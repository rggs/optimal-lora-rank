"""Model loading, target-module discovery and LoRA / AdaLoRA wrapping with per-module ranks."""

from __future__ import annotations

import math
import re

import torch
import torch.nn as nn
from peft import AdaLoraConfig, LoraConfig, TaskType, get_peft_model
from transformers import AutoModelForCausalLM, AutoModelForSequenceClassification, AutoTokenizer

# Attention q/k/v/o and MLP projections, matched against full module names.
TARGET_PATTERNS = {
    "roberta": r"roberta\.encoder\.layer\.\d+\.(attention\.self\.(query|key|value)|attention\.output\.dense"
               r"|intermediate\.dense|output\.dense)",
    "qwen": r"model\.layers\.\d+\.(self_attn\.[qkvo]_proj|mlp\.(gate|up|down)_proj)",
}


def load_tokenizer(cfg: dict):
    tok = AutoTokenizer.from_pretrained(cfg["model_name"])
    if tok.pad_token is None:
        tok.pad_token = tok.eos_token
    return tok


def load_model(cfg: dict, causal: bool, model=None):
    """Returns (model, tokenizer). Weights are kept in fp32; training uses bf16 autocast.
    `model` lets tests pass a small locally built model instead of downloading `model_name`."""
    tok = load_tokenizer(cfg)
    if model is None:
        cls = AutoModelForCausalLM if causal else AutoModelForSequenceClassification
        kw = {} if causal else dict(num_labels=2)
        model = cls.from_pretrained(cfg["model_name"], dtype=torch.float32, **kw)
    model.config.pad_token_id = tok.pad_token_id
    if cfg.get("gradient_checkpointing"):
        model.gradient_checkpointing_enable()
        model.enable_input_require_grads()
    return model, tok


def target_modules(model: nn.Module, family: str) -> dict[str, nn.Linear]:
    pat = re.compile(TARGET_PATTERNS[family])
    return {n: m for n, m in model.named_modules() if isinstance(m, nn.Linear) and pat.fullmatch(n)}


def widths(modules: dict[str, nn.Linear]) -> dict[str, int]:
    return {n: m.in_features + m.out_features for n, m in modules.items()}


def attach_lora(model, ranks: dict[str, int], cfg: dict, causal: bool):
    """LoRA with a per-module rank (rank 0 = module not adapted). `cfg["scaling"]` sets the update scale:
    rslora (default): lora_alpha / √r_ℓ, so the scale of each module's update does not depend on its rank;
    standard: lora_alpha / r_ℓ;  proportional: alpha_ℓ = alpha_over_r · r_ℓ, i.e. a constant scale."""
    active = {n: int(r) for n, r in ranks.items() if r > 0}
    mode = cfg.get("scaling", "rslora")
    alpha_pattern = {}
    if mode == "proportional":
        alpha_pattern = {re.escape(n): cfg["alpha_over_r"] * r for n, r in active.items()}
    elif mode not in ("rslora", "standard"):
        raise ValueError(mode)
    conf = LoraConfig(
        r=max(active.values()), lora_alpha=cfg["lora_alpha"], lora_dropout=cfg["lora_dropout"],
        target_modules=list(active), rank_pattern={re.escape(n): r for n, r in active.items()},
        alpha_pattern=alpha_pattern, use_rslora=mode == "rslora",
        task_type=TaskType.CAUSAL_LM if causal else TaskType.SEQ_CLS,
    )
    return get_peft_model(model, conf)


def adalora_init_r(budget_rank: int, cfg: dict) -> int:
    return int(math.ceil(cfg["adalora"]["init_r_factor"] * budget_rank))


def attach_adalora(model, names: list[str], budget_rank: int, total_step: int, cfg: dict, causal: bool,
                   target_triplets: int | None = None):
    """AdaLoRA starting from init_r = ⌈init_r_factor · budget_rank⌉ per module. Its budget counts kept
    (singular-value) triplets, summed over modules; `target_triplets` overrides target_r × #modules, so the
    caller can search it to hit a parameter budget. peft's AdaLoRA scales updates by lora_alpha / init_r;
    under `scaling: rslora` we pass lora_alpha·√init_r so the scale is lora_alpha/√init_r, as in rsLoRA."""
    a = cfg["adalora"]
    init_r = adalora_init_r(budget_rank, cfg)
    mode = cfg.get("scaling", "rslora")
    alpha = {"rslora": cfg["lora_alpha"] * math.sqrt(init_r), "standard": cfg["lora_alpha"],
             "proportional": cfg.get("alpha_over_r", 0) * init_r}[mode]
    conf = AdaLoraConfig(
        init_r=init_r, target_r=budget_rank, total_step=total_step,
        tinit=int(a["tinit_frac"] * total_step), tfinal=int(a["tfinal_frac"] * total_step), deltaT=a["deltaT"],
        orth_reg_weight=a["orth_reg_weight"], lora_alpha=alpha, lora_dropout=cfg["lora_dropout"],
        target_modules=names, task_type=TaskType.CAUSAL_LM if causal else TaskType.SEQ_CLS,
    )
    model = get_peft_model(model, conf)
    if target_triplets is not None:
        ra = model.base_model.rankallocator
        if not 1 <= target_triplets <= ra.init_bgt:
            raise ValueError(f"target_triplets={target_triplets} outside [1, {ra.init_bgt}]")
        ra.target_bgt = int(target_triplets)
    return model


def adalora_params(ranks: dict[str, int], widths: dict[str, int]) -> int:
    """Effective trainable parameters of a final AdaLoRA allocation: r_ℓ (d_in + d_out + 1) per module
    (the +1 is the singular value). Masked triplets get zero gradient, so they are not counted."""
    return sum(r * (widths[k] + 1) for k, r in ranks.items())


def adalora_final_ranks(peft_model, names: list[str]) -> dict[str, int]:
    """Final per-module ranks from AdaLoRA's rank_pattern (boolean masks over the init_r directions)."""
    rp = peft_model.peft_config["default"].rank_pattern or {}
    out = {n: 0 for n in names}
    for key, mask in rp.items():
        for n in names:
            if f"{n}." in key or key.endswith(n):
                out[n] = int(sum(mask))
    return out
