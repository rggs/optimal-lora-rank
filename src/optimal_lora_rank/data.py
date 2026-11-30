"""Task loading for E3: GLUE classification (RoBERTa) and GSM8K causal LM (Qwen).

Splits: the HF train split is shuffled once with `data_seed`; the first `dev_size` examples form the
early-stopping dev set and the next n form the training subsample (so subsamples are nested in n).
Reported metrics are on the official validation split (GLUE) / test split (GSM8K, loss only).
"""

from __future__ import annotations

from dataclasses import dataclass

import torch
from datasets import load_dataset

TASKS = {
    "sst2": dict(hf=("nyu-mll/glue", "sst2"), text=("sentence", None), metric="accuracy", eval_split="validation"),
    "mrpc": dict(hf=("nyu-mll/glue", "mrpc"), text=("sentence1", "sentence2"), metric="f1", eval_split="validation"),
    "qnli": dict(hf=("nyu-mll/glue", "qnli"), text=("question", "sentence"), metric="accuracy", eval_split="validation"),
    "gsm8k": dict(hf=("openai/gsm8k", "main"), causal=True, metric="neg_loss", eval_split="test"),
}


@dataclass
class TaskData:
    train: list[dict]
    dev: list[dict]
    eval: list[dict]
    meta: dict


def _encode_cls(ds, tok, keys, max_len):
    a, b = keys
    enc = tok(ds[a], ds[b] if b else None, truncation=True, max_length=max_len)
    return [dict(input_ids=i, attention_mask=m, labels=int(y))
            for i, m, y in zip(enc["input_ids"], enc["attention_mask"], ds["label"])]


def _encode_causal(ds, tok, max_len):
    out = []
    for q, a in zip(ds["question"], ds["answer"]):
        p = tok(f"Question: {q}\nAnswer:", add_special_tokens=False)["input_ids"]
        t = tok(" " + a, add_special_tokens=False)["input_ids"] + [tok.eos_token_id]
        ids = (p + t)[:max_len]
        out.append(dict(input_ids=ids, attention_mask=[1] * len(ids), labels=([-100] * len(p) + t)[:max_len]))
    return out


def load_task(task, tok, n, dev_size, eval_size, max_len, data_seed=0, half=None) -> TaskData:
    """`half` in {None, 0, 1} selects a disjoint half of the n-example subsample (stability check)."""
    spec = TASKS[task]
    raw = load_dataset(*spec["hf"])
    tr = raw["train"].shuffle(seed=data_seed)
    n_actual = min(n, len(tr) - dev_size)
    idx = list(range(dev_size, dev_size + n_actual))
    if half is not None:
        idx = idx[: n_actual // 2] if half == 0 else idx[n_actual // 2:]
    ev = raw[spec["eval_split"]]
    if eval_size and len(ev) > eval_size:
        ev = ev.shuffle(seed=data_seed).select(range(eval_size))
    enc = (lambda d: _encode_causal(d[:], tok, max_len)) if spec.get("causal") else \
          (lambda d: _encode_cls(d[:], tok, spec["text"], max_len))
    return TaskData(train=enc(tr.select(idx)), dev=enc(tr.select(range(dev_size))), eval=enc(ev),
                    meta=dict(task=task, metric=spec["metric"], causal=bool(spec.get("causal")), n_actual=len(idx)))


def make_collate(pad_id: int):
    def collate(batch):
        L = max(len(b["input_ids"]) for b in batch)
        pad = lambda key, v: torch.tensor([b[key] + [v] * (L - len(b[key])) for b in batch])
        out = dict(input_ids=pad("input_ids", pad_id), attention_mask=pad("attention_mask", 0))
        if isinstance(batch[0]["labels"], list):
            out["labels"] = pad("labels", -100)
        else:
            out["labels"] = torch.tensor([b["labels"] for b in batch])
        return out

    return collate
