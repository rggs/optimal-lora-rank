"""One training recipe for every E3 method: AdamW, linear warmup (warmup_ratio of the steps) then linear decay,
gradient clipping (max_grad_norm), bf16 autocast, checkpoint selection and early stopping on dev cross-entropy,
and an automatic collapse flag (dev accuracy at chance after half of training)."""

from __future__ import annotations

import math
import time

import numpy as np
import torch
from torch.utils.data import DataLoader
from transformers import get_linear_schedule_with_warmup


def total_steps(n: int, t: dict) -> int:
    return int(np.clip(t["max_epochs"] * math.ceil(n / t["batch_size"]), t["min_steps"], t["max_steps"]))


@torch.no_grad()
def evaluate(model, data: list[dict], collate, meta: dict, batch_size: int, device) -> dict:
    model.eval()
    preds, labels, loss_sum, tok_sum = [], [], 0.0, 0
    for batch in DataLoader(data, batch_size=batch_size, collate_fn=collate):
        batch = {k: v.to(device) for k, v in batch.items()}
        with torch.autocast("cuda", dtype=torch.bfloat16):
            out = model(**batch)
        if meta["causal"]:
            ntok = int((batch["labels"][:, 1:] != -100).sum())
            loss_sum += float(out.loss) * ntok
            tok_sum += ntok
        else:
            loss_sum += float(torch.nn.functional.cross_entropy(out.logits.float(), batch["labels"], reduction="sum"))
            tok_sum += len(batch["labels"])
            preds.append(out.logits.argmax(-1).cpu())
            labels.append(batch["labels"].cpu())
    if meta["causal"]:
        loss = loss_sum / max(tok_sum, 1)
        return dict(score=-loss, loss=loss)
    p, y = torch.cat(preds).numpy(), torch.cat(labels).numpy()
    acc = float((p == y).mean())
    tp, fp, fn = ((p == 1) & (y == 1)).sum(), ((p == 1) & (y == 0)).sum(), ((p == 0) & (y == 1)).sum()
    f1 = float(2 * tp / max(2 * tp + fp + fn, 1))
    return dict(score=f1 if meta["metric"] == "f1" else acc, accuracy=acc, f1=f1, loss=loss_sum / max(tok_sum, 1))


def chance_accuracy(data: list[dict]) -> float:
    """Majority-class rate: the accuracy of a constant predictor."""
    y = np.array([b["labels"] for b in data])
    return float(np.bincount(y).max() / len(y))


def train(model, data, collate, t: dict, lr: float, seed: int, device, adalora_select_from: int | None = None,
          on_step=None, log=print) -> dict:
    """Train trainable params of `model`; restores the weights with the lowest dev cross-entropy.

    `adalora_select_from`: checkpoints before this step are not eligible (AdaLoRA's rank budget is only
    final after total_step − tfinal), and early stopping cannot trigger before it either.
    `on_step(step)` is called after optimizer.step() and before zero_grad() (AdaLoRA's update hook).
    Collapse (classification only): dev accuracy at the first evaluation at or after T/2 (the last one if
    training stopped earlier) is at most the majority-class rate + `collapse_margin`.
    """
    params = [p for p in model.parameters() if p.requires_grad]
    opt = torch.optim.AdamW(params, lr=lr, weight_decay=t["weight_decay"])
    T = total_steps(len(data.train), t)
    sched = get_linear_schedule_with_warmup(opt, int(t["warmup_ratio"] * T), T)
    loader = DataLoader(data.train, batch_size=t["batch_size"], shuffle=True, collate_fn=collate,
                        generator=torch.Generator().manual_seed(seed), drop_last=len(data.train) > t["batch_size"])
    select_from = adalora_select_from or 0
    best, best_score, best_state, best_step, bad, step, t0 = math.inf, None, None, 0, 0, 0, time.time()
    acc_mid = None
    names = {id(p): n for n, p in model.named_parameters()}
    done = False
    while not done:
        for batch in loader:
            model.train()
            batch = {k: v.to(device) for k, v in batch.items()}
            with torch.autocast("cuda", dtype=torch.bfloat16):
                loss = model(**batch).loss
            loss.backward()
            torch.nn.utils.clip_grad_norm_(params, t["max_grad_norm"])
            opt.step()
            sched.step()
            if on_step is not None:
                on_step(step)
            opt.zero_grad(set_to_none=True)
            step += 1
            if step % t["eval_every"] == 0 or step == T:
                ev = evaluate(model, data.dev, collate, data.meta, t["eval_batch_size"], device)
                if acc_mid is None and step >= T / 2:
                    acc_mid = ev.get("accuracy")
                last_acc = ev.get("accuracy")
                if step >= select_from:
                    if ev["loss"] < best:
                        best, best_score, best_step, bad = ev["loss"], ev["score"], step, 0
                        best_state = {names[id(p)]: p.detach().to("cpu", copy=True) for p in params}
                    else:
                        bad += 1
                log(f"  step {step}/{T} loss {loss.item():.4f} dev ce {ev['loss']:.4f} score {ev['score']:.4f} "
                    f"best ce {best:.4f}@{best_step}")
                if bad >= t["patience"]:
                    done = True
            if step >= T or done:
                done = True
                break
    if best_state is not None:
        with torch.no_grad():
            for n, p in model.named_parameters():
                if n in best_state:
                    p.copy_(best_state[n].to(p.device))
    out = dict(dev_best=best_score, dev_loss=best, best_step=best_step, steps=step, total_steps=T,
               secs=time.time() - t0)
    if not data.meta["causal"]:
        chance = chance_accuracy(data.dev)
        acc_mid = last_acc if acc_mid is None else acc_mid
        out.update(dev_acc_mid=acc_mid, chance=chance, collapsed=acc_mid <= chance + t.get("collapse_margin", 0.02))
    return out
