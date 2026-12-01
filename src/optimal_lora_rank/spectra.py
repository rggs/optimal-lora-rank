"""Input second moments via forward hooks, weighted spectra, and power-law fits (E3 pilot rule)."""

from __future__ import annotations

import numpy as np
import torch
import torch.nn as nn
from torch.utils.data import DataLoader


class OutputFisher:
    """K-FAC output factor F_out = E[g gᵀ] per module, g = ∂loss/∂(module output) at one token, accumulated
    over non-padding tokens of every backward pass while active. The loss is the batch mean, so g is rescaled
    by the batch size (per-example gradient). The attention mask is read from the model's forward kwargs.
    Use as a context manager around training or a gradient pass; `.result()` returns {name: F_out} (CPU)."""

    def __init__(self, model, modules: dict[str, nn.Linear], device):
        self.model, self.modules = model, modules
        self.sums = {n: torch.zeros(m.out_features, m.out_features, device=device) for n, m in modules.items()}
        self.tokens, self.mask, self.handles = 0, None, []

    def __enter__(self):
        def pre(_, args, kwargs):
            self.mask = kwargs.get("attention_mask")
            if self.mask is not None and torch.is_grad_enabled():
                self.tokens += int(self.mask.sum())

        def fwd(name):
            def f(_, args, out):
                if out.requires_grad and self.mask is not None:
                    mask, scale = self.mask.bool(), self.mask.shape[0]

                    def g_hook(g):
                        g = g[mask] if g.dim() == 3 else g
                        g = g.float() * scale
                        self.sums[name].addmm_(g.T, g)
                    out.register_hook(g_hook)
            return f

        self.handles = [self.model.register_forward_pre_hook(pre, with_kwargs=True)]
        self.handles += [m.register_forward_hook(fwd(n)) for n, m in self.modules.items()]
        return self

    def __exit__(self, *exc):
        for h in self.handles:
            h.remove()

    def result(self) -> dict[str, torch.Tensor]:
        return {n: (s / max(self.tokens, 1)).cpu() for n, s in self.sums.items()}


def two_sided_matrix(W: torch.Tensor, eig_out: dict, p_out: float, eig_in: dict, p_in: float) -> torch.Tensor:
    """diag((μ+ε_o)^p_out) Pᵀ W Q diag((λ+ε_i)^p_in): the same singular values as (F+ε_oI)^p_out W (Σ̂+ε_iI)^p_in,
    with F = P diag(μ) Pᵀ, Σ̂ = Q diag(λ) Qᵀ (each from `sigma_eig`, damped the same way)."""
    M = eig_out["Q"].T @ W.double().cpu() @ eig_in["Q"]
    return (eig_out["lam"] + eig_out["eps"])[:, None] ** p_out * M * (eig_in["lam"] + eig_in["eps"])[None, :] ** p_in


def collect_moments(model, modules: dict[str, nn.Linear], loader: DataLoader, device, with_grad=False, autocast=True):
    """Σ̂_ℓ = mean over non-padding tokens of x xᵀ at each module's input, at the current weights.

    With `with_grad`, also returns the gradient of the mean training loss w.r.t. each target weight
    (the gradient-at-init proxy), averaged over batches. Runs in eval mode (no dropout).
    """
    sums = {n: torch.zeros(m.in_features, m.in_features, device=device) for n, m in modules.items()}
    state = {"mask": None, "tokens": 0}

    def hook(name):
        def f(_, args):
            x = args[0]
            x = x[state["mask"]] if x.dim() == 3 else x
            x = x.detach().float()
            sums[name].addmm_(x.T, x)
        return f

    handles = [m.register_forward_pre_hook(hook(n)) for n, m in modules.items()]
    req = {p: p.requires_grad for p in model.parameters()}
    if with_grad:
        for p in model.parameters():
            p.requires_grad_(False)
        for m in modules.values():
            m.weight.requires_grad_(True)
            m.weight.grad = None
    model.eval()
    batches = 0
    try:
        for batch in loader:
            batch = {k: v.to(device) for k, v in batch.items()}
            state["mask"] = batch["attention_mask"].bool()
            state["tokens"] += int(state["mask"].sum())
            with torch.set_grad_enabled(with_grad), torch.autocast("cuda", dtype=torch.bfloat16, enabled=autocast):
                out = model(**batch)
            if with_grad:
                out.loss.backward()
            batches += 1
    finally:
        for h in handles:
            h.remove()
    sigma = {n: (s / state["tokens"]).cpu() for n, s in sums.items()}
    grads = {}
    if with_grad:
        grads = {n: (m.weight.grad / batches).float().cpu() for n, m in modules.items()}
        for m in modules.values():
            m.weight.grad = None
    for p, r in req.items():
        p.requires_grad_(r)
    return sigma, grads


def sigma_eig(sigma: torch.Tensor, damp: float = 1e-4) -> dict:
    """Eigendecomposition of Σ̂ (float64, CPU) and the damping ε = damp · tr(Σ̂)/d used for Σ̂ + εI.

    Also returns condition numbers: `cond_raw` = λ_max/λ_min of Σ̂ itself (inf if λ_min ≤ 0) and
    `cond_damped` = (λ_max + ε)/(λ_min + ε), the one the weighted spectra actually see.
    """
    S = sigma.double().cpu()
    lam, Q = torch.linalg.eigh((S + S.T) / 2)
    lam = lam.clamp_min(0)
    eps = float(damp * lam.sum() / len(lam))
    lmax, lmin = float(lam[-1]), float(lam[0])
    return dict(lam=lam, Q=Q, eps=eps, lam_max=lmax, lam_min=lmin, trace_over_d=float(lam.mean()),
                cond_raw=lmax / lmin if lmin > 0 else float("inf"), cond_damped=(lmax + eps) / (lmin + eps))


def weighted_matrix(W: torch.Tensor, eig: dict, power: float) -> torch.Tensor:
    """W Q diag((λ+ε)^power): same singular values and left singular vectors as W (Σ̂+εI)^power."""
    if power == 0:
        return W.double().cpu()
    return (W.double().cpu() @ eig["Q"]) * (eig["lam"] + eig["eps"]) ** power


def weighted_spectrum(W: torch.Tensor, sigma: torch.Tensor | dict, power: float = 0.5, damp: float = 1e-4) -> np.ndarray:
    """Singular values of W (Σ̂ + εI)^power, ε = damp · tr(Σ̂)/d. `sigma` may be a precomputed `sigma_eig`."""
    eig = sigma if isinstance(sigma, dict) else sigma_eig(sigma, damp)
    return torch.linalg.svdvals(weighted_matrix(W, eig, power)).numpy()


def left_subspace_overlap(A: torch.Tensor, B: torch.Tensor, ks: list[int]) -> np.ndarray:
    """For each k: ‖U_A,kᵀ U_B,k‖_F² / k ∈ [0, 1], the overlap of the top-k left singular subspaces
    (the output directions a rank-k LoRA B-matrix would span)."""
    Ua = torch.linalg.svd(A, full_matrices=False)[0]
    Ub = torch.linalg.svd(B, full_matrices=False)[0]
    return np.array([float((Ua[:, :k].T @ Ub[:, :k]).pow(2).sum() / k) for k in ks])


def effective_rank(s: np.ndarray) -> float:
    """exp(entropy) of the energy distribution p_i = s_i² / Σ s_j²."""
    p = np.asarray(s, dtype=float) ** 2
    p = p[p > 0] / p.sum()
    return float(np.exp(-(p * np.log(p)).sum()))


def energy_rank(s: np.ndarray, frac: float = 0.9) -> int:
    """Smallest r whose top-r directions hold `frac` of Σ s_i²."""
    e = np.cumsum(np.asarray(s, dtype=float) ** 2)
    return int(np.searchsorted(e, frac * e[-1]) + 1)


def fit_power_law(s: np.ndarray, i_lo: int = 1, i_hi: int = 32) -> dict:
    """Least-squares fit of log s_i = log C − α log i over i ∈ [i_lo, i_hi]."""
    s = np.asarray(s)
    i = np.arange(1, len(s) + 1)
    sel = (i >= i_lo) & (i <= min(i_hi, len(s))) & (s > 0)
    slope, icept = np.polyfit(np.log(i[sel]), np.log(s[sel]), 1)
    pred = icept + slope * np.log(i[sel])
    resid = np.log(s[sel]) - pred
    r2 = 1 - resid.var() / np.log(s[sel]).var()
    return dict(C=float(np.exp(icept)), alpha=float(-slope), r2=float(r2))
