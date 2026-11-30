"""Closed-form reduced-rank regression (single layer) and block-rank ERM (multi-layer).

Conventions: X is (n, d_in), Y is (n, d_out), weight matrices are (d_out, d_in) as in nn.Linear,
so the model is Y ≈ X Δᵀ.
"""

from __future__ import annotations

import numpy as np


def ols(X: np.ndarray, Y: np.ndarray) -> np.ndarray:
    """Full-rank least squares Δ̂ = Yᵀ X (XᵀX)⁻¹, shape (d_out, d_in)."""
    return np.linalg.solve(X.T @ X, X.T @ Y).T


def rrr_basis(X: np.ndarray, delta_ols: np.ndarray) -> np.ndarray:
    """Right singular vectors of the fitted values X Δ̂_OLSᵀ, as columns, sorted by singular value.

    The rank-r RRR solution is V[:, :r] V[:, :r]ᵀ Δ̂_OLS.
    """
    _, _, vt = np.linalg.svd(X @ delta_ols.T, full_matrices=False)
    return vt.T


def rrr(X: np.ndarray, Y: np.ndarray, r: int) -> np.ndarray:
    """argmin_{rank(Δ) ≤ r} ‖Y − X Δᵀ‖_F² in closed form."""
    d = ols(X, Y)
    if r <= 0:
        return np.zeros_like(d)
    v = rrr_basis(X, d)[:, :r]
    return v @ (v.T @ d)


def weighted_risk(delta_hat: np.ndarray, delta_star: np.ndarray, sigma_half: np.ndarray) -> float:
    """Exact population excess risk ‖(Δ̂ − Δ*) Σ^{1/2}‖_F²."""
    return float(np.sum(((delta_hat - delta_star) @ sigma_half) ** 2))


def rrr_risk_path(X, Y, delta_star, sigma_half) -> np.ndarray:
    """Population risk of the rank-r RRR estimator for every r = 0..min(d_out, n).

    Uses the orthogonality of V: with A = Vᵀ Δ̂_OLS Σ^{1/2} and B = Vᵀ Δ* Σ^{1/2},
    risk_r = Σ_{j≤r} ‖A_j − B_j‖² + Σ_{j>r} ‖B_j‖².
    """
    d = ols(X, Y)
    v = rrr_basis(X, d)
    if v.shape[1] < v.shape[0]:  # n < d_out: complete the basis (extra directions are never kept)
        q, _ = np.linalg.qr(np.hstack([v, np.eye(v.shape[0])]))
        v = np.hstack([v, q[:, v.shape[1]:]])
    a = v.T @ d @ sigma_half
    b = v.T @ delta_star @ sigma_half
    kept = np.concatenate([[0.0], np.cumsum(np.sum((a - b) ** 2, axis=1))])
    dropped = np.sum(b**2, axis=1)
    tail = np.concatenate([np.cumsum(dropped[::-1])[::-1], [0.0]])
    return kept + tail


def svd_truncation_risk_path(delta, delta_star, sigma_half) -> np.ndarray:
    """Population risk of the *unweighted* truncated SVD of `delta`, for every rank r.

    With `delta = Δ̂_OLS` this is the naive estimator that ignores Σ; with `delta = Δ*` it is the
    noise-free oracle that truncates Δ* instead of Δ*Σ^{1/2}.
    """
    u, s, vt = np.linalg.svd(delta, full_matrices=False)
    err = -delta_star @ sigma_half
    out = [float(np.sum(err**2))]
    for j in range(len(s)):
        err = err + s[j] * np.outer(u[:, j], vt[j] @ sigma_half)
        out.append(float(np.sum(err**2)))
    return np.array(out)


def block_rrr(
    Xs: list[np.ndarray],
    Y: np.ndarray,
    ranks: list[int],
    max_iter: int = 200,
    tol: float = 1e-10,
) -> tuple[list[np.ndarray], dict]:
    """Block-rank ERM: min ‖Y − Σ_ℓ X_ℓ Δ_ℓᵀ‖² s.t. rank(Δ_ℓ) ≤ r_ℓ, by block coordinate descent.

    Each block update is an exact rank-r_ℓ RRR of the current residual on X_ℓ, so the objective
    is monotonically non-increasing.
    """
    d_out = Y.shape[1]
    grams = [X.T @ X for X in Xs]
    solvers = [np.linalg.solve(G, X.T) for G, X in zip(grams, Xs)]  # (d_in, n): OLS operator per block
    deltas = [np.zeros((d_out, X.shape[1])) for X in Xs]
    fitted = [np.zeros_like(Y) for _ in Xs]
    total = np.zeros_like(Y)
    prev = np.inf
    it = 0
    for it in range(1, max_iter + 1):
        for l, (X, G, S, r) in enumerate(zip(Xs, grams, solvers, ranks)):
            resid = Y - (total - fitted[l])
            if r <= 0:
                new = np.zeros_like(deltas[l])
            else:
                d = (S @ resid).T
                # right singular vectors of X dᵀ = top eigenvectors of d G dᵀ (d_out × d_out)
                _, vecs = np.linalg.eigh(d @ G @ d.T)
                v = vecs[:, ::-1][:, :r]
                new = v @ (v.T @ d)
            new_fit = X @ new.T
            total += new_fit - fitted[l]
            deltas[l], fitted[l] = new, new_fit
        obj = float(np.sum((Y - total) ** 2))
        if np.isfinite(prev) and prev - obj <= tol * prev:
            break
        prev = obj
    return deltas, {"iters": it, "train_obj": obj / len(Y)}
