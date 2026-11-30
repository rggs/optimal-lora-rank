"""Synthetic linear problems y = Δ* x + ξ with a prescribed weighted spectrum of M* = Δ* Σ^{1/2}."""

from __future__ import annotations

from dataclasses import dataclass

import numpy as np


def random_orthonormal(d: int, k: int, rng: np.random.Generator) -> np.ndarray:
    q, r = np.linalg.qr(rng.standard_normal((d, k)))
    return q * np.sign(np.diag(r))


@dataclass
class Layer:
    delta_star: np.ndarray  # (d_out, d_in)
    sigma_half: np.ndarray  # (d_in, d_in), symmetric Σ^{1/2}
    s: np.ndarray  # singular values of Δ* Σ^{1/2}

    @property
    def d_out(self):
        return self.delta_star.shape[0]

    @property
    def d_in(self):
        return self.delta_star.shape[1]


def make_layer(d_in, d_out, C, alpha, cov_decay, rng, basis: str = "random") -> Layer:
    """Σ has eigenvalues ∝ j^{-cov_decay} (mean 1) in a random basis; M* = U diag(C i^{-α}) Vᵀ.

    basis="random": V is independent of Σ's eigenbasis. basis="aligned": V is Σ's top eigenvectors in
    order, so s_i(Δ*) ∝ i^{-(α - cov_decay/2)}, a different power law from s_i(M*) = C i^{-α}.
    """
    lam = np.arange(1, d_in + 1, dtype=float) ** (-cov_decay)
    lam *= d_in / lam.sum()
    Q = random_orthonormal(d_in, d_in, rng)
    sigma_half = (Q * np.sqrt(lam)) @ Q.T
    sigma_inv_half = (Q / np.sqrt(lam)) @ Q.T
    k = min(d_in, d_out)
    s = C * np.arange(1, k + 1, dtype=float) ** (-alpha)
    V = Q[:, :k] if basis == "aligned" else random_orthonormal(d_in, k, rng)
    M = (random_orthonormal(d_out, k, rng) * s) @ V.T
    return Layer(delta_star=M @ sigma_inv_half, sigma_half=sigma_half, s=s)


def sample(layers: list[Layer], n: int, noise: float, rng) -> tuple[list[np.ndarray], np.ndarray]:
    """Independent Gaussian feature blocks x_ℓ ~ N(0, Σ_ℓ) and a shared output y = Σ Δ*_ℓ x_ℓ + ξ."""
    Xs = [rng.standard_normal((n, L.d_in)) @ L.sigma_half for L in layers]
    Y = sum(X @ L.delta_star.T for X, L in zip(Xs, layers))
    Y = Y + noise * rng.standard_normal(Y.shape)
    return Xs, Y
