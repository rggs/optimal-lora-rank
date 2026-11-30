"""Config loading, seeding and CSV logging shared by all experiments."""

from __future__ import annotations

import csv
import json
import os
import random
from pathlib import Path

import numpy as np
import yaml


def load_config(path: str | os.PathLike, overrides: list[str] | None = None) -> dict:
    """Load a YAML config. `overrides` are `key.sub=value` strings (value parsed as YAML)."""
    with open(path) as f:
        cfg = yaml.safe_load(f)
    for ov in overrides or []:
        key, val = ov.split("=", 1)
        node = cfg
        *parents, leaf = key.split(".")
        for p in parents:
            node = node.setdefault(p, {})
        node[leaf] = yaml.safe_load(val)
    return cfg


def set_seed(seed: int) -> None:
    random.seed(seed)
    np.random.seed(seed)
    try:
        import torch

        torch.manual_seed(seed)
        torch.cuda.manual_seed_all(seed)
    except ImportError:
        pass


def rng_for(*keys: int) -> np.random.Generator:
    """Deterministic numpy Generator derived from a tuple of integer keys."""
    return np.random.default_rng(np.random.SeedSequence([int(k) for k in keys]))


class CsvLog:
    """Append-only CSV with a fixed header; supports resuming via `done(key_cols)`."""

    def __init__(self, path: str | os.PathLike, fields: list[str]):
        self.path = Path(path)
        self.fields = fields
        self.path.parent.mkdir(parents=True, exist_ok=True)
        if not self.path.exists():
            with open(self.path, "w", newline="") as f:
                csv.DictWriter(f, fieldnames=fields).writeheader()

    def write(self, row: dict) -> None:
        with open(self.path, "a", newline="") as f:
            csv.DictWriter(f, fieldnames=self.fields, extrasaction="ignore").writerow(row)

    def done(self, key_cols: list[str]) -> set[tuple[str, ...]]:
        with open(self.path, newline="") as f:
            return {tuple(r[k] for k in key_cols) for r in csv.DictReader(f)}


def save_json(obj, path: str | os.PathLike) -> None:
    Path(path).parent.mkdir(parents=True, exist_ok=True)
    with open(path, "w") as f:
        json.dump(obj, f, indent=2)


def ranks_to_str(ranks) -> str:
    return "|".join(str(int(r)) for r in ranks)
