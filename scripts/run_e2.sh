#!/usr/bin/env bash
# E2: multi-layer synthetic (Part B, Theorem B2). CPU only.
set -euo pipefail
cd "$(dirname "$0")/.."
uv run python -m optimal_lora_rank.e2 --config configs/e2.yaml "$@"
uv run python -m optimal_lora_rank.plots e2 --dir results/e2
