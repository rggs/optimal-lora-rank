#!/usr/bin/env bash
# E1: single-layer synthetic (Part A). CPU only, about a minute.
set -euo pipefail
cd "$(dirname "$0")/.."
uv run python -m optimal_lora_rank.e1 --config configs/e1.yaml "$@"
uv run python -m optimal_lora_rank.plots e1 --dir results/e1
