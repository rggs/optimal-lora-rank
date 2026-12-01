#!/usr/bin/env bash
# E3: real LoRA. roberta-base on SST-2 / MRPC / QNLI; set QWEN=1 to also run Qwen2.5-0.5B on GSM8K.
# Every stage resumes from results/e3/<model>/runs.csv, so the script can be re-run after interruption.
# Extra args are passed to every e3 call as overrides, e.g.:  scripts/run_e3.sh tasks=[sst2] seeds=[0]
set -euo pipefail
cd "$(dirname "$0")/.."

run_model () {
  local cfg=$1 dir=$2; shift 2
  uv run python -m optimal_lora_rank.e3 --config "$cfg" --stage lr --set "$@"
  uv run python -m optimal_lora_rank.e3 --config "$cfg" --stage pilot kfac alloc sweep stability eps analyze --set "$@"
  uv run python -m optimal_lora_rank.plots e3 --dir "$dir"
}

run_model configs/e3_roberta.yaml results/e3/roberta "$@"
if [[ "${QWEN:-0}" == "1" ]]; then
  run_model configs/e3_qwen.yaml results/e3/qwen "$@"
fi
