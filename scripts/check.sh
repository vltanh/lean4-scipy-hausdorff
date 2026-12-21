#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
python3 -c 'if not __debug__: raise SystemExit("Enable Python assertions before running the checks.")'
python3 experiments/independent.py
python3 experiments/check.py
python3 experiments/validate.py
python3 experiments/replay.py
python3 experiments/fluctuations.py
