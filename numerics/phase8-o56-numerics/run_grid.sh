#!/bin/bash
# Full grid, in priority order. Each cell is resumable (seeds already in the jsonl are skipped).
# Usage: bash run_grid.sh > results/grid.log 2>&1
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
cd "$(dirname "$0")"
S=${SEEDS:-50}
for m in 100 128; do
  for tau in 1 0.1; do
    for lam in 1e-2 3e-3 1e-3 3e-4 1e-4; do
      python3 -I run_cell.py $m $tau $lam 0 $S 4 800
    done
  done
done
for m in 8 18; do
  for tau in 1 0.1; do
    for lam in 1e-2 3e-3 1e-3 3e-4 1e-4; do
      python3 -I run_cell.py $m $tau $lam 0 $S 4 800
    done
  done
done
for m in 100 128; do
  for tau in 1 0.1; do
    python3 -I run_cell.py $m $tau 3e-5 0 $S 4 800
  done
done
