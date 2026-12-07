#!/bin/bash
# Full grid, in priority order. Each cell is resumable (seeds already in the jsonl are skipped).
# Usage: bash run_grid.sh > results/grid.log 2>&1
# Stops with a nonzero exit status as soon as any run fails. Prints GRID DONE only after checking that every
# expected cell file exists and holds at least $SEEDS records.
set -euo pipefail
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
cd "$(dirname "$0")"
S=${SEEDS:-50}
CELLS=()
cell() {  # cell m tau lam: run seeds 0..S-1 of one cell and remember its output file for the final check
  python3 -I run_cell.py "$1" "$2" "$3" 0 "$S" 4 800
  CELLS+=("results/cell_m$1_tau$(printf '%g' "$2")_lam$(printf '%g' "$3").jsonl")
}
for m in 100 128; do
  for tau in 1 0.1; do
    for lam in 1e-2 3e-3 1e-3 3e-4 1e-4; do
      cell $m $tau $lam
    done
  done
done
for m in 8 18; do
  for tau in 1 0.1; do
    for lam in 1e-2 3e-3 1e-3 3e-4 1e-4; do
      cell $m $tau $lam
    done
  done
done
for m in 100 128; do
  for tau in 1 0.1; do
    cell $m $tau 3e-5
  done
done
for f in "${CELLS[@]}"; do
  [ -s "$f" ] || { echo "MISSING OR EMPTY: $f" >&2; exit 1; }
  n=$(wc -l < "$f")
  [ "$n" -ge "$S" ] || { echo "INCOMPLETE: $f has $n records, expected at least $S" >&2; exit 1; }
done
echo "GRID DONE (${#CELLS[@]} cells checked)"
