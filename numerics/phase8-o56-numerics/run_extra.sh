#!/bin/bash
# Extensions after run_grid.sh: lambda = 1e-5 (m = 100, 128), seeds 50..99 for m = 100, audits, continuations.
# Usage: bash run_extra.sh > results/extra.log 2>&1
# Stops with a nonzero exit status as soon as any run fails. Prints EXTRA DONE only after checking that every
# expected output exists and is complete.
set -euo pipefail
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
cd "$(dirname "$0")"
fail() { echo "INCOMPLETE: $*" >&2; exit 1; }
cellfile() { echo "results/cell_m$1_tau$(printf '%g' "$2")_lam$(printf '%g' "$3").jsonl"; }
need_cell() {  # need_cell m tau lam n: the cell file exists with at least n records
  local f; f=$(cellfile "$1" "$2" "$3")
  [ -s "$f" ] || fail "$f missing or empty"
  [ "$(wc -l < "$f")" -ge "$4" ] || fail "$f has fewer than $4 records"
}
live_seeds() {  # live_seeds m tau lam lo hi: number of grid records with lo <= seed < hi that did not die
  python3 -I -c 'import json,sys; f,lo,hi=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]); print(sum(1 for l in open(f) for r in [json.loads(l)] if lo<=r["seed"]<hi and r["status"]!="died"))' \
    "$(cellfile "$1" "$2" "$3")" "$4" "$5"
}
continuation() {  # continuation m tau lam0 lo hi: run, then require one block per non-died seed
  local out; out="results/continuation_m$1_tau$(printf '%g' "$2")_lam$(printf '%g' "$3").txt"
  python3 -I continuation.py "$@" > "$out"
  [ "$(grep -c '^seed ' "$out")" -eq "$(live_seeds "$@")" ] || fail "$out does not have one block per seed"
}
audit() {  # audit m tau lam lo hi: run, then require the three summary lines
  local out; out="results/audit_m$1_tau$(printf '%g' "$2")_lam$(printf '%g' "$3").txt"
  python3 -I audit_integration.py "$@" > "$out"
  [ "$(grep -c '^max |db| grid vs [ABC]:' "$out")" -eq 3 ] || fail "$out lacks its summary lines"
}

# lambda = 1e-5, seeds 0..49, m = 100 and 128
for m in 100 128; do for tau in 1 0.1; do python3 -I run_cell.py $m $tau 1e-5 0 50 4 800; done; done
# seeds 50..99 for m = 100 at every lambda (seeds 0..49 are already present and are skipped)
for tau in 1 0.1; do for lam in 1e-2 3e-3 1e-3 3e-4 1e-4 3e-5 1e-5; do
  python3 -I run_cell.py 100 $tau $lam 0 100 4 800
done; done
for tau in 1 0.1; do for lam in 1e-2 3e-3 1e-3 3e-4 1e-4 3e-5 1e-5; do need_cell 100 $tau $lam 100; done; done
for tau in 1 0.1; do need_cell 128 $tau 1e-5 50; done

# integration audits, seeds 0..7
audit 100 1 1e-4 0 8
audit 100 0.1 3e-5 0 8
audit 100 0.1 1e-2 0 8

# continuations (seed ranges as archived: 8 seeds at tau = 1, 4 at tau = 0.1, and seeds 6..9 at width 8)
continuation 100 1 3e-5 0 8
continuation 100 0.1 3e-5 0 4
continuation 8 0.1 1e-4 6 10

echo EXTRA DONE
# NOTE on the archive: results/extra.log is from a run of an earlier version of this script, whose two m = 100
# continuation lines asked for 20 seeds. That run completed the cells and the audits; its first continuation was
# killed by the memory limit (solve_ivp stored every step), so the log ends with "Terminated". continuation.py now
# stores only the end point, and the archived continuation files come from separate reruns with the seed ranges
# above (the width-8 continuation was also run separately). See README.md, "Results".
