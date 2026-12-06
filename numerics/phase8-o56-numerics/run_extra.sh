#!/bin/bash
# Extensions after run_grid.sh: lambda = 1e-5 (m = 100, 128), seeds 50..99 for m = 100, audits, continuation.
# Usage: bash run_extra.sh > results/extra.log 2>&1
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
cd "$(dirname "$0")"
for m in 100 128; do for tau in 1 0.1; do python3 -I run_cell.py $m $tau 1e-5 0 50 4 800; done; done
for tau in 1 0.1; do for lam in 1e-2 3e-3 1e-3 3e-4 1e-4 3e-5 1e-5; do python3 -I run_cell.py 100 $tau $lam 0 100 4 800; done; done
python3 -I audit_integration.py 100 1 1e-4 0 8 > results/audit_m100_tau1_lam0.0001.txt
python3 -I audit_integration.py 100 0.1 3e-5 0 8 > results/audit_m100_tau0.1_lam3e-05.txt
python3 -I audit_integration.py 100 0.1 1e-2 0 8 > results/audit_m100_tau0.1_lam0.01.txt
python3 -I continuation.py 100 1 3e-5 0 20 > results/continuation_m100_tau1_lam3e-05.txt
python3 -I continuation.py 100 0.1 3e-5 0 20 > results/continuation_m100_tau0.1_lam3e-05.txt
echo EXTRA DONE
# NOTE: the two continuation lines above were first run with 20 seeds and were killed by the memory limit
# (solve_ivp stored every step); continuation.py now stores only the end point and was rerun with 8 seeds (tau = 1) and 4 seeds (tau = 0.1):
#   python3 -I continuation.py 100 1 3e-5 0 8 > results/continuation_m100_tau1_lam3e-05.txt
#   python3 -I continuation.py 100 0.1 3e-5 0 4 > results/continuation_m100_tau0.1_lam3e-05.txt
