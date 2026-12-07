"""The second-order constant m(p) on the stratum "exactly one t_j different" (paper, Observation E.3).

m(p) is the quantity computed by strata.py (lambda_min of H on W(p) minus T_p). This script evaluates it at
alpha, beta in {(0,0), (1.1,0.2), (0.6283,1.8850)}, for each index j = 0..4 and t_j in {0.7, 2.3} (the other
t's zero), and at a few generic points. It shows that m is NOT constant on that stratum: it depends on which
t_j differs, on (alpha, beta), and slightly on t_j. Floating point; digits beyond the fifth depend on BLAS.
"""
import os
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
src = open(os.path.join(HERE, "strata.py")).read().split("rng = np.random.default_rng(3)")[0]
exec(compile(src, os.path.join(HERE, "strata.py"), "exec"))  # defines info(p) exactly as strata.py does
rng = np.random.default_rng(5)
ms = []
for (a, b) in [(0, 0), (1.1, 0.2), (0.6283, 1.8850)]:
    for j in range(5):
        for t in [0.7, 2.3]:
            p = np.zeros(7); p[0] = a; p[1] = b; p[2 + j] = t
            rk, m = info(p); ms.append(m)
            print(f"alpha={a} beta={b} t_{j}={t} (others 0): rank J_A={rk}  m={m:.6f}", flush=True)
print(f"one t_j different: min m = {min(ms):.6f}, max m = {max(ms):.6f} over {len(ms)} points")
for k in range(4):
    p = np.r_[rng.uniform(0, 2 * np.pi, 2), rng.uniform(0, 2 * np.pi, 5)]
    rk, m = info(p); print(f"generic (all seven angles random): rank J_A={rk}  m={m:.6f}")
for k in range(3):
    p = np.r_[0, 0, rng.uniform(0, 2 * np.pi, 5)]
    rk, m = info(p); print(f"generic (alpha=beta=0, t random): rank J_A={rk}  m={m:.6f}")
