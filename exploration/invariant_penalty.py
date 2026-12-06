"""Can ANY L-invariant penalty P <= C*variance work?  Its kernel at d must contain span_phi W~(phi). Check H there."""
import sys
import os; HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, "..", "certificates", "theorem-A")); sys.path.insert(0, HERE)  # margin.py from ../certificates/theorem-A; family.py, rep.py from here
import numpy as np
from scipy.linalg import null_space, orth
src = open(__file__.replace("invariant_penalty.py", "aliasing.py")).read().split("n = 18")[0]
ns = {"__file__": __file__.replace("invariant_penalty.py", "aliasing.py")}; exec(compile(src, "al", "exec"), ns)
Gt, Nd, H = ns["Gt"], ns["Nd"], ns["H"]; Hn = Nd.T @ H @ Nd
rng = np.random.default_rng(4); Ws = []
for _ in range(12):
    a, b = rng.uniform(0, 2*np.pi, 2); t = rng.uniform(0, 2*np.pi, 5) if _ % 2 else np.zeros(5)
    Ws.append(null_space(Nd.T @ Gt(a, b, t) @ Nd, rcond=1e-9))
U = orth(np.hstack(Ws), rcond=1e-8)
print("dim span of transported critical subspaces:", U.shape[1], "of", Nd.shape[1])
print("lambda_min(H) on that span: %.4f" % np.linalg.eigvalsh(U.T @ Hn @ U).min())
