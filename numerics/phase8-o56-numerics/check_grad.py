"""Finite-difference checks of s3model.loss_grad / hessp, and agreement with phase5-certify/model.py FloatModel.
Run: python3 -I check_grad.py
Fails (exit status 1) if any check exceeds its tolerance or if the independent implementation cannot be imported."""
import sys, os
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, here)
import numpy as np
from s3model import Model, MUL
sys.path.insert(1, os.path.join(here, "..", "phase5-certify"))
rng = np.random.default_rng(12345)
for m, lam, sc in ((2, 1e-3, 1.0), (7, 3e-2, 0.5), (100, 1e-4, 0.3)):
    M = Model(m, lam)
    x = rng.normal(size=18 * m) * sc
    d = rng.normal(size=18 * m)
    L, g = M.loss_grad(x)
    h = 1e-6
    fd = (M.loss(x + h * d) - M.loss(x - h * d)) / (2 * h)
    hv = M.hessp(x, d)
    fdh = (M.grad(x + h * d) - M.grad(x - h * d)) / (2 * h)
    print(f"m={m} lam={lam}: dir-deriv rel err {abs(fd - g @ d) / abs(g @ d):.2e}; "
          f"Hv rel err {np.linalg.norm(hv - fdh) / np.linalg.norm(hv):.2e}; L={L:.6f}")
    ok = abs(fd - g @ d) / abs(g @ d) < 1e-5 and np.linalg.norm(hv - fdh) / np.linalg.norm(hv) < 1e-5
    from model import FloatModel  # phase5-certify independent implementation (loop Hessian); required
    F = FloatModel(MUL, m, lam)
    dL, dg = abs(F.loss(x) - L), np.linalg.norm(F.grad(x) - g)
    dHv = np.linalg.norm(F.hess(x) @ d - hv) if m <= 7 else 0.0
    print(f"   vs phase5 FloatModel: |dL|={dL:.2e}, |dg|={dg:.2e}" + (f", |dHv|={dHv:.2e}" if m <= 7 else ""))
    ok = ok and dL < 1e-10 and dg < 1e-10 and dHv < 1e-10
    if not ok:
        print("FAILED")
        sys.exit(1)
print("all checks passed")
