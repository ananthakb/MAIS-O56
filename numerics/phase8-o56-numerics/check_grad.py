"""Finite-difference checks of s3model.loss_grad / hessp, and agreement with phase5-certify/model.py FloatModel.
Run: python3 -I check_grad.py"""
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
    try:
        from model import FloatModel  # phase5-certify independent implementation (loop Hessian)
        F = FloatModel(MUL, m, lam)
        print(f"   vs phase5 FloatModel: |dL|={abs(F.loss(x) - L):.2e}, |dg|={np.linalg.norm(F.grad(x) - g):.2e}"
              + (f", |dHv|={np.linalg.norm(F.hess(x) @ d - hv):.2e}" if m <= 7 else ""))
    except ImportError as e:
        print("   phase5 model unavailable:", e)
