"""Self-test of certkit's outward-rounded printing (run: python3 -I test_certkit.py; exits nonzero on failure)."""
import os, sys
from fractions import Fraction
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
import flint
from flint import arb
import certkit as C

fails = []
def check(got, want, what):
    if got != want:
        fails.append(f"{what}: got {got!r}, want {want!r}")

# floats are converted exactly: 0.19120397543636128 rounded down/up at 6 digits
check(C.lo(0.19120397543636128, 6), "0.191203", "lo float")
check(C.hi(0.29034326367012453, 6), "0.290344", "hi float")
check(C.lo(0.05948645862601969, 6), "0.059486", "lo c")
check(C.lo(-0.5, 2), "-0.50", "lo exact negative")
check(C.lo(-0.501, 2), "-0.51", "lo negative rounds away from 0")
check(C.hi(-0.501, 2), "-0.50", "hi negative rounds toward 0")
check(C.lo(Fraction(1, 3), 4, "e"), "3.3333e-01", "lo sci")
check(C.hi(Fraction(1, 3), 4, "e"), "3.3334e-01", "hi sci")
check(C.hi(Fraction(99999, 100000), 2, "e"), "1.00e+00", "hi sci carry")
check(C.lo(Fraction(-99999, 100000), 2, "e"), "-1.00e+00", "lo sci negative carry")
check(C.lo(Fraction(1, 10 ** 30), 3, "e"), "1.000e-30", "lo sci exact power")
check(C.lo(float("nan")), "nan", "nan")
# arb: lower endpoint below the true value, upper above; compare with exact rationals
flint.ctx.prec = 200
x = arb(1) / 3
check(C.lo(x, 20), "0.33333333333333333333", "lo arb")
check(C.hi(x, 20), "0.33333333333333333334", "hi arb")
for _ in range(2000):
    v = np.random.default_rng(_).normal() * 10.0 ** np.random.default_rng(_ + 7).integers(-12, 12)
    for st in ("f", "e"):
        d = 6
        q = Fraction(float(v))
        L, H = Fraction(C.lo(v, d, st)), Fraction(C.hi(v, d, st))
        if not (L <= q <= H):
            fails.append(f"bracket {v} {st}: {L} {H}")
print("certkit self-test:", "PASS" if not fails else "FAIL")
for f in fails:
    print("  ", f)
sys.exit(1 if fails else 0)
