"""Exact MAIS-A5 x^2 network on S3 (vectorized numpy): loss, gradient, Hessian-vector product, observables.

    L(theta) = |G|^-2 sum_{a,b} [ logsumexp_c f(a,b)(c) - f(a,b)(ab) ] + lam * ||theta||^2   (no 1/2)
    f(a,b)(c) = sum_i (u_i(a) + v_i(b))^2 w_i(c).

Layout (same as research/numerics/phase5-certify/model.py): theta flat of length 3*m*n,
index (i, t, g) -> i*3n + t*n + g, t = 0 (u), 1 (v), 2 (w).  Group S3 with the element order and
multiplication (ab)(x) = a(b(x)) of phase5-certify/model.py.
"""
import numpy as np


def S3():
    gens = [(1, 0, 2), (1, 2, 0)]
    e = (0, 1, 2)
    els, frontier = [e], [e]
    while frontier:
        new = []
        for g in frontier:
            for s in gens:
                h = tuple(g[s[x]] for x in range(3))
                if h not in els:
                    els.append(h); new.append(h)
        frontier = new
    idx = {g: i for i, g in enumerate(els)}
    N = len(els)
    mul = np.array([[idx[tuple(a[b[x]] for x in range(3))] for b in els] for a in els])
    inv = np.array([[k for k in range(N) if mul[i, k] == 0][0] for i in range(N)])
    sgn = np.array([round(np.linalg.det(np.eye(3)[list(g)])) for g in els], dtype=float)
    chi_std = np.array([sum(1 for k in range(3) if g[k] == k) - 1 for g in els], dtype=float)
    return els, mul, inv, sgn, chi_std


ELS, MUL, INV, SGN, CHI_STD = S3()
N_G = 6
Y = np.zeros((6, 6, 6))
for _a in range(6):
    for _b in range(6):
        Y[_a, _b, MUL[_a, _b]] = 1.0
PSI = {nm: np.array([[[chi[MUL[MUL[a, b], INV[c]]] for c in range(6)] for b in range(6)] for a in range(6)])
       for nm, chi in (("sgn", SGN), ("std", CHI_STD))}
PSI_N = {k: v / np.linalg.norm(v) for k, v in PSI.items()}
SGN_UNIT = SGN / np.sqrt(6.0)


class Model:
    def __init__(self, m, lam):
        self.m, self.lam, self.n = m, lam, 6

    def split(self, x):
        t = x.reshape(self.m, 3, 6)
        return t[:, 0], t[:, 1], t[:, 2]

    def logits(self, x):
        u, v, w = self.split(x)
        s = u[:, :, None] + v[:, None, :]
        return np.einsum("iab,ic->abc", s * s, w, optimize=True)

    def ce(self, x):
        f = self.logits(x)
        fm = f.max(2, keepdims=True)
        lse = np.log(np.exp(f - fm).sum(2)) + fm[:, :, 0]
        return (lse - (f * Y).sum(2)).sum() / 36.0

    def loss(self, x):
        return self.ce(x) + self.lam * np.dot(x, x)

    def _resid(self, s, w):
        f = np.einsum("iab,ic->abc", s * s, w, optimize=True)
        e = np.exp(f - f.max(2, keepdims=True))
        P = e / e.sum(2, keepdims=True)
        return P, (P - Y) / 36.0

    def loss_grad(self, x):
        u, v, w = self.split(x)
        s = u[:, :, None] + v[:, None, :]
        h = s * s
        f = np.einsum("iab,ic->abc", h, w, optimize=True)
        fm = f.max(2, keepdims=True)
        e = np.exp(f - fm)
        Z = e.sum(2, keepdims=True)
        R = (e / Z - Y) / 36.0
        L = (np.log(Z[:, :, 0]) + fm[:, :, 0] - (f * Y).sum(2)).sum() / 36.0 + self.lam * np.dot(x, x)
        gw = np.einsum("abc,iab->ic", R, h, optimize=True)
        gs = 2 * s * np.einsum("abc,ic->iab", R, w, optimize=True)
        g = np.stack([gs.sum(2), gs.sum(1), gw], 1)
        return L, g.ravel() + 2 * self.lam * x

    def grad(self, x):
        return self.loss_grad(x)[1]

    def hessp(self, x, d):
        """Exact Hessian-vector product H(x) d."""
        u, v, w = self.split(x)
        du, dv, dw = self.split(d)
        s = u[:, :, None] + v[:, None, :]
        ds = du[:, :, None] + dv[:, None, :]
        h = s * s
        P, R = self._resid(s, w)
        # df(a,b,c) = sum_i 2 s ds w + h dw
        df = np.einsum("iab,ic->abc", 2 * s * ds, w, optimize=True) + np.einsum("iab,ic->abc", h, dw, optimize=True)
        # dP = P*(df - <P,df>) ; dR = dP/36
        dR = P * (df - (P * df).sum(2, keepdims=True)) / 36.0
        # grad_w = sum_ab R h  -> d: dR h + R 2 s ds
        gw = np.einsum("abc,iab->ic", dR, h, optimize=True) + np.einsum("abc,iab->ic", R, 2 * s * ds, optimize=True)
        # grad_s = 2 s (R.w) -> d: 2 ds (R.w) + 2 s (dR.w) + 2 s (R.dw)
        Rw = np.einsum("abc,ic->iab", R, w, optimize=True)
        gs = 2 * ds * Rw + 2 * s * (np.einsum("abc,ic->iab", dR, w, optimize=True) +
                                     np.einsum("abc,ic->iab", R, dw, optimize=True))
        g = np.stack([gs.sum(2), gs.sum(1), gw], 1)
        return g.ravel() + 2 * self.lam * d


# ----------------------------------------------------------------------------- observables
def class_weights(f):
    """(b_sgn, b_std) of logits f[a,b,c]; beta = 0 convention when centred logits vanish."""
    lt = f - f.mean(2, keepdims=True)
    nl = np.linalg.norm(lt)
    if nl == 0.0:
        return 0.0, 0.0
    return tuple(abs((lt * PSI_N[k]).sum()) / nl for k in ("sgn", "std"))


def neuron_stats(x, m):
    """Per neuron: norm, centred energy E_i, sgn fraction and std fraction of E_i (isotypic projections).
    On R^{S3} = triv + sgn + std (dims 1, 1, 4): Pi_sgn y = <y, sgn/sqrt6> sgn/sqrt6, Pi_std y° = y° - Pi_sgn y°."""
    t = x.reshape(m, 3, 6)
    norms = np.linalg.norm(t.reshape(m, -1), axis=1)
    tc = t - t.mean(2, keepdims=True)
    E = (tc ** 2).sum((1, 2))
    esgn = ((tc @ SGN_UNIT) ** 2).sum(1)
    with np.errstate(invalid="ignore", divide="ignore"):
        fs = np.where(E > 0, esgn / E, np.nan)
    return norms, E, fs, 1 - fs


def margin(f):
    """min_{(a,b), c != ab} [f(a,b)(ab) - f(a,b)(c)] (unnormalized)."""
    corr = (f * Y).sum(2)
    other = np.where(Y > 0, -np.inf, f).max(2)
    return (corr - other).min()
