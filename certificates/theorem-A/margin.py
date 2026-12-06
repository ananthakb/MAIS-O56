"""Euclidean max-margin problem (P) for the MAIS-A5 x^2 network on S3.

    f(a,b)(c) = sum_i (u_i(a)+v_i(b))^2 w_i(c),    s_{ab,c}(theta) = f(a,b)(ab) - f(a,b)(c), c != ab,
    gamma(theta) = min s / ||theta||^3,   (NLP)  min ||theta||^2  s.t.  s >= 1.

theta flat, index (i,t,g) -> i*3n + t*n + g, t = 0 (u), 1 (v), 2 (w).
"""
import numpy as np


def S3():
    els = []
    import itertools
    els = [tuple(p) for p in itertools.permutations(range(3))]
    # order: identity first
    els.sort(key=lambda p: (p != (0, 1, 2), p))
    idx = {g: i for i, g in enumerate(els)}
    n = len(els)
    mul = np.zeros((n, n), dtype=int)
    for i, a in enumerate(els):
        for j, b in enumerate(els):
            mul[i, j] = idx[tuple(a[b[x]] for x in range(3))]
    inv = np.array([[k for k in range(n) if mul[i, k] == 0][0] for i in range(n)])
    sgn = np.array([round(np.linalg.det(np.eye(3)[list(g)])) for g in els], dtype=int)
    # character of std: fixed points - 1
    chistd = np.array([sum(g[x] == x for x in range(3)) - 1 for g in els], dtype=int)
    return els, mul, inv, sgn, chistd


class Margin:
    def __init__(self, mul, m):
        self.mul = np.asarray(mul); self.n = n = self.mul.shape[0]; self.m = m
        rows = []
        for a in range(n):
            for b in range(n):
                y = self.mul[a, b]
                for c in range(n):
                    if c != y:
                        rows.append((a, b, y, c))
        self.rows = np.array(rows)          # K x 4
        self.K = len(rows)
        # D: K x n^3 matrix, s = D f.ravel()
        D = np.zeros((self.K, n ** 3))
        for k, (a, b, y, c) in enumerate(rows):
            D[k, (a * n + b) * n + y] += 1; D[k, (a * n + b) * n + c] -= 1
        self.D = D

    def split(self, x):
        t = np.asarray(x).reshape(self.m, 3, self.n)
        return t[:, 0], t[:, 1], t[:, 2]

    def logits(self, x):
        u, v, w = self.split(x)
        s = u[:, :, None] + v[:, None, :]
        return np.einsum("iab,ic->abc", s ** 2, w)

    def margins(self, x):
        return self.D @ self.logits(x).ravel()

    def gamma(self, x):
        return self.margins(x).min() / np.dot(x, x) ** 1.5

    def jac_f(self, x):
        """n^3 x N Jacobian of f."""
        u, v, w = self.split(x); n, m = self.n, self.m
        J = np.zeros((n, n, n, m, 3, n))
        s = u[:, :, None] + v[:, None, :]            # i a b
        for a in range(n):
            for b in range(n):
                # d f(a,b,c) / d u_i(a) = 2 s_i(a,b) w_i(c)
                J[a, b, :, :, 0, a] += (2 * s[:, a, b][:, None] * w).T
                J[a, b, :, :, 1, b] += (2 * s[:, a, b][:, None] * w).T
                for c in range(n):
                    J[a, b, c, :, 2, c] += s[:, a, b] ** 2
        return J.reshape(n ** 3, 3 * m * n)

    def jac(self, x):
        return self.D @ self.jac_f(x)

    def hess_comb(self, x, mu):
        """Hessian of sum_k mu_k s_k(x)."""
        u, v, w = self.split(x); n, m = self.n, self.m
        nu = (self.D.T @ mu).reshape(n, n, n)
        H = np.zeros((m, 3, n, m, 3, n))
        s = u[:, :, None] + v[:, None, :]
        for a in range(n):
            for b in range(n):
                nw = w @ nu[a, b]                     # sum_c nu(a,b,c) w_i(c)  (i)
                for i in range(m):
                    H[i, 0, a, i, 0, a] += 2 * nw[i]
                    H[i, 0, a, i, 1, b] += 2 * nw[i]
                    H[i, 1, b, i, 0, a] += 2 * nw[i]
                    H[i, 1, b, i, 1, b] += 2 * nw[i]
                    for c in range(n):
                        t = 2 * s[i, a, b] * nu[a, b, c]
                        H[i, 0, a, i, 2, c] += t; H[i, 2, c, i, 0, a] += t
                        H[i, 1, b, i, 2, c] += t; H[i, 2, c, i, 1, b] += t
        N = 3 * m * n
        return H.reshape(N, N)


def sgn_component(M, x, sgn):
    """<f, psi_sgn> = 2 sum_i (u_i.s)(v_i.s)(w_i.s)."""
    u, v, w = M.split(x)
    return 2 * np.sum((u @ sgn) * (v @ sgn) * (w @ sgn))


def class_weights(M, x, mul, inv, chars):
    n = M.n
    f = M.logits(x)
    ft = f - f.mean(2, keepdims=True)
    out = {}
    for name, chi in chars.items():
        psi = np.array([[[chi[mul[mul[a, b], inv[c]]] for c in range(n)] for b in range(n)] for a in range(n)], float)
        out[name] = abs((ft * psi).sum()) / (np.linalg.norm(ft) * np.linalg.norm(psi))
    return out


def canonicalize(M, x):
    """Per-neuron: remove translation (u+c, v-c) to minimise norm, remove w-mean (w-shift), rebalance
    ||u||^2+||v||^2 = 2||w||^2. None of these changes the margins (w-shift adds a row constant)."""
    u, v, w = [t.copy() for t in M.split(x)]
    for i in range(M.m):
        c = (v[i].mean() - u[i].mean()) / 2
        u[i] += c; v[i] -= c
        w[i] -= w[i].mean()
        A = u[i] @ u[i] + v[i] @ v[i]; B = w[i] @ w[i]
        if A > 0 and B > 0:
            s = (2 * B / A) ** (1 / 6)
            u[i] *= s; v[i] *= s; w[i] /= s ** 2
    return np.stack([u, v, w], 1).ravel()
