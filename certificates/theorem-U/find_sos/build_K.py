"""Float64 reimplementation of ../extarb.py (same conventions, same formulas), and the
bidegree-(1,1) matrix trigonometric polynomial

    K(z1, z2) = H~ + c G_aff(z),   z1 = e^{3i alpha}, z2 = e^{3i beta},
    K(z) = sum_{m,n in {-1,0,1}} K_{mn} z1^m z2^n,  K_{mn} = c G_{3m,3n} (+ H~ for m=n=0),  K_{-m,-n} = K_{mn}^*,

restricted to N~ = span(x0, T0)^perp via an orthonormal basis.

Writes coeffs.npz with: Ht (210x210), x0, T0, Gc (dict of Fourier coefficients of G~ as complex 210x210),
Nb (210x202 orthonormal basis of N~), Kc (3x3x202x202 complex: Kc[m+1,n+1] = K_{mn} restricted to N~).
Usage: python3 -I build_K.py [c]   (default c = 2)
"""
import os, sys, time
os.environ.setdefault("OMP_NUM_THREADS", "2"); os.environ.setdefault("OPENBLAS_NUM_THREADS", "2")
import numpy as np
from scipy.linalg import null_space

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "..", "theorem-A"))
from margin import S3

ELS, MUL, INV, SGN, CHISTD = S3()
n = 6
NE = 210
S2 = np.sqrt(2.0)
s6 = np.sqrt(6.0)
Bm = np.array([[1 / S2, -1 / S2, 0.0], [1 / s6, 1 / s6, -2 / s6]])


def rho(g):
    P = np.zeros((3, 3))
    for x in range(3):
        P[g[x], x] = 1.0          # P[y][x] = [g[x] == y]
    return Bm @ P @ Bm.T


RHO = np.array([rho(g) for g in ELS])            # (6,2,2)
KAP = 5.0 ** (-1.0 / 3)
MU0 = 1 / (9 * KAP)
e = lambda num, den: np.array([np.cos(np.pi * num / den), np.sin(np.pi * num / den)])
Pj = [e(j, 5) for j in range(5)]
Rj = [e(3 * j, 5) for j in range(5)]
Qs = [np.array([1.0, 0.0]), np.array([0.0, 1.0])]
ROWS = [(a, b, MUL[a, b], c) for a in range(n) for b in range(n) for c in range(n)
        if c != MUL[a, b] and SGN[MUL[a, b]] != SGN[c]]
assert len(ROWS) == 108
NU = {}
for (a, b, y, c) in ROWS:
    NU[(a, b, y)] = NU.get((a, b, y), 0) + 1
    NU[(a, b, c)] = NU.get((a, b, c), 0) - 1


def Jrot(x):
    return np.array([-x[1], x[0]])


def phi(x, y):
    return np.einsum("i,gij,j->g", x, RHO, y)


def base_point():
    th = []
    for j in range(5):
        for q in Qs:
            th += [KAP * phi(Pj[j], q), KAP * phi(q, Rj[j]), KAP * phi(Pj[j], Rj[j])]
    return np.r_[np.concatenate(th), np.zeros(30)]


def tangent():
    cols = []
    z = np.zeros(6)
    for kind in ["alpha", "beta"] + [("t", jj) for jj in range(5)]:
        out = []
        for j in range(5):
            for q in Qs:
                p, r = Pj[j], Rj[j]
                if kind == "alpha":
                    u = KAP * phi(Jrot(p), q); v = z; w = KAP * phi(Jrot(p), r)
                elif kind == "beta":
                    u = z; v = KAP * phi(q, Jrot(r)); w = KAP * phi(p, Jrot(r))
                elif j == kind[1]:
                    u = KAP * phi(p, Jrot(q)); v = KAP * phi(Jrot(q), r); w = z
                else:
                    u = v = w = z
                out += [u, v, w]
        cols.append(np.r_[np.concatenate(out), np.zeros(30)])
    return np.array(cols).T                     # 210 x 7


def rot(x):
    return np.array([[np.cos(x), -np.sin(x)], [np.sin(x), np.cos(x)]])


def frame_blocks(alpha, beta):
    Ra, Rb, I2 = rot(alpha), rot(beta), np.eye(2)

    def block(Lm, Rm):
        M = np.zeros((n, n))
        for g in range(n):
            for h in range(n):
                M[g, h] = (1 + SGN[g] * SGN[h]) / 6 + np.sum((Lm @ RHO[h] @ Rm.T) * RHO[g]) / 3
        return M
    return block(Ra, I2), block(I2, Rb), block(Ra, Rb)


def frame_matrix(alpha, beta):
    Lu, Lv, Lw = frame_blocks(alpha, beta)
    L = np.zeros((NE, NE))
    for i in range(10):
        for t, B in enumerate((Lu, Lv, Lw)):
            o = i * 18 + t * 6
            L[o:o + 6, o:o + 6] = B
    for j in range(5):
        o = 180 + 6 * j
        L[o:o + 6, o:o + 6] = Lw
    return L


def jac_margins(x):
    u = x[:180].reshape(10, 3, 6)[:, 0]; v = x[:180].reshape(10, 3, 6)[:, 1]; w = x[:180].reshape(10, 3, 6)[:, 2]

    def grad_f(a, b, c):
        d = np.zeros(NE)
        z = u[:, a] + v[:, b]
        for i in range(10):
            t = 2 * z[i] * w[i, c]
            d[i * 18 + a] += t; d[i * 18 + 6 + b] += t; d[i * 18 + 12 + c] += z[i] ** 2
        for j in range(5):
            d[180 + 6 * j + c] += S2 * z[2 * j] * z[2 * j + 1]
        return d
    J = np.array([grad_f(a, b, y) - grad_f(a, b, c) for (a, b, y, c) in ROWS])
    return J - J.mean(0)


def hess_F(x):
    u = x[:180].reshape(10, 3, 6)[:, 0]; v = x[:180].reshape(10, 3, 6)[:, 1]; w = x[:180].reshape(10, 3, 6)[:, 2]
    Hm = np.zeros((NE, NE))

    def add(p, q, val):
        Hm[p, q] += val
        if p != q:
            Hm[q, p] += val
    for (a, b, c), nu in NU.items():
        if nu == 0:
            continue
        z = u[:, a] + v[:, b]
        for i in range(10):
            ua, vb, wc = i * 18 + a, i * 18 + 6 + b, i * 18 + 12 + c
            add(ua, ua, nu * 2 * w[i, c]); add(vb, vb, nu * 2 * w[i, c]); add(ua, vb, nu * 2 * w[i, c])
            add(ua, wc, nu * 2 * z[i]); add(vb, wc, nu * 2 * z[i])
        for j in range(5):
            ec = 180 + 6 * j + c
            for k, partner in ((2 * j, 2 * j + 1), (2 * j + 1, 2 * j)):
                add(k * 18 + a, ec, nu * S2 * z[partner]); add(k * 18 + 6 + b, ec, nu * S2 * z[partner])
    return MU0 * Hm


X0 = base_point()


def Gtilde(alpha, beta):
    L = frame_matrix(alpha, beta)
    J = jac_margins(L @ X0) @ L
    return J.T @ J


def build(c=2.0, NG=13):
    x0, T0 = X0, tangent()
    Ht = 2 * np.eye(NE) - hess_F(x0)
    ang = 2 * np.pi * np.arange(NG) / NG
    grid = np.array([[Gtilde(a, b) for b in ang] for a in ang])         # NG x NG x 210 x 210
    F = np.fft.fft2(grid, axes=(0, 1)) / NG ** 2                         # F[k,l] = coefficient of e^{i(k a + l b)}
    freqs = list(range(-6, 7))
    Gc = {(k, l): F[k % NG, l % NG] for k in freqs for l in freqs}
    AFF = {(0, 0), (3, 0), (0, 3), (3, 3), (3, -3), (-3, 0), (0, -3), (-3, -3), (-3, 3)}
    epsE = sum(np.linalg.norm(Gc[kl]) for kl in Gc if kl not in AFF)
    Nb = null_space(np.c_[x0, T0].T)                                     # 210 x 202
    Kc = np.zeros((3, 3, Nb.shape[1], Nb.shape[1]), complex)
    for m in (-1, 0, 1):
        for nn in (-1, 0, 1):
            Km = c * Gc[(3 * m, 3 * nn)]
            if m == 0 and nn == 0:
                Km = Km + Ht
            Kc[m + 1, nn + 1] = Nb.T @ Km @ Nb
    return dict(Ht=Ht, x0=x0, T0=T0, Nb=Nb, Kc=Kc, epsE=epsE, c=c,
                Gaff=np.array([[Gc[(3 * m, 3 * nn)] for nn in (-1, 0, 1)] for m in (-1, 0, 1)]))


def K_eval(Kc, z1, z2):
    return sum(Kc[m + 1, nn + 1] * z1 ** m * z2 ** nn for m in (-1, 0, 1) for nn in (-1, 0, 1))


if __name__ == "__main__":
    c = float(sys.argv[1]) if len(sys.argv) > 1 else 2.0
    t0 = time.time()
    D = build(c)
    Kc, Nb = D["Kc"], D["Nb"]
    print(f"built in {time.time() - t0:.1f}s; dim N~ = {Nb.shape[1]}; float eps_E (sum of Frobenius norms off support) = {D['epsE']:.2e}")
    # Hermitian symmetry
    print("max |K_{-m,-n} - K_{mn}^*| =", max(np.abs(Kc[2 - i, 2 - j] - Kc[i, j].conj().T).max() for i in range(3) for j in range(3)))
    print("max |Im K_00| =", np.abs(Kc[1, 1].imag).max())
    # validation against direct evaluation
    rng = np.random.default_rng(0)
    errs, lmins = [], []
    for _ in range(20):
        a, b = rng.uniform(0, 2 * np.pi, 2)
        Kd = Nb.T @ (D["Ht"] + c * Gtilde(a, b)) @ Nb
        Kp = K_eval(Kc, np.exp(3j * a), np.exp(3j * b))
        errs.append(np.abs(Kd - Kp).max()); lmins.append(np.linalg.eigvalsh(Kp).min())
    print(f"direct vs polynomial, 20 random (alpha,beta): max entry error {max(errs):.2e}; lambda_min range [{min(lmins):.4f}, {max(lmins):.4f}]")
    # torus minimum on a grid
    ng = 48
    th = 2 * np.pi * np.arange(ng) / ng
    lm = np.array([[np.linalg.eigvalsh(K_eval(Kc, np.exp(1j * s), np.exp(1j * t))).min() for t in th] for s in th])
    print(f"lambda_min on {ng}x{ng} torus grid (in 3alpha,3beta): min {lm.min():.6f} at {np.unravel_index(lm.argmin(), lm.shape)}")
    np.savez(os.path.join(HERE, "coeffs.npz"), Kc=Kc, Nb=Nb, Ht=D["Ht"], x0=D["x0"], T0=D["T0"], Gaff=D["Gaff"], c=c)
    print("saved coeffs.npz")
