"""Turn the numerical Gram matrix of the reduced, symmetry-adapted problem into an explicit SOS in the original
coordinates of E = R^210, for the matrix polynomial checked by ../certify_ut_sos.py:

    Khat(z) = H~ + c G_aff(z) + T0 T0^T + 3 x0 x0^T / |x0|^2          (210 x 210, bidegree (1,1) in z = (z1, z2)),
    Khat(z) - eps0 I  ~=  sum_{p,q in {0,1}^2} conj(z^p) z^q F_p^* F_q,     F_q in C^{r x 210}.

Steps (all float64):
 1. Q_sym = X + (t/4) I  (X: maxt solution of sos_sdp.py, t = its optimal value; Psi^* Psi = 4 I on the torus), so
    S_{eps0}(z) = Psi^* Q_sym Psi with Q_sym >= t/4 - (solver error).
 2. Orthogonal projection of Q_sym onto the affine space of exact Gram identities (float), blockwise:
    for each coefficient e the residual is split equally among the n_e blocks Q_{p,p+e}.
 3. Per charge block: Q_c = U diag(lam) U^*, rows sqrt(lam) U^* (lam > 0 is checked).
 4. Undo the reductions: symmetric basis -> V coordinates -> Schur lift to N~ (rows for S, plus Cholesky rows of
    D' = D - eps0 I) -> E coordinates; add Cholesky rows of the constant block of Khat - eps0 I on span(x0, T0).
 Output: sos_factors.npz with F (4 x r x 210 complex128, monomial order (0,0),(0,1),(1,0),(1,1)), eps0.
 Every float64 is an exact dyadic rational, so F is an exact rational (Gaussian-dyadic) object, and
 sum conj(z^p) z^q F_p^* F_q is a sum of Hermitian squares (PSD by construction).
Usage: python3 -I lift.py [gram_eps0.2305_d11_maxt.npz]
"""
import os, sys
os.environ.setdefault("OMP_NUM_THREADS", "2"); os.environ.setdefault("OPENBLAS_NUM_THREADS", "2")
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from scipy.linalg import null_space
import sos_sdp as SS

HERE = os.path.dirname(os.path.abspath(__file__))
MON = [(0, 0), (0, 1), (1, 0), (1, 1)]


def main(fn):
    G = np.load(os.path.join(HERE, fn))
    eps0, t = float(G["eps0"]), float(G["t"])
    P = SS.setup(eps0, int(G["da"]), int(G["db"]))
    assert P["M"] == MON
    d, blocks, C = P["d"], P["blocks"], P["C"]
    X = {c: G[f"X{c}"] + (t / 4) * np.eye(len(blocks[c])) for c in blocks if len(blocks[c])}
    # assemble full Q_sym (408 x 408, rows (q, i) -> q*d + i)
    N = len(MON) * d
    Q = np.zeros((N, N), complex)
    for c, rows in blocks.items():
        idx = [qi * d + i for (qi, i) in rows]
        Q[np.ix_(idx, idx)] = X[c]
    mask = np.zeros((N, N), bool)
    for c, rows in blocks.items():
        idx = [qi * d + i for (qi, i) in rows]
        mask[np.ix_(idx, idx)] = True

    def blk(Qm, p, q):
        return Qm[p * d:(p + 1) * d, q * d:(q + 1) * d]

    def gram_coef(Qm):
        out = {}
        for pi, p in enumerate(MON):
            for qi, q in enumerate(MON):
                e = (q[0] - p[0], q[1] - p[1])
                out[e] = out.get(e, 0) + blk(Qm, pi, qi)
        return out

    def target(e):
        return C[e[0] + 1, e[1] + 1] if abs(e[0]) <= 1 and abs(e[1]) <= 1 else np.zeros((d, d))
    gc = gram_coef(Q)
    print("residual before projection:", max(np.abs(gc[e] - target(e)).max() for e in gc))
    # projection: Q_{p,q} += (target_e - coef_e)/n_e on the charge-allowed pattern (keeps Hermitian, block structure)
    cnt = {}
    for p in MON:
        for q in MON:
            e = (q[0] - p[0], q[1] - p[1]); cnt[e] = cnt.get(e, 0) + 1
    Qp = Q.copy()
    for pi, p in enumerate(MON):
        for qi, q in enumerate(MON):
            e = (q[0] - p[0], q[1] - p[1])
            corr = (target(e) - gc[e]) / cnt[e]
            sl = (slice(pi * d, (pi + 1) * d), slice(qi * d, (qi + 1) * d))
            Qp[sl] += np.where(mask[sl], corr, 0)
    Qp = (Qp + Qp.conj().T) / 2
    gc = gram_coef(Qp)
    print("residual after projection:", max(np.abs(gc[e] - target(e)).max() for e in gc))
    # factor per block
    rows_sym = []
    lam_min = np.inf
    for c, rows in blocks.items():
        idx = [qi * d + i for (qi, i) in rows]
        lam, U = np.linalg.eigh(Qp[np.ix_(idx, idx)])
        lam_min = min(lam_min, lam.min())
        R = np.zeros((len(idx), N), complex)
        R[:, idx] = (np.sqrt(np.clip(lam, 0, None))[:, None] * U.conj().T)
        rows_sym.append(R)
    print("min eigenvalue of the projected Gram matrix (symmetric basis):", lam_min)
    assert lam_min > 0
    Gs = np.vstack(rows_sym)                    # Q_sym = Gs^* Gs ; rows act on (q, i) coordinates
    # back to V coordinates: vector at monomial q in sym coords = Ub^* v
    Ub, V, Wc, Nb = P["Ub"], P["V"], P["Wc"], P["Nb"]
    FV = [Gs[:, q * d:(q + 1) * d] @ Ub.conj().T for q in range(4)]          # r1 x 102 each
    # Schur lift to N~ coordinates y (202): v = V^T y, w = Wc^T y
    B, Dm = P["B"], P["Dm"]
    Dp = Dm - eps0 * np.eye(Dm.shape[0])
    Rd = np.linalg.cholesky(Dp).T                                                 # Dp = Rd^T Rd
    Fy = [FV[q] @ V.T for q in range(4)]
    rowsD = Rd @ (np.linalg.solve(Dp, B.T) @ V.T + Wc.T)                          # 100 x 202, monomial (0,0)
    # to E coordinates x: y = Nb^T x
    FE = [Fq @ Nb.T for Fq in Fy]
    rowsD_E = rowsD @ Nb.T
    # span(x0, T0) block of Khat - eps0 I
    D = np.load(os.path.join(HERE, "coeffs.npz"))
    x0, T0, Ht, c = D["x0"], D["T0"], D["Ht"], float(D["c"])
    Gaff = D["Gaff"]                                                              # 3x3 x 210x210, index [m+1][n+1] = G_{3m,3n}
    Proj = T0 @ T0.T + 3 * np.outer(x0, x0) / (x0 @ x0)
    Kh = {(m, n): c * Gaff[m + 1, n + 1] for m in (-1, 0, 1) for n in (-1, 0, 1)}
    Kh[(0, 0)] = Kh[(0, 0)] + Ht + Proj
    Z = null_space(Nb.T)                                                          # 210 x 8, orthonormal basis of span(x0,T0)
    Ms = Z.T @ Kh[(0, 0)].real @ Z - eps0 * np.eye(Z.shape[1])
    print("eigenvalues of the span(x0,T0) block of Khat - eps0 I:", np.round(np.linalg.eigvalsh(Ms), 4))
    Rs = np.linalg.cholesky(Ms).T @ Z.T                                           # 8 x 210
    r1 = Gs.shape[0]
    extra = np.vstack([rowsD_E, Rs])
    F = np.zeros((4, r1 + extra.shape[0], 210), complex)
    for q in range(4):
        F[q, :r1] = FE[q]
    F[0, r1:] = extra
    # float residual against Khat
    res = 0.0; resF = 0.0
    for (m, n), Km in Kh.items():
        S = np.zeros((210, 210), complex)
        for pi, p in enumerate(MON):
            for qi, q in enumerate(MON):
                if (q[0] - p[0], q[1] - p[1]) == (m, n):
                    S += F[pi].conj().T @ F[qi]
        R = Km - (eps0 * np.eye(210) if (m, n) == (0, 0) else 0) - S
        res = max(res, np.abs(R).max()); resF += np.linalg.norm(R)
    print(f"F: 4 x {F.shape[1]} x 210; float residual vs Khat - eps0 I: max entry {res:.2e}, sum of Frobenius norms {resF:.2e}")
    out = os.path.join(HERE, f"sos_factors_eps{eps0}.npz")
    np.savez_compressed(out, F=F, eps0=eps0, c=c)
    print("saved", out)


if __name__ == "__main__":
    main(sys.argv[1] if len(sys.argv) > 1 else "gram_eps0.2305_d11_maxt.npz")
