"""Exact reductions of  "K(z) - eps0 I >= 0 on the torus"  (K on N~, 202 x 202, bidegree (1,1)).

(R1) Schur complement.  V := sum of the ranges of the 8 non-constant coefficients K_mn ((m,n) != 0), W := V^perp in N~.
     In the basis [V | W], K(z) = [[A(z), B], [B^*, D]] with B = V^* K_00 W and D = W^* K_00 W constant.  If
     D - eps0 I > 0 then (Schur) for every z:
         K(z) - eps0 I >= 0   <=>   S(z) := A(z) - eps0 I - B (D - eps0 I)^{-1} B^*  >= 0,
     and S(z) is again a bidegree-(1,1) Hermitian matrix polynomial (only the constant coefficient changes).
     dim V = 102, dim W = 100, lambda_min(D) = 1.0621 (so any eps0 < 1.06 is allowed).

(R2) Z10 symmetry (symmetry.py): K(w1 z1, w2 z2) = S K(z) S^T, w1 = e^{3 pi i/5}, w2 = e^{9 pi i/5}.  V is S-invariant,
     so S(z) inherits the covariance.  In a unitary eigenbasis of S|V (eigenvalues e^{i pi k/5}), the coefficient
     S_mn has nonzero (i,j) entries only for k_i - k_j = 3m + 9n (mod 10), and a Gram matrix may be assumed block
     diagonal with blocks labelled by the total charge  c = k_i + 3a + 9b (mod 10)  of the row (monomial z1^a z2^b,
     basis vector i) (average a Gram matrix over the group; feasibility and PSD are preserved).
"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from scipy.linalg import null_space
import symmetry as SY

HERE = os.path.dirname(os.path.abspath(__file__))
KEYS = [(m, n) for m in (-1, 0, 1) for n in (-1, 0, 1)]


def load():
    D = np.load(os.path.join(HERE, "coeffs.npz"))
    return D["Kc"], D["Nb"]


def schur_split(Kc, tol=1e-9):
    M = np.hstack([Kc[m + 1, n + 1] for (m, n) in KEYS if (m, n) != (0, 0)])
    U, s, _ = np.linalg.svd(M)
    r = int((s > tol * s[0]).sum())
    # V and W real: the ranges are spanned by real and imaginary parts
    Mr = np.hstack([M.real, M.imag])
    U, s, _ = np.linalg.svd(Mr)
    r2 = int((s > tol * s[0]).sum())
    assert r == r2, (r, r2)
    return U[:, :r], U[:, r:], s


def reduced(Kc, eps0, V, Wc):
    K00 = Kc[1, 1].real
    B = V.T @ K00 @ Wc
    Dm = Wc.T @ K00 @ Wc
    assert np.linalg.eigvalsh(Dm).min() > eps0
    Sc = np.array([[V.T @ Kc[m + 1, n + 1] @ V for n in (-1, 0, 1)] for m in (-1, 0, 1)])
    Sc[1, 1] = Sc[1, 1] - eps0 * np.eye(V.shape[1]) - B @ np.linalg.solve(Dm - eps0 * np.eye(Dm.shape[0]), B.T)
    return Sc, B, Dm


def sym_basis(V, Nb):
    """Unitary eigenbasis of S restricted to span(V) (V given in N~ coordinates); returns (Ub, charges)."""
    SN = Nb.T @ SY.S_matrix() @ Nb
    SV = V.T @ SN @ V
    assert np.abs(SV @ SV.T - np.eye(V.shape[1])).max() < 1e-10, "V not S-invariant"
    ev, X = np.linalg.eig(SV)
    k = np.round(np.angle(ev) / (np.pi / 5)).astype(int) % 10
    cols, ch = [], []
    for kk in range(10):
        idx = np.where(k == kk)[0]
        if len(idx):
            q, _ = np.linalg.qr(X[:, idx])
            cols.append(q); ch += [kk] * len(idx)
    Ub = np.hstack(cols)
    assert np.abs(Ub.conj().T @ Ub - np.eye(Ub.shape[1])).max() < 1e-10
    return Ub, np.array(ch)


def to_sym(Sc, Ub, ch, tol=1e-9):
    C = np.array([[Ub.conj().T @ Sc[i, j] @ Ub for j in range(3)] for i in range(3)])
    leak = 0.0
    for (m, n) in KEYS:
        allowed = ((ch[:, None] - ch[None, :] - 3 * m - 9 * n) % 10) == 0
        leak = max(leak, np.abs(C[m + 1, n + 1][~allowed]).max(initial=0))
        C[m + 1, n + 1][~allowed] = 0
    return C, leak


if __name__ == "__main__":
    Kc, Nb = load()
    V, Wc, s = schur_split(Kc)
    print("dim V =", V.shape[1], " dim W =", Wc.shape[1], " singular value gap:", s[V.shape[1] - 1], s[V.shape[1]] if V.shape[1] < len(s) else None)
    K00 = Kc[1, 1].real
    print("lambda_min(D) =", np.linalg.eigvalsh(Wc.T @ K00 @ Wc).min())
    print("non-constant coefficients vanish on W:", max(np.abs(Kc[m + 1, n + 1] @ Wc).max() for (m, n) in KEYS if (m, n) != (0, 0)))
    for eps0 in (0.0, 0.1355, 0.2):
        Sc, B, Dm = reduced(Kc, eps0, V, Wc)
        # check equivalence numerically on random torus points
        rng = np.random.default_rng(0); worst = []
        for _ in range(200):
            z1, z2 = np.exp(2j * np.pi * rng.uniform(size=2))
            Kz = sum(Kc[m + 1, n + 1] * z1 ** m * z2 ** n for (m, n) in KEYS)
            Sz = sum(Sc[m + 1, n + 1] * z1 ** m * z2 ** n for (m, n) in KEYS)
            worst.append((np.linalg.eigvalsh(Kz).min() - eps0, np.linalg.eigvalsh(Sz).min()))
        w = np.array(worst)
        print(f"eps0={eps0}: min over 200 pts lambda_min(K)-eps0 = {w[:, 0].min():.5f}, lambda_min(S) = {w[:, 1].min():.5f}; signs agree: {np.all(np.sign(w[:,0]) == np.sign(w[:,1]))}")
    Ub, ch = sym_basis(V, Nb)
    print("charge multiplicities on V:", np.bincount(ch, minlength=10))
    C, leak = to_sym(Sc, Ub, ch)
    print("max entry outside the charge pattern (should be ~0):", leak)
