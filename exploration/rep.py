"""Real orthogonal std representation of S3 (element order from margin.S3) and matrix coordinates."""
import numpy as np

def std_rep(els):
    # permutation matrices on R^3 restricted to the plane x+y+z=0, orthonormal basis
    Bm = np.array([[1, -1, 0], [1, 1, -2]], float); Bm[0] /= np.sqrt(2); Bm[1] /= np.sqrt(6)
    reps = []
    for g in els:
        P = np.zeros((3, 3))
        for x in range(3):
            P[g[x], x] = 1
        reps.append(Bm @ P @ Bm.T)
    return np.array(reps)        # n x 2 x 2, rho(ab) = rho(a) rho(b) with composition a(b(x))

def to_mat(u, rho):
    """u = sum_ij A_ij rho_ij + (sgn, triv parts); returns A (2x2)."""
    return np.einsum("g,gij->ij", u, rho) / 3.0
