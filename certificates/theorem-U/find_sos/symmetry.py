"""The Z10 symmetry of K(z): Phi(alpha + pi/5, beta + 3 pi/5) = Pi' Phi(alpha, beta) (pair relabelling j+1 -> j,
with the sign flip (u,v,w) -> (-u,-v,w) on the wrapped pair), and L(alpha,beta) commutes with Pi'.  Hence
G~(alpha + pi/5, beta + 3pi/5) = S G~(alpha, beta) S^T with S = L(pi/5, 3pi/5)^T Pi' orthogonal, S x0 = x0, S T0 = T0
(span), S H~ S^T = H~, so on the torus  K(w1 z1, w2 z2) = S K(z) S^T,  w1 = e^{3 pi i/5}, w2 = e^{9 pi i/5}."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
import build_K as B


def Pi_prime():
    P = np.zeros((210, 210))
    sig = np.diag(np.r_[-np.ones(12), np.ones(6)])
    for j in range(5):
        src = (j + 1) % 5
        blk = np.eye(18) if j < 4 else sig
        for k in range(2):
            P[(2 * j + k) * 18:(2 * j + k + 1) * 18, (2 * src + k) * 18:(2 * src + k + 1) * 18] = blk
        P[180 + 6 * j:186 + 6 * j, 180 + 6 * src:186 + 6 * src] = np.eye(6)
    return P


def S_matrix():
    return B.frame_matrix(np.pi / 5, 3 * np.pi / 5).T @ Pi_prime()


W1, W2 = np.exp(3j * np.pi / 5), np.exp(9j * np.pi / 5)

if __name__ == "__main__":
    S = S_matrix()
    print("S orthogonal:", np.abs(S @ S.T - np.eye(210)).max())
    print("Pi' Phi(a,b) = Phi(a+pi/5, b+3pi/5):", np.abs(Pi_prime() @ B.frame_matrix(.3, .8) @ B.X0 - B.frame_matrix(.3 + np.pi / 5, .8 + 3 * np.pi / 5) @ B.X0).max())
    a, b = 0.4, 1.1
    print("G~ covariance:", np.abs(S @ B.Gtilde(a, b) @ S.T - B.Gtilde(a + np.pi / 5, b + 3 * np.pi / 5)).max())
    D = np.load(os.path.join(os.path.dirname(os.path.abspath(__file__)), "coeffs.npz")); Kc, Nb = D["Kc"], D["Nb"]
    print("S x0 - x0:", np.abs(S @ D["x0"] - D["x0"]).max())
    SN = Nb.T @ S @ Nb
    print("S preserves N~:", np.abs(SN @ SN.T - np.eye(202)).max())
    print("coefficient covariance  w^(m,n) K_mn = S K_mn S^T:",
          max(np.abs(W1 ** m * W2 ** n * Kc[m + 1, n + 1] - SN @ Kc[m + 1, n + 1] @ SN.T).max() for m in (-1, 0, 1) for n in (-1, 0, 1)))
    ev = np.linalg.eigvals(SN)
    k = np.round(np.angle(ev) / (np.pi / 5)).astype(int) % 10
    print("eigenvalue multiplicities of S on N~ (index k: e^{i pi k/5}):", np.bincount(k, minlength=10))
