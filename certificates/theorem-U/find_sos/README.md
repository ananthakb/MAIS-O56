# find_sos: how the SOS certificate data was found

> **Untrusted search tools. Not part of the trust base.** Nothing here is used by the certificates. The checkers
> `../certify_lean_hyp.py` (primary: the Lean hypothesis `SOSCert`) and `../certify_ut_sos.py` (cross-check) read the
> data `../sos_factors_eps0.2305.npz` and verify their inequalities in arb. They do not depend on how the data was
> found, on the reductions below, or on any float computation in this folder. A wrong script here could only produce
> data that fails the check.

These scripts are float64 / SDP code (numpy, scipy, cvxpy with SCS or Clarabel). They are copied, with paths fixed to
run from here, from the project's original exploration folder `c1-sos/`, which is not part of this repository (see
"What was not copied" in `../../../exploration/README.md`). The account of the search kept in this repository is this
README, the two logs `run_eps0.2305_SCS.txt` (step 4) and `out_lift_eps0.2305_SCS.txt` (step 5), and Appendix B.4
("How the factor Y was found, and tightness") of `paper/o56.pdf`; `../../../exploration/sdp_tightness.py` reruns the
ε₀ = 0.2 tightness comparison quoted there. Extra
requirement beyond `../../requirements.txt`: `cvxpy` with SCS (or Clarabel). The commands are given without `-I` so that
a user-site cvxpy is found. All scripts set at most 2 threads (`OMP_NUM_THREADS=2` by default).

## Pipeline (run inside this folder)

| step | command | what it does | time |
|---|---|---|---|
| 1 | `python3 build_K.py` | Float64 reimplementation of `../extarb.py`; builds the 9 coefficients K_mn of K̂(z) = H̃ + c G_aff(z) restricted to Ñ (dim 202), and writes the cache `coeffs.npz` (13 MB, regenerable, not kept). | ~15 s |
| 2 | `python3 symmetry.py` | Checks the ℤ₁₀ symmetry K(ω₁z₁, ω₂z₂) = S K(z) Sᵀ, ω₁ = e^{3πi/5}, ω₂ = e^{9πi/5}. | ~2 s |
| 3 | `python3 reduce.py` | (R1) Schur complement onto the 102 varying directions (K is constant with λ_min 1.062 on the other 100); (R2) the symmetry-adapted basis, 10 charge blocks. | ~2 s |
| 4 | `python3 sos_sdp.py 0.2305 1 1 maxt SCS` | The Gram SDP: S(z) − tI = Ψ(z)\*QΨ(z), Ψ = [1, z₂, z₁, z₁z₂] ⊗ I, Q ⪰ 0 block-diagonal (blocks of size 36/44), maximize t. Writes `gram_eps0.2305_d11_maxt.npz` (kept here; log `run_eps0.2305_SCS.txt`). | ~10 s |
| 5 | `python3 lift.py gram_eps0.2305_d11_maxt.npz` | Shifts Q to the interior, projects onto the Gram identities, factors each block, undoes (R2) and (R1), adds the Cholesky rows of the constant blocks, and writes `sos_factors_eps0.2305.npz` here (4 × 516 × 210 complex). Log: `out_lift_eps0.2305_SCS.txt`. | ~3 s |

The certificate data `../sos_factors_eps0.2305.npz` is the output of step 5 on the kept Gram matrix. You need not
rerun the SDP: steps 1 and 5 alone (`python3 build_K.py && python3 lift.py`) regenerate the data from
`gram_eps0.2305_d11_maxt.npz`. This was checked: the regenerated file is bitwise identical, with the same sha256
`5bd39c8b…`. Delete the regenerated `coeffs.npz` and `sos_factors_eps0.2305.npz` afterwards.

**Caveat.** The kept Gram matrix is expressed in a numerically computed symmetry-adapted basis. Eigenvectors inside
degenerate eigenspaces are not unique, so the basis depends on the BLAS path. With the default 2 threads, the
regeneration reproduces the residual 2.2e−5 before projection. With `OMP_NUM_THREADS=1` the basis changes, the stored
Gram matrix no longer fits (residual 31), and `lift.py` stops at `assert lam_min > 0`. In that case rerun
step 4 too. SDP solvers are not bitwise reproducible either, so a fresh step 4 gives a slightly different F. That F
is equally checkable with `../certify_ut_sos.py <file>`.

**The search, in short.** The target ε₀ = 0.2305 lies just below the grid minimum 0.230946 of λ_min(K̂(z)).
After the reductions (R1) and (R2) the Gram SDP of step 4 has size 408 (complex), in ten blocks of size 36 or 44; at
bidegree (1,1) SCS found t = 7.08e−4 > 0 with entry residual 2.2e−5 (`run_eps0.2305_SCS.txt`). Step 5 projected the
Gram matrix onto the identities (residual 1.3e−14, smallest eigenvalue 1.27e−4) and factored it; the float residual
of the resulting F against K̂ − ε₀I has Frobenius sum 4.80e−12 (`out_lift_eps0.2305_SCS.txt`), which the arb checkers
bound rigorously (η ≤ 5.142e−12 in `certify_lean_hyp.py`, ρ ≤ 5.15e−12 in `certify_ut_sos.py`).

Tightness: on a fine grid the true minimum of λ_min(K̂(z)) over the torus is about 0.230946 (at 3α ≡ 3β ≡ π), and the
degree-(1,1) SDP reaches it to solver accuracy, so no higher degree was needed.
