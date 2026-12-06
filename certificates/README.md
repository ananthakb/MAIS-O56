# Certificates

These are the computer-assisted parts of the proof. All use ball arithmetic (Arb, via python-flint): every number is a
ball that contains the exact value.
* **Theorem U** (`theorem-U/`) is the one input that the Lean formalization does not prove. Together with Prop. R and
  the Fourier exactness (pen and paper, proof §6), it gives exactly the hypothesis `S3SOSCN μ₀` of the final Lean
  theorem `not_O56_of_S3SOSCN` (`MAIS05Research/O56Refute/Bridge.lean`): λ_min(K_C(p)|N_p) ≥ m₀ > 0 for all p, at
  C = μ₀ = 5^{1/3}/9 ≈ 0.19, with m₀ = 0.2304. Proof §6.6 states the bridge from this normal-space form to the
  Morse–Bott step, and Lean proves it (`sosc_of_normal`).
* **Theorem A** (`theorem-A/`) is a local check at p = 0 with C = 1/100. Neither the proof of the main theorem nor the
  Lean theorem needs Theorem A itself, because Theorem U at C = μ₀ covers p = 0 too. It is kept as an independent
  cross-check. The pen-and-paper proof uses one by-product of this certificate, the rank statement rank DΦ(0) = 7
  (the Lean proof does not need it).

Floating point enters as follows.
* **Theorem A, and the alternative Theorem U certificate.** Floating point only produces an approximate orthogonal
  matrix Q, which is then used as exact data. The proof does not rely on Q being exactly orthogonal; it uses only
  ‖QᵀQ − I‖_F < 1.
* **Primary Theorem U certificate.** The only floats are the stored sum-of-squares data F, which are read as exact
  dyadic rationals.

| Folder | Proves | Command (run inside the folder) | Time | Reference output |
|---|---|---|---|---|
| `theorem-A/` | Theorem A (cross-check; only the rank is used) at the std-only point d: margins, KKT with the uniform multiplier μ₀, rank of the family tangent T = 7, and the augmented K_C positive definite (λ_min ≥ 0.371371, C = 1/100) | `python3 -I certify_std.py` | ~1 s | `out_certify_std.txt` |
| `theorem-U/` | **Theorem U (primary, SOS):** λ_min(K_C(p)\|N_p) ≥ 0.230499999994858… for every p ∈ 𝕋⁷, with C = μ₀. It runs the 13×13 DFT, bounds the remainder ε_E ≤ 9.01e−31, and checks the identity K̂(z) − ε₀I = Ψ(z)\*(F\*F)Ψ(z) + R(z) with the data `sos_factors_eps0.2305.npz` (residual ρ ≤ 5.15e−12). Fails unless the bound is ≥ m₀ = 0.2304 | `python3 -I certify_ut_sos.py` | ~110 s (~90 s building coefficients) | `out_certify_ut_sos.txt` |
| `theorem-U/` | Theorem U (alternative vertex grid, for cross-checking): λ_min ≥ 0.135501…, using bidisk concavity and Gershgorin at all 32×32 vertex pairs (ε_E ≤ 1.81e−30, doubled count) | `python3 -I certify_ut.py 32 2` | 3–8 min | `out_certify_ut.txt` |
| `certkit/` | shared helpers (no mathematics) | self-test: `python3 -I test_certkit.py` | < 1 s | — |

**Setup.** `pip install -r requirements.txt` (Python 3.13, numpy 2.5.3, scipy 1.18.1, python-flint 0.9.0). The scripts
set `OMP_NUM_THREADS=1` and `OPENBLAS_NUM_THREADS=1` themselves.

**Behaviour:**
* **Run directories.** Each run writes into a new run directory: `--out DIR`, or by default `runs/<script>-<UTC>-<pid>/`,
  which is git-ignored. Files are created exclusively, so a run never overwrites the committed reference outputs. A
  `manifest.json` records the arguments, library versions, input hashes and output hashes.
* **Fail-closed.** A script prints `CERTIFIED: ...` and exits with status 0 only after every check passes. Otherwise it
  prints `NOT CERTIFIED: <reason>` and exits with status 2. An undecided ball comparison counts as a failure.
  `certify_ut_sos.py` also requires its final bound to be at least m₀ = 0.2304, the constant quoted in the proof.
* **Rounding.** Printed lower bounds are rounded down from the arb endpoints, and upper bounds are rounded up.
* **Expected differences** from the reference outputs:
  * timings;
  * float-only diagnostics, such as ‖QᵀQ − I‖ (about 2e−14), which can change in the last digits with the BLAS build.

  The certified bounds agree to every printed digit. The exception is `certify_ut.py`, whose float eigenvector
  matrices can move its last digits; an independent rerun once gave 4.4e−14 lower. `certify_ut_sos.py` has no
  float preconditioner.

**Conventions.** `theorem-A/margin.py` defines the S₃ multiplication-table margins of the x² network (S₃ ordered
lexicographically, identity first) and the parameter layout θ[i, t, g], with t = u, v, w. `theorem-U/extarb.py`
builds the extended pair model of Prop. R in balls. It imports `margin.py` from `../theorem-A`.
`theorem-U/ucoeffs.py` holds step (1), shared by both Theorem U scripts: H̃, x₀, T₀, the Fourier coefficients of G̃
and ε_E. `theorem-U/README.md` describes the two Theorem U certificates. `theorem-U/find_sos/` contains the
float/SDP scripts that found the SOS data; they are **untrusted search tools, not part of the trust base**.

What each script checks, step by step, is stated in its docstring and in Appendix A of `proof/o56-refutation-proof.pdf`.
