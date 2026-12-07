# Certificates

These are the computer-assisted parts of the proof. All use ball arithmetic (Arb, via python-flint): every number is a
ball that contains the exact value.
* **The Lean hypothesis `SOSCert`** (`theorem-U/certify_lean_hyp.py`) is the one input that the Lean formalization
  does not prove. Lean proves `not_O56_of_SOSCert : SOSCert Y ε₀ η δ → ¬ O56`
  (`MAIS05Research/O56Refute/Certificate.lean`), including Prop. R (`S3SOSCN_of_ExtPos`; Proposition 8.1 of
  `paper/o56.pdf`), the Fourier exactness (`Kfam_trigPoly`, exact 13 × 13 DFT reconstruction) and the SOS lemma
  (`fourier_sos_bound`). `SOSCert` is a finite
  inequality about the 169 sample matrices of the 210 × 210 family `Kfam`; `certify_lean_hyp.py` rebuilds `Kfam` from
  the Lean definitions (`theorem-U/leanmodel.py`; correspondence in `theorem-U/LEAN_HYP.md`) and certifies it with
  ε₀ − η − δ ≥ 0.230499999994858. This is the primary check.
* **Theorem U, paper form** (`theorem-U/certify_ut_sos.py`, `certify_ut.py`): independently written certificates of the statement
  λ_min(K_C(p)|N_p) ≥ m₀ (Theorem 8.7, "Uniform second-order bound", of `paper/o56.pdf`), in the form described in
  Appendix B.6 ("Independent cross-check certificates") of `paper/o56.pdf`, with the constant H̃. They are independent
  cross-checks and are not needed by the Lean theorem.
* **Theorem A** (`theorem-A/`) is a local check at p = 0 with C = 1/100: Certified computation 8.10 ("Local
  certificate") of `paper/o56.pdf`, from which the text proves Theorem 8.11 ("Local trap"). Neither the proof of the
  main theorem nor the Lean theorem needs it, because Theorem U at C = μ₀ covers p = 0 too. It is kept as an
  independent cross-check.

**Why the stored data need not be trusted.** `not_O56_of_SOSCert` holds for every factor `Y`. The array
`theorem-U/sos_factors_eps0.2305.npz` is only a witness: a wrong or altered `Y` can make the check fail, never
pass falsely. The matrix family `Kfam` is not stored; it is recomputed from the Lean definitions on every run. To
confirm that you have the published file, compare its SHA-256 with
`5bd39c8b91974614f2611b2a3bb141117ed710c42bd622b33ddc63a340ff0f05` (the script prints it and writes it to the run
manifest). What must be trusted is listed in Appendix B ("What the stored data is, and what a reader must trust")
of `paper/o56.pdf`.

Floating point enters as follows.
* **Theorem A, and the alternative Theorem U certificate.** Floating point only produces an approximate orthogonal
  matrix Q, which is then used as exact data. The proof does not rely on Q being exactly orthogonal; it uses only
  ‖QᵀQ − I‖_F < 1.
* **`SOSCert` and the SOS cross-check.** The only floats are the stored sum-of-squares data F, which are read as exact
  dyadic rationals.

| Folder | Proves | Command (run inside the folder) | Time | Reference output |
|---|---|---|---|---|
| `theorem-A/` | Theorem A (cross-check, not used by the proof) at the std-only base point θ⋆ = Φ(0): margins, KKT with the uniform multiplier μ₀, rank of the family tangent T = 7, and the augmented K_C positive definite (λ_min ≥ 0.371371, C = 1/100) | `python3 -I certify_std.py` | ~1 s | `out_certify_std.txt` |
| `theorem-U/` | **`SOSCert` (primary; the Lean hypothesis):** rebuilds `Kfam` from the Lean definitions, runs the exact 13×13 DFT, and bounds η ≥ Σ_e ‖R_e‖_F (≤ 5.142e−12) and δ ≥ off-affine Fourier mass (≤ 1.897e−30); requires ε₀ − η − δ > 0 (≥ 0.230499999994858) | `python3 -I certify_lean_hyp.py` | about 140 s | `out_certify_lean_hyp.txt` |
| `theorem-U/` | Theorem U, paper form (cross-check, SOS): λ_min(K_C(p)\|N_p) ≥ 0.230499999994858… for every p ∈ 𝕋⁷, with C = μ₀. It runs the 13×13 DFT, bounds the remainder ε_E ≤ 9.01e−31, and checks the identity K̂(z) − ε₀I = Ψ(z)\*(F\*F)Ψ(z) + R(z) with the data `sos_factors_eps0.2305.npz` (residual ρ ≤ 5.15e−12). Fails unless the bound is ≥ m₀ = 0.2304 | `python3 -I certify_ut_sos.py` | about 100 s (most of it building the coefficients) | `out_certify_ut_sos.txt` |
| `theorem-U/` | Theorem U (alternative vertex grid, for cross-checking): λ_min ≥ 0.135501…, using bidisk concavity and Gershgorin at all 32×32 vertex pairs (ε_E ≤ 1.81e−30, doubled count) | `python3 -I certify_ut.py 32 2` | 3–8 min | `out_certify_ut.txt` |
| `certkit/` | shared helpers (no mathematics) | self-test: `python3 -I test_certkit.py` | < 1 s | — |

**Setup.** `pip install -r requirements.txt` (Python 3.13, numpy 2.5.3, scipy 1.18.1, python-flint 0.9.0). The scripts
set `OMP_NUM_THREADS=1` and `OPENBLAS_NUM_THREADS=1` themselves.

**Behaviour:**
* **Run directories.** Each run writes into a new run directory: `--out DIR`, or by default `runs/<script>-<UTC>-<pid>/`,
  which is git-ignored. Files are created exclusively, so a run never overwrites the committed reference outputs. A
  `manifest.json` records the arguments, library versions, input hashes and output hashes. The hashed inputs are the
  data file (if any), the verifier script itself, `certkit/certkit.py`, and every first-party module the script
  imports (`leanmodel.py`, `ucoeffs.py`, `extarb.py`, `../theorem-A/margin.py`, as applicable). They are hashed
  before and after the run, and a change fails the run. The manifest also lists the first-party modules that were
  actually loaded, so an omission from the hashed list would be visible.
* **Fail-closed; exit-status contract.** A script prints `CERTIFIED: ...` and exits with status 0 only after every
  check passes. Every other outcome prints a line `NOT CERTIFIED: <reason>` and exits with status 2:
  * a failed check (an undecided ball comparison counts as a failure; `certify_ut_sos.py` also requires its final
    bound to be at least m₀ = 0.2304, the constant quoted in the proof);
  * a missing input file, or an input that changed during the run;
  * an invalid command line;
  * any unhandled exception, including one during initialization (for example an unreadable data file or a missing
    module). Each script imports `certkit` before anything else, and importing it installs a top-level guard
    (`sys.excepthook`) that prints the traceback and `NOT CERTIFIED: unhandled exception ...` and exits with status 2;
    a failure to import `certkit` itself is caught in the script and handled the same way.

  When the failure happens after the run directory exists, `manifest.json` records status `NOT CERTIFIED` and the
  reason. Status 0 never occurs without the `CERTIFIED` line. (`--help` prints the usage and exits with status 0;
  it certifies nothing.)
* **Rounding.** Printed lower bounds are rounded down from the arb endpoints, and upper bounds are rounded up.
* **Expected differences** from the reference outputs:
  * timings;
  * float-only diagnostics, such as ‖QᵀQ − I‖ (about 2e−14), which can change in the last digits with the BLAS build.

  The certified bounds agree to every printed digit. The exception is `certify_ut.py`, whose float eigenvector
  matrices can move its last digits; an independent rerun once gave 4.4e−14 lower. `certify_ut_sos.py` has no
  float preconditioner.

**Conventions.** `theorem-A/margin.py` defines the S₃ multiplication-table margins of the x² network (S₃ ordered
lexicographically, identity first) and the parameter layout θ[i, t, g], with t = u, v, w. `theorem-U/extarb.py`
builds the extended pair model of Prop. R (Proposition 8.1 of `paper/o56.pdf`) in balls. It imports `margin.py` from `../theorem-A`.
`theorem-U/ucoeffs.py` holds step (1), shared by both Theorem U scripts: H̃, x₀, T₀, the Fourier coefficients of G̃
and ε_E. `theorem-U/README.md` describes the two Theorem U certificates. `theorem-U/find_sos/` contains the
float/SDP scripts that found the SOS data; they are **untrusted search tools, not part of the trust base**.

What each script checks, step by step, is stated in its docstring and in Appendix B of `paper/o56.pdf`.
