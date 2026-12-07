# Theorem U certificates

Theorem U (Theorem 8.7, "Uniform second-order bound", §8.8 of `paper/o56.pdf`): λ_min(K_C(p)|N_p) ≥ m₀ for every
p ∈ 𝕋⁷, with C = μ₀ = 5^{1/3}/9 ≈ 0.19 (c = 2) and m₀ = 0.2304.

**Role.** Since the Lean file `MAIS05Research/O56Refute/Certificate.lean`, the only input the Lean formalization does
not prove is the finite statement `SOSCert Y ε₀ η δ`. Lean proves `not_O56_of_SOSCert : SOSCert Y ε₀ η δ → ¬ O56`,
including Prop. R (`S3SOSCN_of_ExtPos`; Proposition 8.1 of `paper/o56.pdf`), Prop. F′ (`Kfam_trigPoly`; Proposition
8.3), the exact DFT reconstruction (Lemma B.1) and the SOS lemma (`fourier_sos_bound`; Lemma 8.4). `SOSCert` says:
the nine SOS residuals of the DFT coefficients of the Lean-defined 210 × 210 family `Kfam` at the frequencies
3·{−1,0,1}² have total Frobenius norm ≤ η, the other 160 coefficients have total Frobenius norm ≤ δ, and
ε₀ − η − δ > 0.

**Primary check of the Lean hypothesis:** `python3 -I certify_lean_hyp.py` (about 140 s; reference output
`out_certify_lean_hyp.txt`). It rebuilds `Kfam` from the Lean definitions in `leanmodel.py` (which imports nothing
from `extarb.py`/`ucoeffs.py`; those are used only for logged cross-checks), takes Y = F from
`sos_factors_eps0.2305.npz` (the index map from Lean's `ExtIdx` to the extarb order is the identity), and certifies
`SOSCert` with ε₀ = 0.2305 (exact binary float), η = 5.142e−12, δ = 1.897e−30, so ε₀ − η − δ ≥ 0.230499999994858.
Cross-checks: `Kfam` agrees with H̃ + 2G̃ + T₀T₀ᵀ + 3x₀x₀ᵀ/|x₀|² as built by the independent scripts below to ≤ 3.2e−34 at sample points;
tamper tests: changing the augmentation coefficient 3 to −3 in a copy of `leanmodel.py` gives ε₀ − η − δ ≈ −5.77, and scaling F by 10 gives ≈ −1.1e5, both `NOT CERTIFIED` with exit 2. (Small changes of F or a larger ε₀ are not tampering: they give a different valid instance with a larger η, e.g. ε₀ = 0.232 is certified with ε₀ − η − δ ≥ 0.2103.) `LEAN_HYP.md` is the Lean-name → Python table.

The scripts below were written independently of `leanmodel.py` and check Theorem U in the form stated in the text (with the constant H̃; Appendix B.6 of `paper/o56.pdf`)
and remain as independent cross-checks.

Two independent checks of the same statement share step (1): the exact construction of H̃, x₀, T₀, the 169 Fourier
coefficients of G̃ (13 × 13 DFT) and the remainder bound ε_E, all in `ucoeffs.py`.

| | script | method | bound | time | reference output |
|---|---|---|---|---|---|
| cross-check (SOS) | `python3 -I certify_ut_sos.py` | sum-of-squares identity K̂(z) − ε₀I = Ψ(z)\*(F\*F)Ψ(z) + R(z) with the data `sos_factors_eps0.2305.npz`; residual ρ = Σ_e ‖R_e‖_F ≤ 5.15e−12 in arb | ≥ 0.230499999994858… (m₀ = 0.2304) | about 100 s (most of it building the coefficients) | `out_certify_ut_sos.txt` |
| cross-check (vertex grid) | `python3 -I certify_ut.py 32 2` | bidisk concavity + Gershgorin at 32 × 32 polygon vertex pairs | ≥ 0.135501289469780… | 3–8 min | `out_certify_ut.txt` |

Both end with a line `CERTIFIED: for all p in T^7: lambda_min(K_C(p)|N_p) >= ... with C = 2 mu0 / c in [...]` and exit
with status 0. On any failure (a failed check, a missing input, an invalid command line, an exception) they print
`NOT CERTIFIED: <reason>` and exit with status 2; see `../README.md`. `certify_ut_sos.py`
also fails unless its final bound is at least m₀ = 0.2304; `certify_ut.py` only requires a positive bound.

**Tightness.** The true minimum of λ_min(K̂(z)) over the 2-torus is about 0.230946 (0.230945855 in an independent
recomputation), attained at all four points (3α, 3β) ∈ {0, π}². So ε₀ = 0.2305 is within 5e−4 of the best constant.

## Files

* `ucoeffs.py`: step (1), shared by both scripts. It also runs the consistency checks: zero-containment of
  H̃x₀ + 2x₀, H̃T₀, G_k x₀ and G_k T₀ for k ∈ {0, ±3}², and Im G₀₀.
* `extarb.py`: the extended pair model in arb balls (imports `../theorem-A/margin.py`).
* `certify_ut_sos.py` + `sos_factors_eps0.2305.npz`: the independent SOS cross-check of Theorem U in the paper's form
  (the primary check, of the Lean hypothesis, is `certify_lean_hyp.py`, which reads the same data file).
  * The data are F (4 × 516 × 210 complex float64, read as exact dyadic rationals), ε₀ = 0.2305 and c = 2.
  * The script computes the Gram coefficients (F\*F)_e = Σ_{q−p=e} F_p\*F_q with `acb_mat`.
  * It bounds the Frobenius norms of the nine residual coefficients.
  * It concludes λ_min(K_ext|Ñ) ≥ ε₀ − ρ − c·ε_E. Here the sum of Hermitian squares is PSD by construction, and the
    augmentation T₀T₀ᵀ + 3x₀x₀ᵀ/|x₀|² vanishes on Ñ.
  * ε_E is counted once per frequency pair (≤ 9.01e−31). The docstring gives the justification.
  * The data file, the script itself, `../certkit/certkit.py` and the modules it imports (`ucoeffs.py`, `extarb.py`,
    `../theorem-A/margin.py`) are hashed into `manifest.json` before and after the run.
* `certify_ut.py`: the alternative vertex-grid certificate. It uses a doubled ε_E count (≤ 1.81e−30), a safe overestimate.
* `find_sos/`: how the SOS data were found (Gram SDP with a Schur reduction and a ℤ₁₀ symmetry).
  **Untrusted search tools, not part of the trust base**; see `find_sos/README.md`.

## Expected differences from the reference outputs

* **Both scripts.** Timings differ. The reference run of `certify_ut_sos.py` took 94 s; reruns have taken from about
  45 s to about 110 s depending on the machine, most of it the coefficient build. The rest of `out_certify_ut_sos.txt` should agree
  exactly, because the SOS certificate uses no float preconditioner.
* **`certify_ut.py`.** It uses float eigenvector matrices, so its certified digits can change in the last places with
  the BLAS build. An independent rerun once gave a bound 4.4e−14 lower.
