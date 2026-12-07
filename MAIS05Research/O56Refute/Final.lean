module

public import MAIS05Research.O56Refute.Assembly
public import MAIS05Research.O56Refute.Family

/-!
# O56 refutation, part 10: the final theorem

`fam` (`Family.lean`) is the explicit 7-parameter family of 10-neuron std-only networks of the paper
`paper/o56.tex` (Prop. F, i.e. Proposition 4.1 there). This file packages it as a
`TrapFamily S3 10 7 sgnClass`, given the second-order sufficient condition `S3SOSC C` along the family.

The **only hypothesis** of `not_O56_of_S3SOSC` is `S3SOSC C` for some `C ∈ (0, 1/2]`:
`hᵀ K_C(p) h ≥ m₀‖h‖² − B⟪Φ(p), h⟫²` for every `p ∈ ℝ⁷` and every `h ⟂ range DΦ(p)`, where `Qform`
is the second variation `hᵀ K_C h` of the paper. It is discharged by **Theorem U** (Theorem 8.7 of the
paper) together with Prop. R (Proposition 8.1; `S3SOSCN_of_ExtPos`, Lean) along the whole family;
`Certificate.lean` derives it from the finite statement `SOSCert`, checked by
`certificates/theorem-U/certify_lean_hyp.py` at `C = μ₀ = 5^{1/3}/9 ≈ 0.19` (i.e. `c = 2`), giving
`m₀ ≥ 0.2304999999948583` on `N_p = span(Φ p, DΦ(p))^⟂`. Theorem A (the local certificate at one point,
Certified computation 8.10 and Theorem 8.11 of the paper), which is certified at `C = 1/100`, is not
needed for this hypothesis.

The form `− B⟪Φ p, h⟫²` absorbs the radial direction, since `K_C Φ(p) = −2 Φ(p)`; one can take
`B = (m₀ + 2)/R²`. Everything else (Prop. F, Lemma K, `b_sgn = 0`, Lemma 1, Morse–Bott, padding,
the margin barrier, Theorem T and the reduction to the selection law; in the paper Proposition 4.1,
Lemma 7.1 and Corollary 7.2, Lemma 7.7, Proposition 6.4, Proposition 6.2, Theorem 5.6 and Corollary 5.7)
is proved here.
-/

@[expose] public noncomputable section

open Finset Metric Set

set_option linter.unusedSectionVars false

namespace MAIS05

namespace O56

/-- The derivative of the family map. -/
def famD (p : EuclideanSpace ℝ (Fin 7)) : EuclideanSpace ℝ (Fin 7) →L[ℝ] Param S3 10 :=
  fderiv ℝ fam p

lemma hasFDerivAt_famD (p : EuclideanSpace ℝ (Fin 7)) : HasFDerivAt fam (famD p) p :=
  ((contDiff_fam (n := 1)).differentiable one_ne_zero p).hasFDerivAt

/-- **The second-order condition along the S₃ trap family with explicit constants** `m₀, B`
(the conclusion of Corollary 8.8 of the paper): `hᵀ K_C(p) h ≥ m₀‖h‖² − B⟪Φ(p), h⟫²` for every `p`
and every `h ⟂ range DΦ(p)`. -/
def S3SOSCBound (C m₀ B : ℝ) : Prop :=
  ∀ p h, (∀ v, inner ℝ h (famD p v) = 0) →
    m₀ * ‖h‖ ^ 2 ≤ Qform (1 / (9 * κ)) C Afam (fam p) h + B * inner ℝ (fam p) h ^ 2

/-- **The second-order sufficient condition along the S₃ trap family** with penalty parameter `C`:
the single statement that the paper certifies numerically (Prop. R + Theorem U), i.e.
`S3SOSCBound C m₀ B` for some `m₀ > 0` and some `B`. -/
def S3SOSC (C : ℝ) : Prop :=
  ∃ m₀ B : ℝ, 0 < m₀ ∧ S3SOSCBound C m₀ B

/-- The S₃ trap family, given the second-order condition. -/
def s3TrapFamily {C : ℝ} (hC : 0 < C) (hC2 : C ≤ 1 / 2) (hs : S3SOSC C) :
    TrapFamily S3 10 7 sgnClass where
  Φ := fam
  D := famD
  hasFDerivAt := hasFDerivAt_famD
  isCompact_range := isCompact_range_fam
  R := √90 * κ
  R_pos := mul_pos (Real.sqrt_pos.2 (by norm_num)) κ_pos
  norm_eq := norm_fam_eq
  A := Afam
  A_nonempty := Afam_nonempty
  A_sub := Afam_subset
  μ₀ := 1 / (9 * κ)
  C := C
  μ₀_pos := by have := κ_pos; positivity
  C_pos := hC
  active := fun p x hx ↦ margin_fam_of_mem_Afam p hx
  slack := fun p x hx hA ↦ by rw [margin_fam_of_not_mem_Afam p hx hA]; linarith
  kkt := kkt_fam
  classWeight_eq_zero := classWeight_fam_sgn
  centeredLogit_ne := centeredLogit_fam_ne
  sosc := hs

/-- **Main theorem (Lean form).** If the second-order condition holds along the S₃ trap family for
some `C ∈ (0, 1/2]`, then `O56At m τ` fails for every width `m ≥ 10` and every `τ`. -/
theorem not_O56At_of_S3SOSC {C : ℝ} (hC : 0 < C) (hC2 : C ≤ 1 / 2) (hs : S3SOSC C) {m : ℕ}
    (hm : 10 ≤ m) (τ : ℝ) : ¬ O56At m τ :=
  not_O56At_of_trapFamily (s3TrapFamily hC hC2 hs) hm τ

/-- **Conjecture 5.6 (O56) is false**, given the certified second-order condition. -/
theorem not_O56_of_S3SOSC {C : ℝ} (hC : 0 < C) (hC2 : C ≤ 1 / 2) (hs : S3SOSC C) : ¬ O56 :=
  not_O56_of_trapFamily (s3TrapFamily hC hC2 hs) (by norm_num)

end O56

end MAIS05
