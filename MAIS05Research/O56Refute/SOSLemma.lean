module

public import MAIS05Research.O56Refute.Expansion

/-!
# O56 refutation: the sum-of-squares bound for bidegree-(1,1) matrix trigonometric polynomials

This file formalizes the generic part of the paper's Lemma "SOS bound" (`lem:sos`, §6.4 of
`paper/companion/o56-refutation-proof.tex`). Fix finite index types `ι` (the dimension) and `ρ` (the rows of
the factor), coefficients `K̂ : ℤ × ℤ → Matrix ι ι ℂ` (used on `e ∈ {-1,0,1}²`), factor blocks
`Y : Fin 2 × Fin 2 → Matrix ρ ι ℂ` (one per monomial `q ∈ {0,1}²`) and `ε₀ ∈ ℝ`. Put

* `K(z) = Σ_{e ∈ {-1,0,1}²} z₁^{e₁} z₂^{e₂} K̂_e` (`Kz`, integer powers `zpow`),
* `W(z) = Σ_{q ∈ {0,1}²} z^q Y_q` (`Wz`; this is `Y Ψ(z)` in the paper),
* `R_e = K̂_e − ε₀ [e = 0] I − Σ_{p,q ∈ {0,1}², q − p = e} Y_pᴴ Y_q` (`resid`),
* `‖A‖_F = √(Σ_{i,j} |A_{ij}|²)` (`frob`, written out explicitly) and `‖v‖² = Σ |vᵢ|²` (`vnormSq`).

Main results:

* `Kz_sub_eq`: on the torus `|z₁| = |z₂| = 1` (`OnTorus`),
  `K(z) − ε₀ I = W(z)ᴴ W(z) + Σ_e z^e R_e` (because `conj (z^p) z^q = z^{q−p}` there);
* `sos_bound`: if `Σ_e ‖R_e‖_F ≤ η` then `(ε₀ − η) ‖v‖² ≤ re (vᴴ K(z) v)` on the torus, using
  `re (vᴴ WᴴW v) = ‖W v‖² ≥ 0` and the Cauchy–Schwarz bound `|vᴴ A v| ≤ ‖A‖_F ‖v‖²`
  (`norm_qform_le`);
* `sos_bound_real`: the same bound for real vectors cast to `ℂ`;
* `sos_bound_real_of_eq`, `sos_bound_real_family`: if `K(e^{3iα}, e^{3iβ})` is the
  complexification of a real matrix `K(α,β)`, then `(ε₀ − η) Σ vᵢ² ≤ vᵀ K(α,β) v` for all real `v`.

No eigenvalue computation is needed: positivity comes from the Hermitian square alone.
-/

@[expose] public noncomputable section

open Finset Matrix ComplexConjugate

set_option linter.unusedSectionVars false

namespace MAIS05

namespace O56

namespace SOS

variable {ι ρ : Type} [Fintype ι] [DecidableEq ι] [Fintype ρ]

/-- The monomial `z^e = z₁^{e₁} z₂^{e₂}` for `e ∈ ℤ²` (integer powers). -/
def zmon (z : ℂ × ℂ) (e : ℤ × ℤ) : ℂ := z.1 ^ e.1 * z.2 ^ e.2

/-- The monomial `z^q` for `q ∈ {0,1}²`. -/
def qmon (z : ℂ × ℂ) (q : Fin 2 × Fin 2) : ℂ := z.1 ^ (q.1 : ℕ) * z.2 ^ (q.2 : ℕ)

/-- The exponent box `{-1,0,1}²`. -/
def box : Finset (ℤ × ℤ) := Finset.Icc (-1) 1 ×ˢ Finset.Icc (-1) 1

/-- The difference `q - p ∈ ℤ²` of two monomial exponents. -/
def qdiff (p q : Fin 2 × Fin 2) : ℤ × ℤ := ((q.1 : ℤ) - p.1, (q.2 : ℤ) - p.2)

/-- The torus `|z₁| = |z₂| = 1`. -/
def OnTorus (z : ℂ × ℂ) : Prop := ‖z.1‖ = 1 ∧ ‖z.2‖ = 1

lemma conj_pow_mul_pow {w : ℂ} (hw : ‖w‖ = 1) (n m : ℕ) :
    conj (w ^ n) * w ^ m = w ^ ((m : ℤ) - n) := by
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw
  have hc : conj w = w⁻¹ := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hw]; simp
  rw [map_pow, hc, ← zpow_natCast, ← zpow_natCast, _root_.inv_zpow', ← zpow_add₀ hw0]
  congr 1; ring

lemma conj_qmon_mul_qmon {z : ℂ × ℂ} (hz : OnTorus z) (p q : Fin 2 × Fin 2) :
    conj (qmon z p) * qmon z q = zmon z (qdiff p q) := by
  simp only [qmon, zmon, qdiff, map_mul]
  rw [show conj (z.1 ^ (p.1 : ℕ)) * conj (z.2 ^ (p.2 : ℕ)) * (z.1 ^ (q.1 : ℕ) * z.2 ^ (q.2 : ℕ))
      = (conj (z.1 ^ (p.1 : ℕ)) * z.1 ^ (q.1 : ℕ)) * (conj (z.2 ^ (p.2 : ℕ)) * z.2 ^ (q.2 : ℕ))
      by ring, conj_pow_mul_pow hz.1, conj_pow_mul_pow hz.2]

lemma qdiff_mem_box (p q : Fin 2 × Fin 2) : qdiff p q ∈ box := by
  obtain ⟨⟨p1, hp1⟩, ⟨p2, hp2⟩⟩ := p
  obtain ⟨⟨q1, hq1⟩, ⟨q2, hq2⟩⟩ := q
  simp only [qdiff, box, Finset.mem_product, Finset.mem_Icc]
  omega

lemma zero_mem_box : (0 : ℤ × ℤ) ∈ box := by
  simp [box]

lemma zmon_zero (z : ℂ × ℂ) : zmon z 0 = 1 := by simp [zmon]

lemma norm_zmon {z : ℂ × ℂ} (hz : OnTorus z) (e : ℤ × ℤ) : ‖zmon z e‖ = 1 := by
  simp [zmon, norm_zpow, hz.1, hz.2]

/-! ## The SOS data -/

/-- The matrix trigonometric polynomial `K(z) = Σ_{e ∈ {-1,0,1}²} z^e K̂_e`. -/
def Kz (Khat : ℤ × ℤ → Matrix ι ι ℂ) (z : ℂ × ℂ) : Matrix ι ι ℂ :=
  ∑ e ∈ box, zmon z e • Khat e

/-- The factor `W(z) = Σ_{q ∈ {0,1}²} z^q Y_q` (so that `Ψ(z)^* Y^* Y Ψ(z) = W(z)ᴴ W(z)`). -/
def Wz (Y : Fin 2 × Fin 2 → Matrix ρ ι ℂ) (z : ℂ × ℂ) : Matrix ρ ι ℂ :=
  ∑ q, qmon z q • Y q

/-- The residual coefficients
`R_e = K̂_e − ε₀ [e = 0] I − Σ_{p,q ∈ {0,1}², q − p = e} Y_pᴴ Y_q`. -/
def resid (Khat : ℤ × ℤ → Matrix ι ι ℂ) (Y : Fin 2 × Fin 2 → Matrix ρ ι ℂ) (ε₀ : ℝ)
    (e : ℤ × ℤ) : Matrix ι ι ℂ :=
  Khat e - (if e = 0 then ε₀ • (1 : Matrix ι ι ℂ) else 0) -
    ∑ p, ∑ q, if qdiff p q = e then (Y p)ᴴ * Y q else 0

/-- The Frobenius norm, written out explicitly. -/
def frob {m n : Type} [Fintype m] [Fintype n] (A : Matrix m n ℂ) : ℝ :=
  √(∑ i, ∑ j, ‖A i j‖ ^ 2)

/-- The squared Euclidean norm `Σ |vᵢ|²` of a complex vector. -/
def vnormSq (v : ι → ℂ) : ℝ := ∑ i, ‖v i‖ ^ 2

/-! ## The algebraic identity -/

lemma Wz_conjTranspose_mul (Y : Fin 2 × Fin 2 → Matrix ρ ι ℂ) {z : ℂ × ℂ} (hz : OnTorus z) :
    (Wz Y z)ᴴ * Wz Y z = ∑ p, ∑ q, zmon z (qdiff p q) • ((Y p)ᴴ * Y q) := by
  simp only [Wz, conjTranspose_sum, conjTranspose_smul]
  rw [Matrix.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← conj_qmon_mul_qmon hz p q]
  rfl

/-- **Algebraic SOS identity.** On the torus,
`K(z) − ε₀ I = W(z)ᴴ W(z) + Σ_e z^e R_e`. -/
theorem Kz_sub_eq (Khat : ℤ × ℤ → Matrix ι ι ℂ) (Y : Fin 2 × Fin 2 → Matrix ρ ι ℂ) (ε₀ : ℝ)
    {z : ℂ × ℂ} (hz : OnTorus z) :
    Kz Khat z - ε₀ • (1 : Matrix ι ι ℂ) =
      (Wz Y z)ᴴ * Wz Y z + ∑ e ∈ box, zmon z e • resid Khat Y ε₀ e := by
  have h1 : ∑ e ∈ box, zmon z e • (if e = 0 then ε₀ • (1 : Matrix ι ι ℂ) else 0)
      = ε₀ • (1 : Matrix ι ι ℂ) := by
    simp_rw [smul_ite, smul_zero]
    rw [Finset.sum_ite_eq' box (0 : ℤ × ℤ)]
    simp [zero_mem_box, zmon_zero]
  have h2 : ∑ e ∈ box, zmon z e • (∑ p, ∑ q, if qdiff p q = e then (Y p)ᴴ * Y q else 0)
      = ∑ p, ∑ q, zmon z (qdiff p q) • ((Y p)ᴴ * Y q) := by
    simp_rw [Finset.smul_sum, smul_ite, smul_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_ite_eq box (qdiff p q)]
    simp [qdiff_mem_box p q]
  simp only [resid, smul_sub, Finset.sum_sub_distrib, h1, h2, Wz_conjTranspose_mul Y hz, Kz]
  abel

/-! ## Hermitian forms -/

/-- The Hermitian form `vᴴ A v`. -/
def qform (A : Matrix ι ι ℂ) (v : ι → ℂ) : ℂ := star v ⬝ᵥ (A *ᵥ v)

lemma vnormSq_nonneg (v : ι → ℂ) : 0 ≤ vnormSq v :=
  Finset.sum_nonneg fun _ _ => by positivity

lemma frob_nonneg {m n : Type} [Fintype m] [Fintype n] (A : Matrix m n ℂ) : 0 ≤ frob A :=
  Real.sqrt_nonneg _

lemma re_star_dotProduct_self (w : ρ → ℂ) : (star w ⬝ᵥ w).re = ∑ i, ‖w i‖ ^ 2 := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul']
  norm_cast

lemma qform_add (A B : Matrix ι ι ℂ) (v : ι → ℂ) : qform (A + B) v = qform A v + qform B v := by
  simp [qform, add_mulVec, dotProduct_add]

lemma qform_sum_smul (s : Finset (ℤ × ℤ)) (c : ℤ × ℤ → ℂ) (A : ℤ × ℤ → Matrix ι ι ℂ)
    (v : ι → ℂ) : qform (∑ e ∈ s, c e • A e) v = ∑ e ∈ s, c e * qform (A e) v := by
  simp [qform, Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul]

lemma qform_real_smul_one (a : ℝ) (v : ι → ℂ) :
    (qform (a • (1 : Matrix ι ι ℂ)) v).re = a * vnormSq v := by
  rw [qform, Matrix.smul_mulVec, one_mulVec, dotProduct_smul, Complex.smul_re,
    re_star_dotProduct_self, vnormSq, smul_eq_mul]

/-- A Hermitian square is positive: `re (vᴴ WᴴW v) = ‖W v‖² ≥ 0`. -/
lemma qform_conjTranspose_mul_self (W : Matrix ρ ι ℂ) (v : ι → ℂ) :
    (qform (Wᴴ * W) v).re = ∑ r, ‖(W *ᵥ v) r‖ ^ 2 := by
  rw [qform, ← mulVec_mulVec, dotProduct_mulVec, ← star_star v, ← star_mulVec, star_star,
    re_star_dotProduct_self]

lemma qform_conjTranspose_mul_self_nonneg (W : Matrix ρ ι ℂ) (v : ι → ℂ) :
    0 ≤ (qform (Wᴴ * W) v).re := by
  rw [qform_conjTranspose_mul_self]; exact Finset.sum_nonneg fun _ _ => by positivity

/-- **Cauchy–Schwarz:** `|vᴴ A v| ≤ ‖A‖_F · Σ |vᵢ|²`. -/
lemma norm_qform_le (A : Matrix ι ι ℂ) (v : ι → ℂ) : ‖qform A v‖ ≤ frob A * vnormSq v := by
  have h1 : qform A v = ∑ x : ι × ι, star (v x.1) * (A x.1 x.2 * v x.2) := by
    simp only [qform, dotProduct, mulVec, Fintype.sum_prod_type, Finset.mul_sum, Pi.star_apply]
  have h2 : ‖qform A v‖ ≤ ∑ x : ι × ι, ‖A x.1 x.2‖ * (‖v x.1‖ * ‖v x.2‖) := by
    rw [h1]
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_))
    simp only [norm_mul, norm_star]; ring
  have h3 := Real.sum_mul_le_sqrt_mul_sqrt univ (fun x : ι × ι => ‖A x.1 x.2‖)
    (fun x => ‖v x.1‖ * ‖v x.2‖)
  have h4 : ∑ x : ι × ι, (‖v x.1‖ * ‖v x.2‖) ^ 2 = vnormSq v ^ 2 := by
    rw [sq (vnormSq v), vnormSq, Finset.sum_mul_sum, Fintype.sum_prod_type]
    simp [mul_pow]
  have h5 : ∑ x : ι × ι, ‖A x.1 x.2‖ ^ 2 = ∑ i, ∑ j, ‖A i j‖ ^ 2 :=
    Fintype.sum_prod_type _
  rw [h4, h5, Real.sqrt_sq (vnormSq_nonneg v)] at h3
  exact h2.trans h3

/-! ## The SOS bound -/

/-- **SOS bound** (Lemma `lem:sos`). If `Σ_e ‖R_e‖_F ≤ η`, then on the torus
`(ε₀ − η) ‖v‖² ≤ re (vᴴ K(z) v)` for every complex vector `v`, with `‖v‖² = Σ |vᵢ|²`. -/
theorem sos_bound (Khat : ℤ × ℤ → Matrix ι ι ℂ) (Y : Fin 2 × Fin 2 → Matrix ρ ι ℂ) (ε₀ η : ℝ)
    (hη : ∑ e ∈ box, frob (resid Khat Y ε₀ e) ≤ η) {z : ℂ × ℂ} (hz : OnTorus z) (v : ι → ℂ) :
    (ε₀ - η) * vnormSq v ≤ (star v ⬝ᵥ (Kz Khat z *ᵥ v)).re := by
  have hK : Kz Khat z = ((Wz Y z)ᴴ * Wz Y z + ∑ e ∈ box, zmon z e • resid Khat Y ε₀ e) +
      ε₀ • (1 : Matrix ι ι ℂ) := by
    rw [← Kz_sub_eq Khat Y ε₀ hz, sub_add_cancel]
  have hR : ‖qform (∑ e ∈ box, zmon z e • resid Khat Y ε₀ e) v‖ ≤ η * vnormSq v := by
    rw [qform_sum_smul]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ e ∈ box, ‖zmon z e * qform (resid Khat Y ε₀ e) v‖
        ≤ ∑ e ∈ box, frob (resid Khat Y ε₀ e) * vnormSq v := by
          refine Finset.sum_le_sum fun e _ => ?_
          rw [norm_mul, norm_zmon hz, one_mul]
          exact norm_qform_le _ v
      _ = (∑ e ∈ box, frob (resid Khat Y ε₀ e)) * vnormSq v := (Finset.sum_mul _ _ _).symm
      _ ≤ η * vnormSq v := mul_le_mul_of_nonneg_right hη (vnormSq_nonneg v)
  have hRre := (Complex.abs_re_le_norm (qform (∑ e ∈ box, zmon z e • resid Khat Y ε₀ e) v)).trans hR
  have hW := qform_conjTranspose_mul_self_nonneg (Wz Y z) v
  have hE : (star v ⬝ᵥ (Kz Khat z *ᵥ v)).re =
      (qform ((Wz Y z)ᴴ * Wz Y z) v).re + (qform (∑ e ∈ box, zmon z e • resid Khat Y ε₀ e) v).re +
        ε₀ * vnormSq v := by
    rw [← qform_real_smul_one, ← Complex.add_re, ← Complex.add_re, ← qform_add, ← qform_add, ← hK]
    rfl
  rw [hE]
  have := neg_abs_le (qform (∑ e ∈ box, zmon z e • resid Khat Y ε₀ e) v).re
  nlinarith

/-! ## Real vectors and real matrix families -/

lemma vnormSq_ofReal (v : ι → ℝ) : vnormSq (fun i => (v i : ℂ)) = ∑ i, v i ^ 2 := by
  simp [vnormSq, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- **SOS bound for real vectors.** -/
theorem sos_bound_real (Khat : ℤ × ℤ → Matrix ι ι ℂ) (Y : Fin 2 × Fin 2 → Matrix ρ ι ℂ)
    (ε₀ η : ℝ) (hη : ∑ e ∈ box, frob (resid Khat Y ε₀ e) ≤ η) {z : ℂ × ℂ} (hz : OnTorus z)
    (v : ι → ℝ) :
    (ε₀ - η) * ∑ i, v i ^ 2 ≤
      (star (fun i => (v i : ℂ)) ⬝ᵥ (Kz Khat z *ᵥ fun i => (v i : ℂ))).re := by
  rw [← vnormSq_ofReal]
  exact sos_bound Khat Y ε₀ η hη hz _

/-- The real form `vᵀ K v` of a real matrix, computed through the complexification. -/
lemma re_qform_map_ofReal (K : Matrix ι ι ℝ) (v : ι → ℝ) :
    (star (fun i => (v i : ℂ)) ⬝ᵥ (K.map (↑) *ᵥ fun i => (v i : ℂ))).re = v ⬝ᵥ (K *ᵥ v) := by
  have h : star (fun i => (v i : ℂ)) ⬝ᵥ (K.map (↑) *ᵥ fun i => (v i : ℂ)) =
      ((v ⬝ᵥ (K *ᵥ v) : ℝ) : ℂ) := by
    simp [dotProduct, mulVec, Complex.ofReal_sum, Complex.ofReal_mul]
  rw [h, Complex.ofReal_re]

lemma onTorus_exp (α β : ℝ) :
    OnTorus (Complex.exp (3 * α * Complex.I), Complex.exp (3 * β * Complex.I)) := by
  constructor
  · rw [show (3 * (α : ℂ)) = ((3 * α : ℝ) : ℂ) by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  · rw [show (3 * (β : ℂ)) = ((3 * β : ℝ) : ℂ) by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _

/-- **SOS bound for a real matrix family** (pointwise form): if
`K(z) = K(α,β)` (entrywise cast to `ℂ`) at `z = (e^{3iα}, e^{3iβ})`, then
`(ε₀ − η) Σ vᵢ² ≤ vᵀ K(α,β) v` for every real `v`. -/
theorem sos_bound_real_of_eq (Khat : ℤ × ℤ → Matrix ι ι ℂ) (Y : Fin 2 × Fin 2 → Matrix ρ ι ℂ)
    (ε₀ η : ℝ) (hη : ∑ e ∈ box, frob (resid Khat Y ε₀ e) ≤ η) (α β : ℝ) (K : Matrix ι ι ℝ)
    (hK : Kz Khat (Complex.exp (3 * α * Complex.I), Complex.exp (3 * β * Complex.I)) = K.map (↑))
    (v : ι → ℝ) :
    (ε₀ - η) * ∑ i, v i ^ 2 ≤ v ⬝ᵥ (K *ᵥ v) := by
  have := sos_bound_real Khat Y ε₀ η hη (onTorus_exp α β) v
  rwa [hK, re_qform_map_ofReal] at this

/-- **SOS bound for a real matrix family**: if `K(z) = K(α,β)` (entrywise cast to `ℂ`) at
`z = (e^{3iα}, e^{3iβ})` for all `α, β`, then `(ε₀ − η) Σ vᵢ² ≤ vᵀ K(α,β) v` for all real `v` and
all `α, β`. -/
theorem sos_bound_real_family (Khat : ℤ × ℤ → Matrix ι ι ℂ) (Y : Fin 2 × Fin 2 → Matrix ρ ι ℂ)
    (ε₀ η : ℝ) (hη : ∑ e ∈ box, frob (resid Khat Y ε₀ e) ≤ η) (K : ℝ → ℝ → Matrix ι ι ℝ)
    (hK : ∀ α β : ℝ,
      Kz Khat (Complex.exp (3 * α * Complex.I), Complex.exp (3 * β * Complex.I)) =
        (K α β).map (↑)) :
    ∀ (α β : ℝ) (v : ι → ℝ), (ε₀ - η) * ∑ i, v i ^ 2 ≤ v ⬝ᵥ (K α β *ᵥ v) :=
  fun α β v => sos_bound_real_of_eq Khat Y ε₀ η hη α β (K α β) (hK α β) v

end SOS

end O56

end MAIS05

