module

public import MAIS05.Problem

/-!
# MAIS-O5: sanity lemmas

Small *proved* facts showing that the definitions in `MAIS05.Defs` behave as MAIS-A5 says.
None of them is about the open problem itself.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ComplexConjugate ENNReal NNReal

namespace MAIS05

variable {G : Type} [Group G] [Fintype G]

/-! ## Logits and loss -/

omit [Group G] [Fintype G] in
@[simp] lemma logit_zero (σ : Activation) {m : ℕ} (a b c : G) :
    logit σ (0 : Param G m) a b c = 0 := by
  simp [logit, w]

/-- The loss at the origin is `log |G|` (MAIS-A5 §5: `L_λ(θ) = log|G| + λ‖θ‖² + O(‖θ‖³)`). -/
lemma loss_zero (σ : Activation) (m : ℕ) (lam : ℝ) :
    loss G σ m lam 0 = Real.log (Fintype.card G) := by
  have hG : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [loss, crossEntropy, logit_zero, Real.exp_zero, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, sub_zero, norm_zero]
  field_simp
  ring

/-- Each cross-entropy term is nonnegative ("it is nonnegative", MAIS-A5 after
`def:ensemble`), so the cross-entropy is nonnegative. -/
lemma crossEntropy_nonneg (σ : Activation) {m : ℕ} (θ : Param G m) : 0 ≤ crossEntropy σ θ := by
  unfold crossEntropy
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ ?_)
  rw [sub_nonneg, Real.le_log_iff_exp_le (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _)
    Finset.univ_nonempty)]
  exact Finset.single_le_sum (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ _)

/-- The loss dominates the weight-decay term (hence is coercive for `λ > 0`). -/
lemma loss_ge (σ : Activation) (m : ℕ) (lam : ℝ) (θ : Param G m) :
    lam * ‖θ‖ ^ 2 ≤ loss G σ m lam θ := by
  have := crossEntropy_nonneg σ θ
  simp only [loss]
  linarith

/-! ## Initial law -/

instance (m : ℕ) (τ : ℝ) : IsProbabilityMeasure (initLaw G m τ) := by
  unfold initLaw; infer_instance

omit [Group G] in
/-- The initial law has **independent `N(0, τ²)` coordinates**: it is the product of the
one-dimensional Gaussians `N(0, τ²)` over the index set `Fin m × Fin 3 × G`, transported to the
Euclidean space `Θ`. This checks `initLaw` against `def:ensemble` literally. -/
lemma initLaw_eq_pi (m : ℕ) (τ : ℝ) :
    initLaw G m τ = (Measure.pi fun _ : Fin m × Fin 3 × G ↦
      gaussianReal 0 ⟨τ ^ 2, sq_nonneg τ⟩).map (WithLp.toLp 2) := by
  rw [initLaw, ← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
  have hfun : (fun x : Param G m ↦ τ • x) ∘ WithLp.toLp 2 =
      WithLp.toLp 2 ∘ (fun (x : Fin m × Fin 3 × G → ℝ) i ↦ τ * x i) := by
    funext x; rfl
  rw [hfun, ← Measure.map_map (by fun_prop) (by fun_prop),
    Measure.pi_map_pi (fun _ ↦ by fun_prop)]
  congr 2
  funext i
  rw [gaussianReal_map_const_mul]
  congr 1
  · simp
  · ext; simp only [NNReal.coe_mk, mul_one]; rfl

/-! ## Centered logits and spectral weights -/

/-- Centering removes each input pair's mean over answers. -/
lemma sum_centeredLogit (σ : Activation) {m : ℕ} (θ : Param G m) (a b : G) :
    ∑ c, centeredLogit σ θ (a, b, c) = 0 := by
  have hG : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [centeredLogit, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  field_simp
  ring

omit [Group G] in
@[simp] lemma centeredLogit_zero (σ : Activation) {m : ℕ} :
    centeredLogit σ (0 : Param G m) = 0 := by
  funext x; simp [centeredLogit]

/-- The explicit convention `β = 0` when the centered logits vanish. -/
lemma beta_of_centeredLogit_eq_zero (σ : Activation) {m : ℕ} {θ : Param G m}
    (h : centeredLogit σ θ = 0) (χ : G → ℂ) : beta σ θ χ = 0 := by
  simp [beta, h]

@[simp] lemma classWeight_zero (σ : Activation) {m : ℕ} (T : Set (G → ℂ)) :
    classWeight σ (0 : Param G m) T = 0 := by
  simp [classWeight, beta_of_centeredLogit_eq_zero σ (centeredLogit_zero σ)]

/-! ## Conjugation classes -/

omit [Group G] [Fintype G] in
/-- `[ρ] = [ρ̄]`. -/
@[simp] lemma conjClass_conj (χ : G → ℂ) : conjClass (fun g ↦ conj (χ g)) = conjClass χ := by
  simp [conjClass, Set.pair_comm]

/-- `b_{[χ]} = b_{[χ̄]}`: the class weight does not depend on the representative. -/
lemma classWeight_conjClass_conj (σ : Activation) {m : ℕ} (θ : Param G m) (χ : G → ℂ) :
    classWeight σ θ (conjClass fun g ↦ conj (χ g)) = classWeight σ θ (conjClass χ) := by
  rw [conjClass_conj]

/-- For a non-self-conjugate `χ`: `b_{[χ]}² = |β_χ|² + |β_χ̄|²`. -/
lemma classWeight_conjClass_of_ne (σ : Activation) {m : ℕ} (θ : Param G m) {χ : G → ℂ}
    (h : (fun g ↦ conj (χ g)) ≠ χ) :
    classWeight σ θ (conjClass χ) =
      √(‖beta σ θ χ‖ ^ 2 + ‖beta σ θ (fun g ↦ conj (χ g))‖ ^ 2) := by
  rw [classWeight, conjClass, finsum_mem_pair (Ne.symm h)]

/-- For a self-conjugate (real) `χ`: `b_{[χ]} = |β_χ|` (counted once). -/
lemma classWeight_conjClass_of_eq (σ : Activation) {m : ℕ} (θ : Param G m) {χ : G → ℂ}
    (h : (fun g ↦ conj (χ g)) = χ) :
    classWeight σ θ (conjClass χ) = ‖beta σ θ χ‖ := by
  rw [classWeight, conjClass, h, Set.pair_eq_singleton, finsum_mem_singleton,
    Real.sqrt_sq (norm_nonneg _)]

/-! ## Key sets and the selection law -/

lemma keySet_subset_RG (σ : Activation) {m : ℕ} (θ : Param G m) (ε : ℝ) :
    keySet σ θ ε ⊆ RG G := fun _ hT ↦ hT.1

/-- `K_ε(0) = ∅` for every `ε > 0`. -/
lemma keySet_zero (σ : Activation) {m : ℕ} {ε : ℝ} (hε : 0 < ε) :
    keySet σ (0 : Param G m) ε = ∅ := by
  ext T
  simp only [keySet, classWeight_zero, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and,
    not_le]
  exact fun _ ↦ hε

/-- Key sets shrink as the threshold grows. -/
lemma keySet_anti (σ : Activation) {m : ℕ} (θ : Param G m) {ε ε' : ℝ} (h : ε ≤ ε') :
    keySet σ θ ε' ⊆ keySet σ θ ε := fun _ hT ↦ ⟨hT.1, h.trans hT.2⟩

/-- `μ_t` is carried by subsets of `𝓡(G)`: the encoding charges no junk set. -/
lemma selectionLaw_eq_zero_of_not_subset (σ : Activation) (m : ℕ) (τ : ℝ)
    (Φ : ℝ → Param G m → Param G m) (ε t : ℝ) {S : Set (Set (G → ℂ))} (hS : ¬ S ⊆ RG G) :
    selectionLaw G σ m τ Φ ε t S = 0 := by
  have : {θ₀ | keySet σ (Φ t θ₀) ε = S} = ∅ := by
    ext θ₀
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rintro rfl
    exact hS (keySet_subset_RG σ _ ε)
  simp [selectionLaw, this]

/-- `μ_t({S}) ≤ 1`. -/
lemma selectionLaw_le_one (σ : Activation) (m : ℕ) (τ : ℝ) (Φ : ℝ → Param G m → Param G m)
    (ε t : ℝ) (S : Set (Set (G → ℂ))) : selectionLaw G σ m τ Φ ε t S ≤ 1 :=
  prob_le_one

/-! ## The "a.e. sufficiently small `ε`" quantifier is not vacuous -/

/-- Two "a.e. small `ε`" statements hold simultaneously at some actual threshold `ε ∈ (0, 1)`. -/
lemma ForAeSmallEps.exists_and {P Q : ℝ → Prop} (hP : ForAeSmallEps P) (hQ : ForAeSmallEps Q) :
    ∃ ε, 0 < ε ∧ ε < 1 ∧ P ε ∧ Q ε := by
  obtain ⟨a, ha, ha1, hPa⟩ := hP
  obtain ⟨b, hb, hb1, hQb⟩ := hQ
  set c := min a b with hc
  have hc0 : 0 < c := lt_min ha hb
  have hP' : ∀ᵐ ε ∂(volume.restrict (Ioo 0 c)), P ε :=
    ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right (min_le_left a b)) hPa
  have hQ' : ∀ᵐ ε ∂(volume.restrict (Ioo 0 c)), Q ε :=
    ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right (min_le_right a b)) hQb
  have hmem : ∀ᵐ ε ∂(volume.restrict (Ioo 0 c)), ε ∈ Ioo 0 c :=
    ae_restrict_mem measurableSet_Ioo
  have hne : (ae (volume.restrict (Ioo (0 : ℝ) c))).NeBot := by
    rw [ae_neBot, Ne, Measure.restrict_eq_zero, Real.volume_Ioo]
    simpa using hc0
  obtain ⟨ε, ⟨hε0, hεc⟩, hPε, hQε⟩ := (hmem.and (hP'.and hQ')).exists
  exact ⟨ε, hε0, hεc.trans_le ((min_le_left a b).trans ha1), hPε, hQε⟩

end MAIS05
