module

public import MAIS05Research.O56Refute.Expansion

/-!
# O56 refutation, part 8: padding by zero neurons (`paper/o56.tex` §6.2, Proposition 6.4)

For `n ≤ m`, `padParam hnm : Param G n →ₗᵢ[ℝ] Param G m` extends a width-`n` parameter by zero
neurons `n, …, m − 1` (neuron `i < n` of the image is neuron `i` of the input). It preserves the
norm and the logits, hence margins, `qmin`, `γ̄`, centred logits and class weights.

Conversely every `θ : Param G m` splits as `θ = pad (padCore θ) + padRest θ`, where `padCore θ`
keeps the neurons `< n` and `padRest θ` the neurons `≥ n`; margins are additive along this split
(`margin_eq_core_add_rest`) and `‖padCore θ‖² + ‖padRest θ‖² = ‖θ‖²`.

The main result `StrictMaxModulo.pad`: a strict local maximum of `γ̄` modulo a compact set at
width `n` stays one at every width `m ≥ n`, after padding.
-/

@[expose] public noncomputable section

open Finset Metric Set

set_option linter.unusedSectionVars false

namespace MAIS05

namespace O56

variable {G : Type} [Group G] [Fintype G] {n m : ℕ}

/-! ## The padding map -/

/-- The underlying function of `padParam`. -/
def padFun (n : ℕ) (θ : Param G n) : Param G m :=
  WithLp.toLp 2 fun x ↦ if h : (x.1 : ℕ) < n then θ (⟨x.1, h⟩, x.2) else 0

lemma padFun_apply (θ : Param G n) (x : Fin m × Fin 3 × G) :
    padFun n θ x = if h : (x.1 : ℕ) < n then θ (⟨x.1, h⟩, x.2) else 0 := rfl

/-- Extension by zero neurons: `Param G n → Param G m` for `n ≤ m`, as a linear isometry. -/
def padParam (hnm : n ≤ m) : Param G n →ₗᵢ[ℝ] Param G m where
  toFun := padFun n
  map_add' θ θ' := by
    ext x
    simp only [padFun_apply, PiLp.add_apply]
    split_ifs <;> simp
  map_smul' s θ := by
    ext x
    simp only [padFun_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp
  norm_map' θ := by
    show ‖padFun n θ‖ = ‖θ‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq]
    symm
    refine Fintype.sum_of_injective (fun x : Fin n × Fin 3 × G ↦ (Fin.castLE hnm x.1, x.2)) ?_
      _ _ ?_ ?_
    · rintro ⟨i, y⟩ ⟨j, z⟩ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Fin.castLE_injective hnm h.1) h.2
    · rintro ⟨i, y⟩ hi
      rw [padFun_apply]
      split_ifs with h
      · exact (hi ⟨(⟨i, h⟩, y), rfl⟩).elim
      · simp
    · rintro ⟨i, y⟩
      simp [padFun_apply, i.isLt]

lemma padParam_apply (hnm : n ≤ m) (θ : Param G n) (x : Fin m × Fin 3 × G) :
    padParam hnm θ x = if h : (x.1 : ℕ) < n then θ (⟨x.1, h⟩, x.2) else 0 := rfl

@[simp] lemma padParam_apply_castLE (hnm : n ≤ m) (θ : Param G n) (i : Fin n) (k : Fin 3) (g : G) :
    padParam hnm θ (Fin.castLE hnm i, k, g) = θ (i, k, g) := by
  simp [padParam_apply, i.isLt]

lemma padParam_apply_of_le (hnm : n ≤ m) (θ : Param G n) {i : Fin m} (hi : n ≤ i) (k : Fin 3)
    (g : G) : padParam hnm θ (i, k, g) = 0 := by
  simp [padParam_apply, not_lt.2 hi]

@[simp] lemma norm_padParam (hnm : n ≤ m) (θ : Param G n) : ‖padParam hnm θ‖ = ‖θ‖ :=
  (padParam hnm).norm_map θ

/-! ## Invariance of the logits and everything built from them -/

@[simp] lemma logit_padParam (hnm : n ≤ m) (θ : Param G n) (a b c : G) :
    logit .quad (padParam hnm θ) a b c = logit .quad θ a b c := by
  unfold logit
  symm
  refine Fintype.sum_of_injective (M := ℝ) (Fin.castLE hnm) (Fin.castLE_injective hnm) _ _ ?_ ?_
  · intro i hi
    have hle : n ≤ i := by
      by_contra h
      exact hi ⟨⟨i, not_le.1 h⟩, rfl⟩
    simp [w, padParam_apply_of_le hnm θ hle]
  · intro i
    simp [u, v, w]

lemma logitVec_padParam (hnm : n ≤ m) (θ : Param G n) :
    logitVec (padParam hnm θ) = logitVec θ := by
  funext x
  simp [logitVec]

@[simp] lemma margin_padParam (hnm : n ≤ m) (θ : Param G n) (p : G × G) (c : G) :
    margin (padParam hnm θ) p c = margin θ p c := by
  simp [margin, logitVec_padParam]

/-- **Centred logits are unchanged by padding.** -/
@[simp] lemma centeredLogit_padParam (hnm : n ≤ m) (θ : Param G n) :
    centeredLogit .quad (padParam hnm θ) = centeredLogit .quad θ := by
  funext x
  simp [centeredLogit]

@[simp] lemma beta_padParam (hnm : n ≤ m) (θ : Param G n) (χ : G → ℂ) :
    beta .quad (padParam hnm θ) χ = beta .quad θ χ := by
  simp only [beta, centeredLogit_padParam]

/-- **Class weights are unchanged by padding.** -/
@[simp] lemma classWeight_padParam (hnm : n ≤ m) (θ : Param G n) (T : Set (G → ℂ)) :
    classWeight .quad (padParam hnm θ) T = classWeight .quad θ T := by
  simp only [classWeight, beta_padParam]

section Nontrivial

variable [Nontrivial G]

@[simp] lemma qmin_padParam (hnm : n ≤ m) (θ : Param G n) : qmin (padParam hnm θ) = qmin θ := by
  simp only [qmin, margin_padParam]

@[simp] lemma gammaBar_padParam (hnm : n ≤ m) (θ : Param G n) :
    gammaBar (padParam hnm θ) = gammaBar θ := by
  simp only [gammaBar, qmin_padParam, norm_padParam]

end Nontrivial

/-! ## Splitting a width-`m` parameter into its first `n` neurons and the rest -/

/-- The first `n` neurons of `θ : Param G m`. -/
def padCore (hnm : n ≤ m) (θ : Param G m) : Param G n :=
  WithLp.toLp 2 fun x ↦ θ (Fin.castLE hnm x.1, x.2)

/-- The neurons `≥ n` of `θ : Param G m` (the neurons `< n` are set to zero). -/
def padRest (n : ℕ) (θ : Param G m) : Param G m :=
  WithLp.toLp 2 fun x ↦ if (x.1 : ℕ) < n then 0 else θ x

lemma padCore_apply (hnm : n ≤ m) (θ : Param G m) (x : Fin n × Fin 3 × G) :
    padCore hnm θ x = θ (Fin.castLE hnm x.1, x.2) := rfl

lemma padRest_apply (θ : Param G m) (x : Fin m × Fin 3 × G) :
    padRest n θ x = if (x.1 : ℕ) < n then 0 else θ x := rfl

lemma continuous_padCore (hnm : n ≤ m) : Continuous (padCore (G := G) hnm) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ PiLp.continuous_apply 2 _ _)

lemma continuous_padRest : Continuous (padRest (G := G) (m := m) n) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun x ↦ ?_)
  split_ifs
  · exact continuous_const
  · exact PiLp.continuous_apply 2 _ _

lemma padParam_padCore_apply (hnm : n ≤ m) (θ : Param G m) (x : Fin m × Fin 3 × G) :
    padParam hnm (padCore hnm θ) x = if (x.1 : ℕ) < n then θ x else 0 := by
  rw [padParam_apply]
  split_ifs <;> rfl

lemma padParam_padCore_add_padRest (hnm : n ≤ m) (θ : Param G m) :
    padParam hnm (padCore hnm θ) + padRest n θ = θ := by
  ext x
  rw [PiLp.add_apply, padParam_padCore_apply, padRest_apply]
  split_ifs <;> simp

@[simp] lemma padCore_padParam (hnm : n ≤ m) (θ : Param G n) :
    padCore hnm (padParam hnm θ) = θ := by
  ext x
  rw [padCore_apply]
  exact padParam_apply_castLE hnm θ x.1 x.2.1 x.2.2

@[simp] lemma padRest_padParam (hnm : n ≤ m) (θ : Param G n) : padRest n (padParam hnm θ) = 0 := by
  ext x
  rw [padRest_apply]
  split_ifs with h
  · rfl
  · exact padParam_apply_of_le hnm θ (not_lt.1 h) _ _

/-- Each neuron's contribution to the logit splits between the core and the rest. -/
lemma logit_eq_core_add_rest (hnm : n ≤ m) (θ : Param G m) (a b c : G) :
    logit .quad θ a b c =
      logit .quad (padParam hnm (padCore hnm θ)) a b c + logit .quad (padRest n θ) a b c := by
  simp only [logit, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [u, v, w, padParam_padCore_apply, padRest_apply, Activation.fn_quad]
  split_ifs <;> simp

/-- **Margins are additive along the split `θ = pad (padCore θ) + padRest θ`.** -/
lemma margin_eq_core_add_rest (hnm : n ≤ m) (θ : Param G m) (p : G × G) (c : G) :
    margin θ p c = margin (padParam hnm (padCore hnm θ)) p c + margin (padRest n θ) p c := by
  simp only [margin, logitVec, logit_eq_core_add_rest hnm θ]
  ring

/-- **The split is orthogonal:** `‖padCore θ‖² + ‖padRest θ‖² = ‖θ‖²`. -/
lemma norm_padCore_sq_add_norm_padRest_sq (hnm : n ≤ m) (θ : Param G m) :
    ‖padCore hnm θ‖ ^ 2 + ‖padRest n θ‖ ^ 2 = ‖θ‖ ^ 2 := by
  rw [← norm_padParam hnm, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, ← sum_add_distrib]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [padParam_padCore_apply, padRest_apply]
  split_ifs <;> simp

/-! ## Padding a strict local maximum modulo a compact set -/

variable [Nontrivial G]

/-- `qmin θ ≤ qmin (pad (padCore θ)) + 8 m ‖padRest θ‖³`. -/
lemma qmin_le_core_add (hnm : n ≤ m) (θ : Param G m) :
    qmin θ ≤ qmin (padCore hnm θ) + 8 * m * ‖padRest n θ‖ ^ 3 := by
  obtain ⟨p, c, hc, h⟩ := exists_margin_eq_qmin (padCore hnm θ)
  have h1 := qmin_le θ hc
  rw [margin_eq_core_add_rest hnm, margin_padParam, h] at h1
  have h2 := (le_abs_self _).trans (abs_margin_le (padRest n θ) p c)
  linarith

/-- **Padding (Proposition 6.4 of the paper).** A strict local maximum of `γ̄` modulo a compact set at
width `n` gives one at every width `m ≥ n`, with the same value. -/
theorem StrictMaxModulo.pad (hnm : n ≤ m) {M : Set (Param G n)} {γs : ℝ}
    (h : StrictMaxModulo G n M γs) : StrictMaxModulo G m (padParam hnm '' M) γs := by
  obtain ⟨hMc, hMne, hMs, hγs, hγM, V, hVo, hMV, hmax⟩ := h
  have hMs' : ∀ φ ∈ M, ‖φ‖ = 1 := fun φ hφ ↦ by simpa using hMs hφ
  set r : ℝ := γs / (8 * m + 1) with hr
  have hden : (0 : ℝ) < 8 * m + 1 := by positivity
  have hr0 : 0 < r := div_pos hγs hden
  set V' : Set (Param G m) := {θ | ‖padRest n θ‖ < r} ∩
    ({θ | padCore hnm θ ≠ 0} ∩ (fun θ ↦ ‖padCore hnm θ‖⁻¹ • padCore hnm θ) ⁻¹' V) with hV'
  refine ⟨hMc.image (padParam hnm).continuous, hMne.image _, ?_, hγs, ?_, V', ?_, ?_, ?_⟩
  · rintro _ ⟨φ, hφ, rfl⟩
    simpa using hMs' φ hφ
  · rintro _ ⟨φ, hφ, rfl⟩
    rw [gammaBar_padParam, hγM φ hφ]
  · refine (isOpen_lt continuous_padRest.norm continuous_const).inter ?_
    refine ContinuousOn.isOpen_inter_preimage ?_ (isOpen_ne_fun (continuous_padCore hnm)
      continuous_const) hVo
    intro θ hθ
    have hc := (continuous_padCore (G := G) hnm).continuousAt (x := θ)
    exact (((hc.norm).inv₀ (norm_ne_zero_iff.2 hθ)).smul hc).continuousWithinAt
  · rintro _ ⟨φ, hφ, rfl⟩
    have hφ0 : φ ≠ 0 := by
      intro h0
      have := hMs' φ hφ
      rw [h0, norm_zero] at this
      exact zero_ne_one this
    refine ⟨by simpa using hr0, ?_, ?_⟩
    · simpa using hφ0
    · simpa [hMs' φ hφ] using hMV hφ
  · rintro θ ⟨⟨hR, hc0, hcV⟩, hθS⟩ hθM
    have hθ1 : ‖θ‖ = 1 := by simpa using hθS
    rw [gammaBar_of_norm_eq_one hθ1]
    set c := padCore hnm θ with hcdef
    set R := ‖padRest n θ‖ with hRdef
    have hc0' : c ≠ 0 := hc0
    have hNR : ‖c‖ ^ 2 + R ^ 2 = 1 := by
      rw [norm_padCore_sq_add_norm_padRest_sq, hθ1, one_pow]
    set ψ := ‖c‖⁻¹ • c with hψ
    have hψV : ψ ∈ V := hcV
    have hcpos : 0 < ‖c‖ := norm_pos_iff.2 hc0'
    have hψ1 : ‖ψ‖ = 1 := by
      rw [hψ, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hcpos.ne']
    have hcψ : c = ‖c‖ • ψ := by
      rw [hψ, smul_smul, mul_inv_cancel₀ hcpos.ne', one_smul]
    have hψle : qmin ψ ≤ γs := by
      rw [← gammaBar_of_norm_eq_one hψ1]
      by_cases hψM : ψ ∈ M
      · exact (hγM ψ hψM).le
      · exact (hmax ψ ⟨hψV, by simpa using hψ1⟩ hψM).le
    rcases (show 0 ≤ R from norm_nonneg _).eq_or_lt with hR0 | hRpos
    · -- `R = 0`: `θ = pad c` with `c = ψ` a unit vector
      have hrest : padRest n θ = 0 := norm_eq_zero.1 hR0.symm
      have hθeq : θ = padParam hnm c := by
        have := padParam_padCore_add_padRest hnm θ
        rw [hrest, add_zero] at this
        exact this.symm
      have hc1 : ‖c‖ = 1 := by
        have : ‖c‖ ^ 2 = 1 := by
          have h' := hNR
          rw [← hR0] at h'
          simpa using h'
        nlinarith [norm_nonneg c]
      have hcψ' : c = ψ := by rw [hψ, hc1, inv_one, one_smul]
      have hψM : ψ ∉ M := fun hψM ↦ hθM ⟨ψ, hψM, by rw [hθeq, hcψ']⟩
      rw [hθeq, qmin_padParam, hcψ', ← gammaBar_of_norm_eq_one hψ1]
      exact hmax ψ ⟨hψV, by simpa using hψ1⟩ hψM
    · -- `R > 0`
      have h1 := qmin_le_core_add hnm θ
      rw [← hcdef, ← hRdef, hcψ, qmin_smul (norm_nonneg c)] at h1
      have hc1 : ‖c‖ ≤ 1 := by nlinarith [norm_nonneg c]
      have hc3 : ‖c‖ ^ 3 ≤ ‖c‖ ^ 2 := pow_le_pow_of_le_one (norm_nonneg c) hc1 (by norm_num)
      have h2 : ‖c‖ ^ 3 * qmin ψ ≤ ‖c‖ ^ 2 * γs :=
        (mul_le_mul_of_nonneg_left hψle (by positivity)).trans
          (mul_le_mul_of_nonneg_right hc3 hγs.le)
      have h3 : 8 * m * R < γs := by
        have : R * (8 * m + 1) < γs := (lt_div_iff₀ hden).1 hR
        nlinarith
      have h4 : 8 * m * R ^ 3 < γs * R ^ 2 := by
        have hR2 : 0 < R ^ 2 := by positivity
        calc 8 * m * R ^ 3 = (8 * m * R) * R ^ 2 := by ring
          _ < γs * R ^ 2 := mul_lt_mul_of_pos_right h3 hR2
      nlinarith

end O56

end MAIS05
