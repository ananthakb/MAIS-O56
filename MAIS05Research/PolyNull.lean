module

public import MAIS05Research.NullSets

/-!
# Milestone 8: the zero set of the centred logits is Lebesgue-null

For a nontrivial group (`2 ≤ |G|`) and `m ≥ 1`, `{θ | ℓ̃(θ) = 0}` is Lebesgue-null
(`volume_centeredLogit_eq_zero`).

Rather than a general theorem on zero sets of polynomials, we use that the single coordinate
`g(θ) = ℓ̃_θ(1,1,1)` is *affine* in the coordinate `w_{i₀}(1)` with slope
`(1 - 1/|G|) (u_{i₀}(1) + v_{i₀}(1))²`, and Fubini (`volume_null_of_slices`): every line in that
coordinate direction meets `{g = 0, u_{i₀}(1) + v_{i₀}(1) ≠ 0}` in at most one point, and the
hyperplane `{u_{i₀}(1) + v_{i₀}(1) = 0}` is null by the same argument.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set

namespace MAIS05

/-- **Fubini along a coordinate.** A measurable set of `ℝ^ι` meeting every line parallel to the
`k`-th axis in a null set is null. -/
theorem volume_null_of_slices {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ι)
    {A : Set (ι → ℝ)} (hA : MeasurableSet A)
    (h : ∀ x : ι → ℝ, volume {s : ℝ | Function.update x k s ∈ A} = 0) : volume A = 0 := by
  set e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ ℝ) (· = k)
  have he := volume_preserving_piEquivPiSubtypeProd (fun _ : ι ↦ ℝ) (· = k)
  have h1 : volume A = volume (e.symm ⁻¹' A) := by
    convert (he.symm.measure_preimage_equiv A).symm
  rw [h1, Measure.volume_eq_prod, Measure.prod_apply_symm (e.symm.measurable hA)]
  have hfib : ∀ y, volume ((fun z ↦ (z, y)) ⁻¹' (e.symm ⁻¹' A)) = 0 := by
    intro y
    set u := MeasurableEquiv.funUnique {i // i = k} ℝ
    have hu := volume_preserving_funUnique {i // i = k} ℝ
    set x₀ : ι → ℝ := e.symm (u.symm 0, y)
    have hset : (fun z ↦ (z, y)) ⁻¹' (e.symm ⁻¹' A) = u ⁻¹' {s | Function.update x₀ k s ∈ A} := by
      ext z
      simp only [mem_preimage, mem_ofPred_eq]
      have : e.symm (z, y) = Function.update x₀ k (u z) := by
        funext i
        by_cases hi : i = k
        · subst hi
          simp [e, u, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply,
            MeasurableEquiv.funUnique]
          rfl
        · simp [e, x₀, hi, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply]
      rw [this]
    rw [hset]
    convert (hu.measure_preimage_equiv _).trans (h x₀)
  simp only [hfib, lintegral_zero]

variable {G : Type} [Group G] [Fintype G] {m : ℕ}

omit [Fintype G] in
lemma logit_update [DecidableEq G] (x : Fin m × Fin 3 × G → ℝ) (i₀ : Fin m) (s : ℝ) (c : G) :
    logit .quad (WithLp.toLp 2 (Function.update x (i₀, 2, 1) s) : Param G m) 1 1 c =
      logit .quad (WithLp.toLp 2 (Function.update x (i₀, 2, 1) 0) : Param G m) 1 1 c +
        if c = 1 then (x (i₀, 0, 1) + x (i₀, 1, 1)) ^ 2 * s else 0 := by
  simp only [logit, u, v, w, Activation.fn_quad, Function.update_apply, Prod.mk.injEq]
  by_cases hc : c = 1
  · subst hc
    simp
    rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib,
      Finset.sum_eq_single i₀ (fun b _ hb ↦ by simp [hb])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp
  · simp [hc]

/-- **Milestone 8.** For a nontrivial group and `m ≥ 1`, the centred logits vanish only on a
Lebesgue-null set of parameters. -/
theorem volume_centeredLogit_eq_zero (hG : 2 ≤ Fintype.card G) (hm : 0 < m) :
    volume {θ : Param G m | centeredLogit .quad θ = 0} = 0 := by
  classical
  set i₀ : Fin m := ⟨0, hm⟩
  set n : ℝ := (Fintype.card G : ℝ) with hn
  have hn2 : (2 : ℝ) ≤ n := by rw [hn]; exact_mod_cast hG
  have hβ0 : (1 - 1 / n) ≠ 0 := by
    have : 1 / n ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hn2
    linarith
  set gy : (Fin m × Fin 3 × G → ℝ) → ℝ :=
    fun y ↦ centeredLogit .quad (WithLp.toLp 2 y : Param G m) (1, 1, 1)
  set uy : (Fin m × Fin 3 × G → ℝ) → ℝ := fun y ↦ y (i₀, 0, 1) + y (i₀, 1, 1)
  set k : Fin m × Fin 3 × G := (i₀, 2, 1)
  have hform : ∀ x s, gy (Function.update x k s) =
      gy (Function.update x k 0) + (1 - 1 / n) * uy x ^ 2 * s := by
    intro x s
    simp only [gy, uy, k, centeredLogit, logit_update x i₀ s, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [← hn]
    ring
  have huy : ∀ x s, uy (Function.update x k s) = uy x := by
    intro x s
    simp [uy, k]
  have hgc : Continuous gy :=
    (continuous_apply _).comp ((continuous_centeredLogit .quad m).comp (PiLp.continuous_toLp 2 _))
  have huc : Continuous uy := by fun_prop
  -- the two pieces
  set A₁ := {y | gy y = 0 ∧ uy y ≠ 0}
  set A₂ := {y | uy y = 0}
  have hA₁ : volume A₁ = 0 := by
    refine volume_null_of_slices k ((isClosed_eq hgc continuous_const).measurableSet.inter
      (isOpen_ne_fun huc continuous_const).measurableSet) fun x ↦ ?_
    refine Set.Subsingleton.measure_zero (fun s hs s' hs' ↦ ?_) _
    simp only [A₁, mem_ofPred_eq, huy] at hs hs'
    rw [hform] at hs hs'
    have hβ : (1 - 1 / n) * uy x ^ 2 ≠ 0 := mul_ne_zero hβ0 (pow_ne_zero 2 hs.2)
    have : (1 - 1 / n) * uy x ^ 2 * (s - s') = 0 := by linarith [hs.1, hs'.1]
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hβ)
  have hA₂ : volume A₂ = 0 := by
    refine volume_null_of_slices (i₀, 0, 1) (isClosed_eq huc continuous_const).measurableSet
      fun x ↦ ?_
    refine Set.Subsingleton.measure_zero (fun s hs s' hs' ↦ ?_) _
    simp only [A₂, uy, mem_ofPred_eq, Function.update_apply, Prod.mk.injEq] at hs hs'
    simp at hs hs'
    linarith
  have hsub : (WithLp.toLp 2 : (Fin m × Fin 3 × G → ℝ) → Param G m) ⁻¹'
      {θ | centeredLogit .quad θ = 0} ⊆ A₁ ∪ A₂ := by
    intro y hy
    simp only [mem_preimage, mem_ofPred_eq] at hy
    by_cases hu : uy y = 0
    · exact Or.inr hu
    · exact Or.inl ⟨by simp only [gy, hy, Pi.zero_apply], hu⟩
  have h2 := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
    (Fin m × Fin 3 × G)).symm
  rw [MeasurableEquiv.symm_symm] at h2
  rw [← h2.measure_preimage_equiv]
  exact measure_mono_null hsub (measure_union_null hA₁ hA₂)

end MAIS05
