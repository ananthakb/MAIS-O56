module

public import Mathlib

/-!
# `cor:qual`: continuity of `Π_p` for a `C¹` family with `dim span(θ_p, T_p)` constant

Paper `o56.tex`, Corollary `cor:qual` (*Qualitative positivity suffices*): "suppose that
`p ↦ θ_p` and `p ↦ Π_p`, the orthogonal projection onto `span(θ_p, T_p)`, are continuous (for
example, if `p ↦ θ_p` is `C¹` and `dim span(θ_p, T_p)` is constant)", with `T_p = range DΦ(p)`.

`qualitative_positivity` (`QualitativePositivity.lean`) takes the continuity of `p ↦ Π_p` as a
hypothesis. This file proves the parenthetical example:

* `starProjection_span_eq_projFormula`: for a linearly independent finite family `w`, the
  orthogonal projection onto `span(w)` is `x ↦ Σ_{i,j} (M⁻¹)_{ij} ⟪w_j, x⟫ w_i`, `M` the Gram
  matrix (`gramM`, invertible: `det_gramM_ne_zero`);
* `continuous_starProjection_span`: if `v : X → (Fin N → F)` is continuous and
  `dim span(v(p))` is constant, then `p ↦ Π_{span v(p)}` is continuous (in operator norm);
* `continuousOn_starProjection_of_contDiff` (the example of `cor:qual`): if `Φ : E → F` is `C¹`
  (`E`, `F` finite-dimensional, `F` an inner product space) and `dim span(Φ(p), range DΦ(p))` is
  constant on a set `P`, then `p ↦ Π_p = (span{Φ(p)} ⊔ range DΦ(p)).starProjection` is
  continuous on `P` (and hence, on a compact `P`, the hypothesis `hProj` of
  `qualitative_positivity` with `P` the subtype: `continuous_starProjection_of_contDiff`).
-/

@[expose] public noncomputable section

open Finset Filter Topology Module

set_option linter.unusedSectionVars false

namespace MAIS05

namespace O56

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The Gram matrix `M_{ij} = ⟪w_i, w_j⟫`. -/
def gramM {κ : Type*} (w : κ → F) : Matrix κ κ ℝ := Matrix.of fun i j ↦ inner ℝ (w i) (w j)

/-- The Gram matrix of a linearly independent family is invertible. (Used for `cor:qual`.) -/
lemma det_gramM_ne_zero {κ : Type*} [Fintype κ] [DecidableEq κ] {w : κ → F}
    (hw : LinearIndependent ℝ w) : (gramM w).det ≠ 0 := by
  intro h
  obtain ⟨c, hc0, hc⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  apply hc0
  have hsum : ∑ j, c j • w j = 0 := by
    have hnorm : inner ℝ (∑ j, c j • w j) (∑ j, c j • w j) = 0 := by
      have e : inner ℝ (∑ j, c j • w j) (∑ j, c j • w j)
          = ∑ i, c i * ((gramM w).mulVec c) i := by
        simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
          Matrix.mulVec, dotProduct, gramM, Matrix.of_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          rw [real_inner_comm]; ring
      rw [e, hc]
      simp
    exact inner_self_eq_zero.1 hnorm
  exact funext fun j ↦ Fintype.linearIndependent_iff.1 hw c hsum j

/-- The explicit projection formula `x ↦ Σ_{i,j} (M⁻¹)_{ij} ⟪w_j, x⟫ w_i`. -/
def projFormula {κ : Type*} [Fintype κ] [DecidableEq κ] (w : κ → F) (x : F) : F :=
  ∑ i, ∑ j, ((gramM w)⁻¹ i j * inner ℝ (w j) x) • w i

variable [FiniteDimensional ℝ F]

/-- **The orthogonal projection onto the span of a linearly independent family** is given by the
Gram formula. (Used for `cor:qual`.) -/
theorem starProjection_span_eq_projFormula {κ : Type*} [Fintype κ] [DecidableEq κ] {w : κ → F}
    (hw : LinearIndependent ℝ w) (x : F) :
    (Submodule.span ℝ (Set.range w)).starProjection x = projFormula w x := by
  have hdet : IsUnit (gramM w).det := isUnit_iff_ne_zero.2 (det_gramM_ne_zero hw)
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ fun y hy ↦ ?_
  · exact Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · -- it suffices to test against the generators `w k`
    have hgen : ∀ k, inner ℝ (x - projFormula w x) (w k) = 0 := by
      intro k
      have hMM := congrFun (congrFun (Matrix.mul_nonsing_inv (gramM w) hdet) k)
      simp only [Matrix.mul_apply, Matrix.one_apply] at hMM
      rw [inner_sub_left, projFormula, sum_inner]
      simp only [sum_inner, real_inner_smul_left]
      have e : ∀ i, ∑ j, (gramM w)⁻¹ i j * inner ℝ (w j) x * inner ℝ (w i) (w k)
          = ∑ j, gramM w k i * (gramM w)⁻¹ i j * inner ℝ (w j) x := fun i ↦
        Finset.sum_congr rfl fun j _ ↦ by
          rw [show gramM w k i = inner ℝ (w i) (w k) by
            simp [gramM, real_inner_comm]]
          ring
      simp only [e]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul, hMM, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true, real_inner_comm, sub_self]
    induction hy using Submodule.span_induction with
    | mem z hz => obtain ⟨k, rfl⟩ := hz; exact hgen k
    | zero => simp
    | add a b _ _ ha hb => rw [inner_add_right, ha, hb, add_zero]
    | smul c a _ ha => rw [real_inner_smul_right, ha, mul_zero]

/-- **`Π_p` is continuous when the spanning vectors are continuous and the dimension is
constant.** For a topological space `X`, a family `v : X → (Fin N → F)` with continuous entries
and `dim span(v(p)) = r` for all `p`, the orthogonal projection onto `span(v(p))` depends
continuously on `p` (operator norm). (Used for `cor:qual`.) -/
theorem continuous_starProjection_span {X : Type*} [TopologicalSpace X] {N : ℕ}
    (v : X → Fin N → F) (hv : ∀ i, Continuous fun p ↦ v p i) {r : ℕ}
    (hr : ∀ p, finrank ℝ (Submodule.span ℝ (Set.range (v p))) = r) :
    Continuous fun p ↦ (Submodule.span ℝ (Set.range (v p))).starProjection := by
  classical
  refine continuous_iff_continuousAt.2 fun p₀ ↦ ?_
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' ℝ (v p₀)
  have : Finite κ := Finite.of_injective a ha
  let _ : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card κ = r := by
    rw [← finrank_span_eq_card hli, hsp, hr]
  -- linear independence of `(v p (a k))_k` near `p₀`
  have hcont : Continuous fun p ↦ (fun k ↦ v p (a k)) := continuous_pi fun k ↦ hv (a k)
  have hev : ∀ᶠ p in 𝓝 p₀, LinearIndependent ℝ (fun k ↦ v p (a k)) :=
    hcont.continuousAt.eventually hli.eventually
  -- there, the span is that of the subfamily
  have hspan : ∀ᶠ p in 𝓝 p₀, Submodule.span ℝ (Set.range (v p))
      = Submodule.span ℝ (Set.range (fun k ↦ v p (a k))) := by
    filter_upwards [hev] with p hp
    symm
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_mono ?_) ?_
    · rintro _ ⟨k, rfl⟩; exact ⟨a k, rfl⟩
    · rw [finrank_span_eq_card hp, hcard, hr]
  refine continuousAt_clm_apply.2 fun x ↦ ?_
  have heq : (fun p ↦ (Submodule.span ℝ (Set.range (v p))).starProjection x)
      =ᶠ[𝓝 p₀] fun p ↦ projFormula (fun k ↦ v p (a k)) x := by
    filter_upwards [hspan, hev] with p hp hpi
    rw [hp, starProjection_span_eq_projFormula hpi]
  refine ContinuousAt.congr ?_ heq.symm
  -- continuity of the Gram formula
  have hM : Continuous fun p ↦ gramM (fun k ↦ v p (a k)) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ (hv (a i)).inner (hv (a j))
  have hdet0 : (gramM (fun k ↦ v p₀ (a k))).det ≠ 0 := det_gramM_ne_zero hli
  have hinv : ∀ i j, ContinuousAt (fun p ↦ (gramM (fun k ↦ v p (a k)))⁻¹ i j) p₀ := by
    intro i j
    have e : (fun p ↦ (gramM (fun k ↦ v p (a k)))⁻¹ i j)
        = fun p ↦ Ring.inverse (gramM (fun k ↦ v p (a k))).det
          * (gramM (fun k ↦ v p (a k))).adjugate i j := by
      funext p
      rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul]
    rw [e]
    simp only [Ring.inverse_eq_inv']
    exact (hM.matrix_det.continuousAt.inv₀ hdet0).mul
      ((hM.matrix_adjugate.matrix_elem i j).continuousAt)
  unfold projFormula
  refine tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦ ?_
  exact ((hinv i j).mul ((hv (a j)).inner continuous_const).continuousAt).smul
    (hv (a i)).continuousAt

/-- `span(Φ(p), range DΦ(p))` is spanned by `Φ(p)` and the images of a basis. (Used for
`cor:qual`.) -/
lemma span_insert_range_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (x : F) (D : E →L[ℝ] F) :
    Submodule.span ℝ {x} ⊔ LinearMap.range (D : E →ₗ[ℝ] F)
      = Submodule.span ℝ (Set.range (Fin.cons x fun i ↦ D (Module.finBasis ℝ E i) :
          Fin (finrank ℝ E + 1) → F)) := by
  rw [Fin.range_cons, Submodule.span_insert, LinearMap.range_eq_map,
    ← (Module.finBasis ℝ E).span_eq, Submodule.map_span, ← Set.range_comp]
  rfl

/-- **`cor:qual`, the example "`Φ` `C¹` and `dim span(θ_p, T_p)` constant ⇒ `Π_p` continuous".**
Let `E`, `F` be finite-dimensional (`F` an inner product space), `Φ : E → F` of class `C¹`, and
`P ⊆ E` a set on which `dim span(Φ(p), range DΦ(p))` is constant. Then
`p ↦ Π_p = (span{Φ(p)} ⊔ range DΦ(p)).starProjection` is continuous on `P` (operator norm). -/
theorem continuousOn_starProjection_of_contDiff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Φ : E → F} (hΦ : ContDiff ℝ 1 Φ) {P : Set E}
    {r : ℕ} (hr : ∀ p ∈ P, finrank ℝ ((Submodule.span ℝ {Φ p}
      ⊔ LinearMap.range (fderiv ℝ Φ p : E →ₗ[ℝ] F) : Submodule ℝ F)) = r) :
    ContinuousOn (fun p ↦ (Submodule.span ℝ {Φ p}
      ⊔ LinearMap.range (fderiv ℝ Φ p : E →ₗ[ℝ] F)).starProjection) P := by
  rw [continuousOn_iff_continuous_domRestrict]
  let v : P → Fin (finrank ℝ E + 1) → F :=
    fun p ↦ Fin.cons (Φ p) fun i ↦ fderiv ℝ Φ p (Module.finBasis ℝ E i)
  have hfd : Continuous (fderiv ℝ Φ) := hΦ.continuous_fderiv one_ne_zero
  have hv : ∀ i, Continuous fun p ↦ v p i := by
    intro i
    refine Fin.cases ?_ (fun i ↦ ?_) i
    · simp only [v, Fin.cons_zero]
      exact hΦ.continuous.comp continuous_subtypeVal
    · simp only [v, Fin.cons_succ]
      exact (hfd.comp continuous_subtypeVal).clm_apply continuous_const
  have e : ∀ p : P, Submodule.span ℝ {Φ p} ⊔ LinearMap.range (fderiv ℝ Φ p : E →ₗ[ℝ] F)
      = Submodule.span ℝ (Set.range (v p)) := fun p ↦ span_insert_range_eq _ _
  have hr' : ∀ p : P, finrank ℝ (Submodule.span ℝ (Set.range (v p))) = r := fun p ↦ by
    rw [← e]; exact hr p p.2
  have := continuous_starProjection_span v hv hr'
  convert this using 2 with p
  simp only [Set.domRestrict_apply, e]

/-- **`cor:qual`, the example, in the form of the hypothesis `hProj` of `qualitative_positivity`**:
for `Φ` of class `C¹` and a set `P` on which `dim span(Φ(p), range DΦ(p))` is constant, the map
`p ↦ Π_p` on the subtype `P` is continuous. -/
theorem continuous_starProjection_of_contDiff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Φ : E → F} (hΦ : ContDiff ℝ 1 Φ) {P : Set E}
    {r : ℕ} (hr : ∀ p ∈ P, finrank ℝ ((Submodule.span ℝ {Φ p}
      ⊔ LinearMap.range (fderiv ℝ Φ p : E →ₗ[ℝ] F) : Submodule ℝ F)) = r) :
    Continuous fun p : P ↦ (Submodule.span ℝ {Φ p}
      ⊔ LinearMap.range (fderiv ℝ Φ p : E →ₗ[ℝ] F)).starProjection :=
  (continuousOn_iff_continuous_domRestrict.1 (continuousOn_starProjection_of_contDiff hΦ hr))

end O56

end MAIS05
