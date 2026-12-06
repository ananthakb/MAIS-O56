module

public import MAIS05Research.Loss

/-!
# Milestones 6–7: null preimages and absolute continuity of the initial law

* `measure_inter_preimage_null_of_antilipschitzOn` (milestone 6): if `Ψ` is, near every point of
  `B`, antilipschitz (`κ ‖a - b‖ ≤ ‖Ψ a - Ψ b‖`), then `B ∩ Ψ⁻¹(Z)` is Lebesgue-null whenever `Z`
  is. The proof inverts `Ψ` on each piece (a Lipschitz map) and uses that Lipschitz maps do not
  increase Hausdorff measure, together with `μH[dim] ≪ volume ≪ μH[dim]` (both are Haar).
* `initLaw_absolutelyContinuous` (milestone 7): `initLaw ≪ volume` for `τ ≠ 0` (product of
  one-dimensional Gaussians, each with a density).
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set ProbabilityTheory

namespace MAIS05

/-! ## Antilipschitz maps pull back null sets -/

section Antilip

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- One antilipschitz piece. -/
lemma volume_inter_preimage_null_of_antilip (μ : Measure E) [μ.IsAddHaarMeasure] {Ψ : E → E}
    {U : Set E} {κ : ℝ} (hκ : 0 < κ) (hU : ∀ a ∈ U, ∀ b ∈ U, κ * ‖a - b‖ ≤ ‖Ψ a - Ψ b‖)
    {Z : Set E} (hZ : μ Z = 0) : μ (U ∩ Ψ ⁻¹' Z) = 0 := by
  have : (μH[(Module.finrank ℝ E : ℝ)] : Measure E).IsAddHaarMeasure :=
    isAddHaarMeasure_hausdorffMeasure
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  set S := U ∩ Ψ ⁻¹' Z
  rcases isEmpty_or_nonempty E with hE | hE
  · simp [Set.eq_empty_of_isEmpty S]
  have hinj : InjOn Ψ S := fun a ha b hb hab ↦ by
    have := hU a ha.1 b hb.1
    rw [hab, sub_self, norm_zero] at this
    have : ‖a - b‖ ≤ 0 := by nlinarith [norm_nonneg (a - b)]
    exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
  set g := Function.invFunOn Ψ S
  have hgS : ∀ p ∈ Ψ '' S, g p ∈ S ∧ Ψ (g p) = p := fun p hp ↦
    ⟨Function.invFunOn_mem hp, Function.invFunOn_eq hp⟩
  have hlip : LipschitzOnWith (Real.toNNReal κ⁻¹) g (Ψ '' S) := by
    refine LipschitzOnWith.of_dist_le_mul fun p hp q hq ↦ ?_
    obtain ⟨hp1, hp2⟩ := hgS p hp
    obtain ⟨hq1, hq2⟩ := hgS q hq
    have := hU _ hp1.1 _ hq1.1
    rw [hp2, hq2] at this
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (inv_pos.2 hκ).le, inv_mul_eq_div,
      le_div_iff₀ hκ, mul_comm]
    exact this
  have hsub : S ⊆ g '' (Ψ '' S) := fun a ha ↦
    ⟨Ψ a, mem_image_of_mem _ ha, hinj.leftInvOn_invFunOn ha⟩
  have hZH : μH[d] Z = 0 :=
    Measure.absolutelyContinuous_isAddHaarMeasure μH[d] μ hZ
  have hSH : μH[d] S = 0 := by
    have hΨS : μH[d] (Ψ '' S) = 0 :=
      measure_mono_null (image_subset_iff.2 fun a (ha : a ∈ S) ↦ ha.2) hZH
    refine measure_mono_null hsub (le_antisymm ?_ (zero_le))
    calc μH[d] (g '' (Ψ '' S)) ≤ _ := hlip.hausdorffMeasure_image_le (Nat.cast_nonneg _)
      _ = 0 := by rw [hΨS, mul_zero]
  exact Measure.absolutelyContinuous_isAddHaarMeasure μ μH[d] hSH

/-- **Milestone 6.** If `Ψ` is locally antilipschitz near each point of `B`, the part of `B`
mapped into a Lebesgue-null set is Lebesgue-null. -/
theorem measure_inter_preimage_null_of_antilipschitzOn (μ : Measure E) [μ.IsAddHaarMeasure]
    {Ψ : E → E} {B : Set E}
    (h : ∀ x ∈ B, ∃ U ∈ 𝓝 x, ∃ κ > 0, ∀ a ∈ U, ∀ b ∈ U, κ * ‖a - b‖ ≤ ‖Ψ a - Ψ b‖)
    {Z : Set E} (hZ : μ Z = 0) : μ (B ∩ Ψ ⁻¹' Z) = 0 := by
  choose! U hU κ hκ hlip using h
  obtain ⟨t, htB, htc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (f := U) (s := B) fun x hx ↦ mem_nhdsWithin_of_mem_nhds (hU x hx)
  have : B ∩ Ψ ⁻¹' Z ⊆ ⋃ x ∈ t, U x ∩ Ψ ⁻¹' Z := fun y hy ↦ by
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (hcov hy.1)
    exact mem_iUnion₂.2 ⟨x, hx, hyx, hy.2⟩
  refine measure_mono_null this ((measure_biUnion_null_iff htc).2 fun x hx ↦ ?_)
  exact volume_inter_preimage_null_of_antilip μ (hκ x (htB hx)) (hlip x (htB hx)) hZ

end Antilip

/-! ## The Gaussian initial law is absolutely continuous -/

lemma pi_fin_absolutelyContinuous {μ ν : Measure ℝ} [SigmaFinite μ] [SigmaFinite ν]
    (h : μ ≪ ν) : ∀ n : ℕ, Measure.pi (fun _ : Fin n ↦ μ) ≪ Measure.pi (fun _ : Fin n ↦ ν)
  | 0 => by rw [Measure.pi_of_empty, Measure.pi_of_empty]
  | n + 1 => by
    have ih := pi_fin_absolutelyContinuous h n
    have hμ := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) 0).symm
    have hν := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ν) 0).symm
    rw [← hμ.map_eq, ← hν.map_eq]
    exact (h.prod ih).map (MeasurableEquiv.piFinSuccAbove _ 0).symm.measurable

lemma pi_absolutelyContinuous {ι : Type*} [Fintype ι] {μ ν : Measure ℝ} [SigmaFinite μ]
    [SigmaFinite ν] (h : μ ≪ ν) : Measure.pi (fun _ : ι ↦ μ) ≪ Measure.pi (fun _ : ι ↦ ν) := by
  set e := Fintype.equivFin ι
  have hμ := measurePreserving_piCongrLeft (α := fun _ : Fin (Fintype.card ι) ↦ ℝ)
    (fun _ ↦ μ) e
  have hν := measurePreserving_piCongrLeft (α := fun _ : Fin (Fintype.card ι) ↦ ℝ)
    (fun _ ↦ ν) e
  have hμ' := hμ.symm
  have hν' := hν.symm
  rw [← hμ'.map_eq, ← hν'.map_eq]
  exact (pi_fin_absolutelyContinuous h _).map (MeasurableEquiv.piCongrLeft _ e).symm.measurable

variable {G : Type} [Group G] [Fintype G]

omit [Group G] in
/-- **Milestone 7.** The Gaussian initial law is absolutely continuous (`τ ≠ 0`). -/
theorem initLaw_absolutelyContinuous (m : ℕ) {τ : ℝ} (hτ : τ ≠ 0) :
    initLaw G m τ ≪ volume := by
  rw [initLaw_eq_pi]
  have hv : (⟨τ ^ 2, sq_nonneg τ⟩ : NNReal) ≠ 0 := by
    intro h
    have : τ ^ 2 = 0 := congrArg Subtype.val h
    exact hτ (pow_eq_zero_iff two_ne_zero |>.1 this)
  have := instIsProbabilityMeasureGaussianReal 0 ⟨τ ^ 2, sq_nonneg τ⟩
  have h1 : Measure.pi (fun _ : Fin m × Fin 3 × G ↦ gaussianReal 0 ⟨τ ^ 2, sq_nonneg τ⟩) ≪
      volume := pi_absolutelyContinuous (gaussianReal_absolutelyContinuous 0 hv)
  have h2 := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
    (Fin m × Fin 3 × G)).symm
  have h3 := h1.map (MeasurableEquiv.toLp 2 (Fin m × Fin 3 × G → ℝ)).measurable
  rw [MeasurableEquiv.symm_symm] at h2
  rw [h2.map_eq] at h3
  exact h3

end MAIS05
