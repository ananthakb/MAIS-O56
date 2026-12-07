module

public import MAIS05Research.O56Refute.Capture
public import MAIS05.Agenda

/-!
# O56 refutation, part 5: from the margin barrier to `¬ O56At`

* `O56.volume_absolutelyContinuous_initLaw`, `O56.initLaw_pos_of_isOpen`: the Gaussian initial law
  (`τ ≠ 0`) charges every nonempty open set.
* `O56.selectionLaw_le_of_barrier` (any nontrivial finite `G`, any class `T ∈ 𝓡(G)`, fixed `ε`):
  under (W_ε) there are `λ₀ > 0` and `q < 1` with `μ_t^λ({𝓡(G)}) ≤ q` for every `λ ∈ (0, λ₀)`,
  every selection and every `t ≥ 0`.
* `O56.not_tendsto_liminf_of_barrier`: hence `lim_{λ→0⁺} liminf_t μ_t^λ({𝓡(G)}) = 1` fails at
  that `ε`.
* `O56.not_O56At_of_barrier`: if (W_ε) holds for some class `T ∈ 𝓡(S₃)` and every `ε` in an
  interval `(0, ε₁)`, then `¬ O56At m τ`.

The barrier itself is a hypothesis here; for all `ε` it is supplied by the trap-family theorem,
Theorem 7.11(b) of `paper/o56.tex`, applied to the pentagon family.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace MAIS05

namespace O56

variable {G : Type} [Group G] [Fintype G] {m : ℕ}

omit [Group G] in
/-- Lebesgue measure is absolutely continuous with respect to the Gaussian initial law. -/
theorem volume_absolutelyContinuous_initLaw (m : ℕ) {τ : ℝ} (hτ : τ ≠ 0) :
    (volume : Measure (Param G m)) ≪ initLaw G m τ := by
  rw [initLaw_eq_pi]
  have hv : (⟨τ ^ 2, sq_nonneg τ⟩ : NNReal) ≠ 0 := by
    intro h
    have : τ ^ 2 = 0 := congrArg Subtype.val h
    exact hτ (pow_eq_zero_iff two_ne_zero |>.1 this)
  have := instIsProbabilityMeasureGaussianReal 0 ⟨τ ^ 2, sq_nonneg τ⟩
  have h1 : (volume : Measure (Fin m × Fin 3 × G → ℝ)) ≪
      Measure.pi (fun _ : Fin m × Fin 3 × G ↦ gaussianReal 0 ⟨τ ^ 2, sq_nonneg τ⟩) := by
    rw [volume_pi]
    exact pi_absolutelyContinuous (gaussianReal_absolutelyContinuous' 0 hv)
  have h2 := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
    (Fin m × Fin 3 × G)).symm
  have h3 := h1.map (MeasurableEquiv.toLp 2 (Fin m × Fin 3 × G → ℝ)).measurable
  rw [MeasurableEquiv.symm_symm] at h2
  rw [h2.map_eq] at h3
  exact h3

omit [Group G] in
/-- The Gaussian initial law charges every nonempty open set (`τ ≠ 0`). -/
theorem initLaw_pos_of_isOpen {τ : ℝ} (hτ : τ ≠ 0) {U : Set (Param G m)} (hU : IsOpen U)
    (hne : U.Nonempty) : 0 < initLaw G m τ U := by
  refine pos_iff_ne_zero.2 fun h ↦ ?_
  have := volume_absolutelyContinuous_initLaw (G := G) m hτ h
  exact (hU.measure_pos volume hne).ne' this

omit [Group G] in
lemma initLaw_compl_lt_one {τ : ℝ} (hτ : τ ≠ 0) {U : Set (Param G m)} (hU : IsOpen U)
    (hne : U.Nonempty) : initLaw G m τ Uᶜ < 1 := by
  rw [prob_compl_eq_one_sub hU.measurableSet]
  exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (initLaw_pos_of_isOpen hτ hU hne).ne'

variable [Nontrivial G]

/-- **Fixed-`ε` bound.** Under (W_ε) for a class `T ∈ 𝓡(G)`, there are `λ₀ > 0` and `q < 1`
(namely `q = N_τ(Uᶜ)`) such that `μ_t^λ({𝓡(G)}) ≤ q` for all `λ ∈ (0, λ₀)`, all selections and all
`t ≥ 0`. -/
theorem selectionLaw_le_of_barrier {T : Set (G → ℂ)} (hT : T ∈ RG G) {ε τ : ℝ} (hτ : τ ≠ 0)
    (hB : MarginBarrier G m T ε) :
    ∃ lam₀ > 0, ∃ q < 1, ∀ lam ∈ Ioo 0 lam₀, ∀ Φ, TrainingSelection G .quad m lam Φ →
      ∀ t, 0 ≤ t → selectionLaw G .quad m τ Φ ε t (RG G) ≤ q := by
  obtain ⟨U, hU, hUne, lam₀, hlam₀, h⟩ := capture_selection hB
  refine ⟨lam₀, hlam₀, initLaw G m τ Uᶜ, initLaw_compl_lt_one hτ hU hUne,
    fun lam hlam Φ hΦ t ht ↦ measure_mono fun θ₀ hθ₀ hθU ↦ ?_⟩
  have h1 := h lam hlam Φ hΦ θ₀ hθU t ht
  have h2 : keySet .quad (Φ t θ₀) ε = RG G := hθ₀
  rw [h2] at h1
  exact h1 hT

/-- Under (W_ε), `lim_{λ → 0⁺} liminf_{t → ∞} μ_t^λ({𝓡(G)}) = 1` fails, for every family of
selections. -/
theorem not_tendsto_liminf_of_barrier {T : Set (G → ℂ)} (hT : T ∈ RG G) {ε τ : ℝ} (hτ : τ ≠ 0)
    (hB : MarginBarrier G m T ε) (Φ : ℝ → ℝ → Param G m → Param G m)
    (hΦ : ∀ lam > 0, TrainingSelection G .quad m lam (Φ lam)) :
    ¬ Tendsto (fun lam ↦ liminf (fun t ↦ selectionLaw G .quad m τ (Φ lam) ε t (RG G)) atTop)
      (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨lam₀, hlam₀, q, hq, h⟩ := selectionLaw_le_of_barrier hT hτ hB
  intro htend
  have hev : ∀ᶠ lam in 𝓝[>] (0 : ℝ),
      liminf (fun t ↦ selectionLaw G .quad m τ (Φ lam) ε t (RG G)) atTop ≤ q := by
    filter_upwards [Ioo_mem_nhdsGT hlam₀] with lam hlam
    refine liminf_le_of_frequently_le' (Eventually.frequently ?_)
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact h lam hlam (Φ lam) (hΦ lam hlam.1) t ht
  have := le_of_tendsto htend hev
  exact absurd hq (not_lt.2 this)

/-- **`¬ O56At` from the margin barrier.** If, for some class `T ∈ 𝓡(S₃)` and some `ε₁ > 0`, the
barrier (W_ε) holds at width `m` for every `ε ∈ (0, ε₁)`, then O56 fails at `(m, τ)` for every
`τ`. (Width `m ≥ 100` and `τ > 0` are part of `O56At` and need not be assumed.) -/
theorem not_O56At_of_barrier {m : ℕ} {T : Set (S3 → ℂ)} (hT : T ∈ RG S3) {ε₁ : ℝ}
    (hε₁ : 0 < ε₁) (hB : ∀ ε ∈ Ioo 0 ε₁, MarginBarrier S3 m T ε) (τ : ℝ) : ¬ O56At m τ := by
  rintro ⟨-, hτ, hsel, hO⟩
  classical
  -- a family of selections, one for each `λ > 0`
  set Φ : ℝ → ℝ → Param S3 m → Param S3 m :=
    fun lam ↦ if h : 0 < lam then (hsel lam h).choose else fun _ θ ↦ θ
  have hΦ : ∀ lam > 0, TrainingSelection S3 .quad m lam (Φ lam) := by
    intro lam hlam
    simp only [Φ, hlam, ↓reduceDIte]
    exact (hsel lam hlam).choose_spec
  obtain ⟨ε₀, hε₀, -, hae⟩ := hO Φ hΦ
  set e := min ε₀ ε₁
  have he : 0 < e := lt_min hε₀ hε₁
  have hbad : Ioo 0 e ⊆ {ε | ¬ Tendsto (fun lam ↦ liminf (fun t ↦
      selectionLaw S3 .quad m τ (Φ lam) ε t (RG S3)) atTop) (𝓝[>] 0) (𝓝 1)} := fun ε hε ↦
    not_tendsto_liminf_of_barrier hT hτ.ne' (hB ε ⟨hε.1, hε.2.trans_le (min_le_right _ _)⟩) Φ hΦ
  have hnull := measure_mono_null hbad (ae_iff.1 hae)
  rw [Measure.restrict_apply measurableSet_Ioo,
    inter_eq_left.2 (Ioo_subset_Ioo_right (min_le_left _ _)), Real.volume_Ioo] at hnull
  simp only [sub_zero, ENNReal.ofReal_eq_zero] at hnull
  linarith

/-- **`¬ O56` from the margin barrier** at some width `m ≥ 100`. -/
theorem not_O56_of_barrier {m : ℕ} (hm : 100 ≤ m) {T : Set (S3 → ℂ)} (hT : T ∈ RG S3) {ε₁ : ℝ}
    (hε₁ : 0 < ε₁) (hB : ∀ ε ∈ Ioo 0 ε₁, MarginBarrier S3 m T ε) : ¬ O56 :=
  fun h ↦ not_O56At_of_barrier hT hε₁ hB 1 (h m hm 1 one_pos)

/-! ## The sign class of `S₃` -/

/-- The sign character of `S₃`. -/
def sgnChar : S3 → ℂ := fun g ↦ ((Equiv.Perm.sign g : ℤ) : ℂ)

/-- The sign representation of `S₃` on `ℂ`. -/
def sgnRep : Representation ℂ S3 ℂ where
  toFun g := sgnChar g • LinearMap.id
  map_one' := by simp [sgnChar]; rfl
  map_mul' g h := by
    ext
    simp [sgnChar, Equiv.Perm.sign_mul, mul_comm]

lemma character_sgnRep : (FDRep.of sgnRep).character = sgnChar := by
  funext g
  unfold FDRep.character
  rw [FDRep.of_ρ']
  simp [sgnRep]

/-- The sign character is a nontrivial irreducible character (norm-one criterion). -/
lemma sgnChar_mem_nontrivIrrChar : sgnChar ∈ NontrivIrrChar S3 := by
  refine ⟨⟨FDRep.of sgnRep, ?_, character_sgnRep⟩, ?_⟩
  · rw [FDRep.simple_iff_char_is_norm_one, character_sgnRep]
    have h1 : ∀ g : S3, sgnChar g * sgnChar g⁻¹ = 1 := by
      intro g
      simp only [sgnChar, Equiv.Perm.sign_inv]
      rcases Int.units_eq_one_or (Equiv.Perm.sign g) with h | h <;> simp [h]
    simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      Nat.card_eq_fintype_card]
  · intro h
    have := congrFun h (Equiv.swap 0 1)
    simp [sgnChar] at this
    norm_num at this

/-- The sign class `{sgn} ∈ 𝓡(S₃)`. -/
def sgnClass : Set (S3 → ℂ) := conjClass sgnChar

lemma sgnClass_mem_RG : sgnClass ∈ RG S3 := ⟨sgnChar, sgnChar_mem_nontrivIrrChar, rfl⟩

/-- **`¬ O56At` from the sign-class margin barrier** (hypothesis: (W_ε) for the
sign class at width `m` for all small `ε`). -/
theorem not_O56At_of_sgnBarrier {m : ℕ} {ε₁ : ℝ} (hε₁ : 0 < ε₁)
    (hB : ∀ ε ∈ Ioo 0 ε₁, MarginBarrier S3 m sgnClass ε) (τ : ℝ) : ¬ O56At m τ :=
  not_O56At_of_barrier sgnClass_mem_RG hε₁ hB τ

/-- **Fixed-threshold refutation from the sign-class barrier** (one threshold `ε`): if
(W_ε) holds for the sign class at width `m` and threshold `ε`, then for every `τ > 0` and every family
of selections, `lim_{λ→0⁺} liminf_t μ_t^λ({𝓡(S₃)}) = 1` fails at that `ε`. -/
theorem not_tendsto_liminf_of_sgnBarrier {m : ℕ} {ε τ : ℝ} (hτ : 0 < τ)
    (hB : MarginBarrier S3 m sgnClass ε) (Φ : ℝ → ℝ → Param S3 m → Param S3 m)
    (hΦ : ∀ lam > 0, TrainingSelection S3 .quad m lam (Φ lam)) :
    ¬ Tendsto (fun lam ↦ liminf (fun t ↦ selectionLaw S3 .quad m τ (Φ lam) ε t (RG S3)) atTop)
      (𝓝[>] 0) (𝓝 1) :=
  not_tendsto_liminf_of_barrier sgnClass_mem_RG hτ.ne' hB Φ hΦ

end O56

end MAIS05
