module

public import MAIS05.Exclusive

/-!
# MAIS-O5: alternative readings of the source's ambiguities, and how they compare

MAIS-A5 leaves four points open. For each one we state the alternative reading next to the one
used in `MAIS05.Problem`, and prove the implications between them that are cheap to prove. If a
reading implies another, it is the stronger one: harder to prove, and more informative once
proved.

1. **Quantifier order** (selections vs. thresholds): `O5aAtUniform` ⟹ `O5aAtCommonEps` ⟹ `O5aAt`.
   The converses hold when all selections give the same laws, e.g. if the flow is unique, as
   for `σ = x²` (`O5aAt.toUniform_of_law_unique`).
2. **Every tuple vs. one explicit tuple** for (a): `O5a` ⟹ `O5aAt` at every admissible tuple
   ⟹ `O5aSome`. One tuple can be very cheap: for the trivial group, `O5aAt` is *equivalent* to the
   mere existence of selections (`O5aAt_iff_of_RG_eq_empty`, `RG_unit`).
3. **`λ > 0` vs. `λ ≥ 0`** in (c): `O5c` ⟹ `O5cNonneg` (allowing `λ = 0` gives an easier
   existential).
4. **Borel vs. a.e. (completion) measurable selections**: every Borel selection is an a.e. one.
   The a.e. reading therefore makes "selections exist" *easier* and "for every selection …"
   *harder* (`TrainingSelection.toAE`, `O5aAtAE.toO5aAt`).
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace MAIS05

variable {G : Type} [Group G] [Fintype G]

/-! ## 1. Quantifier order -/

variable (G) in
/-- (a) with one threshold scale `ε₀` common to all selections (null sets may still depend on
the selection): `∃ ε₀, ∀ Φ, ∀ᵐ ε`. -/
def O5aAtCommonEps (σ : Activation) (m : ℕ) (lam τ : ℝ) : Prop :=
  SelectionsExist G σ m lam ∧
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧ ∀ Φ, TrainingSelection G σ m lam Φ →
      ∀ᵐ ε ∂(volume.restrict (Ioo 0 ε₀)), LimitLawExists G σ m τ Φ ε

variable (G) in
/-- (a), fully uniform reading: one null set of thresholds for all selections at once,
`∃ ε₀, ∀ᵐ ε, ∀ Φ`. -/
def O5aAtUniform (σ : Activation) (m : ℕ) (lam τ : ℝ) : Prop :=
  SelectionsExist G σ m lam ∧
    ForAeSmallEps fun ε ↦ ∀ Φ, TrainingSelection G σ m lam Φ → LimitLawExists G σ m τ Φ ε

theorem O5aAtUniform.toCommonEps {σ : Activation} {m : ℕ} {lam τ : ℝ}
    (h : O5aAtUniform G σ m lam τ) : O5aAtCommonEps G σ m lam τ := by
  obtain ⟨hex, ε₀, h0, h1, hae⟩ := h
  exact ⟨hex, ε₀, h0, h1, fun Φ hΦ ↦ hae.mono fun _ hε ↦ hε Φ hΦ⟩

theorem O5aAtCommonEps.toO5aAt {σ : Activation} {m : ℕ} {lam τ : ℝ}
    (h : O5aAtCommonEps G σ m lam τ) : O5aAt G σ m lam τ := by
  obtain ⟨hex, ε₀, h0, h1, hae⟩ := h
  exact ⟨hex, fun Φ hΦ ↦ ⟨ε₀, h0, h1, hae Φ hΦ⟩⟩

/-- The converse direction when every selection has the same selection laws (for instance when
the flow is unique, as for `σ = x²`): then the per-selection and the uniform readings agree. -/
theorem O5aAt.toUniform_of_law_unique {σ : Activation} {m : ℕ} {lam τ : ℝ}
    (h : O5aAt G σ m lam τ)
    (huniq : ∀ Φ Ψ, TrainingSelection G σ m lam Φ → TrainingSelection G σ m lam Ψ →
      ∀ ε t S, selectionLaw G σ m τ Φ ε t S = selectionLaw G σ m τ Ψ ε t S) :
    O5aAtUniform G σ m lam τ := by
  obtain ⟨⟨Φ₀, hΦ₀⟩, hall⟩ := h
  refine ⟨⟨Φ₀, hΦ₀⟩, (hall Φ₀ hΦ₀).mono fun ε hε Φ hΦ S hS ↦ ?_⟩
  obtain ⟨p, hp⟩ := hε S hS
  refine ⟨p, ?_⟩
  simpa only [huniq Φ Φ₀ hΦ hΦ₀] using hp

/-! ## 2. Every tuple vs. one explicit tuple (part (a)) -/

/-- (a) under MAIS-A5's acceptance criterion "a proof for a single explicit choice is a full
solution": some admissible tuple satisfies `O5aAt`. -/
def O5aSome : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : Fintype G) (σ : Activation) (m : ℕ) (lam τ : ℝ),
    0 < m ∧ 0 < lam ∧ 0 < τ ∧ O5aAt G σ m lam τ

theorem O5a.toO5aAt (h : O5a) {σ : Activation} {m : ℕ} {lam τ : ℝ} (hm : 0 < m)
    (hlam : 0 < lam) (hτ : 0 < τ) : O5aAt G σ m lam τ :=
  h G σ m lam τ hm hlam hτ

theorem O5a.toO5aSome (h : O5a) : O5aSome :=
  ⟨Unit, inferInstance, inferInstance, .quad, 1, 1, 1, one_pos, one_pos, one_pos,
    h.toO5aAt one_pos one_pos one_pos⟩

/-- The trivial group has no nontrivial irreducible character: `𝓡(1) = ∅`. -/
theorem RG_unit : RG Unit = ∅ := by
  ext T
  simp only [RG, NontrivIrrChar, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists,
    not_and]
  rintro χ ⟨hχ, hne⟩ -
  apply hne
  have horth := sum_irrChar_mul_inv hχ hχ
  obtain ⟨V, -, rfl⟩ := hχ
  have hsq : (V.character 1) * (V.character 1) = 1 := by
    simpa using horth
  rw [FDRep.char_one] at hsq
  have hnat : Module.finrank ℂ V * Module.finrank ℂ V = 1 := by exact_mod_cast hsq
  have hn : Module.finrank ℂ V = 1 := Nat.eq_one_of_mul_eq_one_right hnat
  funext g
  rw [Subsingleton.elim g 1, FDRep.char_one, hn]
  simp

/-- If `𝓡(G) = ∅` (e.g. `G` trivial), part (a) at a tuple is *equivalent* to the existence of
measurable selections: the key set is always empty and `μ_t = δ_∅`. So under the "one explicit
tuple" criterion, (a) has a degenerate solution that is purely a statement about the existence
of the flow. -/
theorem O5aAt_iff_of_RG_eq_empty (hRG : RG G = ∅) {σ : Activation} {m : ℕ} {lam τ : ℝ} :
    O5aAt G σ m lam τ ↔ SelectionsExist G σ m lam := by
  refine ⟨fun h ↦ h.1, fun hex ↦ ⟨hex, fun Φ _ ↦ ⟨1, one_pos, le_rfl, ae_of_all _ ?_⟩⟩⟩
  intro ε S hS
  have hS' : S = ∅ := by rw [hRG] at hS; exact Set.subset_empty_iff.mp hS
  have hK : ∀ θ : Param G m, keySet σ θ ε = ∅ := fun θ ↦
    Set.subset_empty_iff.mp (hRG ▸ keySet_subset_RG σ θ ε)
  refine ⟨1, ?_⟩
  have : ∀ t, selectionLaw G σ m τ Φ ε t S = 1 := by
    intro t
    simp [selectionLaw, hK, hS']
  simp_rw [this]
  exact tendsto_const_nhds

/-! ## 3. `λ > 0` vs. `λ ≥ 0` in part (c) -/

/-- (c) allowing `λ = 0` ("overriding the fixed data" read as overriding `λ > 0` too). -/
def O5cNonneg : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : Fintype G),
    (∃ a b : G, a * b ≠ b * a) ∧
      ∃ (σ : Activation) (m : ℕ) (lam τ : ℝ) (p : ℝ → Set (Set (G → ℂ)) → ℝ≥0∞),
        0 < m ∧ 0 ≤ lam ∧ 0 < τ ∧ O5cAtSmallEps G σ m lam τ p

theorem O5c.toNonneg (h : O5c) : O5cNonneg := by
  obtain ⟨G, _, _, hna, σ, m, lam, τ, p, hm, hlam, hτ, hc⟩ := h
  exact ⟨G, _, _, hna, σ, m, lam, τ, p, hm, hlam.le, hτ, hc⟩

/-! ## 4. Borel vs. a.e. (completion) measurable selections -/

section AE

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- A selection whose time-`t` maps are only measurable for the completion of the initial law. -/
structure IsAEMeasurableSelection (f : E → ℝ) (μ : Measure E) (Φ : ℝ → E → E) : Prop where
  init : ∀ θ₀, Φ 0 θ₀ = θ₀
  traj : ∀ θ₀, IsClarkeTrajectory f (fun t ↦ Φ t θ₀)
  aemeas : ∀ t, 0 ≤ t → AEMeasurable (Φ t) μ

end AE

variable (G) in
/-- Training selections in the a.e.-measurable sense. -/
def TrainingSelectionAE (σ : Activation) (m : ℕ) (lam τ : ℝ)
    (Φ : ℝ → Param G m → Param G m) : Prop :=
  IsAEMeasurableSelection (loss G σ m lam) (initLaw G m τ) Φ

theorem TrainingSelection.toAE {σ : Activation} {m : ℕ} {lam : ℝ} (τ : ℝ)
    {Φ : ℝ → Param G m → Param G m} (h : TrainingSelection G σ m lam Φ) :
    TrainingSelectionAE G σ m lam τ Φ :=
  ⟨h.init, h.traj, fun t ht ↦ (h.meas t ht).aemeasurable⟩

variable (G) in
/-- (a) quantified over a.e.-measurable selections. -/
def O5aAtAE (σ : Activation) (m : ℕ) (lam τ : ℝ) : Prop :=
  (∃ Φ, TrainingSelectionAE G σ m lam τ Φ) ∧
    ∀ Φ, TrainingSelectionAE G σ m lam τ Φ → ForAeSmallEps (LimitLawExists G σ m τ Φ)

/-- Existence: the a.e. reading is easier (Borel selections are a.e. selections). -/
theorem SelectionsExist.toAE {σ : Activation} {m : ℕ} {lam : ℝ} (τ : ℝ)
    (h : SelectionsExist G σ m lam) : ∃ Φ, TrainingSelectionAE G σ m lam τ Φ :=
  let ⟨Φ, hΦ⟩ := h
  ⟨Φ, hΦ.toAE τ⟩

/-- "For every selection": the a.e. reading is harder. Its universal part implies the Borel one
(given that Borel selections exist). -/
theorem O5aAtAE.toO5aAt {σ : Activation} {m : ℕ} {lam τ : ℝ} (h : O5aAtAE G σ m lam τ)
    (hex : SelectionsExist G σ m lam) : O5aAt G σ m lam τ :=
  ⟨hex, fun Φ hΦ ↦ h.2 Φ (hΦ.toAE τ)⟩

end MAIS05
