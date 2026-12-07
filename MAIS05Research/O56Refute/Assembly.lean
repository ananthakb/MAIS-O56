module

public import MAIS05Research.O56Refute.MorseBott
public import MAIS05Research.O56Refute.Padding

/-!
# O56 refutation, part 9: assembly

`not_O56At_of_trapFamily`: a compact family of KKT points at width `n` satisfying the second-order
condition, on which the sign weight vanishes, refutes `O56At m τ` at every width `m ≥ n` and every
`τ` (the trap-family theorem, Theorem 7.11 of `paper/o56.tex`). This combines Morse–Bott
(`strictMaxModulo_of_secondOrder`), padding (`StrictMaxModulo.pad`) and the barrier
(`not_O56At_of_StrictMaxModulo`).

The hypotheses are bundled in `TrapFamily`. All of them except `sosc` are exact algebraic facts
about the concrete family of the paper (formalized in `Family.lean`). `sosc` is the second-order
sufficient condition along the family, which the paper derives from the finite certificate checked by
interval arithmetic (Theorem 8.7, called Theorem U in the Lean docstrings, and Corollary 8.8).
-/

@[expose] public noncomputable section

open Finset Metric Set

set_option linter.unusedSectionVars false

namespace MAIS05

namespace O56

/-- **A trap family** at width `n` for the group `G` and the class `T`. -/
structure TrapFamily (G : Type) [Group G] [Fintype G] (n k : ℕ) (T : Set (G → ℂ)) where
  Φ : EuclideanSpace ℝ (Fin k) → Param G n
  D : EuclideanSpace ℝ (Fin k) → (EuclideanSpace ℝ (Fin k) →L[ℝ] Param G n)
  hasFDerivAt : ∀ p, HasFDerivAt Φ (D p) p
  isCompact_range : IsCompact (range Φ)
  R : ℝ
  R_pos : 0 < R
  norm_eq : ∀ p, ‖Φ p‖ = R
  A : Finset ((G × G) × G)
  A_nonempty : A.Nonempty
  A_sub : A ⊆ marginSet G
  μ₀ : ℝ
  C : ℝ
  μ₀_pos : 0 < μ₀
  C_pos : 0 < C
  active : ∀ p, ∀ x ∈ A, margin (Φ p) x.1 x.2 = 1
  slack : ∀ p, ∀ x ∈ marginSet G, x ∉ A → 1 + C ≤ margin (Φ p) x.1 x.2
  kkt : ∀ p h, μ₀ * ∑ x ∈ A, marginD1 (Φ p) h x.1 x.2 = 2 * inner ℝ (Φ p) h
  classWeight_eq_zero : ∀ p, classWeight .quad (Φ p) T = 0
  centeredLogit_ne : ∀ p, centeredLogit .quad (Φ p) ≠ 0
  /-- The second-order sufficient condition along the family (certified numerically). -/
  sosc : ∃ m₀ B : ℝ, 0 < m₀ ∧ ∀ p h, (∀ v, inner ℝ h (D p v) = 0) →
    m₀ * ‖h‖ ^ 2 ≤ Qform μ₀ C A (Φ p) h + B * inner ℝ (Φ p) h ^ 2

variable {G : Type} [Group G] [Fintype G] [Nontrivial G]

/-- The normalized family is a strict local maximum of `γ̄` modulo itself. -/
theorem TrapFamily.strictMaxModulo {n k : ℕ} {T : Set (G → ℂ)} (F : TrapFamily G n k T) :
    StrictMaxModulo G n ((fun θ ↦ F.R⁻¹ • θ) '' range F.Φ) (1 / F.R ^ 3) := by
  obtain ⟨m₀, B, hm₀, hs⟩ := F.sosc
  exact strictMaxModulo_of_secondOrder F.Φ F.D F.hasFDerivAt F.isCompact_range F.R_pos F.norm_eq
    F.A_nonempty F.A_sub F.μ₀_pos F.C_pos hm₀ F.active F.slack F.kkt hs

/-- **The refutation from a trap family**: `¬ O56At m τ` for every `m ≥ n` and every `τ`. -/
theorem not_O56At_of_trapFamily {n k : ℕ} (F : TrapFamily S3 n k sgnClass) {m : ℕ}
    (hnm : n ≤ m) (τ : ℝ) : ¬ O56At m τ := by
  refine not_O56At_of_StrictMaxModulo (F.strictMaxModulo.pad hnm) ?_ ?_ τ
  · rintro _ ⟨_, ⟨_, ⟨p, rfl⟩, rfl⟩, rfl⟩
    rw [centeredLogit_padParam, centeredLogit_smul]
    intro h0
    apply F.centeredLogit_ne p
    exact (smul_eq_zero.1 h0).resolve_left (pow_ne_zero _ (inv_ne_zero F.R_pos.ne'))
  · rintro _ ⟨_, ⟨_, ⟨p, rfl⟩, rfl⟩, rfl⟩
    rw [classWeight_padParam, classWeight_smul (inv_pos.2 F.R_pos)]
    exact F.classWeight_eq_zero p

/-- **¬ O56** from a trap family at width `n ≤ 100`. -/
theorem not_O56_of_trapFamily {n k : ℕ} (F : TrapFamily S3 n k sgnClass) (hn : n ≤ 100) :
    ¬ O56 := fun h ↦ not_O56At_of_trapFamily F hn 1 (h 100 le_rfl 1 one_pos)

end O56

end MAIS05
