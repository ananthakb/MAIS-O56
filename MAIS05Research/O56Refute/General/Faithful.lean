module

public import MAIS05Research.O56Refute.General.Rep
public import MAIS05Research.O56Refute.Expansion

/-!
# Beyond `S₃`, part 6: faithfulness is necessary for positive margins (`lem:faithful`)

Paper: `paper/o56.tex`, Appendix F, `lem:faithful` ("Faithfulness").

`lem:faithful`: let `𝓡'` be a set of irreducible representations with
`K := ⋂_{ρ ∈ 𝓡'} ker ρ ≠ {e}`. If every output function `w_i` lies in
`V_triv ⊕ ⨁_{ρ ∈ 𝓡'} V_{[ρ]}`, then `f_θ(a,b)(·)` is constant on the cosets of `K`, so
`q_{(a,b,abk)}(θ) = 0` for `k ∈ K ∖ {e}`, `q_min(θ) ≤ 0` and `γ̄(θ) ≤ 0`.

Modelling: the representations are an arbitrary family `σ i : G →* M_{n_i}(ℂ)` (irreducibility is
not needed), and `V_triv ⊕ ⨁ V_{[ρ]}` is modelled by `outputSpace σ`, the real span of the constant
function `1` and of the real and imaginary parts of all matrix coefficients `g ↦ σ_i(g)_{kl}`.
(The isotypic subspace `V_{[ρ]} ⊆ ℝ^G` is the real span of the real and imaginary parts of the matrix
coefficients of `ρ`; this model contains it, so the hypothesis used here is weaker.)

* `logit_mul_right_of_invariant`, `margin_eq_zero_of_invariant`, `qmin_nonpos_of_invariant`,
  `gammaBar_nonpos_of_invariant`: the core statement for right-`k`-invariant outputs.
* `lem_faithful`: the paper's statement.
* `injective_of_qmin_pos`: for one orthogonal representation `ρ` with all `w_i` in
  `span({1} ∪ {matrix coefficients of ρ})`, `q_min(θ) > 0` forces `ρ` to be faithful.
-/

@[expose] public noncomputable section

open Finset

set_option linter.unusedSectionVars false

namespace MAIS05

namespace O56

namespace General

variable {G : Type} [Group G] [Fintype G] {m : ℕ}

/-- The functions `f : G → ℝ` with `f(ck) = f(c)` for all `c`, as a subspace. -/
def rightInvariant (k : G) : Submodule ℝ (G → ℝ) where
  carrier := {f | ∀ c, f (c * k) = f c}
  add_mem' := fun hf hg c ↦ by simp [hf c, hg c]
  zero_mem' := fun c ↦ rfl
  smul_mem' := fun a f hf c ↦ by simp [hf c]

/-- `lem:faithful`, core: if every output function `w_i` is right-`k`-invariant, then so is
each `f_θ(a,b)(·)`. -/
theorem logit_mul_right_of_invariant {θ : Param G m} {k : G}
    (hw : ∀ i, w θ i ∈ rightInvariant k) (a b c : G) :
    logit .quad θ a b (c * k) = logit .quad θ a b c := by
  simp only [logit]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hw i c]

/-- `lem:faithful`, core: right-`k`-invariant outputs give `q_{(a,b,abk)}(θ) = 0`. -/
theorem margin_eq_zero_of_invariant {θ : Param G m} {k : G}
    (hw : ∀ i, w θ i ∈ rightInvariant k) (a b : G) :
    margin θ (a, b) (a * b * k) = 0 := by
  simp only [margin, logitVec, logit_mul_right_of_invariant hw, sub_self]

/-- `lem:faithful`, core: right-`k`-invariant outputs with `k ≠ e` give `q_min(θ) ≤ 0`. -/
theorem qmin_nonpos_of_invariant [Nontrivial G] {θ : Param G m} {k : G} (hk : k ≠ 1)
    (hw : ∀ i, w θ i ∈ rightInvariant k) : qmin θ ≤ 0 := by
  have hc : (1 : G) * 1 * k ∈ rivals ((1 : G), (1 : G)) := by
    simp [rivals, hk]
  have := qmin_le θ hc
  rwa [margin_eq_zero_of_invariant hw] at this

/-- `lem:faithful`, core: right-`k`-invariant outputs with `k ≠ e` give `γ̄(θ) ≤ 0`. -/
theorem gammaBar_nonpos_of_invariant [Nontrivial G] {θ : Param G m} {k : G} (hk : k ≠ 1)
    (hw : ∀ i, w θ i ∈ rightInvariant k) : gammaBar θ ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg (qmin_nonpos_of_invariant hk hw) (by positivity)

/-- The model of `V_triv ⊕ ⨁_{ρ ∈ 𝓡'} V_{[ρ]}`: the real span of `1` and of the real and imaginary
parts of all matrix coefficients of the representations `σ i`. -/
def outputSpace {ι : Type*} {n : ι → ℕ} (σ : ∀ i, G →* Matrix (Fin (n i)) (Fin (n i)) ℂ) :
    Submodule ℝ (G → ℝ) :=
  Submodule.span ℝ ({fun _ ↦ 1} ∪
    (⋃ i, ⋃ k, ⋃ l, {fun g ↦ (σ i g k l).re, fun g ↦ (σ i g k l).im}))

lemma outputSpace_le_rightInvariant {ι : Type*} {n : ι → ℕ}
    (σ : ∀ i, G →* Matrix (Fin (n i)) (Fin (n i)) ℂ) {k : G} (hk : ∀ i, σ i k = 1) :
    outputSpace σ ≤ rightInvariant k := by
  refine Submodule.span_le.2 ?_
  rintro f (hf | hf)
  · rw [Set.mem_singleton_iff] at hf; subst hf; intro c; rfl
  · simp only [Set.mem_iUnion, Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    obtain ⟨i, k', l, rfl | rfl⟩ := hf <;>
    · intro c; simp [map_mul, hk i]

/-- **`lem:faithful`** ("Faithfulness"). If `k ≠ e` lies in the kernel of every `σ i`
(`K = ⋂ ker σ_i ≠ {e}`) and every output function `w_i` lies in `outputSpace σ`
(`V_triv ⊕ ⨁ V_{[ρ]}`), then `f_θ(a,b)(·)` is constant on the cosets `cK` (for the element `k`),
`q_{(a,b,abk)}(θ) = 0` for all `a, b`, `q_min(θ) ≤ 0` and `γ̄(θ) ≤ 0`. -/
theorem lem_faithful [Nontrivial G] {ι : Type*} {n : ι → ℕ}
    (σ : ∀ i, G →* Matrix (Fin (n i)) (Fin (n i)) ℂ) {k : G} (hk : ∀ i, σ i k = 1) (hk1 : k ≠ 1)
    {θ : Param G m} (hw : ∀ i, w θ i ∈ outputSpace σ) :
    (∀ a b c, logit .quad θ a b (c * k) = logit .quad θ a b c) ∧
      (∀ a b, margin θ (a, b) (a * b * k) = 0) ∧ qmin θ ≤ 0 ∧ gammaBar θ ≤ 0 := by
  have hw' : ∀ i, w θ i ∈ rightInvariant k := fun i ↦ outputSpace_le_rightInvariant σ hk (hw i)
  exact ⟨logit_mul_right_of_invariant hw', margin_eq_zero_of_invariant hw',
    qmin_nonpos_of_invariant hk1 hw', gammaBar_nonpos_of_invariant hk1 hw'⟩

/-- `V_triv ⊕ V_{[ρ]}` for one orthogonal representation: the span of `1` and of the matrix
coefficients `g ↦ ρ(g)_{kl}`. -/
def outputSpaceρ {d : ℕ} (ρ : OrthRep G d) : Submodule ℝ (G → ℝ) :=
  Submodule.span ℝ ({fun _ ↦ 1} ∪ ⋃ k, ⋃ l, {fun g ↦ mat ρ g k l})

/-- **`lem:faithful`**, single-representation form: a network whose outputs `w_i` use only `ρ`
(and the trivial representation) can have positive minimal margin only if `ρ` is faithful. -/
theorem injective_of_qmin_pos [Nontrivial G] {d : ℕ} (ρ : OrthRep G d) {θ : Param G m}
    (hw : ∀ i, w θ i ∈ outputSpaceρ ρ) (hq : 0 < qmin θ) : Function.Injective ρ := by
  have hker : ∀ k, ρ k = 1 → k = 1 := by
    intro k hk
    by_contra hk1
    have hinv : outputSpaceρ ρ ≤ rightInvariant k := by
      refine Submodule.span_le.2 ?_
      rintro f (hf | hf)
      · rw [Set.mem_singleton_iff] at hf; subst hf; intro c; rfl
      · simp only [Set.mem_iUnion, Set.mem_singleton_iff] at hf
        obtain ⟨k', l, rfl⟩ := hf
        intro c
        have : mat ρ k = 1 := by simp [mat, hk]
        simp [mat_mul, this]
    have := qmin_nonpos_of_invariant hk1 fun i ↦ hinv (hw i)
    linarith
  intro g h hgh
  have : ρ (g * h⁻¹) = 1 := by rw [map_mul, hgh, map_inv, mul_inv_cancel]
  exact mul_inv_eq_one.1 (hker _ this)

end General

end O56

end MAIS05
