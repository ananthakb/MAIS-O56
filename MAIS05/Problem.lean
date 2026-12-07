module

public import MAIS05.Defs

/-!
# MAIS-O5: the problem statements (MAIS-A5 Problem 5.1 = `prob:law`)

> Fix a finite group `G`, `σ ∈ {x², ReLU}`, a width `m`, and `λ, τ > 0`, and consider
> `𝒯(G, σ, m, λ, τ)` (for `σ = ReLU`, under every measurable selection of Clarke trajectories).
> (a) Prove that the limiting selection law `μ_∞` exists.
> (b) Decide whether `μ_∞` is a point mass.
> (c) (Existential, overriding the fixed data above.) Compute `μ_∞` for at least one nonabelian
>     `G`, one activation, and one explicit parameter regime `(m, λ, τ, ε)`.

Every statement here is a `def … : Prop`. **Nothing is claimed**: these are the targets a solution
would prove. The convention "for every measurable selection" is applied uniformly to both
activations; for `σ = x²` the Clarke trajectory is the unique gradient-flow solution, so this is
the same as the classical statement (see `MAIS05.IsClarkeTrajectory`).

Each "for every selection" statement carries the conjunct `∃ Φ, TrainingSelection …`. MAIS-A5
§3.2 asserts (with a proof sketch via Kuratowski–Ryll-Nardzewski, not a proof) that measurable
selections exist; without this conjunct every universally quantified statement would be vacuously
true if they did not.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace MAIS05

variable (G : Type) [Group G] [Fintype G]

/-- Measurable selections of Clarke trajectories exist for `𝒯(G, σ, m, λ, ·)` — the background
claim of MAIS-A5 §3.2, made explicit so that the "every selection" statements are not vacuous. -/
def SelectionsExist (σ : Activation) (m : ℕ) (lam : ℝ) : Prop :=
  ∃ Φ : ℝ → Param G m → Param G m, TrainingSelection G σ m lam Φ

/-! ## Part (a) -/

/-- **MAIS-O5(a) at a fixed tuple `(G, σ, m, λ, τ)`.** For every measurable selection, for
Lebesgue-a.e. sufficiently small `ε`, the limiting selection law `μ_∞ = lim_{t→∞} μ_t` exists.

Quantifier order: `∀ Φ, ∃ ε₀, ∀ᵐ ε`, so `ε₀` and the exceptional null set may depend on the
selection. This is the literal reading of MAIS-A5 §3.2 ("every formal statement … is asserted for
every measurable assignment"); a uniform reading `∃ ε₀, ∀ Φ` would be stronger. -/
def O5aAt (σ : Activation) (m : ℕ) (lam τ : ℝ) : Prop :=
  SelectionsExist G σ m lam ∧
    ∀ Φ, TrainingSelection G σ m lam Φ → ForAeSmallEps (LimitLawExists G σ m τ Φ)

/-- **MAIS-O5(a), uniform reading.** For every finite group `G`, activation `σ`, width `m ≥ 1`
and `λ, τ > 0`, the limiting selection law exists (in the sense of `O5aAt`).

This is *stronger* than MAIS-A5's own acceptance criterion: §5 says that displayed parameters
are "fixed but arbitrary, and a proof for a single explicit choice is a full solution", and
(a)/(b) "are posed for each fixed tuple separately". By that criterion the per-instance target is
`O5aAt` at one explicit tuple. Note that the source criterion admits degenerate tuples: for the
trivial group `𝓡(G) = ∅`, `μ_t = δ_∅`, and `O5aAt` reduces to `SelectionsExist`. -/
def O5a : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (σ : Activation) (m : ℕ) (lam τ : ℝ),
    0 < m → 0 < lam → 0 < τ → O5aAt G σ m lam τ

/-! ## Part (b)

"Decide whether `μ_∞` is a point mass" means: given that `μ_∞` exists (part (a)), prove either
the positive answer `O5bDeterministicAt` or its negation. The exact negative answer is
`O5bNotDeterministicAt := O5aAt ∧ ¬ O5bDeterministicAt`: for some selection, `μ_∞` exists but fails
to be a point mass for a set of arbitrarily small thresholds of positive measure.
`MAIS05.O5bDeterministicAt_or_notDeterministic` records that these two answers are exhaustive
under (a), and they are trivially exclusive.

MAIS-A5 also describes a stronger negative result, a "random-selection theorem" in which `μ_∞`
charges two distinct sets. That is `O5bRandomAt`, which asks for this under *every* selection
and for a.e. small `ε`. It implies the negative answer (`MAIS05.O5bRandomAt.notDeterministic`),
but it is strictly stronger: for ReLU the answer may depend on the selection (MAIS-A5 allows this
explicitly for the neighbouring Problem O52), or on `ε`. -/

/-- **MAIS-O5(b), deterministic answer, at a fixed tuple.** For every selection and a.e. small `ε`,
`μ_∞` exists and is a point mass `δ_S` for some `S ⊆ 𝓡(G)`. (The `LimitLawExists` conjunct is
implied by `μ_t({S}) → 1` once the key-set events are measurable; it is kept so that `μ_∞` is
literally a limit law, as in `def:law`.) -/
def O5bDeterministicAt (σ : Activation) (m : ℕ) (lam τ : ℝ) : Prop :=
  SelectionsExist G σ m lam ∧
    ∀ Φ, TrainingSelection G σ m lam Φ → ForAeSmallEps fun ε ↦
      LimitLawExists G σ m τ Φ ε ∧
        ∃ S ⊆ RG G, Tendsto (fun t ↦ selectionLaw G σ m τ Φ ε t S) atTop (𝓝 1)

/-- **MAIS-O5(b), random answer, at a fixed tuple.** For every selection and a.e. small `ε`,
`μ_∞` exists and charges at least two distinct subsets of `𝓡(G)`. -/
def O5bRandomAt (σ : Activation) (m : ℕ) (lam τ : ℝ) : Prop :=
  SelectionsExist G σ m lam ∧
    ∀ Φ, TrainingSelection G σ m lam Φ → ForAeSmallEps fun ε ↦
      LimitLawExists G σ m τ Φ ε ∧
        ∃ S ⊆ RG G, ∃ S' ⊆ RG G, S ≠ S' ∧ ∃ p p' : ℝ≥0∞, 0 < p ∧ 0 < p' ∧
          Tendsto (fun t ↦ selectionLaw G σ m τ Φ ε t S) atTop (𝓝 p) ∧
          Tendsto (fun t ↦ selectionLaw G σ m τ Φ ε t S') atTop (𝓝 p')

/-- **MAIS-O5(b), negative answer, at a fixed tuple** (the exact negation of the positive answer,
given part (a)). `μ_∞` exists (`O5aAt`), but it is *not* the case that for every selection and
a.e. small `ε` it is a point mass. -/
def O5bNotDeterministicAt (σ : Activation) (m : ℕ) (lam τ : ℝ) : Prop :=
  O5aAt G σ m lam τ ∧ ¬ O5bDeterministicAt G σ m lam τ

/-! ## Part (c)

(c) lists `ε` in the "explicit parameter regime `(m, λ, τ, ε)`". Read literally, with `ε` fixed,
the problem is degenerate. For `G = S₃` and `m = 1` the centered logits factor as
`s(a,b) w̃(c)` with `s ≥ 0`. This gives `b_sgn ≤ 1/√2` (the correlation of a nonnegative vector
with a balanced `±1` vector) and `b_std ≤ 1/2`, so `K_{0.9}(θ) = ∅` for *every* `θ`. Then
`μ_∞ = δ_∅`, and "computing" it needs no dynamics: see `MAIS05.O5cAt_of_forall_keySet_eq_empty`.
The bound itself is proved in the text and checked numerically, not in Lean. We therefore read (c) under
the §5 convention ("each statement is asserted for Lebesgue-almost every sufficiently small `ε`"),
with the answer `p ε` allowed to depend on `ε`: `O5cAtSmallEps`, and `O5c` built from it. The
fixed-`ε` template `O5cAt` is kept, because it is the literal wording. -/

/-- **MAIS-O5(c) answer template, a.e.-small-`ε` reading (the faithful target).** At the explicit
regime `(G, σ, m, λ, τ)`, for every selection and a.e. sufficiently small `ε`, the limiting
selection law is `p ε`: `μ_t({S}) → p ε S` for every `S ⊆ 𝓡(G)`. A solution of (c) proves this for
a concrete, explicitly written `p`.

One `p` serves every selection. For `σ = x²` the selection is unique, so nothing changes. For
`σ = ReLU` this is stronger than the source if `μ_∞` depends on the selection. -/
def O5cAtSmallEps (σ : Activation) (m : ℕ) (lam τ : ℝ)
    (p : ℝ → Set (Set (G → ℂ)) → ℝ≥0∞) : Prop :=
  SelectionsExist G σ m lam ∧
    ∀ Φ, TrainingSelection G σ m lam Φ → ForAeSmallEps fun ε ↦
      ∀ S ⊆ RG G, Tendsto (fun t ↦ selectionLaw G σ m τ Φ ε t S) atTop (𝓝 (p ε S))

/-- **MAIS-O5(c) answer template, literal fixed-`ε` reading.** At the explicit regime
`(G, σ, m, λ, τ, ε)`, `μ_t({S}) → p S` for every `S ⊆ 𝓡(G)` under every selection.

**Degenerate:** a threshold `ε` above every attainable class weight makes `μ_∞ = δ_∅` trivially
(see the section docstring and `MAIS05.O5cAt_of_forall_keySet_eq_empty`). Use `O5cAtSmallEps`. -/
def O5cAt (σ : Activation) (m : ℕ) (lam τ ε : ℝ) (p : Set (Set (G → ℂ)) → ℝ≥0∞) : Prop :=
  SelectionsExist G σ m lam ∧
    ∀ Φ, TrainingSelection G σ m lam Φ →
      ∀ S ⊆ RG G, Tendsto (fun t ↦ selectionLaw G σ m τ Φ ε t S) atTop (𝓝 (p S))

/-- **MAIS-O5(c), existence-only form.** Some nonabelian `G`, activation, and regime `m ≥ 1`,
`λ, τ > 0` admit a limiting law `p ε` for a.e. small `ε` (`O5cAtSmallEps`).

This is weaker than "compute `μ_∞`": a Lean proof of an existential need not exhibit `p` in closed
form. It may even be provable without computing anything. (Unchecked sketch: for `σ = x²` and `λ`
large, every trajectory tends to `0` along an asymptotic direction `v(θ₀)`. `β` is 0-homogeneous,
so `μ_∞ = Law(K_ε(v(θ₀)))` at every non-atomic `ε`.) The faithful target is `O5cAtSmallEps` at
concrete, closed-form arguments; whether `p` is "explicit" must be judged by a reader. `λ > 0` is
kept from the fixed data; whether "overriding the fixed data" also permits `λ = 0` is ambiguous in
the source. -/
def O5c : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : Fintype G),
    (∃ a b : G, a * b ≠ b * a) ∧
      ∃ (σ : Activation) (m : ℕ) (lam τ : ℝ) (p : ℝ → Set (Set (G → ℂ)) → ℝ≥0∞),
        0 < m ∧ 0 < lam ∧ 0 < τ ∧ O5cAtSmallEps G σ m lam τ p

/-! ## `prop:symmetry` (a proved proposition of MAIS-A5, stated here, not proved) -/

variable {G} in
/-- The action of `α ∈ Aut(G)` on characters: `ρ ↦ ρ ∘ α⁻¹`, i.e. `χ ↦ χ ∘ α⁻¹`. -/
def autActChar (α : MulAut G) (χ : G → ℂ) : G → ℂ := fun g ↦ χ (α.symm g)

variable {G} in
/-- The induced action on subsets of `𝓡(G)` (each class is mapped elementwise). -/
def autActSet (α : MulAut G) (S : Set (Set (G → ℂ))) : Set (Set (G → ℂ)) :=
  (fun T ↦ autActChar α '' T) '' S

/-- **MAIS-A5 `prop:symmetry`** (key-set part). For `σ = x²` and `λ ≥ 0`, every `μ_t` (`t ≥ 0`)
is invariant under `Aut(G)` acting on subsets of `𝓡(G)`; inner automorphisms act trivially, so
this is `Out(G)`-invariance. MAIS-A5 proves this; it is stated here only as a `Prop`. -/
def SymmetryStatement : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (m : ℕ) (lam τ : ℝ), 0 ≤ lam → 0 < τ →
    ∀ Φ, TrainingSelection G .quad m lam Φ →
      ∀ (α : MulAut G) (t : ℝ), 0 ≤ t → ∀ (ε : ℝ) (S : Set (Set (G → ℂ))),
        selectionLaw G .quad m τ Φ ε t (autActSet α S) = selectionLaw G .quad m τ Φ ε t S

/-- **The `C_p` corollary of `prop:symmetry`** (MAIS-A5 `prop:symmetry`; also the MAIS-O5 problem
page). For `G = C_p` (realised as `Multiplicative (ZMod p)`) with `p` an odd prime, `σ = x²`,
`λ ≥ 0`, every frequency is key with the same probability:
`P([ρ_ζ] ∈ K_ε(θ(t))) = 2/(p−1) · E|K_ε(θ(t))|` for every class `[ρ_ζ] ∈ 𝓡(C_p)`.

`p` must be odd. For `p = 2`, `𝓡(C₂) = {sign}` and the formula would read `P = 2P`, which is false
whenever `P > 0`. MAIS-A5 sets up `C_p` with `p` an odd prime in §3.1. Stated only, not proved. -/
def SymmetryCpStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ (m : ℕ) (lam τ : ℝ), 0 ≤ lam → 0 < τ →
    ∀ Φ, TrainingSelection (Multiplicative (ZMod p)) .quad m lam Φ →
      ∀ (t : ℝ), 0 ≤ t → ∀ (ε : ℝ), ∀ T ∈ RG (Multiplicative (ZMod p)),
        (initLaw (Multiplicative (ZMod p)) m τ {θ₀ | T ∈ keySet .quad (Φ t θ₀) ε}).toReal =
          2 / ((p : ℝ) - 1) *
            ∫ θ₀, ((keySet .quad (Φ t θ₀) ε).ncard : ℝ) ∂(initLaw (Multiplicative (ZMod p)) m τ)

end MAIS05
