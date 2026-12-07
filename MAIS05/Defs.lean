module

public import Mathlib

/-!
# MAIS-O5: definitions (MAIS-A5, Sections 2–4 and the convention opening Section 5)

This file formalizes the *objects* that MAIS-A5 uses to state Open Problem MAIS-O5
("Representation theory of learned circuits"):

* `def:arch`      → `Activation`, `Param`, `u`, `v`, `w`, `logit`;
* `def:ensemble`  → `crossEntropy`, `loss`, `initLaw`;
* Clarke-trajectory convention of §3.2 → `clarkeDirDeriv`, `clarkeSubdiff`,
  `IsClarkeTrajectory`, `IsMeasurableSelection`, `TrainingSelection`;
* §3.1 (`\Rcl(G)`) → `IrrChar`, `NontrivIrrChar`, `conjClass`, `RG`;
* `def:keyset`    → `centeredLogit`, `psi`, `l2inner`, `l2norm`, `beta`, `classWeight`, `keySet`;
* `def:law`       → `selectionLaw`;
* the "Lebesgue-a.e. sufficiently small `ε`" convention opening §5 → `ForAeSmallEps`.

Nothing in this file asserts anything about training; the problem statements are in
`MAIS05.Problem` and the sanity lemmas are in `MAIS05.Sanity`.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ComplexConjugate ENNReal

namespace MAIS05

/-! ## Architecture (`def:arch`) -/

/-- The two activations of interest in MAIS-A5 `def:arch`: the quadratic activation
`σ(x) = x²` and the rectifier `ReLU(x) = max(x, 0)`. -/
inductive Activation
  | quad
  | relu
  deriving DecidableEq

namespace Activation

/-- The activation function `σ : ℝ → ℝ`. -/
def fn : Activation → ℝ → ℝ
  | quad, x => x ^ 2
  | relu, x => max x 0

@[simp] lemma fn_quad (x : ℝ) : quad.fn x = x ^ 2 := rfl
@[simp] lemma fn_relu (x : ℝ) : relu.fn x = max x 0 := rfl
@[simp] lemma fn_zero (σ : Activation) : σ.fn 0 = 0 := by cases σ <;> simp [fn]

end Activation

variable {G : Type} [Group G] [Fintype G]

variable (G) in
/-- The parameter space `Θ = ((ℝ^G)^3)^m` of `def:arch`, realised as the Euclidean space on the
index set `Fin m × Fin 3 × G` (neuron `i`, slot `k ∈ {u, v, w}`, group element `g`). Its norm is
the Euclidean norm used for weight decay in `def:ensemble`. -/
abbrev Param (m : ℕ) : Type := EuclideanSpace ℝ (Fin m × Fin 3 × G)

/-- Input embedding `u_i : G → ℝ` of neuron `i` (slot `0`). -/
def u {m : ℕ} (θ : Param G m) (i : Fin m) (a : G) : ℝ := θ (i, 0, a)

/-- Input embedding `v_i : G → ℝ` of neuron `i` (slot `1`). -/
def v {m : ℕ} (θ : Param G m) (i : Fin m) (b : G) : ℝ := θ (i, 1, b)

/-- Unembedding `w_i : G → ℝ` of neuron `i` (slot `2`). -/
def w {m : ℕ} (θ : Param G m) (i : Fin m) (c : G) : ℝ := θ (i, 2, c)

/-- The logits of `def:arch`:
`f_θ(a,b)(c) = ∑_{i=1}^m σ(u_i(a) + v_i(b)) w_i(c)`. -/
def logit (σ : Activation) {m : ℕ} (θ : Param G m) (a b c : G) : ℝ :=
  ∑ i, σ.fn (u θ i a + v θ i b) * w θ i c

/-! ## Training ensemble (`def:ensemble`) -/

/-- The cross-entropy part of the loss of `def:ensemble`:
`|G|⁻² ∑_{(a,b)} [log ∑_c exp f_θ(a,b)(c) − f_θ(a,b)(ab)]`. -/
def crossEntropy (σ : Activation) {m : ℕ} (θ : Param G m) : ℝ :=
  (1 / (Fintype.card G : ℝ) ^ 2) *
    ∑ a, ∑ b, (Real.log (∑ c, Real.exp (logit σ θ a b c)) - logit σ θ a b (a * b))

variable (G) in
/-- The loss `L_λ(θ) = crossEntropy(θ) + λ ‖θ‖²` of `def:ensemble` (`λ` is written `lam`). -/
def loss (σ : Activation) (m : ℕ) (lam : ℝ) (θ : Param G m) : ℝ :=
  crossEntropy σ θ + lam * ‖θ‖ ^ 2

variable (G) in
/-- The law of `θ(0)` in `def:ensemble`: independent `N(0, τ²)` coordinates, written as the image
of the standard Gaussian of `Θ` under `x ↦ τ • x`. `MAIS05.initLaw_eq_pi` proves that this is the
product of the one-dimensional laws `N(0, τ²)`, transported to `Θ`. -/
def initLaw (m : ℕ) (τ : ℝ) : Measure (Param G m) :=
  (stdGaussian (Param G m)).map (fun x ↦ τ • x)

/-! ## Clarke trajectories (the convention of MAIS-A5 §3.2)

Mathlib has no Clarke subdifferential, so we define it from first principles. -/

section Clarke

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Clarke's generalized directional derivative
`f°(x; v) = limsup_{y → x, s ↓ 0} (f(y + s v) − f(y)) / s`, valued in `EReal` so that it is
defined for every `f` (it is finite when `f` is locally Lipschitz near `x`). -/
def clarkeDirDeriv (f : E → ℝ) (x v : E) : EReal :=
  limsup (fun p : E × ℝ ↦ (((f (p.1 + p.2 • v) - f p.1) / p.2 : ℝ) : EReal))
    (𝓝 x ×ˢ 𝓝[>] (0 : ℝ))

/-- The Clarke subdifferential `∂f(x) = {ξ | ∀ v, ⟪ξ, v⟫ ≤ f°(x; v)}`. -/
def clarkeSubdiff (f : E → ℝ) (x : E) : Set E :=
  {ξ | ∀ v, ((inner ℝ ξ v : ℝ) : EReal) ≤ clarkeDirDeriv f x v}

/-- A **Clarke trajectory** of `f` (MAIS-A5 §3.2): an absolutely continuous path
`γ : [0, ∞) → E` with `γ'(t) ∈ −∂f(γ(t))` for a.e. `t ≥ 0`.

Absolute continuity is encoded in integral form: `γ(t) = γ(0) + ∫₀ᵗ g` for a function `g`
that is locally integrable on `[0, ∞)`; then `γ' = g` a.e., and conversely every locally
absolutely continuous path into a finite-dimensional space has this form. Values of `γ` at
negative times are irrelevant. This is *local* absolute continuity on `[0, ∞)` (absolute
continuity on every `[0, T]`), the standard notion for flows on an unbounded interval; MAIS-A5
says only "absolutely continuous".

For `σ = x²` the loss is `C¹`, its Clarke subdifferential is `{∇L}`, and a Clarke trajectory is
exactly the classical gradient-flow solution; for `σ = ReLU` this is the differential inclusion
of MAIS-A5. The same definition is used uniformly for both activations. -/
def IsClarkeTrajectory (f : E → ℝ) (γ : ℝ → E) : Prop :=
  ∃ g : ℝ → E, LocallyIntegrableOn g (Ici 0) ∧
    (∀ t, 0 ≤ t → γ t = γ 0 + ∫ s in (0 : ℝ)..t, g s) ∧
    ∀ᵐ t ∂(volume.restrict (Ici (0 : ℝ))), -g t ∈ clarkeSubdiff f (γ t)

/-- A **measurable selection of Clarke trajectories** (MAIS-A5 §3.2): one complete Clarke
trajectory `t ↦ Φ t θ₀` from each initial condition `θ₀`, depending measurably on `θ₀`.

Measurability is required of each time-`t` map `θ₀ ↦ Φ t θ₀`. For continuous paths this is
equivalent to measurability of `θ₀ ↦ (Φ t θ₀)_{t ≥ 0}` into path space, whether path space
carries the product (cylinder) σ-algebra or the Borel σ-algebra of the locally uniform topology
on `C([0, ∞), E)`, because the latter is generated by evaluations at rational times.
"Measurable" means Borel measurable. MAIS-A5 does not say whether measurability with respect to
the Gaussian-completed σ-algebra is intended; that reading would enlarge the class of selections
and make "for every selection" statements stronger. -/
structure IsMeasurableSelection [MeasurableSpace E] (f : E → ℝ) (Φ : ℝ → E → E) : Prop where
  init : ∀ θ₀, Φ 0 θ₀ = θ₀
  traj : ∀ θ₀, IsClarkeTrajectory f (fun t ↦ Φ t θ₀)
  meas : ∀ t, 0 ≤ t → Measurable (Φ t)

end Clarke

variable (G) in
/-- A measurable selection of Clarke trajectories for the training loss `L_λ` of the ensemble
`𝒯(G, σ, m, λ, ·)`. The initial scale `τ` enters only through the law of `θ₀`. -/
def TrainingSelection (σ : Activation) (m : ℕ) (lam : ℝ) (Φ : ℝ → Param G m → Param G m) :
    Prop :=
  IsMeasurableSelection (loss G σ m lam) Φ

/-! ## Irreducible characters and conjugation classes (MAIS-A5 §3.1) -/

variable (G) in
/-- Characters of irreducible complex representations of `G`.
(A finite-dimensional representation is irreducible iff it is a simple object of `FDRep ℂ G`.) -/
def IrrChar : Set (G → ℂ) :=
  {χ | ∃ V : FDRep ℂ G, CategoryTheory.Simple V ∧ V.character = χ}

variable (G) in
/-- Characters of *nontrivial* irreducible representations. An irreducible representation is
trivial iff its character is the constant function `1`. -/
def NontrivIrrChar : Set (G → ℂ) := {χ | χ ∈ IrrChar G ∧ χ ≠ 1}

/-- The conjugation class `[ρ] = {ρ, ρ̄}` encoded by characters: `{χ, χ̄}` (a singleton when `χ` is
real-valued). The character of the conjugate representation `ρ̄` is `g ↦ conj (χ g)`. -/
def conjClass (χ : G → ℂ) : Set (G → ℂ) := {χ, fun g ↦ conj (χ g)}

variable (G) in
/-- `𝓡(G)`: the set of conjugation classes `[ρ]` of nontrivial irreducible representations. -/
def RG : Set (Set (G → ℂ)) := {T | ∃ χ ∈ NontrivIrrChar G, T = conjClass χ}

/-! ## Spectral weights and key sets (`def:keyset`) -/

/-- Centered logits `ℓ̃_θ(a,b,c) = f_θ(a,b)(c) − |G|⁻¹ ∑_{c'} f_θ(a,b)(c')`, as a function on
`G³ = G × G × G`. -/
def centeredLogit (σ : Activation) {m : ℕ} (θ : Param G m) (x : G × G × G) : ℝ :=
  logit σ θ x.1 x.2.1 x.2.2 - (1 / (Fintype.card G : ℝ)) * ∑ c', logit σ θ x.1 x.2.1 c'

/-- `ψ_ρ(a,b,c) = χ_ρ(a b c⁻¹)`. -/
def psi (χ : G → ℂ) (x : G × G × G) : ℂ := χ (x.1 * x.2.1 * x.2.2⁻¹)

/-- The (unnormalized) complex inner product of `L²(G³)`: `⟨F, H⟩ = ∑ F(x) conj(H(x))`. -/
def l2inner (F H : G × G × G → ℂ) : ℂ := ∑ x, F x * conj (H x)

/-- The norm of `L²(G³)`: `‖F‖ = √(∑ |F(x)|²)`. -/
def l2norm (F : G × G × G → ℂ) : ℝ := √(∑ x, ‖F x‖ ^ 2)

open scoped Classical in
/-- The spectral weight (correlation) of `def:keyset`:
`β_ρ(θ) = ⟨ℓ̃_θ, ψ_ρ⟩ / (‖ℓ̃_θ‖ ‖ψ_ρ‖)`, with the explicit convention `β_ρ(θ) = 0` if `ℓ̃_θ = 0`. -/
def beta (σ : Activation) {m : ℕ} (θ : Param G m) (χ : G → ℂ) : ℂ :=
  if centeredLogit σ θ = 0 then 0
  else l2inner (fun x ↦ (centeredLogit σ θ x : ℂ)) (psi χ) /
    ((l2norm (fun x ↦ (centeredLogit σ θ x : ℂ)) * l2norm (psi χ) : ℝ) : ℂ)

/-- The weight of a conjugation class: `b_{[ρ]}(θ) = √(∑_{ρ' ∈ [ρ]} |β_{ρ'}(θ)|²)`.
The sum is over the *set* `T`, so `ρ = ρ̄` is counted once, exactly as in `def:keyset`
(see `MAIS05.classWeight_conjClass_of_ne` / `MAIS05.classWeight_conjClass_of_eq`). -/
def classWeight (σ : Activation) {m : ℕ} (θ : Param G m) (T : Set (G → ℂ)) : ℝ :=
  √(∑ᶠ χ ∈ T, ‖beta σ θ χ‖ ^ 2)

/-- The key set `K_ε(θ) = {[ρ] ∈ 𝓡(G) | b_{[ρ]}(θ) ≥ ε}` of `def:keyset`, a subset of `𝓡(G)`. -/
def keySet (σ : Activation) {m : ℕ} (θ : Param G m) (ε : ℝ) : Set (Set (G → ℂ)) :=
  {T | T ∈ RG G ∧ ε ≤ classWeight σ θ T}

/-! ## The selection law (`def:law`) -/

variable (G) in
/-- The selection law at time `t` (`def:law`), evaluated on the singleton `{S}` of the power set
of `𝓡(G)`: `μ_t({S}) = P(K_ε(θ(t)) = S)` where `θ(t) = Φ t θ₀` and `θ₀ ∼ initLaw`. Since the power
set of `𝓡(G)` is finite, `μ_t` is determined by these numbers, and weak convergence of `μ_t` is
convergence of each `μ_t({S})`. -/
def selectionLaw (σ : Activation) (m : ℕ) (τ : ℝ) (Φ : ℝ → Param G m → Param G m)
    (ε t : ℝ) (S : Set (Set (G → ℂ))) : ℝ≥0∞ :=
  initLaw G m τ {θ₀ | keySet σ (Φ t θ₀) ε = S}

/-- "For Lebesgue-almost every sufficiently small `ε`" (opening of MAIS-A5 §5): there is
`ε₀ ∈ (0, 1]` such that `P ε` holds for a.e. `ε ∈ (0, ε₀)`. (`ε₀ ≤ 1` reflects `ε ∈ (0, 1)` in
`def:keyset`; it is harmless because shrinking `ε₀` preserves the statement.) -/
def ForAeSmallEps (P : ℝ → Prop) : Prop :=
  ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧ ∀ᵐ ε ∂(volume.restrict (Ioo 0 ε₀)), P ε

variable (G) in
/-- The limiting selection law `μ_∞ = lim_{t → ∞} μ_t` exists (at a fixed `ε`, for a fixed
selection `Φ`): each `μ_t({S})`, `S ⊆ 𝓡(G)`, converges as `t → ∞`. -/
def LimitLawExists (σ : Activation) (m : ℕ) (τ : ℝ) (Φ : ℝ → Param G m → Param G m)
    (ε : ℝ) : Prop :=
  ∀ S ⊆ RG G, ∃ p : ℝ≥0∞, Tendsto (fun t ↦ selectionLaw G σ m τ Φ ε t S) atTop (𝓝 p)

/-- The network's **prediction** (`def:arch`): `c` is an answer of the network on input `(a, b)` if
its logit is maximal, `f_θ(a,b)(c') ≤ f_θ(a,b)(c)` for all `c'`. Ties are allowed (no tie-break is
chosen). Key sets and the selection law are computed from the logits themselves, not from this
predicate; it is recorded for completeness of the architecture. -/
def IsPrediction (σ : Activation) {m : ℕ} (θ : Param G m) (a b c : G) : Prop :=
  ∀ c', logit σ θ a b c' ≤ logit σ θ a b c

end MAIS05
