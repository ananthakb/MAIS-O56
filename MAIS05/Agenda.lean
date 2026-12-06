module

public import MAIS05.Observables
public import MAIS05.Readings

/-!
# MAIS-A5 §§4–5: the remaining open problems, conjectures and questions

Each item is stated as a `def … : Prop`; **nothing is claimed**. Line numbers refer to
`agendas/A5/MAIS-A5.tex` (MAIS commit `8f6a4a6`). The conventions of MAIS-O5 carry over:

* statements are asserted for Lebesgue-a.e. sufficiently small thresholds `ε` (and `δ`) where the
  source leaves them free (§4, line 231), via `ForAeSmallEps`;
* "for every measurable selection of Clarke trajectories" (§2.2), with an explicit conjunct that
  selections exist so that no statement is vacuous;
* "prove or refute" and "decide whether" become the positive proposition (its negation is the
  other answer); "compute / determine" becomes an answer template with the answer as a parameter.

| MAIS-A5 | Lines | Lean |
|---|---|---|
| O52 `prob:sparse` | 252–258 | `O52SparseAt`, `O52DenseAt`, `O52GrowthAt` |
| O53 `conj:lln` | 264–271 | `O53ConstantsValid`, `O53At`, `O53` |
| O54 `q:dsquared` | 273–275 | `isotypicDim`, `O54Yes` |
| O55 `prob:s3` | 281–287 | `O55aAt`, `O55a`, `O55bExistsAt`, `O55bLawAt`, `O55bStdAlwaysAt`, `O55bSgnNotAlwaysAt` |
| O56 `conj:s3` | 289–291 | `O56At`, `O56` |
| O57 `prob:nonident` | 297–302 | `O57` |
| O58 `q:exchangeable` | 306–308 | `permImage`, `O58YesAt`, `O58Yes` |
| O59 `start:c5` | 314–316 | `O59AttractsOpenSet`, `O59Alignment`, `O59SameFreqProb` |
| O60 `start:relu` | 320–322 | `ActiveOne`, `O60At`, `O60` (resolved negatively in the source) |
| O92 `start:outcome` | 337–345 | `Dies`, `Aligns`, `Memorizes`, `O92AlignPositiveAt`, `O92LawAt`, `O92BoundsAt`, `O92SoftplusAt`, `O92Softplus` |
| `prop:symmetry`, multiplicity part | 213–215 | `SymmetryMultiplicityStatement` |

O61 (`start:measure`, an experimental protocol) is in `MAIS05.Pilot` (not included in this branch).
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ComplexConjugate ENNReal

namespace MAIS05

/-! ## Groups used by the problems -/

/-- The cyclic group `C_p`, as `Multiplicative (ZMod p)`. -/
abbrev Cyc (p : ℕ) : Type := Multiplicative (ZMod p)

/-- The symmetric group `S₃`. -/
abbrev S3 : Type := Equiv.Perm (Fin 3)

/-- The symmetric group `S₅`. -/
abbrev S5 : Type := Equiv.Perm (Fin 5)

instance fact_prime_five : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- The filter "`p → ∞` through odd primes". -/
def oddPrimes : Filter ℕ := atTop ⊓ 𝓟 {p | p.Prime ∧ p ≠ 2}

/-- A function of a prime `p` (needing `[Fact p.Prime]`) extended by `d` to non-primes; only its
values at primes matter for limits along `oddPrimes`. -/
def primeFun {α : Type*} (d : α) (f : (p : ℕ) → [Fact p.Prime] → α) : ℕ → α :=
  fun p ↦ if h : p.Prime then @f p ⟨h⟩ else d

/-- A group is nonabelian. -/
def Nonabelian (G : Type) [Group G] : Prop := ∃ a b : G, a * b ≠ b * a

variable {G : Type} [Group G] [Fintype G]

/-! ## O52: sparse or dense -/

/-- `E N_δ(θ(t))`, as a lower Lebesgue integral (equal to the integral when `N_δ ∘ Φ t` is
measurable, as it is for measurable selections). -/
def expectedSpectralCount (σ : Activation) (m : ℕ) (τ : ℝ) (Φ : ℝ → Param G m → Param G m)
    (δ t : ℝ) : ℝ≥0∞ :=
  ∫⁻ θ₀, (spectralCount σ (Φ t θ₀) δ : ℝ≥0∞) ∂(initLaw G m τ)

/-- O52's width `m = ⌈C₀ p⌉`. -/
def o52Width (C₀ : ℝ) (p : ℕ) : ℕ := ⌈C₀ * p⌉₊

/-- O52's initialization scale `τ = τ₀ p^{-1/2}`. -/
def o52Scale (τ₀ : ℝ) (p : ℕ) : ℝ := τ₀ / Real.sqrt p

/-- `limsup_{t→∞} E N_δ(θ(t))` for a selection `Φ` of the ensemble `𝒯(C_p, ReLU, ⌈C₀p⌉, lam₀, τ₀p^{-1/2})`. -/
def o52Rate (C₀ τ₀ δ : ℝ) (p : ℕ) [Fact p.Prime]
    (Φ : ℝ → Param (Cyc p) (o52Width C₀ p) → Param (Cyc p) (o52Width C₀ p)) : ℝ≥0∞ :=
  limsup (fun t ↦ expectedSpectralCount .relu (o52Width C₀ p) (o52Scale τ₀ p) Φ δ t) atTop

/-- The largest rate over all measurable selections at `p`. -/
def o52Worst (C₀ lam₀ τ₀ δ : ℝ) (p : ℕ) [Fact p.Prime] : ℝ≥0∞ :=
  ⨆ (Φ) (_ : TrainingSelection (Cyc p) .relu (o52Width C₀ p) lam₀ Φ), o52Rate C₀ τ₀ δ p Φ

/-- The smallest rate over all measurable selections at `p`. -/
def o52Best (C₀ lam₀ τ₀ δ : ℝ) (p : ℕ) [Fact p.Prime] : ℝ≥0∞ :=
  ⨅ (Φ) (_ : TrainingSelection (Cyc p) .relu (o52Width C₀ p) lam₀ Φ), o52Rate C₀ τ₀ δ p Φ

/-- Selections exist for every odd prime of O52. -/
def O52SelectionsExist (C₀ lam₀ : ℝ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → SelectionsExist (Cyc p) .relu (o52Width C₀ p) lam₀

/-- O52's parameter hypotheses `C₀, λ₀, τ₀ > 0`, together with existence of selections. Without the
guards the answer templates are degenerate (width `⌈0 · p⌉ = 0` makes every key set empty). -/
def O52Admissible (C₀ lam₀ τ₀ : ℝ) : Prop :=
  0 < C₀ ∧ 0 < lam₀ ∧ 0 < τ₀ ∧ O52SelectionsExist C₀ lam₀

/-- **O52, sparse answer** (at fixed `C₀, lam₀, τ₀ > 0`). For a.e. small `δ`,
`limsup_p limsup_t E N_δ(θ(t)) / p = 0` for every choice of selections. Because the selection at
each `p` may be chosen independently, "for every family of selections" is equivalent to the
statement for the worst selection at each `p`, which is what is written. -/
def O52SparseAt (C₀ lam₀ τ₀ : ℝ) : Prop :=
  O52Admissible C₀ lam₀ τ₀ ∧ ForAeSmallEps fun δ ↦
    limsup (primeFun 0 fun p _ ↦ o52Worst C₀ lam₀ τ₀ δ p / p) oddPrimes = 0

/-- **O52, dense answer.** For a.e. small `δ`, the limsup is positive for every choice of
selections (equivalently, for the best selection at each `p`). -/
def O52DenseAt (C₀ lam₀ τ₀ : ℝ) : Prop :=
  O52Admissible C₀ lam₀ τ₀ ∧ ForAeSmallEps fun δ ↦
    0 < limsup (primeFun 0 fun p _ ↦ o52Best C₀ lam₀ τ₀ δ p / p) oddPrimes

/-- **O52, growth rate template** (sparse case). For a.e. small `δ`, `limsup_t E N_δ(θ(t)) = Θ(g(p))`
along odd primes for every choice of selections: the worst selection is `O(g)` and the best is
`Ω(g)`. -/
def O52GrowthAt (C₀ lam₀ τ₀ : ℝ) (g : ℕ → ℝ) : Prop :=
  O52Admissible C₀ lam₀ τ₀ ∧ ForAeSmallEps fun δ ↦
    (fun p ↦ (primeFun 0 (fun p _ ↦ o52Worst C₀ lam₀ τ₀ δ p) p).toReal) =O[oddPrimes] g ∧
      g =O[oddPrimes] fun p ↦ (primeFun 0 (fun p _ ↦ o52Best C₀ lam₀ τ₀ δ p) p).toReal

/-! ## O53 and O54: multiplicities in the quadratic, no-decay regime -/

/-- `lim_{t→∞} ν_{[ρ], δ}(θ(t))` (Lean's `limUnder`; meaningful when the limit exists). -/
def limitMultiplicity {m : ℕ} (Φ : ℝ → Param G m → Param G m) (θ₀ : Param G m)
    (T : Set (G → ℂ)) (δ : ℝ) : ℝ :=
  limUnder atTop fun t ↦ multiplicity (Φ t θ₀) T δ

variable (G) in
/-- Constants `q_{[ρ]} > 0` on `𝓡(G)` summing to `1` (O53). -/
def O53ConstantsValid (q : Set (G → ℂ) → ℝ) : Prop :=
  (∀ T ∈ RG G, 0 < q T) ∧ ∑ᶠ T ∈ RG G, q T = 1

variable (G) in
/-- **O53 at a fixed `G`, constants `q` and scale `τ`.** In `𝒯(G, x², m, 0, τ)`:
* for each `m` and each `δ ∈ (0, ½)`, almost surely the inner limit `lim_t ν_{[ρ],δ}(θ_m(t))` exists
  for every class ("part of the conjecture"; the null set may depend on `δ`);
* for every `δ ∈ (0, ½)` and every class, `lim_t ν_{[ρ],δ}(θ_m(t)) → q_{[ρ]}` in probability as
  `m → ∞`.
The selections `Φ m` may be chosen independently for each width. -/
def O53At (q : Set (G → ℂ) → ℝ) (τ : ℝ) : Prop :=
  0 < τ ∧ (∀ m, SelectionsExist G .quad m 0) ∧
    ∀ Φ : (m : ℕ) → ℝ → Param G m → Param G m, (∀ m, TrainingSelection G .quad m 0 (Φ m)) →
      (∀ m, ∀ δ ∈ Ioo (0 : ℝ) (1 / 2), ∀ᵐ θ₀ ∂(initLaw G m τ), ∀ T ∈ RG G,
        ∃ L, Tendsto (fun t ↦ multiplicity (Φ m t θ₀) T δ) atTop (𝓝 L)) ∧
      ∀ δ ∈ Ioo (0 : ℝ) (1 / 2), ∀ T ∈ RG G, ∀ η > 0,
        Tendsto (fun m ↦ initLaw G m τ {θ₀ | η < |limitMultiplicity (Φ m) θ₀ T δ - q T|})
          atTop (𝓝 0)

/-- **O53 (conjecture).** For every nonabelian `G` there are constants `q` (positive, summing to
`1`), *not depending on `τ`*, satisfying `O53At` for every `τ > 0`. -/
def O53 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G], Nonabelian G →
    ∃ q, O53ConstantsValid G q ∧ ∀ τ > 0, O53At G q τ

/-- `dim Π_{[ρ]} = ∑_{ρ' ∈ [ρ]} d_{ρ'}²`, with `d = χ(1)`. -/
def isotypicDim (T : Set (G → ℂ)) : ℝ := ∑ᶠ χ ∈ T, ‖χ 1‖ ^ 2

/-- **O54 (question), "yes" answer.** In the setting of O53, `q_{[ρ]}` is proportional to
`dim Π_{[ρ]}`; with `∑ q = 1` this pins `q`. The "no" answer is `O53 ∧ ¬ O54Yes`. -/
def O54Yes : Prop :=
  ∀ (G : Type) [Group G] [Fintype G], Nonabelian G → ∀ q, O53ConstantsValid G q →
    (∀ τ > 0, O53At G q τ) →
      ∀ T ∈ RG G, q T = isotypicDim T / ∑ᶠ T' ∈ RG G, isotypicDim T'

/-! ## O55 and O56: `S₃` -/

/-- A class of degree `n`: it contains a character with `χ(1) = n`. In `𝓡(S₃)`, the degree-1
class is `sgn` and the degree-2 class is `std`; this names them intrinsically. -/
def IsDegClass (n : ℕ) (T : Set (G → ℂ)) : Prop := ∃ χ ∈ T, χ 1 = n

/-- Neuron `i` is inactive: `u_i(a) + v_i(b) < 0` for all `(a, b)` (O55(a)). -/
def Inactive {m : ℕ} (θ : Param G m) (i : Fin m) : Prop := ∀ a b, u θ i a + v θ i b < 0

/-- **O55(a) at `(m, λ, τ)`** (ReLU): under every selection, almost surely every neuron ends
silent (eventually inactive) or pure: some class `[ρ]` such that for every `δ ∈ (0, ½)` the neuron
is `(δ, [ρ])`-pure for all large `t`. -/
def O55aAt (m : ℕ) (lam τ : ℝ) : Prop :=
  100 ≤ m ∧ 0 < lam ∧ 0 < τ ∧ SelectionsExist S3 .relu m lam ∧
    ∀ Φ, TrainingSelection S3 .relu m lam Φ → ∀ᵐ θ₀ ∂(initLaw S3 m τ), ∀ i,
      (∀ᶠ t in atTop, Inactive (Φ t θ₀) i) ∨
        ∃ T ∈ RG S3, ∀ δ ∈ Ioo (0 : ℝ) (1 / 2), ∀ᶠ t in atTop, IsPure (Φ t θ₀) i δ T

/-- **O55(a)** for all `m ≥ 100`, `λ, τ > 0`. (By MAIS-A5 §4, one explicit choice already
counts as a solution; that is `O55aAt`.) -/
def O55a : Prop := ∀ m ≥ 100, ∀ lam > 0, ∀ τ > 0, O55aAt m lam τ

/-! Every O55 predicate carries the guard `m ≥ 100, λ, τ > 0`, so a "refute" answer is
`guard ∧ ¬ …` and no predicate holds degenerately at width `0`. -/

/-- **O55(b), existence of `μ_∞`** at `(σ, m, λ, τ)`: MAIS-O5(a) for `G = S₃`. -/
def O55bExistsAt (σ : Activation) (m : ℕ) (lam τ : ℝ) : Prop :=
  100 ≤ m ∧ 0 < lam ∧ 0 < τ ∧ O5aAt S3 σ m lam τ

/-- **O55(b), "determine it"**: the limiting law is the explicit `p` on subsets of `𝓡(S₃)`. -/
def O55bLawAt (σ : Activation) (m : ℕ) (lam τ : ℝ)
    (p : ℝ → Set (Set (S3 → ℂ)) → ℝ≥0∞) : Prop :=
  100 ≤ m ∧ 0 < lam ∧ 0 < τ ∧ O5cAtSmallEps S3 σ m lam τ p

/-- `μ_t({S : the degree-n class ∈ S}) = P(the degree-n class is key)`. -/
def degClassKeyProb (σ : Activation) (m : ℕ) (τ : ℝ) (Φ : ℝ → Param S3 m → Param S3 m)
    (ε t : ℝ) (n : ℕ) : ℝ≥0∞ :=
  initLaw S3 m τ {θ₀ | ∃ T ∈ keySet σ (Φ t θ₀) ε, IsDegClass n T}

/-- **O55(b), first decision, "yes" answer**: `μ_∞({S : std ∈ S}) = 1`. -/
def O55bStdAlwaysAt (σ : Activation) (m : ℕ) (lam τ : ℝ) : Prop :=
  100 ≤ m ∧ 0 < lam ∧ 0 < τ ∧ SelectionsExist S3 σ m lam ∧ ∀ Φ, TrainingSelection S3 σ m lam Φ → ForAeSmallEps fun ε ↦
    Tendsto (fun t ↦ degClassKeyProb σ m τ Φ ε t 2) atTop (𝓝 1)

/-- **O55(b), second decision, "yes" answer**: `μ_∞({S : sgn ∈ S}) < 1`. -/
def O55bSgnNotAlwaysAt (σ : Activation) (m : ℕ) (lam τ : ℝ) : Prop :=
  100 ≤ m ∧ 0 < lam ∧ 0 < τ ∧ SelectionsExist S3 σ m lam ∧ ∀ Φ, TrainingSelection S3 σ m lam Φ → ForAeSmallEps fun ε ↦
    ∃ q < 1, Tendsto (fun t ↦ degClassKeyProb σ m τ Φ ε t 1) atTop (𝓝 q)

/-- **O56 at `(m, τ)` (conjecture).** In `𝒯(S₃, x², m, λ, τ)`, at a.e. small (nonexceptional) `ε`:
in the double limit `t → ∞` then `λ → 0⁺`, the selection law converges to the point mass at
`{sgn, std} = 𝓡(S₃)`. For a point-mass target this is `lim_{λ→0⁺} liminf_{t→∞} μ_t^λ({𝓡(S₃)}) = 1`,
which is how it is written: it needs neither the inner limits `lim_t μ_t^λ` to exist for every small
`λ` nor a threshold that is non-exceptional for all of them at once (the source leaves both
implicit). -/
def O56At (m : ℕ) (τ : ℝ) : Prop :=
  100 ≤ m ∧ 0 < τ ∧ (∀ lam > 0, SelectionsExist S3 .quad m lam) ∧
    ∀ Φ : ℝ → ℝ → Param S3 m → Param S3 m, (∀ lam > 0, TrainingSelection S3 .quad m lam (Φ lam)) →
      ForAeSmallEps fun ε ↦
        Tendsto (fun lam ↦ liminf (fun t ↦ selectionLaw S3 .quad m τ (Φ lam) ε t (RG S3)) atTop)
          (𝓝[>] 0) (𝓝 1)

/-- **O56** for all `m ≥ 100` and `τ > 0`. -/
def O56 : Prop := ∀ m ≥ 100, ∀ τ > 0, O56At m τ

/-! ## O57: non-identifiability at width 128 -/

/-- **O57 ("prove" answer).** For some `λ, τ > 0`, in `𝒯(S₅, ReLU, 128, λ, τ)`, under every selection
and for a.e. small `ε`, two distinct key sets `S ≠ S'` have `liminf_t μ_t({S}) > 0` and
`liminf_t μ_t({S'}) > 0`. The "refute" answer is `¬ O57`. -/
def O57 : Prop :=
  ∃ lam τ : ℝ, 0 < lam ∧ 0 < τ ∧ SelectionsExist S5 .relu 128 lam ∧
    ∀ Φ, TrainingSelection S5 .relu 128 lam Φ → ForAeSmallEps fun ε ↦
      ∃ S ⊆ RG S5, ∃ S' ⊆ RG S5, S ≠ S' ∧
        0 < liminf (fun t ↦ selectionLaw S5 .relu 128 τ Φ ε t S) atTop ∧
        0 < liminf (fun t ↦ selectionLaw S5 .relu 128 τ Φ ε t S') atTop

/-! ## O58: exchangeability beyond symmetry -/

/-- The image of a set of classes under a permutation `π` of `𝓡(G)`. -/
def permImage (π : Equiv.Perm (RG G)) (S : Set (Set (G → ℂ))) : Set (Set (G → ℂ)) :=
  {T | ∃ x : RG G, (x : Set (G → ℂ)) ∈ S ∧ ((π x : RG G) : Set (G → ℂ)) = T}

/-- **O58 at `(p, σ, m, λ, τ)`, "yes" answer.** Under every selection and for a.e. small `ε`, every
limit point `ν` of the selection laws `(μ_t)_{t ≥ 0}` (as functions on subsets of `𝓡(C_p)`, with
the product topology) is invariant under *all* permutations of the frequency classes. -/
def O58YesAt (p : ℕ) [Fact p.Prime] (σ : Activation) (m : ℕ) (lam τ : ℝ) : Prop :=
  7 ≤ p ∧ 0 < m ∧ 0 < lam ∧ 0 < τ ∧ SelectionsExist (Cyc p) σ m lam ∧ ∀ Φ, TrainingSelection (Cyc p) σ m lam Φ →
    ForAeSmallEps fun ε ↦ ∀ ν : Set (Set (Cyc p → ℂ)) → ℝ≥0∞,
      MapClusterPt ν atTop (fun t S ↦ selectionLaw (Cyc p) σ m τ Φ ε t S) →
        ∀ (π : Equiv.Perm (RG (Cyc p))), ∀ S ⊆ RG (Cyc p), ν (permImage π S) = ν S

/-- **O58, "yes" answer**, for all primes `p ≥ 7` and all tuples as in MAIS-O5. -/
def O58Yes : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 7 ≤ p → ∀ (σ : Activation) (m : ℕ) (lam τ : ℝ),
    0 < m → 0 < lam → 0 < τ → O58YesAt p σ m lam τ

/-! ## O59: the smallest case with competition (`C₅`, `x²`, `m = 2`, `λ = 0`, `τ = 1`) -/

/-- **O59, first part (the decision at its end).** The ordered frequency assignment `(T₀, T₁)`
attracts an open set: under every selection there is a nonempty open set of initializations from
which neuron `0` aligns with `T₀` and neuron `1` with `T₁`. (The preceding steps, writing the gradient
field in a Fourier basis and classifying single-frequency stationary directions and their transverse
stability, are calculations rather than propositions, and are not formalized.) -/
def O59AttractsOpenSet (T₀ T₁ : Set (Cyc 5 → ℂ)) : Prop :=
  T₀ ∈ RG (Cyc 5) ∧ T₁ ∈ RG (Cyc 5) ∧ SelectionsExist (Cyc 5) .quad 2 0 ∧ ∀ Φ, TrainingSelection (Cyc 5) .quad 2 0 Φ →
    ∃ U : Set (Param (Cyc 5) 2), IsOpen U ∧ U.Nonempty ∧
      ∀ θ₀ ∈ U, AlignsTo Φ θ₀ 0 T₀ ∧ AlignsTo Φ θ₀ 1 T₁

/-- **O59, second part ("prove" answer).** Almost surely each neuron aligns: `θ(t)/‖θ(t)‖`
converges and neuron `i` of the limit is `(δ, [ρ_{ζᵢ}])`-pure for every `δ > 0`. -/
def O59Alignment : Prop :=
  SelectionsExist (Cyc 5) .quad 2 0 ∧ ∀ Φ, TrainingSelection (Cyc 5) .quad 2 0 Φ →
    ∀ᵐ θ₀ ∂(initLaw (Cyc 5) 2 1), ∀ i, ∃ T ∈ RG (Cyc 5), AlignsTo Φ θ₀ i T

/-- **O59, third part (answer template).** The probability that both neurons align with the same
frequency is `q`. -/
def O59SameFreqProb (q : ℝ≥0∞) : Prop :=
  SelectionsExist (Cyc 5) .quad 2 0 ∧ ∀ Φ, TrainingSelection (Cyc 5) .quad 2 0 Φ →
    initLaw (Cyc 5) 2 1 {θ₀ | ∃ T ∈ RG (Cyc 5), AlignsTo Φ θ₀ 0 T ∧ AlignsTo Φ θ₀ 1 T} = q

/-! ## O60 and O92: one rectifier neuron (`C_p`, ReLU, `m = 1`, `λ = 0`) -/

/-- The single neuron is active at `θ`: `u₁(a) + v₁(b) > 0` for some `(a, b)`. -/
def ActiveOne (θ : Param G 1) : Prop := ∃ a b, 0 < u θ 0 a + v θ 0 b

/-- **O60 at `p` ("prove" answer).** Under every selection, almost surely on the active event the
normalized weights converge to a limit that is `(δ, [ρ_ζ])`-pure for every `δ > 0`, for some `ζ`.
MAIS-A5 records this as **resolved in the negative** for every prime `p ≥ 5` (lines 324–325), i.e.
`¬ O60At p`; that resolution is not formalized here. -/
def O60At (p : ℕ) [Fact p.Prime] : Prop :=
  p ≠ 2 ∧ SelectionsExist (Cyc p) .relu 1 0 ∧ ∀ Φ, TrainingSelection (Cyc p) .relu 1 0 Φ →
    ∀ᵐ θ₀ ∂(initLaw (Cyc p) 1 1), ActiveOne θ₀ → ∃ T ∈ RG (Cyc p), AlignsTo Φ θ₀ 0 T

/-- **O60** for every odd prime `p`. -/
def O60 : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → O60At p

/-- **The source's resolution of O60** (MAIS-A5 lines 324–325, Memana, August 2026): for every prime
`p ≥ 5` the statement fails. Stated, **not proved** here; the source's argument (open sets of
initializations that die or memorize, under every selection) is outside this formalization. -/
def O60Resolution : Prop := ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ¬ O60At p

/-- The trajectory **dies**: it reaches a completely inactive state (`u₁(a) + v₁(b) ≤ 0` for all
`(a, b)`, so the neuron outputs nothing) in finite time and is constant thereafter. -/
def Dies (Φ : ℝ → Param G 1 → Param G 1) (θ₀ : Param G 1) : Prop :=
  ∃ t₀ ≥ 0, (∀ a b, u (Φ t₀ θ₀) 0 a + v (Φ t₀ θ₀) 0 b ≤ 0) ∧ ∀ t ≥ t₀, Φ t θ₀ = Φ t₀ θ₀

/-- The trajectory **aligns**: the normalized limit exists and is `(δ, [ρ_ζ])`-pure for every
`δ > 0` and some frequency `ζ`. -/
def Aligns (Φ : ℝ → Param G 1 → Param G 1) (θ₀ : Param G 1) : Prop :=
  ∃ T ∈ RG G, AlignsTo Φ θ₀ 0 T

/-- The trajectory **memorizes**: it does not die, and the normalized limit exists but is not pure for
any class. MAIS-A5's literal definition ("the normalized limit exists but is not pure") also covers
dying trajectories, since a frozen state has a normalized limit. Its resolution of O60 and the
question's request for the probabilities of the three outcomes treat death and memorization as
distinct, so death is excluded here. -/
def Memorizes (Φ : ℝ → Param G 1 → Param G 1) (θ₀ : Param G 1) : Prop :=
  ¬ Dies Φ θ₀ ∧ ∃ L, Tendsto (fun t ↦ normalize (Φ t θ₀)) atTop (𝓝 L) ∧
    ¬ ∃ T ∈ RG G, ∀ δ > 0, IsPure L 0 δ T

/-- **O92(1), "yes" answer** (at scale `τ`; the setting of O60 is `τ = 1`): under every selection,
alignment has positive probability on the active event. -/
def O92AlignPositiveAt (p : ℕ) [Fact p.Prime] (τ : ℝ) : Prop :=
  p ≠ 2 ∧ 0 < τ ∧ SelectionsExist (Cyc p) .relu 1 0 ∧ ∀ Φ, TrainingSelection (Cyc p) .relu 1 0 Φ →
    0 < initLaw (Cyc p) 1 τ {θ₀ | ActiveOne θ₀ ∧ Aligns Φ θ₀}

/-- The three outcomes of O92. -/
inductive O92Outcome
  | dies
  | memorizes
  | aligns

/-- The event of an outcome. -/
def O92Outcome.event (k : O92Outcome) (Φ : ℝ → Param G 1 → Param G 1) : Set (Param G 1) :=
  match k with
  | .dies => {θ₀ | Dies Φ θ₀}
  | .memorizes => {θ₀ | Memorizes Φ θ₀}
  | .aligns => {θ₀ | Aligns Φ θ₀}

/-- `P(outcome | active)` under a selection. -/
def o92CondProb (p : ℕ) [Fact p.Prime] (τ : ℝ) (k : O92Outcome)
    (Φ : ℝ → Param (Cyc p) 1 → Param (Cyc p) 1) : ℝ≥0∞ :=
  cond (initLaw (Cyc p) 1 τ) {θ₀ | ActiveOne θ₀} (k.event Φ)

/-- **O92(2)/(3), answer template.** At `(p, τ)`, under every selection the conditional
probabilities of death, memorization and alignment given activity are `pd, pm, pa`. Part (3) asks
for these as functions of `τ`. -/
def O92LawAt (p : ℕ) [Fact p.Prime] (τ : ℝ) (pd pm pa : ℝ≥0∞) : Prop :=
  p ≠ 2 ∧ 0 < τ ∧ SelectionsExist (Cyc p) .relu 1 0 ∧ ∀ Φ, TrainingSelection (Cyc p) .relu 1 0 Φ →
    o92CondProb p τ .dies Φ = pd ∧ o92CondProb p τ .memorizes Φ = pm ∧
      o92CondProb p τ .aligns Φ = pa

/-- **O92(2), bound template as `p → ∞`.** For all large odd primes `p` and every selection,
`lo p ≤ P(outcome | active) ≤ hi p` (at scale `τ`). -/
def O92BoundsAt (τ : ℝ) (k : O92Outcome) (lo hi : ℕ → ℝ) : Prop :=
  0 < τ ∧ ∀ᶠ p in oddPrimes, primeFun False (fun p _ ↦
    SelectionsExist (Cyc p) .relu 1 0 ∧ ∀ Φ, TrainingSelection (Cyc p) .relu 1 0 Φ →
      lo p ≤ (o92CondProb p τ k Φ).toReal ∧ (o92CondProb p τ k Φ).toReal ≤ hi p) p

/-! ### O92(4): softplus, an everywhere-positive activation

The activations of `MAIS05.Activation` are `x²` and ReLU only, so O92(4) needs the architecture for
a general activation `f`. `lossGen G σ.fn = loss G σ` holds by definition (`lossGen_fn`). -/

/-- The logits of `def:arch` for an arbitrary activation `f : ℝ → ℝ`. -/
def logitGen (f : ℝ → ℝ) {m : ℕ} (θ : Param G m) (a b c : G) : ℝ :=
  ∑ i, f (u θ i a + v θ i b) * w θ i c

variable (G) in
/-- The loss of `def:ensemble` for an arbitrary activation. -/
def lossGen (f : ℝ → ℝ) (m : ℕ) (lam : ℝ) (θ : Param G m) : ℝ :=
  (1 / (Fintype.card G : ℝ) ^ 2) *
      ∑ a, ∑ b, (Real.log (∑ c, Real.exp (logitGen f θ a b c)) - logitGen f θ a b (a * b)) +
    lam * ‖θ‖ ^ 2

lemma lossGen_fn (σ : Activation) (m : ℕ) (lam : ℝ) : lossGen G σ.fn m lam = loss G σ m lam :=
  rfl

/-- The softplus `σ_β(x) = β⁻¹ log(1 + e^{βx})`. -/
def softplus (β x : ℝ) : ℝ := β⁻¹ * Real.log (1 + Real.exp (β * x))

/-- **O92(4) at `(p, β)`, "yes" answer.** For softplus `σ_β`, `C_p`, `m = 1`, `λ = 0`, `τ = 1`:
under every selection (the loss is smooth, so the flow is unique), almost surely the normalized
weights converge to a limit pure for a single frequency. -/
def O92SoftplusAt (p : ℕ) [Fact p.Prime] (β : ℝ) : Prop :=
  p ≠ 2 ∧ 0 < β ∧ (∃ Φ, IsMeasurableSelection (lossGen (Cyc p) (softplus β) 1 0) Φ) ∧
    ∀ Φ, IsMeasurableSelection (lossGen (Cyc p) (softplus β) 1 0) Φ →
      ∀ᵐ θ₀ ∂(initLaw (Cyc p) 1 1), Aligns Φ θ₀

/-- **O92(4)** for every odd prime and every `β > 0`. -/
def O92Softplus : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ β > 0, O92SoftplusAt p β

/-! ## `prop:symmetry`: the multiplicity profile -/

/-- The multiplicity profile `([ρ] ↦ ν_{[ρ], δ}(θ))`. -/
def multProfile {m : ℕ} (θ : Param G m) (δ : ℝ) : Set (G → ℂ) → ℝ := fun T ↦ multiplicity θ T δ

/-- **`prop:symmetry`, multiplicity part** (proved in MAIS-A5, stated here). For `σ = x²`, `λ ≥ 0`,
the law of the multiplicity profile at every time `t ≥ 0` is invariant under `Aut(G)` relabeling
the classes. (The law of the spectral count `N_δ`, a number, is trivially invariant: `Out(G)` acts on
it trivially. The key-set part is `SymmetryStatement`.) -/
def SymmetryMultiplicityStatement : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (m : ℕ) (lam τ : ℝ), 0 ≤ lam → 0 < τ →
    ∀ Φ, TrainingSelection G .quad m lam Φ →
      ∀ (α : MulAut G) (t : ℝ), 0 ≤ t → ∀ (δ : ℝ) (A : Set (Set (G → ℂ) → ℝ)),
        initLaw G m τ {θ₀ | (fun T ↦ multProfile (Φ t θ₀) δ (autActChar α '' T)) ∈ A} =
          initLaw G m τ {θ₀ | multProfile (Φ t θ₀) δ ∈ A}

/-! ## Regression checks (from the independent audit)

The audit proved `O52SparseAt 0 1 1` and `O55bSgnNotAlwaysAt .quad 0 1 1` before the parameter
guards were added: width `0` made every key set empty. These lemmas show that such degenerate
instances are now *false*, and that the O92 outcomes "dies" and "memorizes" no longer overlap. -/

lemma not_O52SparseAt_of_nonpos {C₀ lam₀ τ₀ : ℝ} (h : C₀ ≤ 0) : ¬ O52SparseAt C₀ lam₀ τ₀ :=
  fun hs ↦ absurd hs.1.1 (not_lt.mpr h)

lemma not_O52DenseAt_of_nonpos {C₀ lam₀ τ₀ : ℝ} (h : C₀ ≤ 0) : ¬ O52DenseAt C₀ lam₀ τ₀ :=
  fun hs ↦ absurd hs.1.1 (not_lt.mpr h)

lemma not_O55bSgnNotAlwaysAt_of_lt {σ : Activation} {m : ℕ} {lam τ : ℝ} (h : m < 100) :
    ¬ O55bSgnNotAlwaysAt σ m lam τ :=
  fun hs ↦ absurd hs.1 (not_le.mpr h)

lemma not_O55bStdAlwaysAt_of_lt {σ : Activation} {m : ℕ} {lam τ : ℝ} (h : m < 100) :
    ¬ O55bStdAlwaysAt σ m lam τ :=
  fun hs ↦ absurd hs.1 (not_le.mpr h)

lemma not_O58YesAt_zero_width (p : ℕ) [Fact p.Prime] (σ : Activation) (lam τ : ℝ) :
    ¬ O58YesAt p σ 0 lam τ :=
  fun hs ↦ lt_irrefl _ hs.2.1

lemma not_dies_and_memorizes (Φ : ℝ → Param G 1 → Param G 1) (θ₀ : Param G 1) :
    ¬ (Dies Φ θ₀ ∧ Memorizes Φ θ₀) :=
  fun h ↦ h.2.1 h.1

end MAIS05
