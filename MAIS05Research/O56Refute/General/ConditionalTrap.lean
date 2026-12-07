module

public import MAIS05Research.O56Refute.General.Orbit
public import MAIS05Research.O56Refute.General.TrapSet
public import MAIS05Research.O56Refute.General.S3Torus
public import MAIS05Research.O56Refute.General.S3Corollaries

/-!
# Beyond `S₃`: the second-order hypothesis and the conditional trap (`hyp:sosc`, `cor:condtrap`)

Paper: `paper/o56.tex`, §9.4 "What is proved and what is conditional" (the hypothesis as it stood
before the second Lean audit):

> **Hypothesis `hyp:sosc`** (Second-order condition for `(G, ρ, 𝓜)`). `𝓜 ⊂ Θ_{ℓd}` is a compact
> embedded submanifold consisting of configurations `θ(𝓕)` as in `def:config` (all with the same
> `𝒜` and `μ₀`), it contains the orbit of `thm:config`(6) through one of its points, and the
> pointwise second-order condition (`def:psosc`) holds on `𝓜` with `T_θ = T_θ𝓜`.
>
> **Corollary `cor:condtrap`** (Conditional trap). Assume `hyp:sosc`. Then for every class
> `T ∈ 𝓡(G) ∖ {[ρ]}` the conclusions of `thm:trapfamily`(a)–(c) hold with `n₀ = ℓd`, and `𝓡(G)`
> is not selected deterministically at any `(m, τ)` with `m ≥ ℓd` (provided `𝓡(G) ≠ {[ρ]}`).

## Formal reading of the hypothesis (`SOSCHyp`)

Mathlib has no embedded submanifolds of a Euclidean space, so "compact embedded submanifold with
tangent spaces `T_θ𝓜`" is replaced by the two properties of `(𝓜, T_θ𝓜)` that the proof uses:

* `tangent`: every `v ∈ T_θ` is the velocity `c'(0)` of a curve `c` with `c(0) = θ` that stays in
  `𝓜` near `t = 0`;
* `proj_cont`: the orthogonal projection onto `span(θ, T_θ)` depends continuously on `θ ∈ 𝓜`
  (the hypothesis of `cor:qual`).

For a compact embedded `C¹` submanifold and `T_θ = T_θ𝓜` both hold (the tangent bundle is
continuous, and `θ ⟂ T_θ𝓜` because `𝓜` lies on a sphere, so `span(θ, T_θ𝓜)` has constant
dimension). So the paper's hypothesis implies `SOSCHyp` with `Tan θ = T_θ𝓜`; `SOSCHyp` is a
weakening of `hyp:sosc`, and the corollary below is at least as strong as the paper's.

The other clauses: `configs` (every point is `θ(𝓕')` for a balanced rank-one frame and
orthonormal hidden bases, with the common `κ`, hence the same `𝒜 = 𝒜_S` and `μ₀`), `nonempty`,
and `psosc` (`def:psosc` with the forms `Hform` and `Jrow` of `QualitativePositivity.lean`).
`configs` fixes one neuron enumeration `e : Fin m ≃ ι × Fin d` for all points of `𝓜`; the paper
leaves the enumeration implicit in `def:config`, and this is the reading taken here (a set `𝓜`
whose points are configurations with neurons permuted across blocks is not covered).

**The orbit clause.** The paper's clause "`𝓜` contains the orbit of `thm:config`(6) through one of
its points" is replaced by `nonempty : 𝓜.Nonempty`; the proof uses the orbit clause only to pick a
point of `𝓜`. The paper's form is `SOSCHypOrbit`, and `SOSCHypOrbit.toSOSCHyp` shows that it
implies `SOSCHyp`, so the paper's wording still yields `cor_condtrap`. The orbit clause must not
be required: at `S₃` it is **false** for `𝓜 = range fam` (`not_orbit_sub_S3`,
`not_soscHypOrbit_S3`). The full `O(2)² × O(2)⁵`-orbit has components, obtained by reflections,
that are not in the `SO(2)⁷`-torus orbit `range fam` (the invariant `reflInv` changes sign).

## The `S₃` instance

`soscHyp_S3_of_SOSCert` proves `SOSCHyp` at `S₃` from the main theorem's single hypothesis
`SOSCert` (`cert:soscert`), with `𝓜 = range fam` and `Tan = torusTan` (the tangent spaces of the
torus orbit, `General/S3Torus.lean`, equal to `range DΦ(p)` at every preimage `p`).
`cor_condtrap_S3_of_SOSCert` is `cor:condtrap` at `S₃`, with the class `[sgn]` of the main
refutation as the witness of `𝓡(S₃) ≠ {[std]}`.

## The corollary (`cor_condtrap`)

`exists_trapSet` builds, from `SOSCHyp`, a `TrapSet` (the set form of `def:trapfamily`, see
`General/TrapSet.lean`) on `𝓜` for every `T ∈ 𝓡(G) ∖ {[ρ]}`: (T1)–(T4) from `thm:config`
(items (2), (4), (5)), (T5) from `cor:qual` (`qualitative_positivity`) with `C = min(2/c₀, C₀)`.
Then `TrapSet.strictMaxModulo`, `.marginBarrier`, `.selectionLaw_le`, `.not_detSelectedAt` give
(a)–(d). The paper's proof uses `lem:4U` in place of `lem:MB` (`rem:param`); here this is the
nearest-point lemma `morseBott_set` for compact sets with curve-velocity tangent directions.

Differences from the paper, all in the direction of a stronger Lean statement: (c) and (d) are
proved for every `τ ≠ 0` (not only `τ > 0`) and (c) for every `ε > 0` (not only `ε ∈ (0, 1)`); the
manifold hypothesis is weakened as described above.
-/

@[expose] public noncomputable section

open Finset Metric Set Filter Topology

set_option linter.unusedSectionVars false

namespace MAIS05

namespace O56

namespace General

variable {G : Type} [Group G] [Fintype G] [DecidableEq G] [Nontrivial G] {d m : ℕ}
  {ι : Type*} [Fintype ι] [Nonempty ι]

variable (ρ : OrthRep G d) in
/-- The orbit of a parameter `θ₀` under the action `L` of `O(d)² × O(d)^ℓ` of `thm:config`(6). -/
def rotOrbit (e : Fin m ≃ ι × Fin d) (θ₀ : Param G m) : Set (Param G m) :=
  (fun g : Amb ι d ↦ rotAct ρ (Matrix.of g.1.1) (Matrix.of g.1.2) (fun j ↦ Matrix.of (g.2 j))
    (fun i ↦ (e i).1) θ₀) '' orthSet ι d

/-- The orbit of `θ(𝓕)` under the action is the image of the orbit map. (Used for `cor:condtrap`
(Conditional trap).) -/
theorem rotOrbit_config {ρ : OrthRep G d} (hS : SchurOrthogonal ρ) (hd : 0 < d) (κ : ℝ)
    (p r : ι → Fin d → ℝ) (q : ι → Fin d → Fin d → ℝ) (e : Fin m ≃ ι × Fin d) :
    rotOrbit ρ e (config ρ κ p r q e) = orbit ρ κ p r q e := by
  unfold rotOrbit orbit
  congr 1
  funext g
  exact (orbitMap_eq_rotAct hS hd g).symm

/-- The hidden bases are orthonormal. -/
def OrthonormalBases (q : ι → Fin d → Fin d → ℝ) : Prop :=
  ∀ j s s', ∑ k, q j s k * q j s' k = if s = s' then 1 else 0

/-- **Hypothesis `hyp:sosc`** (*Second-order condition for `(G, ρ, 𝓜)`*), in the formal reading
explained in the module docstring: `𝓜` is compact and nonempty; it consists of configurations
`θ(𝓕)` (common `κ`, hence common `𝒜` and `μ₀`, and the fixed neuron enumeration `e`); `Tan θ` are
tangent directions (velocities of curves in `𝓜`) whose span with `θ` has a continuous orthogonal
projection; and the pointwise second-order condition `def:psosc` holds on `𝓜` with `T_θ = Tan θ`.

The paper's clause "`𝓜` contains the orbit of `thm:config`(6) through one of its points" is
replaced by `nonempty : 𝓜.Nonempty`, the only consequence of it that the proof of `cor:condtrap`
uses. The orbit form (`SOSCHypOrbit`) implies this one (`SOSCHypOrbit.toSOSCHyp`); the converse
fails at `S₃` for `𝓜 = range fam` (see the module docstring), where this form holds
(`soscHyp_S3_of_SOSCert`). -/
structure SOSCHyp (ρ : OrthRep G d) (κ : ℝ) (e : Fin m ≃ ι × Fin d) (M : Set (Param G m))
    (Tan : Param G m → Submodule ℝ (Param G m)) : Prop where
  isCompact : IsCompact M
  configs : ∀ θ ∈ M, ∃ (p r : ι → Fin d → ℝ) (q : ι → Fin d → Fin d → ℝ),
    BalancedRankOneFrame p r ∧ OrthonormalBases q ∧ θ = config ρ κ p r q e
  nonempty : M.Nonempty
  tangent : ∀ θ ∈ M, ∀ v ∈ Tan θ, ∃ c : ℝ → Param G m, c 0 = θ ∧ HasDerivAt c v 0 ∧
    ∀ᶠ t in 𝓝 0, c t ∈ M
  proj_cont : ContinuousOn (fun θ ↦ (Submodule.span ℝ {θ} ⊔ Tan θ).starProjection) M
  psosc : ∀ θ ∈ M, ∀ x ∈ (Submodule.span ℝ {θ} ⊔ Tan θ)ᗮ, x ≠ 0 →
    (∀ k ∈ activeSet (Smax ρ), Jrow (activeSet (Smax ρ)) θ x k = 0) →
      0 < Hform (mu0 ρ κ) (activeSet (Smax ρ)) θ x

/-- **Hypothesis `hyp:sosc` with the paper's orbit clause** (the form of `SOSCHyp` before the
second Lean audit): the clause `nonempty` of `SOSCHyp` is replaced by `orbit_sub`, "the orbit
`rotOrbit` of the full group `O(d)² × O(d)^ℓ` of `thm:config`(6) through some point of `𝓜` is
contained in `𝓜`". It implies `SOSCHyp` (`SOSCHypOrbit.toSOSCHyp`), so the paper's original
wording of `hyp:sosc` still yields `cor:condtrap`. -/
structure SOSCHypOrbit (ρ : OrthRep G d) (κ : ℝ) (e : Fin m ≃ ι × Fin d) (M : Set (Param G m))
    (Tan : Param G m → Submodule ℝ (Param G m)) : Prop where
  isCompact : IsCompact M
  configs : ∀ θ ∈ M, ∃ (p r : ι → Fin d → ℝ) (q : ι → Fin d → Fin d → ℝ),
    BalancedRankOneFrame p r ∧ OrthonormalBases q ∧ θ = config ρ κ p r q e
  orbit_sub : ∃ θ₀ ∈ M, rotOrbit ρ e θ₀ ⊆ M
  tangent : ∀ θ ∈ M, ∀ v ∈ Tan θ, ∃ c : ℝ → Param G m, c 0 = θ ∧ HasDerivAt c v 0 ∧
    ∀ᶠ t in 𝓝 0, c t ∈ M
  proj_cont : ContinuousOn (fun θ ↦ (Submodule.span ℝ {θ} ⊔ Tan θ).starProjection) M
  psosc : ∀ θ ∈ M, ∀ x ∈ (Submodule.span ℝ {θ} ⊔ Tan θ)ᗮ, x ≠ 0 →
    (∀ k ∈ activeSet (Smax ρ), Jrow (activeSet (Smax ρ)) θ x k = 0) →
      0 < Hform (mu0 ρ κ) (activeSet (Smax ρ)) θ x

variable {ρ : OrthRep G d} {κ : ℝ} {e : Fin m ≃ ι × Fin d} {M : Set (Param G m)}
  {Tan : Param G m → Submodule ℝ (Param G m)}

/-- **The orbit form of `hyp:sosc` implies the nonempty form** (`hyp:sosc`, `cor:condtrap`): a set
containing an orbit through one of its points is nonempty. -/
theorem SOSCHypOrbit.toSOSCHyp (H : SOSCHypOrbit ρ κ e M Tan) : SOSCHyp ρ κ e M Tan where
  isCompact := H.isCompact
  configs := H.configs
  nonempty := let ⟨θ₀, hθ₀, _⟩ := H.orbit_sub; ⟨θ₀, hθ₀⟩
  tangent := H.tangent
  proj_cont := H.proj_cont
  psosc := H.psosc

/-- The common norm `R = √(3nℓκ²)` of the configurations (`thm:config`(3)). -/
def configNorm (κ : ℝ) (ℓ : ℕ) : ℝ := √(3 * Fintype.card G * ℓ * κ ^ 2)

/-- The width of the configurations is `n₀ = ℓd`. (Used for `cor:condtrap` (Conditional trap).) -/
lemma width_eq (e : Fin m ≃ ι × Fin d) : m = Fintype.card ι * d := by
  simpa using Fintype.card_congr e

/-- **From `hyp:sosc` to a trap set** (proof of `cor:condtrap`, first step), for any set `T` of
characters with `b_T = 0` on `𝓜`: `𝓜` carries a `TrapSet` with `R = √(3nℓκ²)`, `𝒜 = 𝒜_S`, `μ₀` as in
`thm:config`(5) and `Tan θ = T_θ`. -/
theorem exists_trapSet_of_weight (hS : SchurOrthogonal ρ) (hinj : Function.Injective ρ)
    (hd : 2 ≤ d) (hκ : κ ^ 3 = (d : ℝ) ^ 2 / (2 * Fintype.card ι * ((d : ℝ) - chiMax ρ)))
    (H : SOSCHyp ρ κ e M Tan) {T : Set (G → ℂ)} (hTw : ∀ θ ∈ M, classWeight .quad θ T = 0) :
    ∃ F : TrapSet G m T, F.M = M ∧ F.R = configNorm (G := G) κ (Fintype.card ι) ∧
      F.A = activeSet (Smax ρ) ∧ F.μ₀ = mu0 ρ κ := by
  have hd0 : 0 < d := by omega
  set A := activeSet (Smax ρ) with hAdef
  set μ₀ := mu0 ρ κ with hμdef
  set R := configNorm (G := G) κ (Fintype.card ι) with hRdef
  -- items (1)–(5) on `𝓜`
  have hitems : ∀ θ ∈ M, ConfigItems ρ κ (Fintype.card ι) θ := by
    intro θ hθ
    obtain ⟨p, r, q, hF, hq, rfl⟩ := H.configs θ hθ
    exact configItems_config hS hinj hd hF hq hκ
  have hcl : ∀ θ ∈ M, centeredLogit .quad θ ≠ 0 := by
    intro θ hθ
    obtain ⟨p, r, q, hF, hq, rfl⟩ := H.configs θ hθ
    exact centeredLogit_config_ne hS hinj hd hF hq hκ
  have hκ0 := kappa_pos hinj hd0 hκ
  have hR : 0 < R := by
    have : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
    have : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
    exact Real.sqrt_pos.2 (by positivity)
  have hnorm : ∀ θ ∈ M, ‖θ‖ = R := by
    intro θ hθ
    rw [hRdef, configNorm, ← (hitems θ hθ).2.2.2.2.1.1, Real.sqrt_sq (norm_nonneg _)]
  have hKKT : ∀ θ ∈ M, IsUniformKKT θ A μ₀ := fun θ hθ ↦ (hitems θ hθ).2.2.2.2.2.2.2.2
  obtain ⟨θ₀, hθ₀⟩ := H.nonempty
  have hA : A.Nonempty := (hKKT θ₀ hθ₀).nonempty
  have hμ : 0 < μ₀ := (hKKT θ₀ hθ₀).pos
  -- `cor:qual` on the compact space `𝓜`
  have : CompactSpace M := isCompact_iff_compactSpace.mp H.isCompact
  obtain ⟨c₀, a, hc₀, ha, hqual⟩ := qualitative_positivity (P := M) hμ hA (fun p ↦ p.1)
    continuous_subtypeVal (fun p ↦ Tan p.1) (fun p ↦ (hKKT p.1 p.2).active)
    (fun p ↦ (hKKT p.1 p.2).stationary)
    (fun p v hv ↦ by
      obtain ⟨c, hc0, hcv, hcM⟩ := H.tangent p.1 p.2 v hv
      exact ⟨c, hc0, hcv, hcM.mono fun t ht ↦ ⟨(hKKT _ ht).active, (hKKT _ ht).stationary⟩⟩)
    H.proj_cont.domRestrict (fun p ↦ H.psosc p.1 p.2)
  set C := min (2 / c₀) (C0 ρ) with hCdef
  have hC0 := C0_pos ρ hinj
  have hC : 0 < C := lt_min (by positivity) hC0
  refine ⟨TrapSet.mk M H.isCompact ⟨θ₀, hθ₀⟩ R hR hnorm (fun θ ↦ (Tan θ : Set (Param G m)))
    H.tangent A hA (activeSet_subset (one_not_mem_Smax ρ)) μ₀ C hμ hC
    (fun θ hθ ↦ (hKKT θ hθ).active) (fun θ hθ k hk hkA ↦ ?_) (fun θ hθ ↦ (hKKT θ hθ).stationary)
    hTw hcl ⟨a, c₀ / R ^ 2, ha, fun θ hθ h hh ↦ ?_⟩, rfl, rfl, rfl, rfl⟩
  · have := (hitems θ hθ).2.2.2.1.2 k hk hkA
    have : C ≤ C0 ρ := min_le_right _ _
    linarith
  · have := hqual C hC (min_le_left _ _) ⟨θ, hθ⟩ h hh
    simp only [hnorm θ hθ] at this
    linarith

/-- **From `hyp:sosc` to a trap set** (proof of `cor:condtrap`): for every
`T ∈ 𝓡(G) ∖ {[ρ]}`, `𝓜` carries a `TrapSet` for `T` (`b_T = 0` on `𝓜` by `thm:config`(4)). -/
theorem exists_trapSet (hS : SchurOrthogonal ρ) (hinj : Function.Injective ρ) (hd : 2 ≤ d)
    (hκ : κ ^ 3 = (d : ℝ) ^ 2 / (2 * Fintype.card ι * ((d : ℝ) - chiMax ρ)))
    (H : SOSCHyp ρ κ e M Tan) {T : Set (G → ℂ)} (hT : T ∈ RG G)
    (hTne : T ≠ conjClass (chiC ρ)) :
    ∃ F : TrapSet G m T, F.M = M ∧ F.R = configNorm (G := G) κ (Fintype.card ι) ∧
      F.A = activeSet (Smax ρ) ∧ F.μ₀ = mu0 ρ κ := by
  refine exists_trapSet_of_weight hS hinj hd hκ H fun θ hθ ↦ ?_
  obtain ⟨p, r, q, hF, hq, rfl⟩ := H.configs θ hθ
  exact thm_config_4_other' hS hinj hd hF hq hκ hT hTne

/-- **Corollary `cor:condtrap`** (*Conditional trap*). Let `ρ : G → O(d)` be faithful and of real
type (`SchurOrthogonal ρ`), `d ≥ 2`, `κ³ = d²/(2ℓ(d − χ_max))`, and assume Hypothesis `hyp:sosc`
for `(G, ρ, 𝓜)` (`SOSCHyp`). Put `R = √(3nℓκ²)` and `n₀ = ℓd` (the width `m`, `width_eq`). Then:
* (a) `γ̄` has a strict local maximum modulo `R⁻¹ 𝓜` with value `R⁻³`;
* for every `T ∈ 𝓡(G) ∖ {[ρ]}`:
  (b) for every width `m' ≥ n₀` and every `ε > 0` there is a margin barrier for `T` at
  threshold `ε`; (c) for every `m' ≥ n₀`, `τ ≠ 0` and `ε > 0` there are a nonempty open `U` with
  `𝒩_τ(U) > 0` and `λ₀ > 0` such that `μ_t^λ({S}) ≤ 1 − 𝒩_τ(U)` for all `S ∋ T`,
  `λ ∈ (0, λ₀)`, `t ≥ 0` and every training selection;
* (d) if `𝓡(G) ≠ {[ρ]}` (some `T ∈ 𝓡(G)` differs from `[ρ]`), then `𝓡(G)` is not selected
  deterministically at any `(m', τ)` with `m' ≥ n₀`, `τ ≠ 0`. -/
theorem cor_condtrap (hS : SchurOrthogonal ρ) (hinj : Function.Injective ρ) (hd : 2 ≤ d)
    (hκ : κ ^ 3 = (d : ℝ) ^ 2 / (2 * Fintype.card ι * ((d : ℝ) - chiMax ρ)))
    (H : SOSCHyp ρ κ e M Tan) :
    m = Fintype.card ι * d ∧
    StrictMaxModulo G m ((fun θ ↦ (configNorm (G := G) κ (Fintype.card ι))⁻¹ • θ) '' M)
      (1 / configNorm (G := G) κ (Fintype.card ι) ^ 3) ∧
    (∀ T ∈ RG G, T ≠ conjClass (chiC ρ) →
      (∀ m', m ≤ m' → ∀ ε > 0, MarginBarrier G m' T ε) ∧
      (∀ m', m ≤ m' → ∀ τ : ℝ, τ ≠ 0 → ∀ ε > 0,
        ∃ U : Set (Param G m'), IsOpen U ∧ U.Nonempty ∧ 0 < initLaw G m' τ U ∧ ∃ lam₀ > 0,
          ∀ lam ∈ Set.Ioo 0 lam₀, ∀ Φ, TrainingSelection G .quad m' lam Φ → ∀ t, 0 ≤ t →
            ∀ S : Set (Set (G → ℂ)), T ∈ S →
              selectionLaw G .quad m' τ Φ ε t S ≤ 1 - initLaw G m' τ U)) ∧
    ((∃ T ∈ RG G, T ≠ conjClass (chiC ρ)) →
      ∀ m', m ≤ m' → ∀ τ : ℝ, τ ≠ 0 → ¬ DetSelectedAt G m' τ) := by
  refine ⟨width_eq e, ?_, fun T hT hTne ↦ ?_, fun ⟨T, hT, hTne⟩ m' hm' τ hτ ↦ ?_⟩
  · -- (a) does not involve `T`: use the trap set for the empty set of characters (`b_∅ = 0`)
    obtain ⟨F, hFM, hFR, -, -⟩ := exists_trapSet_of_weight (T := ∅) hS hinj hd hκ H
      fun θ _ ↦ by simp [classWeight]
    rw [← hFM, ← hFR]
    exact F.strictMaxModulo
  · obtain ⟨F, -, -, -, -⟩ := exists_trapSet hS hinj hd hκ H hT hTne
    exact ⟨fun m' hm' ε hε ↦ F.marginBarrier hT hm' hε,
      fun m' hm' τ hτ ε hε ↦ F.selectionLaw_le hT hm' hτ hε⟩
  · obtain ⟨F, -, -, -, -⟩ := exists_trapSet hS hinj hd hκ H hT hTne
    exact F.not_detSelectedAt hT hm' hτ

/-! ## The `S₃` instance of `hyp:sosc` (`SOSCHyp`), from the certificate -/

section S3

open Real

/-- **`hyp:sosc` at `S₃`** (in the form `SOSCHyp`), from the certified second-order statement
`S3SOSCN C` on the normal spaces (for any `C`): `G = S₃`, `ρ = std` (`rhoS3`), `d = 2`, `ℓ = 5`,
`κ = 5^{-1/3}`, the enumeration `pairIdx`, `𝓜 = range fam` (the `SO(2)⁷`-torus orbit of `fam 0`,
`S3Torus.lean`) and `Tan θ = torusTan θ`, the tangent space of the torus orbit through `θ`, which
is `range DΦ(p)` at every preimage `p` of `θ` (`torusTan_fam`).

* `configs`: `fam p = θ(𝓕)` for the pentagon frame `(pvec (p 0), rvec (p 1))` and the hidden bases
  `qfam p` (`config_eq_fam`, definitional);
* `nonempty`: `fam 0 ∈ 𝓜`;
* `tangent`: `v = DΦ(p) w` is the velocity of `t ↦ fam (p + t w)` (`tangentCurve_of_hasFDerivAt`);
* `proj_cont`: `continuousOn_starProjection_torusTan` (torus equivariance `DΦ(p) = L(p) DΦ(0)`);
* `psosc` (`def:psosc`): if `x ⟂ span(θ, range DΦ(p))` and `J(θ)x = 0`, then `Γ(θ)x = 0`, so
  `H(θ)[x, x] = Q_p(x) ≥ m₀‖x‖² > 0` by `S3SOSCN`. -/
theorem soscHyp_S3_of_S3SOSCN {C : ℝ} (hs : S3SOSCN C) :
    SOSCHyp rhoS3 O56.κ pairIdx (Set.range fam) torusTan where
  isCompact := isCompact_range_fam
  configs := by
    rintro _ ⟨p, rfl⟩
    exact ⟨pvec (p 0), rvec (p 1), qfam p, pentagonFrame _ _, hq_fam p, (config_eq_fam p).symm⟩
  nonempty := ⟨fam 0, 0, rfl⟩
  tangent := by
    rintro _ ⟨p, rfl⟩ v hv
    rw [torusTan_fam] at hv
    obtain ⟨w, rfl⟩ := hv
    obtain ⟨hd, h0, hr⟩ := tangentCurve_of_hasFDerivAt (hasFDerivAt_famD p) w
    exact ⟨fun t ↦ fam (p + t • w), h0, hd, Eventually.of_forall hr⟩
  proj_cont := continuousOn_starProjection_torusTan
  psosc := by
    rintro _ ⟨p, rfl⟩ x hx hx0 hJ
    obtain ⟨m₀, hm₀, hN⟩ := hs
    rw [Submodule.mem_orthogonal] at hx
    have hθ : inner ℝ (fam p) x = 0 :=
      hx _ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
    have hT : ∀ v, inner ℝ x (famD p v) = 0 := fun v ↦ by
      rw [real_inner_comm]
      refine hx _ (Submodule.mem_sup_right ?_)
      rw [torusTan_fam]
      exact ⟨v, rfl⟩
    have hQ := hN p x hθ hT
    rw [activeSet_Smax_rhoS3] at hJ
    have hG : Gform (1 / (9 * O56.κ)) Afam (fam p) x = 0 := by
      simp only [Gform]
      rw [Finset.sum_eq_zero fun k hk ↦ by rw [hJ k hk]; ring, mul_zero]
    rw [Qform_eq_Hform_add, hG, mul_zero, add_zero] at hQ
    rw [activeSet_Smax_rhoS3, mu0_rhoS3]
    have : 0 < ‖x‖ := norm_pos_iff.2 hx0
    have : 0 < m₀ * ‖x‖ ^ 2 := by positivity
    linarith

/-- **`hyp:sosc` at `S₃` from the main theorem's single hypothesis `SOSCert`** (the finite
certificate of §8, `cert:soscert`): `SOSCHyp` holds for `𝓜 = range fam` and `Tan = torusTan`. -/
theorem soscHyp_S3_of_SOSCert {ρ' : Type} [Fintype ρ'] {Y : Fin 2 × Fin 2 → Matrix ρ' ExtIdx ℂ}
    {ε₀ η δ : ℝ} (h : SOSCert Y ε₀ η δ) :
    SOSCHyp rhoS3 O56.κ pairIdx (Set.range fam) torusTan :=
  soscHyp_S3_of_S3SOSCN (S3SOSCN_of_SOSCert h)

/-- **Corollary `cor:condtrap` at `S₃`** (*Conditional trap*), from the main theorem's single
hypothesis `SOSCert` (`cert:soscert`): the general-`G` corollary `cor_condtrap`, applied to the
instance `soscHyp_S3_of_SOSCert` (`G = S₃`, `ρ = std`, `d = 2`, `ℓ = 5`, `κ = 5^{-1/3}`,
`𝓜 = range fam`), with `R = configNorm κ 5 = √(90κ²)` and `n₀ = ℓd = 10`:
* (a) `γ̄` has a strict local maximum modulo `R⁻¹ 𝓜` with value `R⁻³`;
* for every `T ∈ 𝓡(S₃) ∖ {[std]}` (that is, `T = [sgn]`, the class of the main refutation):
  (b) margin barriers for `T` at every width `m' ≥ 10` and threshold `ε > 0`;
  (c) the selection-law bound `μ_t^λ({S}) ≤ 1 − 𝒩_τ(U)` for `S ∋ T`;
* (d) `𝓡(S₃)` is not selected deterministically at any `(m', τ)` with `m' ≥ 10`, `τ ≠ 0` (the
  proviso `𝓡(S₃) ≠ {[std]}` of `cor:condtrap` is discharged by `[sgn] ∈ 𝓡(S₃)`,
  `sgnClass_ne_std`). -/
theorem cor_condtrap_S3_of_SOSCert {ρ' : Type} [Fintype ρ'] {Y : Fin 2 × Fin 2 → Matrix ρ' ExtIdx ℂ}
    {ε₀ η δ : ℝ} (h : SOSCert Y ε₀ η δ) :
    (10 : ℕ) = Fintype.card (Fin 5) * 2 ∧
    StrictMaxModulo S3 10
      ((fun θ ↦ (configNorm (G := S3) O56.κ (Fintype.card (Fin 5)))⁻¹ • θ) '' Set.range fam)
      (1 / configNorm (G := S3) O56.κ (Fintype.card (Fin 5)) ^ 3) ∧
    (∀ T ∈ RG S3, T ≠ conjClass (chiC rhoS3) →
      (∀ m', 10 ≤ m' → ∀ ε > 0, MarginBarrier S3 m' T ε) ∧
      (∀ m', 10 ≤ m' → ∀ τ : ℝ, τ ≠ 0 → ∀ ε > 0,
        ∃ U : Set (Param S3 m'), IsOpen U ∧ U.Nonempty ∧ 0 < initLaw S3 m' τ U ∧ ∃ lam₀ > 0,
          ∀ lam ∈ Set.Ioo 0 lam₀, ∀ Φ, TrainingSelection S3 .quad m' lam Φ → ∀ t, 0 ≤ t →
            ∀ S : Set (Set (S3 → ℂ)), T ∈ S →
              selectionLaw S3 .quad m' τ Φ ε t S ≤ 1 - initLaw S3 m' τ U)) ∧
    (∀ m', 10 ≤ m' → ∀ τ : ℝ, τ ≠ 0 → ¬ DetSelectedAt S3 m' τ) := by
  obtain ⟨hw, ha, hbc, hd⟩ := cor_condtrap (ι := Fin 5) schur_rhoS3 injective_rhoS3 le_rfl hκ_S3
    (soscHyp_S3_of_SOSCert h)
  exact ⟨hw, ha, hbc, hd ⟨sgnClass, sgnClass_mem_RG, sgnClass_ne_std⟩⟩

/-! ### The orbit clause fails at `S₃` (second Lean audit, N1) -/

/-- An invariant of the torus orbit `range fam` that the reflections of `O(2)` reverse:
`I(θ) = (Z₀Z₁ᵀ)₀₁ − (Z₀Z₁ᵀ)₁₀`, where `Z_i = X(w_i)` is the `V_std`-coordinate (`fcoef`) of the
output weights of neuron `i`, for the neurons `0` and `2` (blocks `0` and `1`). (Used for
`hyp:sosc`: the orbit clause of `thm:config`(6) fails at `S₃`.) -/
def reflInv (θ : Param S3 10) : ℝ :=
  (fcoef rhoS3 (w θ 0) * (fcoef rhoS3 (w θ 2)).transpose) 0 1
    - (fcoef rhoS3 (w θ 0) * (fcoef rhoS3 (w θ 2)).transpose) 1 0

/-- `I(θ(𝓕)) = κ² ⟨r₀, r₁⟩ det[p₀, p₁]`. (Used for `hyp:sosc` at `S₃`.) -/
lemma reflInv_config (κ' : ℝ) (p r : Fin 5 → Fin 2 → ℝ) (q : Fin 5 → Fin 2 → Fin 2 → ℝ) :
    reflInv (config rhoS3 κ' p r q pairIdx)
      = κ' ^ 2 * (r 0 0 * r 1 0 + r 0 1 * r 1 1) * (p 0 0 * p 1 1 - p 0 1 * p 1 0) := by
  simp only [reflInv, w_config_coef, fcoef_coef schur_rhoS3 (by norm_num : 0 < 2)]
  have h0 : pairIdx 0 = (0, 0) := rfl
  have h2 : pairIdx 2 = (1, 0) := rfl
  rw [h0, h2]
  simp [rankOne, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMulVec_apply]
  ring

/-- `I` is constant on `range fam`: `I(fam p) = κ² cos(3π/5) sin(π/5)` (`≠ 0`). (Used for
`hyp:sosc` at `S₃`.) -/
lemma reflInv_fam (p : EuclideanSpace ℝ (Fin 7)) :
    reflInv (fam p) = O56.κ ^ 2 * Real.cos (3 * π / 5) * Real.sin (π / 5) := by
  rw [← config_eq_fam, reflInv_config]
  simp [pvec, rvec, ev]
  have h1 : Real.cos (3 * π / 5) = Real.cos (p 1 + 3 * π / 5 - p 1) := by ring_nf
  have h2 : Real.sin (π / 5) = Real.sin (p 0 + π / 5 - p 0) := by ring_nf
  rw [h1, h2, Real.cos_sub, Real.sin_sub]
  ring

/-- The reflection `diag(1, −1) ∈ O(2)`, as an array. -/
def reflArr : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, -1]]

/-- The identity of `O(2)`, as an array. -/
def oneArr : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = j then 1 else 0

lemma isOrth_reflArr : IsOrth reflArr := by
  unfold IsOrth
  ext i j; fin_cases i <;> fin_cases j <;> simp [reflArr, Matrix.mul_apply, Fin.sum_univ_two]

lemma isOrth_oneArr : IsOrth oneArr := by
  unfold IsOrth
  rw [show Matrix.of oneArr = 1 from rfl]; simp

/-- The reflection `R₁ = diag(1, −1)` (in the first factor of `O(2)² × O(2)⁵`) reverses `I`.
(Used for `hyp:sosc` at `S₃`.) -/
lemma reflInv_refl (p : EuclideanSpace ℝ (Fin 7)) :
    reflInv (rotAct rhoS3 (Matrix.of reflArr) (Matrix.of oneArr) (fun _ ↦ Matrix.of oneArr)
      (fun i ↦ (pairIdx i).1) (fam p))
      = -(O56.κ ^ 2 * Real.cos (3 * π / 5) * Real.sin (π / 5)) := by
  rw [← config_eq_fam, rotAct_config schur_rhoS3 (by norm_num), reflInv_config]
  rw [show Matrix.of oneArr = 1 from rfl]
  simp [pvec, rvec, ev, reflArr, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h1 : Real.cos (3 * π / 5) = Real.cos (p 1 + 3 * π / 5 - p 1) := by ring_nf
  have h2 : Real.sin (π / 5) = Real.sin (p 0 + π / 5 - p 0) := by ring_nf
  rw [h1, h2, Real.cos_sub, Real.sin_sub]
  ring

/-- **The orbit clause of `hyp:sosc` fails at `S₃` for `𝓜 = range fam`** (second Lean audit,
finding N1): no point of `range fam` has its full `O(2)² × O(2)⁵`-orbit (`thm:config`(6)) inside
`range fam`. The reflected point `L(diag(1,−1), 1, 1) fam p` has `I = −κ² cos(3π/5) sin(π/5)`,
while `I = κ² cos(3π/5) sin(π/5) ≠ 0` on all of `range fam`. -/
theorem not_orbit_sub_S3 :
    ¬ ∃ θ₀ ∈ Set.range fam, rotOrbit rhoS3 pairIdx θ₀ ⊆ Set.range fam := by
  rintro ⟨_, ⟨p, rfl⟩, hsub⟩
  have hmem : rotAct rhoS3 (Matrix.of reflArr) (Matrix.of oneArr) (fun _ ↦ Matrix.of oneArr)
      (fun i ↦ (pairIdx i).1) (fam p) ∈ rotOrbit rhoS3 pairIdx (fam p) :=
    ⟨((reflArr, oneArr), fun _ ↦ oneArr), ⟨isOrth_reflArr, isOrth_oneArr, fun _ ↦ isOrth_oneArr⟩,
      rfl⟩
  obtain ⟨p', hp'⟩ := hsub hmem
  have h := congrArg reflInv hp'
  rw [reflInv_fam, reflInv_refl] at h
  have hκ := κ_pos
  have hc : Real.cos (3 * π / 5) < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hs : 0 < Real.sin (π / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have : O56.κ ^ 2 * Real.cos (3 * π / 5) * Real.sin (π / 5) < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) hc) hs
  linarith

/-- **The paper's orbit form of `hyp:sosc` is unsatisfiable at `S₃` with `𝓜 = range fam`**, for
every choice of tangent spaces (so `SOSCHyp`, with `nonempty` in place of the orbit clause, is
the form that `soscHyp_S3_of_SOSCert` instantiates). -/
theorem not_soscHypOrbit_S3 (Tan : Param S3 10 → Submodule ℝ (Param S3 10)) :
    ¬ SOSCHypOrbit rhoS3 O56.κ pairIdx (Set.range fam) Tan :=
  fun H ↦ not_orbit_sub_S3 H.orbit_sub

end S3

end General

end O56

end MAIS05
