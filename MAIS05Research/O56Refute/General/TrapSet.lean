module

public import MAIS05Research.O56Refute.Assembly
public import MAIS05Research.O56Refute.QualitativePositivity
public import MAIS05Research.Existence

/-!
# Trap sets: the trap-family theorem for compact families without a global parametrization

Paper: `paper/o56.tex`, §6 `def:trapfamily`, `thm:trapfamily` (*Trap-family theorem*),
`lem:4U` (*Compact Morse–Bott*), `rem:param` (*Parametrizations*), §3 `def:det`
(*Deterministic selection*).

`TrapFamily` (`Assembly.lean`) parametrizes the family by `Φ : ℝᵏ → Θ` and asks for the
second-order condition on `range DΦ(p)^⟂`. As `rem:param` explains, this is fine for torus orbits
(`S₃`) but an orbit of a non-abelian compact group (e.g. the `O(d)² × O(d)^ℓ`-orbits of
`thm:config`(6)) need not have such a parametrization, and the paper then uses `lem:4U` instead of
`lem:MB`. This file formalizes that route:

* `morseBott_set`: the nearest-point Morse–Bott lemma (`lem:MB`) for a compact set `M` on a
  sphere, with tangent directions `Tan x` given as velocities of curves in `M`
  (`lem:4U`, in the form used by `cor:condtrap`).
* `strictMaxModulo_of_secondOrder_set`: (T1)–(T3) and (T5) on `M` give a strict local maximum of
  `γ̄` modulo `R⁻¹ M` (`thm:trapfamily`(a)).
* `TrapSet G n T`: a trap family whose family is a compact set `M` with tangent data
  (`def:trapfamily`, with "differentiable `Φ : ℝᵏ → Θ` with compact range" replaced by "compact
  `M` with tangent directions that are velocities of curves in `M`" and (T5) required on the
  orthogonal complement of those directions).
* `TrapSet.strictMaxModulo`, `TrapSet.marginBarrier`, `TrapSet.selectionLaw_le`,
  `TrapSet.not_detSelectedAt`: `thm:trapfamily`(a)–(d) for **every** nontrivial finite group `G`
  and every `T ∈ 𝓡(G)`. Part (d) uses `DetSelectedAt`, the general-`G` form of `def:det`
  (`O56At m τ` implies `DetSelectedAt S3 m τ`, `detSelectedAt_of_O56At`).
* `TrapFamily.toTrapSet`: every `TrapFamily` is a `TrapSet`
  (with `Tan x = ⋃_{Φ p = x} range DΦ(p)`).
-/

@[expose] public noncomputable section

open Finset Metric Set Filter Topology MeasureTheory

set_option linter.unusedSectionVars false

namespace MAIS05

namespace O56

/-! ## Deterministic selection for a general group (`def:det`) -/

variable (G : Type) [Group G] [Fintype G] in
/-- **Deterministic selection** (`def:det`) for a general finite group `G`: `𝓡(G)` is selected
deterministically at `(m, τ)` if for every family `(Φ_λ)_{λ > 0}` of training selections, for a.e.
sufficiently small `ε`, `lim_{λ→0⁺} liminf_{t→∞} μ_t^λ({𝓡(G)}) = 1`. For `G = S₃` this is the
last conjunct of `O56At` (`detSelectedAt_of_O56At`). -/
def DetSelectedAt (m : ℕ) (τ : ℝ) : Prop :=
  ∀ Φ : ℝ → ℝ → Param G m → Param G m, (∀ lam > 0, TrainingSelection G .quad m lam (Φ lam)) →
    ForAeSmallEps fun ε ↦
      Tendsto (fun lam ↦ liminf (fun t ↦ selectionLaw G .quad m τ (Φ lam) ε t (RG G)) atTop)
        (𝓝[>] 0) (𝓝 1)

/-- `O56At m τ` contains `DetSelectedAt S3 m τ` (the conjecture is deterministic selection for
`S₃` at `m ≥ 100`, `τ > 0`, with selections existing). Used for `def:det`. -/
theorem detSelectedAt_of_O56At {m : ℕ} {τ : ℝ} (h : O56At m τ) : DetSelectedAt S3 m τ :=
  h.2.2.2

variable {G : Type} [Group G] [Fintype G] [Nontrivial G]

/-- **`cor:law`, last clause, for a general group** ("If a barrier for `T` exists at threshold `ε`
for every `ε ∈ (0, ε₁)`, then `𝓡(G)` is not selected deterministically at `(m, τ)`"), for every
`τ ≠ 0`. Selections exist for every `λ > 0` (`selectionsExist`), so the statement is not
vacuous. -/
theorem not_detSelectedAt_of_barrier {m : ℕ} {T : Set (G → ℂ)} (hT : T ∈ RG G) {ε₁ : ℝ}
    (hε₁ : 0 < ε₁) (hB : ∀ ε ∈ Ioo 0 ε₁, MarginBarrier G m T ε) {τ : ℝ} (hτ : τ ≠ 0) :
    ¬ DetSelectedAt G m τ := by
  intro hdet
  classical
  set Φ : ℝ → ℝ → Param G m → Param G m :=
    fun lam ↦ if h : 0 < lam then (selectionsExist (G := G) (m := m) h).choose else fun _ θ ↦ θ
  have hΦ : ∀ lam > 0, TrainingSelection G .quad m lam (Φ lam) := by
    intro lam hlam
    simp only [Φ, hlam, ↓reduceDIte]
    exact (selectionsExist (G := G) (m := m) hlam).choose_spec
  obtain ⟨ε₀, hε₀, -, hae⟩ := hdet Φ hΦ
  set e := min ε₀ ε₁
  have he : 0 < e := lt_min hε₀ hε₁
  have hbad : Ioo 0 e ⊆ {ε | ¬ Tendsto (fun lam ↦ liminf (fun t ↦
      selectionLaw G .quad m τ (Φ lam) ε t (RG G)) atTop) (𝓝[>] 0) (𝓝 1)} := fun ε hε ↦
    not_tendsto_liminf_of_barrier hT hτ (hB ε ⟨hε.1, hε.2.trans_le (min_le_right _ _)⟩) Φ hΦ
  have hnull := measure_mono_null hbad (ae_iff.1 hae)
  rw [Measure.restrict_apply measurableSet_Ioo,
    Set.inter_eq_left.2 (Set.Ioo_subset_Ioo_right (min_le_left _ _)), Real.volume_Ioo] at hnull
  simp only [sub_zero, ENNReal.ofReal_eq_zero] at hnull
  linarith

/-! ## Morse–Bott on a compact set with tangent directions (`lem:4U`) -/

/-- **Nearest-point Morse–Bott lemma for a compact set** (`lem:MB` / `lem:4U`, set form). Let `M`
be a compact subset of the sphere of radius `R`, and `Tan x` (`x ∈ M`) sets of velocities of
curves in `M` through `x`. If `F` has the cubic upper expansion (E) at every point of `M` and the
quadratic forms satisfy (S) on `{h : h ⟂ Tan x}`, then `F < F₀` at every point of the sphere
near, but off, `M`. -/
theorem morseBott_set {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Set E} (hc : IsCompact M) (hne : M.Nonempty) {R : ℝ}
    (hn : ∀ x ∈ M, ‖x‖ = R) (Tan : E → Set E)
    (hTan : ∀ x ∈ M, ∀ v ∈ Tan x, ∃ c : ℝ → E, c 0 = x ∧ HasDerivAt c v 0 ∧ ∀ᶠ t in 𝓝 0, c t ∈ M)
    (F : E → ℝ) (F₀ : ℝ) (Q : E → E → ℝ)
    {m₀ B Cr r₀ : ℝ} (hm₀ : 0 < m₀) (hr₀ : 0 < r₀)
    (hexp : ∀ x ∈ M, ∀ h, ‖h‖ ≤ r₀ →
      F (x + h) ≤ F₀ + 2 * inner ℝ x h + ‖h‖ ^ 2 - Q x h / 2 + Cr * ‖h‖ ^ 3)
    (hQ : ∀ x ∈ M, ∀ h, (∀ v ∈ Tan x, inner ℝ h v = 0) →
      m₀ * ‖h‖ ^ 2 ≤ Q x h + B * inner ℝ x h ^ 2) :
    ∃ r > 0, ∀ y : E, ‖y‖ = R → infDist y M < r → y ∉ M → F y < F₀ := by
  set K : ℝ := |B| / 8 + |Cr| with hK
  have hK0 : 0 ≤ K := by positivity
  set r : ℝ := min r₀ (min 1 (m₀ / (2 * K + 2))) with hr
  have hr0 : 0 < r := lt_min hr₀ (lt_min one_pos (by positivity))
  refine ⟨r, hr0, fun y hy hd hyM ↦ ?_⟩
  obtain ⟨x, hxM, hxd⟩ := hc.exists_infDist_eq_dist hne y
  set h : E := y - x with hh
  have hy' : y = x + h := by rw [hh]; abel
  have hs : ‖h‖ = infDist y M := by rw [hxd, dist_eq_norm]
  have hpos : 0 < ‖h‖ := by
    rcases (norm_nonneg h).eq_or_lt with h0 | h0
    · exact absurd (by rw [hy', norm_eq_zero.1 h0.symm, add_zero]; exact hxM) hyM
    · exact h0
  have hsr : ‖h‖ < r := hs ▸ hd
  have hs1 : ‖h‖ ≤ 1 := (hsr.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le
  have hsr₀ : ‖h‖ ≤ r₀ := (hsr.trans_le (min_le_left _ _)).le
  have hsm : ‖h‖ < m₀ / (2 * K + 2) :=
    hsr.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  -- first-order condition at the nearest point: `h ⟂ Tan x`
  have horth : ∀ v ∈ Tan x, inner ℝ h v = 0 := by
    intro v hv
    obtain ⟨c, hc0, hcv, hcM⟩ := hTan x hxM v hv
    have hmin : IsLocalMin (fun t ↦ ‖c t - y‖ ^ 2) 0 := by
      filter_upwards [hcM] with t ht
      have h1 : infDist y M ≤ dist y (c t) := infDist_le_dist_of_mem ht
      rw [hxd] at h1
      have h2 : ‖c 0 - y‖ ≤ ‖c t - y‖ := by
        rw [hc0, ← dist_eq_norm, ← dist_eq_norm, dist_comm, dist_comm (c t)]; exact h1
      exact pow_le_pow_left₀ (norm_nonneg _) h2 2
    have hder : HasDerivAt (fun t ↦ ‖c t - y‖ ^ 2) (2 * inner ℝ (c 0 - y) v) 0 := by
      simpa using (hcv.sub_const y).norm_sq
    have hz := hmin.hasDerivAt_eq_zero hder
    rw [hc0] at hz
    have h3 : inner ℝ (x - y) v = 0 := by linarith
    have h4 : x - y = -h := by rw [hh]; abel
    rw [h4, inner_neg_left, neg_eq_zero] at h3
    exact h3
  have hsph : 2 * inner ℝ x h = -‖h‖ ^ 2 := by
    have h1 : ‖x + h‖ ^ 2 = ‖x‖ ^ 2 + 2 * inner ℝ x h + ‖h‖ ^ 2 := norm_add_sq_real _ _
    rw [← hy', hy, hn x hxM] at h1
    linarith
  have hin : inner ℝ x h = -‖h‖ ^ 2 / 2 := by linarith
  have hQh := hQ x hxM h horth
  have hF := hexp x hxM h hsr₀
  rw [← hy'] at hF
  rw [hin] at hQh
  set s := ‖h‖ with hsdef
  have hB : B * (-s ^ 2 / 2) ^ 2 ≤ |B| / 4 * s ^ 3 := by
    have : B * (-s ^ 2 / 2) ^ 2 = B / 4 * s ^ 4 := by ring
    rw [this]
    have hs4 : s ^ 4 ≤ s ^ 3 := by
      have := pow_le_pow_of_le_one (norm_nonneg h) hs1 (show 3 ≤ 4 by norm_num); simpa using this
    calc B / 4 * s ^ 4 ≤ |B| / 4 * s ^ 4 := by gcongr; exact le_abs_self B
      _ ≤ |B| / 4 * s ^ 3 := by gcongr
  have hCr : Cr * s ^ 3 ≤ |Cr| * s ^ 3 := by gcongr; exact le_abs_self Cr
  have hKs : K * s < m₀ / 2 := by
    have h2K : 0 < 2 * K + 2 := by positivity
    calc K * s ≤ K * (m₀ / (2 * K + 2)) := by gcongr
      _ < m₀ / 2 := by
        rw [mul_div_assoc', div_lt_div_iff₀ h2K two_pos]; nlinarith
  have hs2 : 0 < s ^ 2 := by positivity
  have key : F y ≤ F₀ - s ^ 2 * (m₀ / 2 - K * s) := by
    have : F y ≤ F₀ + 2 * (-s ^ 2 / 2) + s ^ 2 - Q x h / 2 + Cr * s ^ 3 := by
      rw [← hin]; exact hF
    nlinarith
  nlinarith

/-! ## A strict local maximum modulo a compact set of KKT points -/

variable {m : ℕ}

/-- **`thm:trapfamily`(a), set form.** A compact nonempty set `M` of KKT points on the sphere of
radius `R` (active margins `1` on `𝒜`, inactive margins `≥ 1 + C`, uniform multiplier `μ₀`), with
tangent directions `Tan x` that are velocities of curves in `M`, and with the second-order
condition `Q(h) ≥ m₀‖h‖² − B⟪x,h⟫²` for `h ⟂ Tan x`, is a strict local maximum of `γ̄` modulo
`R⁻¹ M`, with value `R⁻³`. -/
theorem strictMaxModulo_of_secondOrder_set {M : Set (Param G m)} (hc : IsCompact M)
    (hne : M.Nonempty) {R : ℝ} (hR : 0 < R) (hn : ∀ x ∈ M, ‖x‖ = R)
    (Tan : Param G m → Set (Param G m))
    (hTan : ∀ x ∈ M, ∀ v ∈ Tan x, ∃ c : ℝ → Param G m, c 0 = x ∧ HasDerivAt c v 0 ∧
      ∀ᶠ t in 𝓝 0, c t ∈ M)
    {A : Finset ((G × G) × G)} (hA : A.Nonempty) (hAM : A ⊆ marginSet G)
    {μ₀ C m₀ B : ℝ} (hμ : 0 < μ₀) (hC : 0 < C) (hm₀ : 0 < m₀)
    (h1 : ∀ x ∈ M, ∀ k ∈ A, margin x k.1 k.2 = 1)
    (hslack : ∀ x ∈ M, ∀ k ∈ marginSet G, k ∉ A → 1 + C ≤ margin x k.1 k.2)
    (hkkt : ∀ x ∈ M, ∀ h, μ₀ * ∑ k ∈ A, marginD1 x h k.1 k.2 = 2 * inner ℝ x h)
    (hsosc : ∀ x ∈ M, ∀ h, (∀ v ∈ Tan x, inner ℝ h v = 0) →
      m₀ * ‖h‖ ^ 2 ≤ Qform μ₀ C A x h + B * inner ℝ x h ^ 2) :
    StrictMaxModulo G m ((fun θ ↦ R⁻¹ • θ) '' M) (1 / R ^ 3) := by
  classical
  obtain ⟨r, hr, hMB⟩ := morseBott_set hc hne hn Tan hTan (FC μ₀ C A) (μ₀ * A.card)
    (fun x h ↦ Qform μ₀ C A x h) hm₀ one_pos
    (fun x hx h hh ↦ FC_expansion hμ hC hA (hn x hx) (h1 x hx) (hkkt x hx) h hh) hsosc
  have hR3 : 0 < R ^ 3 := pow_pos hR 3
  have hq1 : ∀ x ∈ M, qmin x = 1 := fun x hx ↦ qmin_eq_one_of hA hAM (h1 x hx) fun k hk ↦ by
    by_cases hkA : k ∈ A
    · exact (h1 x hx k hkA).ge
    · linarith [hslack x hx k hk hkA]
  have hnorm1 : ∀ θ : Param G m, ‖θ‖ = R → ‖R⁻¹ • θ‖ = 1 := fun θ hθ ↦ by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hR, hθ, inv_mul_cancel₀ hR.ne']
  have hqs : ∀ θ : Param G m, qmin (R⁻¹ • θ) = qmin θ / R ^ 3 := fun θ ↦ by
    rw [qmin_smul (inv_nonneg.2 hR.le), inv_pow, inv_mul_eq_div]
  set VC : Set (Param G m) := {θ | (∀ x ∈ A, |margin θ x.1 x.2 - 1| < C / 2) ∧
      ∀ x ∈ marginSet G, x ∉ A → 1 + C / 2 < margin θ x.1 x.2} with hVC
  have hVCo : IsOpen VC := by
    have e : VC = (⋂ x ∈ A, {θ | |margin θ x.1 x.2 - 1| < C / 2}) ∩
        ⋂ x ∈ (marginSet G).filter (· ∉ A), {θ | 1 + C / 2 < margin θ x.1 x.2} := by
      ext θ; simp [VC]
    rw [e]
    refine IsOpen.inter (isOpen_biInter_finset fun x _ ↦ ?_) (isOpen_biInter_finset fun x _ ↦ ?_)
    · exact isOpen_lt (((continuous_margin _ _).sub continuous_const).abs) continuous_const
    · exact isOpen_lt continuous_const (continuous_margin _ _)
  set V : Set (Param G m) := (fun φ ↦ R • φ) ⁻¹' (VC ∩ {y | infDist y M < r}) with hV
  have hVo : IsOpen V :=
    (hVCo.inter (isOpen_lt (continuous_infDist_pt _) continuous_const)).preimage
      (continuous_const_smul R)
  refine ⟨hc.image (continuous_const_smul _), hne.image _, ?_, by positivity, ?_,
    V, hVo, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [mem_sphere_zero_iff_norm]
    exact hnorm1 _ (hn x hx)
  · rintro _ ⟨x, hx, rfl⟩
    rw [gammaBar_of_norm_eq_one (hnorm1 _ (hn x hx)), hqs, hq1 x hx]
  · rintro _ ⟨x, hx, rfl⟩
    have e : R • R⁻¹ • x = x := by rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
    refine ⟨⟨fun k hk ↦ ?_, fun k hk hkA ↦ ?_⟩, ?_⟩
    · rw [show (fun φ ↦ R • φ) (R⁻¹ • x) = x from e, h1 x hx k hk]; simp; positivity
    · show 1 + C / 2 < margin (R • R⁻¹ • x) k.1 k.2
      rw [e]; linarith [hslack x hx k hk hkA]
    · show infDist (R • R⁻¹ • x) M < r
      rw [e, infDist_zero_of_mem hx]; exact hr
  · rintro φ ⟨⟨hVC', hd⟩, hφ⟩ hφM
    have hφ1 : ‖φ‖ = 1 := by simpa using hφ
    set y := R • φ with hy
    have hyR : ‖y‖ = R := by rw [hy, norm_smul, Real.norm_eq_abs, abs_of_pos hR, hφ1, mul_one]
    have hyM : y ∉ M := by
      intro hyM
      apply hφM
      refine ⟨y, hyM, ?_⟩
      show R⁻¹ • y = φ
      rw [hy, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
    have hF := hMB y hyR hd hyM
    have hL1 := qmin_le_FC hμ hC hA hAM hVC'.1 hVC'.2
    have hcard : (0 : ℝ) < μ₀ * A.card := mul_pos hμ (by exact_mod_cast hA.card_pos)
    have hqy : qmin y < 1 := by
      by_contra hcon
      have hcon' : 1 ≤ qmin y := le_of_not_gt hcon
      nlinarith
    have hφy : φ = R⁻¹ • y := by rw [hy, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
    rw [gammaBar_of_norm_eq_one hφ1, hφy, hqs]
    exact div_lt_div_of_pos_right (by linarith) hR3

/-! ## Trap sets and the trap-family theorem for general `G` -/

variable (G) in
/-- **A trap family given by a compact set** (`def:trapfamily`, set form) at width `n` for the
class `T`: a compact nonempty set `M` of parameters of norm `R > 0`, tangent directions `Tan x`
that are velocities of curves in `M`, a nonempty `𝒜 ⊆ 𝒦`, `μ₀, C > 0`, with (T1) active margins
`1`, (T2) slack `C`, (T3) the KKT equation with uniform multiplier `μ₀`, (T4) `b_T = 0` and
`ℓ̃ ≠ 0`, and (T5) `Q(h) + B⟪x,h⟫² ≥ m₀‖h‖²` for `h ⟂ Tan x`, all on `M`. -/
structure TrapSet (n : ℕ) (T : Set (G → ℂ)) where
  M : Set (Param G n)
  isCompact : IsCompact M
  nonempty : M.Nonempty
  R : ℝ
  R_pos : 0 < R
  norm_eq : ∀ x ∈ M, ‖x‖ = R
  Tan : Param G n → Set (Param G n)
  tangent : ∀ x ∈ M, ∀ v ∈ Tan x, ∃ c : ℝ → Param G n, c 0 = x ∧ HasDerivAt c v 0 ∧
    ∀ᶠ t in 𝓝 0, c t ∈ M
  A : Finset ((G × G) × G)
  A_nonempty : A.Nonempty
  A_sub : A ⊆ marginSet G
  μ₀ : ℝ
  C : ℝ
  μ₀_pos : 0 < μ₀
  C_pos : 0 < C
  active : ∀ x ∈ M, ∀ k ∈ A, margin x k.1 k.2 = 1
  slack : ∀ x ∈ M, ∀ k ∈ marginSet G, k ∉ A → 1 + C ≤ margin x k.1 k.2
  kkt : ∀ x ∈ M, ∀ h, μ₀ * ∑ k ∈ A, marginD1 x h k.1 k.2 = 2 * inner ℝ x h
  classWeight_eq_zero : ∀ x ∈ M, classWeight .quad x T = 0
  centeredLogit_ne : ∀ x ∈ M, centeredLogit .quad x ≠ 0
  /-- (T5) The second-order condition on the normal directions. -/
  sosc : ∃ m₀ B : ℝ, 0 < m₀ ∧ ∀ x ∈ M, ∀ h, (∀ v ∈ Tan x, inner ℝ h v = 0) →
    m₀ * ‖h‖ ^ 2 ≤ Qform μ₀ C A x h + B * inner ℝ x h ^ 2

namespace TrapSet

variable {n : ℕ} {T : Set (G → ℂ)} (F : TrapSet G n T)
include F

/-- **`thm:trapfamily`(a)** (*Trap-family theorem*), set form: `γ̄` has a strict local maximum
modulo `R⁻¹ M`, with value `R⁻³`. -/
theorem strictMaxModulo :
    StrictMaxModulo G n ((fun θ ↦ F.R⁻¹ • θ) '' F.M) (1 / F.R ^ 3) := by
  obtain ⟨m₀, B, hm₀, hs⟩ := F.sosc
  exact strictMaxModulo_of_secondOrder_set F.isCompact F.nonempty F.R_pos F.norm_eq F.Tan
    F.tangent F.A_nonempty F.A_sub F.μ₀_pos F.C_pos hm₀ F.active F.slack F.kkt hs

/-- **`thm:trapfamily`(b)**: for every width `m ≥ n` and every `ε > 0` there is a margin barrier
for `T` at threshold `ε` (around the padded family). -/
theorem marginBarrier (hT : T ∈ RG G) {m : ℕ} (hnm : n ≤ m) {ε : ℝ} (hε : 0 < ε) :
    MarginBarrier G m T ε := by
  obtain ⟨hMc, hMne, hMs, hγs, hγM, V, hVo, hMV, hmax⟩ := F.strictMaxModulo.pad hnm
  refine marginBarrier_of_strictMaxModulo (finite_of_mem_RG hT) hMc hMne hMs hγs hγM hVo hMV
    hmax ?_ ?_
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    rw [centeredLogit_padParam, centeredLogit_smul]
    intro h0
    apply F.centeredLogit_ne x hx
    exact (smul_eq_zero.1 h0).resolve_left (pow_ne_zero _ (inv_ne_zero F.R_pos.ne'))
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    rw [classWeight_padParam, classWeight_smul (inv_pos.2 F.R_pos), F.classWeight_eq_zero x hx]
    exact hε

/-- **`thm:trapfamily`(c)**: for every width `m ≥ n`, `τ ≠ 0` and `ε > 0` there are a nonempty
open set `U` of initializations, charged by the initial law, and `λ₀ > 0` such that
`μ_t^λ({S}) ≤ 1 − 𝒩_τ(U)` for every set `S ∋ T` of classes, `λ ∈ (0, λ₀)`, `t ≥ 0` and every
training selection. -/
theorem selectionLaw_le (hT : T ∈ RG G) {m : ℕ} (hnm : n ≤ m) {τ : ℝ} (hτ : τ ≠ 0) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ U : Set (Param G m), IsOpen U ∧ U.Nonempty ∧ 0 < initLaw G m τ U ∧ ∃ lam₀ > 0,
      ∀ lam ∈ Set.Ioo 0 lam₀, ∀ Φ, TrainingSelection G .quad m lam Φ → ∀ t, 0 ≤ t →
        ∀ S : Set (Set (G → ℂ)), T ∈ S →
          selectionLaw G .quad m τ Φ ε t S ≤ 1 - initLaw G m τ U := by
  obtain ⟨U, hU, hUne, lam₀, hlam₀, h⟩ := capture_selection (F.marginBarrier hT hnm hε)
  refine ⟨U, hU, hUne, initLaw_pos_of_isOpen hτ hU hUne, lam₀, hlam₀,
    fun lam hlam Φ hΦ t ht S hTS ↦ ?_⟩
  rw [← prob_compl_eq_one_sub hU.measurableSet]
  refine measure_mono fun θ₀ hθ₀ hθU ↦ ?_
  have h1 := h lam hlam Φ hΦ θ₀ hθU t ht
  have h2 : keySet .quad (Φ t θ₀) ε = S := hθ₀
  rw [h2] at h1
  exact h1 hTS

/-- **`thm:trapfamily`(d)** for a general nontrivial finite group: `𝓡(G)` is not selected
deterministically at any `(m, τ)` with `m ≥ n` and `τ ≠ 0`. (The paper formalizes (d) only for
`S₃`.) -/
theorem not_detSelectedAt (hT : T ∈ RG G) {m : ℕ} (hnm : n ≤ m) {τ : ℝ} (hτ : τ ≠ 0) :
    ¬ DetSelectedAt G m τ :=
  not_detSelectedAt_of_barrier hT one_pos (fun _ hε ↦ F.marginBarrier hT hnm hε.1) hτ

end TrapSet

/-- Every `TrapFamily` (parametrized by `ℝᵏ`) is a `TrapSet`, with `M = range Φ` and tangent
directions `Tan x = ⋃_{Φ p = x} range DΦ(p)`. (Used to compare `def:trapfamily` with its set
form.) -/
def TrapFamily.toTrapSet {n k : ℕ} {T : Set (G → ℂ)} (F : TrapFamily G n k T) : TrapSet G n T where
  M := range F.Φ
  isCompact := F.isCompact_range
  nonempty := range_nonempty F.Φ
  R := F.R
  R_pos := F.R_pos
  norm_eq := by rintro _ ⟨p, rfl⟩; exact F.norm_eq p
  Tan x := {v | ∃ p w, F.Φ p = x ∧ v = F.D p w}
  tangent := by
    rintro x - v ⟨p, w, rfl, rfl⟩
    obtain ⟨h1, h2, h3⟩ := tangentCurve_of_hasFDerivAt (F.hasFDerivAt p) w
    exact ⟨_, h2, h1, Eventually.of_forall h3⟩
  A := F.A
  A_nonempty := F.A_nonempty
  A_sub := F.A_sub
  μ₀ := F.μ₀
  C := F.C
  μ₀_pos := F.μ₀_pos
  C_pos := F.C_pos
  active := by rintro _ ⟨p, rfl⟩; exact F.active p
  slack := by rintro _ ⟨p, rfl⟩; exact F.slack p
  kkt := by rintro _ ⟨p, rfl⟩; exact F.kkt p
  classWeight_eq_zero := by rintro _ ⟨p, rfl⟩; exact F.classWeight_eq_zero p
  centeredLogit_ne := by rintro _ ⟨p, rfl⟩; exact F.centeredLogit_ne p
  sosc := by
    obtain ⟨m₀, B, hm₀, hs⟩ := F.sosc
    refine ⟨m₀, B, hm₀, ?_⟩
    rintro _ ⟨p, rfl⟩ h hh
    exact hs p h fun w ↦ hh _ ⟨p, w, rfl, rfl⟩

end O56

end MAIS05
