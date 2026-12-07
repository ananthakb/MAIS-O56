module

public import MAIS05Research.O56Refute.SecondVariation

/-!
# O56 refutation: qualitative positivity suffices (paper `cor:qual`)

Paper, Corollary `cor:qual` (*Qualitative positivity suffices*). For a compact family of KKT
points `θ_p`, `p ∈ P`, with uniform multiplier `μ₀` on `𝒜`, let `T_p` be the tangent directions
of the family, `N_p = span(θ_p, T_p)^⟂`, `Π_p` the orthogonal projection onto `span(θ_p, T_p)`,
and `Q_p(h) = hᵀ K_C(p) h`, `K_C = H + (2/C) Γ`. If `P` is compact, `p ↦ θ_p` and `p ↦ Π_p` are
continuous, and the pointwise second-order condition holds (`xᵀ H(θ_p) x > 0` for nonzero
`x ∈ N_p` with `J(θ_p) x = 0`), then there are `c₀, a > 0` such that for every `C ∈ (0, 2/c₀]`,
with `R = ‖θ_p‖` and `B = c₀/R²`, `Q_p(h) ≥ a‖h‖² − B⟪θ_p, h⟫²` for all `p` and all `h ⟂ T_p`.

Formal reading (`qualitative_positivity`):

* `P` is any compact topological space, `Φ : P → Θ_m` continuous (`θ_p = Φ p`);
* the KKT points have active margins `1` (`q_k(θ_p) = 1`, `k ∈ 𝒜`) and satisfy the KKT equation
  with uniform multiplier (`μ₀ Σ_𝒜 ∇q_k(θ_p) = 2θ_p`, see `kkt_iff_hasGradientAt`);
* the tangent spaces are given as subspaces `T p`; the only property used of them is that every
  `v ∈ T p` is the velocity at `0` of a curve through `θ_p` consisting of such KKT points (this
  holds for `T_p = range DΦ(p)` of a differentiable family, `tangentCurve_of_hasFDerivAt`); it
  yields `θ_p ⟂ T_p`, which the paper derives the same way (from the constant norm);
* `Π_p = (span{θ_p} ⊔ T_p).starProjection` and `p ↦ Π_p` is continuous in operator norm;
* `xᵀ H(θ) x = Hform`, `xᵀ Γ(θ) x = Gform`, and `J(θ) x = 0` means that all centred
  first-order margin changes `D₁q_k(θ,x) − D̄₁q(θ,x)`, `k ∈ 𝒜`, vanish.

The constant `R = ‖θ_p‖` is the same for all `p` (`norm_sq_eq_of_kkt`).
-/

@[expose] public noncomputable section

open Finset Filter Topology Metric

set_option linter.unusedSectionVars false

namespace MAIS05

namespace O56

variable {G : Type} [Group G] [Fintype G] {m : ℕ}

/-! ## The forms `H` and `Γ` -/

/-- `xᵀ H(θ) x` for the Hessian of the Lagrangian `H(θ) = 2I − μ₀ Σ_𝒜 ∇²q_k(θ)`
(`½ xᵀ∇²q_k(θ)x = D₂q_k(θ,x)`). -/
def Hform (μ₀ : ℝ) (A : Finset ((G × G) × G)) (θ x : Param G m) : ℝ :=
  2 * ‖x‖ ^ 2 - 2 * μ₀ * ∑ k ∈ A, marginD2 θ x k.1 k.2

/-- The centred first-order change `(J(θ) x)_k = D₁q_k(θ,x) − D̄₁q(θ,x)`, `k ∈ 𝒜`. -/
def Jrow (A : Finset ((G × G) × G)) (θ x : Param G m) (k : (G × G) × G) : ℝ :=
  marginD1 θ x k.1 k.2 - (∑ y ∈ A, marginD1 θ x y.1 y.2) / A.card

/-- `xᵀ Γ(θ) x = μ₀ ‖J(θ) x‖²` for the constraint Gram matrix `Γ = μ₀ JᵀJ`. -/
def Gform (μ₀ : ℝ) (A : Finset ((G × G) × G)) (θ x : Param G m) : ℝ :=
  μ₀ * ∑ k ∈ A, Jrow A θ x k ^ 2

/-- Auxiliary lemma for `cor:qual` (Qualitative positivity suffices). -/
lemma Qform_eq_Hform_add (μ₀ C : ℝ) (A : Finset ((G × G) × G)) (θ x : Param G m) :
    Qform μ₀ C A θ x = Hform μ₀ A θ x + 2 / C * Gform μ₀ A θ x := by
  simp only [Qform, Hform, Gform, Jrow]
  ring

/-- Auxiliary lemma for `cor:qual` (Qualitative positivity suffices). -/
lemma Gform_nonneg {μ₀ : ℝ} (hμ : 0 ≤ μ₀) (A : Finset ((G × G) × G)) (θ x : Param G m) :
    0 ≤ Gform μ₀ A θ x :=
  mul_nonneg hμ (sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Auxiliary lemma for `cor:qual` (Qualitative positivity suffices). -/
lemma Jrow_smul (A : Finset ((G × G) × G)) (θ x : Param G m) (s : ℝ) (k : (G × G) × G) :
    Jrow A θ (s • x) k = s * Jrow A θ x k := by
  simp only [Jrow, marginD1_smul, ← mul_sum]
  ring

/-- Auxiliary lemma for `cor:qual` (Qualitative positivity suffices). -/
lemma Hform_smul (μ₀ : ℝ) (A : Finset ((G × G) × G)) (θ x : Param G m) (s : ℝ) :
    Hform μ₀ A θ (s • x) = s ^ 2 * Hform μ₀ A θ x := by
  simp only [Hform, marginD2_smul, ← mul_sum, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

/-- Auxiliary lemma for `cor:qual` (Qualitative positivity suffices). -/
lemma Gform_smul (μ₀ : ℝ) (A : Finset ((G × G) × G)) (θ x : Param G m) (s : ℝ) :
    Gform μ₀ A θ (s • x) = s ^ 2 * Gform μ₀ A θ x := by
  simp only [Gform, Jrow_smul, mul_pow, ← mul_sum]
  ring

/-! ## Continuity of the expansion terms -/

/-- Auxiliary lemma for `cor:qual` (Qualitative positivity suffices). -/
lemma continuous_coord (x : Fin m × Fin 3 × G) : Continuous fun θ : Param G m ↦ θ x :=
  (EuclideanSpace.proj x).continuous

section Cont

variable {X : Type*} [TopologicalSpace X] {f g : X → Param G m}

/-- Auxiliary lemma for `cor:qual` (Qualitative positivity suffices). -/
lemma continuous_logitD1 (hf : Continuous f) (hg : Continuous g) (a b c : G) :
    Continuous fun z ↦ logitD1 (f z) (g z) a b c := by
  have hc : ∀ x, Continuous fun z ↦ f z x := fun x ↦ (continuous_coord x).comp hf
  have hd : ∀ x, Continuous fun z ↦ g z x := fun x ↦ (continuous_coord x).comp hg
  simp only [logitD1, u, v, w]
  refine continuous_finsetSum _ fun i _ ↦ ?_
  exact ((continuous_const.mul ((hc _).add (hc _))).mul ((hd _).add (hd _))).mul (hc _) |>.add
    ((((hc _).add (hc _)).pow 2).mul (hd _))

/-- Auxiliary lemma for `cor:qual` (Qualitative positivity suffices). -/
lemma continuous_logitD2 (hf : Continuous f) (hg : Continuous g) (a b c : G) :
    Continuous fun z ↦ logitD2 (f z) (g z) a b c := by
  have hc : ∀ x, Continuous fun z ↦ f z x := fun x ↦ (continuous_coord x).comp hf
  have hd : ∀ x, Continuous fun z ↦ g z x := fun x ↦ (continuous_coord x).comp hg
  simp only [logitD2, u, v, w]
  refine continuous_finsetSum _ fun i _ ↦ ?_
  exact ((((hd _).add (hd _)).pow 2).mul (hc _)).add
    (((continuous_const.mul ((hc _).add (hc _))).mul ((hd _).add (hd _))).mul (hd _))

/-- Auxiliary lemma for `cor:qual` (Qualitative positivity suffices). -/
lemma continuous_marginD1 (hf : Continuous f) (hg : Continuous g) (p : G × G) (c : G) :
    Continuous fun z ↦ marginD1 (f z) (g z) p c :=
  (continuous_logitD1 hf hg _ _ _).sub (continuous_logitD1 hf hg _ _ _)

/-- Auxiliary lemma for `cor:qual` (Qualitative positivity suffices). -/
lemma continuous_marginD2 (hf : Continuous f) (hg : Continuous g) (p : G × G) (c : G) :
    Continuous fun z ↦ marginD2 (f z) (g z) p c :=
  (continuous_logitD2 hf hg _ _ _).sub (continuous_logitD2 hf hg _ _ _)

end Cont

/-! ## Tangent directions of a family of KKT points are orthogonal to it -/

/-- At a KKT point with uniform multiplier and active margins `1`, `‖θ‖² = 3μ₀|𝒜|/2`; in
particular all points of a family of such points have the same norm `R`.
Used for `cor:qual` (Qualitative positivity suffices). -/
lemma norm_sq_eq_of_kkt {μ₀ : ℝ} {A : Finset ((G × G) × G)} {θ : Param G m}
    (h1 : ∀ x ∈ A, margin θ x.1 x.2 = 1)
    (hkkt : ∀ h, μ₀ * ∑ x ∈ A, marginD1 θ h x.1 x.2 = 2 * inner ℝ θ h) :
    ‖θ‖ ^ 2 = 3 * μ₀ * A.card / 2 := by
  have := three_mul_card_eq h1 hkkt; linarith

/-- The velocity of a curve of KKT points (uniform multiplier `μ₀` on `𝒜`, active margins `1`)
is orthogonal to its base point. Used for `cor:qual` (Qualitative positivity suffices). -/
lemma inner_eq_zero_of_kkt_curve {μ₀ : ℝ} {A : Finset ((G × G) × G)} {γ : ℝ → Param G m}
    {v : Param G m} (hγ : HasDerivAt γ v 0)
    (hK : ∀ᶠ t in 𝓝 0, (∀ x ∈ A, margin (γ t) x.1 x.2 = 1) ∧
      ∀ h, μ₀ * ∑ x ∈ A, marginD1 (γ t) h x.1 x.2 = 2 * inner ℝ (γ t) h) :
    inner ℝ (γ 0) v = 0 := by
  have h1 : HasDerivAt (fun t ↦ ‖γ t‖ ^ 2) (2 * inner ℝ (γ 0) v) 0 := by
    have := hγ.norm_sq
    simpa using this
  have h2 : HasDerivAt (fun t ↦ ‖γ t‖ ^ 2) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (3 * μ₀ * A.card / 2)).congr_of_eventuallyEq
      (hK.mono fun t ht ↦ norm_sq_eq_of_kkt ht.1 ht.2)
  have := h1.unique h2
  linarith

/-- For a family `Φ : F → Θ_m` differentiable at `q`, every vector of `range DΦ(q)` is the
velocity of a curve in the family: `t ↦ Φ(q + t w)`.
Used for `cor:qual` (Qualitative positivity suffices). -/
lemma tangentCurve_of_hasFDerivAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Φ : F → Param G m} {D : F →L[ℝ] Param G m} {q : F} (hΦ : HasFDerivAt Φ D q) (w : F) :
    HasDerivAt (fun t : ℝ ↦ Φ (q + t • w)) (D w) 0 ∧ Φ (q + (0 : ℝ) • w) = Φ q ∧
      ∀ t : ℝ, Φ (q + t • w) ∈ Set.range Φ := by
  refine ⟨?_, by simp, fun t ↦ ⟨_, rfl⟩⟩
  have h : HasDerivAt (fun t : ℝ ↦ q + t • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add q
  have hΦ' : HasFDerivAt Φ D (q + (0 : ℝ) • w) := by simpa using hΦ
  exact hΦ'.comp_hasDerivAt (0 : ℝ) h

/-! ## The corollary -/

/-- The nonnegative form of the proof of `cor:qual`: `xᵀΓ(θ_p)x + ‖Π_p x‖²`. -/
def corQG {P : Type*} (μ₀ : ℝ) (A : Finset ((G × G) × G)) (Φ : P → Param G m)
    (T : P → Submodule ℝ (Param G m)) (p : P) (x : Param G m) : ℝ :=
  Gform μ₀ A (Φ p) x + ‖(Submodule.span ℝ {Φ p} ⊔ T p).starProjection x‖ ^ 2

/-- Auxiliary lemma for `cor:qual` (Qualitative positivity suffices). -/
lemma continuous_Hform_comp {P : Type*} [TopologicalSpace P] (μ₀ : ℝ)
    (A : Finset ((G × G) × G)) {Φ : P → Param G m} (hΦc : Continuous Φ) :
    Continuous fun z : P × Param G m ↦ Hform μ₀ A (Φ z.1) z.2 := by
  have hD : ∀ k : (G × G) × G, Continuous fun z : P × Param G m ↦ marginD2 (Φ z.1) z.2 k.1 k.2 :=
    fun k ↦ continuous_marginD2 (hΦc.comp continuous_fst) continuous_snd k.1 k.2
  have hn : Continuous fun z : P × Param G m ↦ 2 * ‖z.2‖ ^ 2 :=
    continuous_const.mul (continuous_snd.norm.pow 2)
  have hs : Continuous fun z : P × Param G m ↦ 2 * μ₀ * ∑ k ∈ A, marginD2 (Φ z.1) z.2 k.1 k.2 :=
    continuous_const.mul (continuous_finsetSum A fun k _ ↦ hD k)
  exact hn.sub hs

/-- Auxiliary lemma for `cor:qual` (Qualitative positivity suffices). -/
lemma continuous_corQG {P : Type*} [TopologicalSpace P] (μ₀ : ℝ)
    (A : Finset ((G × G) × G)) {Φ : P → Param G m} (hΦc : Continuous Φ)
    (T : P → Submodule ℝ (Param G m))
    (hProj : Continuous fun p ↦ (Submodule.span ℝ {Φ p} ⊔ T p).starProjection) :
    Continuous fun z : P × Param G m ↦ corQG μ₀ A Φ T z.1 z.2 := by
  have hD : ∀ k : (G × G) × G, Continuous fun z : P × Param G m ↦ marginD1 (Φ z.1) z.2 k.1 k.2 :=
    fun k ↦ continuous_marginD1 (hΦc.comp continuous_fst) continuous_snd k.1 k.2
  have hJ : ∀ k : (G × G) × G, Continuous fun z : P × Param G m ↦ Jrow A (Φ z.1) z.2 k :=
    fun k ↦ (hD k).sub ((continuous_finsetSum A fun y _ ↦ hD y).div_const _)
  have hG : Continuous fun z : P × Param G m ↦ Gform μ₀ A (Φ z.1) z.2 :=
    continuous_const.mul (continuous_finsetSum A fun k _ ↦ (hJ k).pow 2)
  have hP : Continuous fun z : P × Param G m ↦
      ‖(Submodule.span ℝ {Φ z.1} ⊔ T z.1).starProjection z.2‖ ^ 2 :=
    ((hProj.comp continuous_fst).clm_apply continuous_snd).norm.pow 2
  exact hG.add hP

/-- **Corollary `cor:qual` (Qualitative positivity suffices).** Let `P` be compact, `p ↦ θ_p`
continuous, and `p ↦ Π_p` (orthogonal projection onto `span(θ_p, T_p)`) continuous, for a family
of KKT points with uniform multiplier `μ₀` on `𝒜` and active margins `1`, whose tangent
directions `T_p` are velocities of curves of such points. If the pointwise second-order
condition holds, there are `c₀, a > 0` such that for every `C ∈ (0, 2/c₀]`,
`Q_p(h) ≥ a‖h‖² − (c₀/R²)⟪θ_p, h⟫²` (`R = ‖θ_p‖`) for all `p` and all `h ⟂ T_p`. -/
theorem qualitative_positivity {P : Type*} [TopologicalSpace P] [CompactSpace P]
    {μ₀ : ℝ} (hμ : 0 < μ₀) {A : Finset ((G × G) × G)} (hA : A.Nonempty)
    (Φ : P → Param G m) (hΦc : Continuous Φ) (T : P → Submodule ℝ (Param G m))
    (h1 : ∀ p, ∀ x ∈ A, margin (Φ p) x.1 x.2 = 1)
    (hkkt : ∀ p h, μ₀ * ∑ x ∈ A, marginD1 (Φ p) h x.1 x.2 = 2 * inner ℝ (Φ p) h)
    (hT : ∀ p, ∀ v ∈ T p, ∃ γ : ℝ → Param G m, γ 0 = Φ p ∧ HasDerivAt γ v 0 ∧
      ∀ᶠ t in 𝓝 0, (∀ x ∈ A, margin (γ t) x.1 x.2 = 1) ∧
        ∀ h, μ₀ * ∑ x ∈ A, marginD1 (γ t) h x.1 x.2 = 2 * inner ℝ (γ t) h)
    (hProj : Continuous fun p ↦ (Submodule.span ℝ {Φ p} ⊔ T p).starProjection)
    (hsoc : ∀ p, ∀ x ∈ (Submodule.span ℝ {Φ p} ⊔ T p)ᗮ, x ≠ 0 →
      (∀ k ∈ A, Jrow A (Φ p) x k = 0) → 0 < Hform μ₀ A (Φ p) x) :
    ∃ c₀ a : ℝ, 0 < c₀ ∧ 0 < a ∧ ∀ C : ℝ, 0 < C → C ≤ 2 / c₀ → ∀ p, ∀ h : Param G m,
      (∀ v ∈ T p, inner ℝ h v = 0) →
        a * ‖h‖ ^ 2 - c₀ / ‖Φ p‖ ^ 2 * inner ℝ (Φ p) h ^ 2 ≤ Qform μ₀ C A (Φ p) h := by
  let QH : P → Param G m → ℝ := fun p x ↦ Hform μ₀ A (Φ p) x
  let QG : P → Param G m → ℝ := corQG μ₀ A Φ T
  have hHc : Continuous fun z : P × Param G m ↦ QH z.1 z.2 := continuous_Hform_comp μ₀ A hΦc
  have hGc : Continuous fun z : P × Param G m ↦ QG z.1 z.2 := continuous_corQG μ₀ A hΦc T hProj
  have hGnn : ∀ p x, 0 ≤ QG p x := fun p x ↦
    add_nonneg (Gform_nonneg hμ.le A _ _) (sq_nonneg _)
  -- positivity on the zero set of `QG`
  have hpos : ∀ p x, ‖x‖ = 1 → QG p x = 0 → 0 < QH p x := by
    intro p x hx hz
    have hG0 : Gform μ₀ A (Φ p) x = 0 :=
      le_antisymm (by
        have := sq_nonneg ‖(Submodule.span ℝ {Φ p} ⊔ T p).starProjection x‖
        simp only [QG, corQG] at hz; linarith)
        (Gform_nonneg hμ.le A _ _)
    have hP0 : ‖(Submodule.span ℝ {Φ p} ⊔ T p).starProjection x‖ ^ 2 = 0 :=
      le_antisymm (by have := Gform_nonneg hμ.le A (Φ p) x; simp only [QG, corQG] at hz; linarith)
        (sq_nonneg _)
    have hxN : x ∈ (Submodule.span ℝ {Φ p} ⊔ T p)ᗮ := by
      rw [← Submodule.starProjection_apply_eq_zero_iff]
      simpa using hP0
    have hJ : ∀ k ∈ A, Jrow A (Φ p) x k = 0 := by
      have hs : ∑ k ∈ A, Jrow A (Φ p) x k ^ 2 = 0 := by
        rcases mul_eq_zero.1 hG0 with h | h
        · exact absurd h hμ.ne'
        · exact h
      intro k hk
      exact pow_eq_zero_iff (two_ne_zero) |>.1 <|
        (sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).1 hs k hk
    exact hsoc p x hxN (by rintro rfl; simp at hx) hJ
  obtain ⟨c, a, hc, ha, hfin⟩ := finsler_uniform QH QG hHc hGc hGnn hpos
  set c₀ := c + 1
  have hc₀ : 0 < c₀ := by positivity
  -- the bound for all vectors, by homogeneity
  have hall : ∀ p (h : Param G m), a * ‖h‖ ^ 2 ≤ QH p h + c₀ * QG p h := by
    intro p h
    rcases eq_or_ne h 0 with rfl | hh
    · simp [QH, QG, corQG, Gform, Jrow, Hform, marginD2_zero_right, marginD1_zero_right]
    have hn : ‖h‖ ≠ 0 := norm_ne_zero_iff.2 hh
    set x := ‖h‖⁻¹ • h
    have hx : ‖x‖ = 1 := by simp [x, norm_smul, hn]
    have hhx : h = ‖h‖ • x := by simp [x, smul_smul, hn]
    have h1' := hfin p x hx
    have h2 : c * QG p x ≤ c₀ * QG p x := by
      have := hGnn p x; simp only [c₀]; nlinarith
    have hQH : QH p h = ‖h‖ ^ 2 * QH p x := by
      have := Hform_smul μ₀ A (Φ p) x ‖h‖
      rw [← hhx] at this; exact this
    have hQG : QG p h = ‖h‖ ^ 2 * QG p x := by
      have e1 := Gform_smul μ₀ A (Φ p) x ‖h‖
      rw [← hhx] at e1
      have e2 : ‖(Submodule.span ℝ {Φ p} ⊔ T p).starProjection h‖ ^ 2
          = ‖h‖ ^ 2 * ‖(Submodule.span ℝ {Φ p} ⊔ T p).starProjection x‖ ^ 2 := by
        conv_lhs => rw [hhx]
        rw [map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      simp only [QG, corQG]; rw [e1, e2]; ring
    rw [hQH, hQG]
    have := mul_le_mul_of_nonneg_left (h1'.trans (by linarith : QH p x + c * QG p x ≤
      QH p x + c₀ * QG p x)) (sq_nonneg ‖h‖)
    nlinarith
  refine ⟨c₀, a, hc₀, ha, fun C hC hCc p h hhT ↦ ?_⟩
  -- `θ_p ⟂ T_p`
  have hθT : ∀ v ∈ T p, inner ℝ (Φ p) v = 0 := by
    intro v hv
    obtain ⟨γ, hγ0, hγ, hK'⟩ := hT p v hv
    rw [← hγ0]; exact inner_eq_zero_of_kkt_curve hγ hK'
  -- the norm is positive
  have hR2 : ‖Φ p‖ ^ 2 = 3 * μ₀ * A.card / 2 := norm_sq_eq_of_kkt (h1 p) (hkkt p)
  have hcard : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hRpos : 0 < ‖Φ p‖ ^ 2 := by rw [hR2]; positivity
  have hRne : ‖Φ p‖ ≠ 0 := fun h0 ↦ by rw [h0] at hRpos; simp at hRpos
  -- `Π_p h = ⟪θ_p,h⟫/R² θ_p` for `h ⟂ T_p`
  have hproj : (Submodule.span ℝ {Φ p} ⊔ T p).starProjection h
      = (inner ℝ (Φ p) h / ‖Φ p‖ ^ 2) • Φ p := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ ?_
    · exact Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
    · intro w hw
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hw
      obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hy
      have hzT := hhT z hz
      have hθz := hθT z hz
      rw [inner_add_right, inner_sub_left, inner_sub_left]
      simp only [inner_smul_left, inner_smul_right, conj_trivial, real_inner_self_eq_norm_sq, hzT,
        hθz]
      rw [real_inner_comm h (Φ p)]
      field_simp
      ring
  have hprojn : ‖(Submodule.span ℝ {Φ p} ⊔ T p).starProjection h‖ ^ 2
      = inner ℝ (Φ p) h ^ 2 / ‖Φ p‖ ^ 2 := by
    rw [hproj, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    field_simp
  -- assemble
  have hb := hall p h
  simp only [QH, QG, corQG] at hb
  rw [hprojn] at hb
  have hGn := Gform_nonneg hμ.le A (Φ p) h
  have h2C : c₀ ≤ 2 / C := by
    rw [le_div_iff₀ hC]; rw [le_div_iff₀ hc₀] at hCc; linarith
  rw [Qform_eq_Hform_add]
  have : c₀ * Gform μ₀ A (Φ p) h ≤ 2 / C * Gform μ₀ A (Φ p) h :=
    mul_le_mul_of_nonneg_right h2C hGn
  have e : c₀ / ‖Φ p‖ ^ 2 * inner ℝ (Φ p) h ^ 2 = c₀ * (inner ℝ (Φ p) h ^ 2 / ‖Φ p‖ ^ 2) := by
    ring
  rw [e]
  nlinarith

end O56

end MAIS05
