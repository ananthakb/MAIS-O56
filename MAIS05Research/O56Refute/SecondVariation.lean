module

public import MAIS05Research.O56Refute.Bridge
public import MAIS05Research.O56Refute.SphereHessian

/-!
# O56 refutation: the second variation of `F_C` (paper `lem:23`)

Paper, Lemma `lem:23` (*Second variation of `F_C`*): let `θ` be a KKT point with uniform
multiplier `μ₀` on `𝒜` and `q_k(θ) = 1` for `k ∈ 𝒜`. Then

1. `F_C(θ) = |μ|` (`FC_eq_of_active`);
2. `∇F_C(θ) = 2θ` (`hasGradientAt_FC`);
3. on the sphere `{‖·‖ = ‖θ‖}` the Riemannian Hessian of `F_C` at `θ` is `−K_C` on `θ^⟂`
   (`sphereHess_FC`);
4. `K_C θ = −2θ` (already in Lean: `Qform_add_smul_self`, `Bridge.lean`);
5. if `θ = Φ(p)` lies on a `C¹` family of such points, `K_C(p) DΦ(p) = 0`
   (`KCbil_fderiv_eq_zero`);
6. the cubic upper expansion `(eq:FCexp)` (already in Lean: `FC_expansion`, `MorseBott.lean`).

Conventions (as in the rest of the development). Margins are cubic forms and
`q_k(θ + h) = q_k(θ) + D₁q_k(θ,h) + D₂q_k(θ,h) + q_k(h)` exactly (`margin_add`). We prove here
that `D₁q_k(θ, ·)` *is* the Fréchet derivative of `q_k` at `θ` (`hasFDerivAt_margin`), so the
KKT equation `2θ = μ₀ Σ_𝒜 ∇q_k(θ)` is the hypothesis `hkkt` below
(`kkt_iff_hasGradientAt`). The quadratic form `Q(h) = hᵀK_C h` is `Qform`
(`Q(h) = 2‖h‖² − 2μ₀ Σ_𝒜 D₂q_k(θ,h) + (2μ₀/C) Σ_𝒜 (D₁q_k − D̄₁)²`, i.e. `K_C = H + (2/C)Γ`),
and the symmetric bilinear form `⟨h, K_C k⟩` is its polarization `KCbil`. The Riemannian
Hessian on the sphere is `sphereHess` (second derivative along great circles,
`SphereHessian.lean`).
-/

@[expose] public noncomputable section

open Finset Filter Topology Metric

set_option linter.unusedSectionVars false

namespace MAIS05

namespace O56

/-! ## 1. A remainder criterion for Fréchet derivatives -/

/-- Auxiliary lemma for `lem:23` (Second variation of `F_C`). -/
lemma hasFDerivAt_of_sq_remainder {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {L : E →L[ℝ] ℝ} {x : E} {K : ℝ}
    (h : ∀ k, ‖k‖ ≤ 1 → |f (x + k) - f x - L k| ≤ K * ‖k‖ ^ 2) : HasFDerivAt f L x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  have hK1 : (0 : ℝ) < |K| + 1 := by positivity
  filter_upwards [ball_mem_nhds (0 : E) (lt_min one_pos (div_pos hc hK1))] with k hk
  rw [mem_ball_zero_iff] at hk
  have hk1 : ‖k‖ ≤ 1 := (hk.trans_le (min_le_left _ _)).le
  have hk2 : ‖k‖ ≤ c / (|K| + 1) := (hk.trans_le (min_le_right _ _)).le
  have hk3 : (|K| + 1) * ‖k‖ ≤ c := by rwa [le_div_iff₀ hK1, mul_comm] at hk2
  rw [Real.norm_eq_abs]
  have hn := norm_nonneg k
  calc |f (x + k) - f x - L k| ≤ K * ‖k‖ ^ 2 := h k hk1
    _ ≤ (|K| + 1) * ‖k‖ * ‖k‖ := by nlinarith [le_abs_self K]
    _ ≤ c * ‖k‖ := by gcongr

variable {G : Type} [Group G] [Fintype G] {m : ℕ}

/-! ## 2. Margins are differentiable, with derivative `D₁` -/

/-- `h ↦ D₁q_{p,c}(θ, h)` as a continuous linear map. -/
def marginD1L (θ : Param G m) (p : G × G) (c : G) : Param G m →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun h ↦ marginD1 θ h p c
      map_add' := fun h₁ h₂ ↦ marginD1_add θ h₁ h₂ p c
      map_smul' := fun s h ↦ by simp [marginD1_smul] }

@[simp] lemma marginD1L_apply (θ h : Param G m) (p : G × G) (c : G) :
    marginD1L θ p c h = marginD1 θ h p c := rfl

/-- **The linear term of the exact expansion is the derivative:** `Dq_k(θ) = D₁q_k(θ, ·)`.
Used for `lem:23` (Second variation of `F_C`). -/
theorem hasFDerivAt_margin (θ : Param G m) (p : G × G) (c : G) :
    HasFDerivAt (fun θ ↦ margin θ p c) (marginD1L θ p c) θ := by
  refine hasFDerivAt_of_sq_remainder (K := 24 * m * ‖θ‖ + 8 * m) fun k hk ↦ ?_
  have e : margin (θ + k) p c - margin θ p c - marginD1L θ p c k
      = marginD2 θ k p c + margin k p c := by
    rw [marginD1L_apply, margin_add]; ring
  rw [e]
  have h2 := abs_marginD2_le θ k p c
  have h3 := abs_margin_le k p c
  have hk3 : ‖k‖ ^ 3 ≤ ‖k‖ ^ 2 := pow_le_pow_of_le_one (norm_nonneg k) hk (by norm_num)
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  calc _ ≤ |marginD2 θ k p c| + |margin k p c| := abs_add_le _ _
    _ ≤ 24 * m * (‖θ‖ * ‖k‖ ^ 2) + 8 * m * ‖k‖ ^ 2 := by
        gcongr; exact h3.trans (by gcongr)
    _ = _ := by ring

/-- The KKT equation with uniform multiplier, `2θ = μ₀ Σ_{k ∈ 𝒜} ∇q_k(θ)`, is equivalent to the
form `μ₀ Σ_𝒜 D₁q_k(θ, h) = 2⟪θ, h⟫` used throughout the development.
Used for `lem:23` (Second variation of `F_C`). -/
theorem kkt_iff_hasGradientAt (μ₀ : ℝ) (A : Finset ((G × G) × G)) (θ : Param G m) :
    (∀ h, μ₀ * ∑ x ∈ A, marginD1 θ h x.1 x.2 = 2 * inner ℝ θ h) ↔
      HasGradientAt (fun θ' ↦ μ₀ * ∑ x ∈ A, margin θ' x.1 x.2) ((2 : ℝ) • θ) θ := by
  have hd : HasFDerivAt (fun θ' ↦ μ₀ * ∑ x ∈ A, margin θ' x.1 x.2)
      (μ₀ • ∑ x ∈ A, marginD1L θ x.1 x.2) θ :=
    (HasFDerivAt.fun_sum fun x _ ↦ hasFDerivAt_margin θ x.1 x.2).const_mul μ₀
  rw [hasGradientAt_iff_hasFDerivAt]
  constructor
  · intro hk
    refine hd.congr_fderiv ?_
    ext h
    simp [hk h]
  · intro hg h
    have := congrArg (fun L : Param G m →L[ℝ] ℝ ↦ L h) (hd.unique hg)
    simpa [inner_smul_left] using this

/-! ## 3. Value and gradient of `F_C` at the point -/

/-- **`lem:23`, value:** `F_C(θ) = |μ| = μ₀|𝒜|` when all active margins equal `1`. -/
theorem FC_eq_of_active {μ₀ C : ℝ} {A : Finset ((G × G) × G)} {θ : Param G m}
    (h1 : ∀ x ∈ A, margin θ x.1 x.2 = 1) : FC μ₀ C A θ = μ₀ * A.card := by
  have hsum : ∑ x ∈ A, margin θ x.1 x.2 = A.card := by
    rw [sum_congr rfl h1, sum_const, nsmul_one]
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp [FC]
  have hbar : qbarA A θ = 1 := by
    rw [qbarA, hsum, div_self (by exact_mod_cast hA.card_pos.ne')]
  have hpen : ∑ x ∈ A, (margin θ x.1 x.2 - qbarA A θ) ^ 2 = 0 :=
    sum_eq_zero fun x hx ↦ by rw [h1 x hx, hbar]; ring
  rw [FC, hsum, hpen, mul_zero, sub_zero]

/-- **`lem:23`, gradient:** at a KKT point with uniform multiplier `μ₀` on `𝒜` and active
margins `1`, `∇F_C(θ) = 2θ`. -/
theorem hasGradientAt_FC {μ₀ C : ℝ} {A : Finset ((G × G) × G)} (hA : A.Nonempty)
    {θ : Param G m} (h1 : ∀ x ∈ A, margin θ x.1 x.2 = 1)
    (hkkt : ∀ h, μ₀ * ∑ x ∈ A, marginD1 θ h x.1 x.2 = 2 * inner ℝ θ h) :
    HasGradientAt (FC μ₀ C A) ((2 : ℝ) • θ) θ := by
  have hq : ∀ x : (G × G) × G, HasFDerivAt (fun θ ↦ margin θ x.1 x.2) (marginD1L θ x.1 x.2) θ :=
    fun x ↦ hasFDerivAt_margin θ x.1 x.2
  have hsum := HasFDerivAt.fun_sum (u := A) fun x _ ↦ hq x
  have hbar : HasFDerivAt (qbarA (m := m) A) ((A.card : ℝ)⁻¹ • ∑ x ∈ A, marginD1L θ x.1 x.2)
      θ := by
    have := hsum.mul_const ((A.card : ℝ)⁻¹)
    have e : (qbarA (m := m) A) = fun a ↦ (∑ x ∈ A, margin a x.1 x.2) * (A.card : ℝ)⁻¹ := by
      funext a; simp [qbarA, div_eq_mul_inv]
    rw [e]; exact this
  have hcard : (A.card : ℝ) ≠ 0 := by exact_mod_cast hA.card_pos.ne'
  have hb1 : qbarA A θ = 1 := by
    rw [qbarA, sum_congr rfl h1, sum_const, nsmul_one, div_self hcard]
  have hpen : HasFDerivAt (fun a ↦ ∑ x ∈ A, (margin a x.1 x.2 - qbarA A a) ^ 2)
      (0 : Param G m →L[ℝ] ℝ) θ := by
    have := HasFDerivAt.fun_sum (u := A) (A' := fun _ ↦ (0 : Param G m →L[ℝ] ℝ)) fun x hx ↦
      (((hq x).fun_sub hbar).pow 2).congr_fderiv (by simp [h1 x hx, hb1])
    simpa using this
  have hF : HasFDerivAt (FC μ₀ C A) _ θ := (hsum.const_mul μ₀).sub (hpen.const_mul (μ₀ / C))
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hF.congr_fderiv ?_
  ext h
  simp [hkkt h]

/-! ## 4. The Riemannian Hessian on the sphere is `−K_C` -/

/-- The values of a logit on the plane spanned by `θ` and `v`.
Used for `lem:23` (Second variation of `F_C`). -/
lemma logit_smul_add_smul (α β : ℝ) (θ v : Param G m) (a b c : G) :
    logit .quad (α • θ + β • v) a b c = α ^ 3 * logit .quad θ a b c
      + α ^ 2 * β * logitD1 θ v a b c + α * β ^ 2 * logitD2 θ v a b c
      + β ^ 3 * logit .quad v a b c := by
  simp only [logit, logitD1, logitD2, Activation.fn_quad, u_add, v_add, w_add, u_smul, v_smul,
    w_smul, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  ring

/-- Auxiliary lemma for `lem:23` (Second variation of `F_C`). -/
lemma margin_smul_add_smul (α β : ℝ) (θ v : Param G m) (p : G × G) (c : G) :
    margin (α • θ + β • v) p c = α ^ 3 * margin θ p c + α ^ 2 * β * marginD1 θ v p c
      + α * β ^ 2 * marginD2 θ v p c + β ^ 3 * margin v p c := by
  simp only [margin, logitVec, marginD1, marginD2, logit_smul_add_smul]
  ring

/-- The derivative of `t ↦ a c³ + b c² s + d c s² + e s³`, `c = cos(tω)`, `s = sin(tω)`. -/
def trigCubic1 (a b d e ω t : ℝ) : ℝ :=
  ω * (-3 * a * Real.cos (t * ω) ^ 2 * Real.sin (t * ω)
    + b * (Real.cos (t * ω) ^ 3 - 2 * Real.cos (t * ω) * Real.sin (t * ω) ^ 2)
    + d * (2 * Real.cos (t * ω) ^ 2 * Real.sin (t * ω) - Real.sin (t * ω) ^ 3)
    + 3 * e * Real.cos (t * ω) * Real.sin (t * ω) ^ 2)

/-- Auxiliary lemma for `lem:23` (Second variation of `F_C`). -/
lemma hasDerivAt_trigCubic (a b d e ω t : ℝ) :
    HasDerivAt (fun t ↦ a * Real.cos (t * ω) ^ 3 + b * (Real.cos (t * ω) ^ 2 * Real.sin (t * ω))
      + d * (Real.cos (t * ω) * Real.sin (t * ω) ^ 2) + e * Real.sin (t * ω) ^ 3)
      (trigCubic1 a b d e ω t) t := by
  have hc : HasDerivAt (fun t ↦ Real.cos (t * ω)) (-Real.sin (t * ω) * ω) t := by
    simpa using (hasDerivAt_mul_const ω).cos (x := t)
  have hs : HasDerivAt (fun t ↦ Real.sin (t * ω)) (Real.cos (t * ω) * ω) t := by
    simpa using (hasDerivAt_mul_const ω).sin (x := t)
  have := ((((hc.fun_pow 3).const_mul a).add (((hc.fun_pow 2).fun_mul hs).const_mul b)).add
    ((hc.fun_mul (hs.fun_pow 2)).const_mul d)).add ((hs.fun_pow 3).const_mul e)
  refine this.congr_deriv ?_
  simp only [trigCubic1]
  push_cast
  ring

/-- Auxiliary lemma for `lem:23` (Second variation of `F_C`). -/
lemma hasDerivAt_trigCubic1 (a b d e ω : ℝ) :
    HasDerivAt (trigCubic1 a b d e ω) (ω ^ 2 * (2 * d - 3 * a)) 0 := by
  have hc : HasDerivAt (fun t ↦ Real.cos (t * ω)) (-Real.sin (0 * ω) * ω) 0 :=
    (hasDerivAt_mul_const ω).cos
  have hs : HasDerivAt (fun t ↦ Real.sin (t * ω)) (Real.cos (0 * ω) * ω) 0 :=
    (hasDerivAt_mul_const ω).sin
  have := ((((((hc.fun_pow 2).fun_mul hs).const_mul (-3 * a)).add
    (((hc.fun_pow 3).sub ((hc.fun_mul (hs.fun_pow 2)).const_mul 2)).const_mul b)).add
    ((((hc.fun_pow 2).fun_mul hs).const_mul 2).sub (hs.fun_pow 3) |>.const_mul d)).add
    (((hc.fun_mul (hs.fun_pow 2))).const_mul (3 * e))).const_mul ω
  refine (this.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
  · simp only [trigCubic1, Pi.add_apply, Pi.sub_apply]; ring
  · simp
    ring

/-- Second derivative at `0` of a penalized sum `μ₀ Σ g_i − (μ₀/C) Σ (g_i − ḡ)²` of functions
that all take the value `1` at `0`. Used for `lem:23` (Second variation of `F_C`). -/
lemma deriv_deriv_penalized {ι : Type*} (A : Finset ι) (hA : A.Nonempty) (μ₀ C : ℝ)
    (g g1 : ι → ℝ → ℝ) (g2 : ι → ℝ) (hg : ∀ i t, HasDerivAt (g i) (g1 i t) t)
    (hg1 : ∀ i, HasDerivAt (g1 i) (g2 i) 0) (h0 : ∀ i ∈ A, g i 0 = 1) :
    deriv (deriv fun t ↦ μ₀ * ∑ i ∈ A, g i t
        - μ₀ / C * ∑ i ∈ A, (g i t - (∑ j ∈ A, g j t) / A.card) ^ 2) 0
      = μ₀ * ∑ i ∈ A, g2 i
        - 2 * μ₀ / C * ∑ i ∈ A, (g1 i 0 - (∑ j ∈ A, g1 j 0) / A.card) ^ 2 := by
  set n : ℝ := (A.card : ℝ)
  have hn : n ≠ 0 := by simp only [n]; exact_mod_cast hA.card_pos.ne'
  have hgb : ∀ t, HasDerivAt (fun t ↦ (∑ j ∈ A, g j t) / n) ((∑ j ∈ A, g1 j t) / n) t :=
    fun t ↦ (HasDerivAt.fun_sum fun j _ ↦ hg j t).div_const n
  have hgb1 : HasDerivAt (fun t ↦ (∑ j ∈ A, g1 j t) / n) ((∑ j ∈ A, g2 j) / n) 0 :=
    (HasDerivAt.fun_sum fun j _ ↦ hg1 j).div_const n
  set Φ1 : ℝ → ℝ := fun t ↦ μ₀ * ∑ i ∈ A, g1 i t - μ₀ / C * ∑ i ∈ A,
    (2 * (g i t - (∑ j ∈ A, g j t) / n) * (g1 i t - (∑ j ∈ A, g1 j t) / n))
  have hΦ : ∀ t, HasDerivAt (fun t ↦ μ₀ * ∑ i ∈ A, g i t
      - μ₀ / C * ∑ i ∈ A, (g i t - (∑ j ∈ A, g j t) / n) ^ 2) (Φ1 t) t := by
    intro t
    have hsq : ∀ i, HasDerivAt (fun t ↦ (g i t - (∑ j ∈ A, g j t) / n) ^ 2)
        (2 * (g i t - (∑ j ∈ A, g j t) / n) * (g1 i t - (∑ j ∈ A, g1 j t) / n)) t := fun i ↦
      (((hg i t).fun_sub (hgb t)).fun_pow 2).congr_deriv (by push_cast; ring)
    exact ((HasDerivAt.fun_sum fun i _ ↦ hg i t).const_mul μ₀).sub
      ((HasDerivAt.fun_sum fun i _ ↦ hsq i).const_mul (μ₀ / C))
  rw [show (deriv fun t ↦ μ₀ * ∑ i ∈ A, g i t
      - μ₀ / C * ∑ i ∈ A, (g i t - (∑ j ∈ A, g j t) / n) ^ 2) = Φ1 from
    funext fun t ↦ (hΦ t).deriv]
  have hbar0 : (∑ j ∈ A, g j 0) / n = 1 := by
    rw [sum_congr rfl h0, sum_const, nsmul_one, div_self hn]
  have hΦ1 : HasDerivAt Φ1 (μ₀ * ∑ i ∈ A, g2 i - μ₀ / C * ∑ i ∈ A,
      (2 * (g1 i 0 - (∑ j ∈ A, g1 j 0) / n) * (g1 i 0 - (∑ j ∈ A, g1 j 0) / n)
        + 2 * (g i 0 - (∑ j ∈ A, g j 0) / n) * (g2 i - (∑ j ∈ A, g2 j) / n))) 0 := by
    have hterm : ∀ i, HasDerivAt
        (fun t ↦ 2 * (g i t - (∑ j ∈ A, g j t) / n) * (g1 i t - (∑ j ∈ A, g1 j t) / n))
        (2 * (g1 i 0 - (∑ j ∈ A, g1 j 0) / n) * (g1 i 0 - (∑ j ∈ A, g1 j 0) / n)
          + 2 * (g i 0 - (∑ j ∈ A, g j 0) / n) * (g2 i - (∑ j ∈ A, g2 j) / n)) 0 := fun i ↦
      ((((hg i 0).fun_sub (hgb 0)).const_mul 2).fun_mul ((hg1 i).fun_sub hgb1)).congr_deriv
        (by ring)
    exact ((HasDerivAt.fun_sum fun i _ ↦ hg1 i).const_mul μ₀).sub
      ((HasDerivAt.fun_sum fun i _ ↦ hterm i).const_mul (μ₀ / C))
  rw [hΦ1.deriv, hbar0]
  have : ∀ i ∈ A, 2 * (g1 i 0 - (∑ j ∈ A, g1 j 0) / n) * (g1 i 0 - (∑ j ∈ A, g1 j 0) / n)
        + 2 * (g i 0 - 1) * (g2 i - (∑ j ∈ A, g2 j) / n)
      = 2 * (g1 i 0 - (∑ j ∈ A, g1 j 0) / n) ^ 2 := fun i hi ↦ by rw [h0 i hi]; ring
  rw [sum_congr rfl this, ← mul_sum]
  ring

/-- At a KKT point with uniform multiplier and active margins `1`: `3 μ₀ |𝒜| = 2 ‖θ‖²`.
Used for `lem:23` (Second variation of `F_C`). -/
lemma three_mul_card_eq {μ₀ : ℝ} {A : Finset ((G × G) × G)} {θ : Param G m}
    (h1 : ∀ x ∈ A, margin θ x.1 x.2 = 1)
    (hkkt : ∀ h, μ₀ * ∑ x ∈ A, marginD1 θ h x.1 x.2 = 2 * inner ℝ θ h) :
    3 * μ₀ * A.card = 2 * ‖θ‖ ^ 2 := by
  have := hkkt θ
  have e : ∑ x ∈ A, marginD1 θ θ x.1 x.2 = 3 * A.card := by
    have : ∀ x ∈ A, marginD1 θ θ x.1 x.2 = 3 := fun x hx ↦ by
      have := marginD1_add_smul_self θ 0 1 x.1 x.2
      rw [zero_add, one_smul] at this
      rw [this, h1 x hx]
      simp [marginD1, logitD1, u, v, w]
    rw [sum_congr rfl this, sum_const, nsmul_eq_mul]; ring
  rw [e, real_inner_self_eq_norm_sq] at this
  linarith

/-- Auxiliary lemma for `lem:23` (Second variation of `F_C`). -/
lemma marginD1_zero_right (θ : Param G m) (p : G × G) (c : G) : marginD1 θ 0 p c = 0 := by
  simpa using marginD1_smul θ 0 0 p c

/-- Auxiliary lemma for `lem:23` (Second variation of `F_C`). -/
lemma marginD2_zero_right (θ : Param G m) (p : G × G) (c : G) : marginD2 θ 0 p c = 0 := by
  simpa using marginD2_smul θ 0 0 p c

/-- **`lem:23`, Riemannian Hessian:** at a KKT point `θ` with uniform multiplier `μ₀` on `𝒜` and
active margins `1`, the Riemannian Hessian of `F_C` on the sphere `{‖·‖ = ‖θ‖}` is `−K_C` on
`θ^⟂`: `Hess_S F_C(θ)[v, v] = −Q(v) = −vᵀK_C v` for every `v ⊥ θ`. -/
theorem sphereHess_FC {μ₀ C : ℝ} (hμ : 0 < μ₀) {A : Finset ((G × G) × G)} (hA : A.Nonempty)
    {θ : Param G m} (h1 : ∀ x ∈ A, margin θ x.1 x.2 = 1)
    (hkkt : ∀ h, μ₀ * ∑ x ∈ A, marginD1 θ h x.1 x.2 = 2 * inner ℝ θ h) {v : Param G m}
    (hv : inner ℝ θ v = 0) : sphereHess (FC μ₀ C A) θ v = -Qform μ₀ C A θ v := by
  have hR := three_mul_card_eq h1 hkkt
  have hcard : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hθ : ‖θ‖ ≠ 0 := by
    intro h0; rw [h0] at hR; nlinarith [mul_pos hμ hcard]
  set ω := gcRate θ v
  set k := ‖θ‖ / ‖v‖
  -- `ω k = 1` unless `v = 0`
  have hkω : ∀ (f : Param G m → ℝ), f 0 = 0 → ω * k * f v = f v := by
    intro f hf
    rcases eq_or_ne v 0 with rfl | hv0
    · rw [hf, mul_zero]
    · have : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv0
      simp only [ω, k, gcRate]; field_simp
  have hkω2 : ∀ (f : Param G m → ℝ), f 0 = 0 → ω ^ 2 * k ^ 2 * f v = f v := by
    intro f hf
    have := hkω f hf
    calc ω ^ 2 * k ^ 2 * f v = ω * k * (ω * k * f v) := by ring
      _ = f v := by rw [this, this]
  -- each margin along the great circle is a trigonometric cubic
  set g : (G × G) × G → ℝ → ℝ := fun x t ↦ margin (greatCircle θ v t) x.1 x.2
  have hgform : ∀ x, g x = fun t ↦ margin θ x.1 x.2 * Real.cos (t * ω) ^ 3
      + (k * marginD1 θ v x.1 x.2) * (Real.cos (t * ω) ^ 2 * Real.sin (t * ω))
      + (k ^ 2 * marginD2 θ v x.1 x.2) * (Real.cos (t * ω) * Real.sin (t * ω) ^ 2)
      + (k ^ 3 * margin v x.1 x.2) * Real.sin (t * ω) ^ 3 := fun x ↦ by
    funext t
    simp only [g, greatCircle, margin_smul_add_smul]
    ring
  set g1 : (G × G) × G → ℝ → ℝ := fun x ↦ trigCubic1 (margin θ x.1 x.2)
    (k * marginD1 θ v x.1 x.2) (k ^ 2 * marginD2 θ v x.1 x.2) (k ^ 3 * margin v x.1 x.2) ω
  have hg : ∀ x t, HasDerivAt (g x) (g1 x t) t := fun x t ↦ by
    rw [hgform x]; exact hasDerivAt_trigCubic _ _ _ _ _ t
  have hg1 : ∀ x, HasDerivAt (g1 x) (ω ^ 2 * (2 * (k ^ 2 * marginD2 θ v x.1 x.2)
      - 3 * margin θ x.1 x.2)) 0 := fun x ↦ hasDerivAt_trigCubic1 _ _ _ _ _
  have h0 : ∀ x ∈ A, g x 0 = 1 := fun x hx ↦ by simp [g, h1 x hx]
  have hD := deriv_deriv_penalized A hA μ₀ C g g1 _ hg hg1 h0
  have hFC : (fun t ↦ FC μ₀ C A (greatCircle θ v t)) = fun t ↦ μ₀ * ∑ x ∈ A, g x t
      - μ₀ / C * ∑ x ∈ A, (g x t - (∑ j ∈ A, g j t) / A.card) ^ 2 := rfl
  rw [sphereHess, hFC, hD]
  -- evaluate at `t = 0`
  have hg10 : ∀ x, g1 x 0 = marginD1 θ v x.1 x.2 := fun x ↦ by
    have := hkω (fun h ↦ marginD1 θ h x.1 x.2) (marginD1_zero_right θ x.1 x.2)
    simp only [g1, trigCubic1, zero_mul, Real.cos_zero, Real.sin_zero]
    linear_combination this
  have hg2 : ∀ x ∈ A, ω ^ 2 * (2 * (k ^ 2 * marginD2 θ v x.1 x.2) - 3 * margin θ x.1 x.2)
      = 2 * marginD2 θ v x.1 x.2 - 3 * ω ^ 2 := fun x hx ↦ by
    have := hkω2 (fun h ↦ marginD2 θ h x.1 x.2) (marginD2_zero_right θ x.1 x.2)
    rw [h1 x hx]
    linear_combination 2 * this
  have hω2 : ω ^ 2 * (3 * μ₀ * A.card) = 2 * ‖v‖ ^ 2 := by
    rw [hR]; simp only [ω, gcRate]; field_simp
  simp only [hg10]
  rw [sum_congr rfl hg2, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, Qform]
  linear_combination (-1 : ℝ) * hω2

/-! ## 5. `K_C` annihilates the tangent space of a family of KKT points -/

/-- The symmetric bilinear form `⟨h, K_C k⟩`: the polarization of `Q(h) = hᵀ K_C h`. -/
def KCbil (μ₀ C : ℝ) (A : Finset ((G × G) × G)) (θ h k : Param G m) : ℝ :=
  (Qform μ₀ C A θ (h + k) - Qform μ₀ C A θ h - Qform μ₀ C A θ k) / 2

/-- The symmetric bilinear part of the quadratic logit term `D₂`. -/
def logitD2b (θ h k : Param G m) (a b c : G) : ℝ :=
  ∑ i, ((u h i a + v h i b) * (u k i a + v k i b) * w θ i c
    + (u θ i a + v θ i b) * (u h i a + v h i b) * w k i c
    + (u θ i a + v θ i b) * (u k i a + v k i b) * w h i c)

/-- The symmetric bilinear part of the quadratic margin term `D₂`. -/
def marginD2b (θ h k : Param G m) (p : G × G) (c : G) : ℝ :=
  logitD2b θ h k p.1 p.2 (p.1 * p.2) - logitD2b θ h k p.1 p.2 c

/-- Auxiliary lemma for `lem:23` (Second variation of `F_C`). -/
lemma marginD2_add (θ h k : Param G m) (p : G × G) (c : G) :
    marginD2 θ (h + k) p c = marginD2 θ h p c + marginD2 θ k p c + 2 * marginD2b θ h k p c := by
  have e : ∀ a b c : G, logitD2 θ (h + k) a b c
      = logitD2 θ h a b c + logitD2 θ k a b c + 2 * logitD2b θ h k a b c := fun a b c ↦ by
    simp only [logitD2, logitD2b, u_add, v_add, w_add, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    ring
  simp only [marginD2, marginD2b, e]
  ring

/-- Expansion of `D₁` in the base point: `D₁(θ + k, h) = D₁(θ, h) + 2 D₂b(θ; h, k) + D₂b(k; h, k)`.
Used for `lem:23` (Second variation of `F_C`). -/
lemma marginD1_add_left (θ k h : Param G m) (p : G × G) (c : G) :
    marginD1 (θ + k) h p c = marginD1 θ h p c + 2 * marginD2b θ h k p c + marginD2b k h k p c := by
  have e : ∀ a b c : G, logitD1 (θ + k) h a b c
      = logitD1 θ h a b c + 2 * logitD2b θ h k a b c + logitD2b k h k a b c := fun a b c ↦ by
    simp only [logitD1, logitD2b, u_add, v_add, w_add, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    ring
  simp only [marginD1, marginD2b, e]
  ring

/-- Auxiliary lemma for `lem:23` (Second variation of `F_C`). -/
lemma marginD2b_add_right (θ h k₁ k₂ : Param G m) (p : G × G) (c : G) :
    marginD2b θ h (k₁ + k₂) p c = marginD2b θ h k₁ p c + marginD2b θ h k₂ p c := by
  have e : ∀ a b c : G, logitD2b θ h (k₁ + k₂) a b c
      = logitD2b θ h k₁ a b c + logitD2b θ h k₂ a b c := fun a b c ↦ by
    simp only [logitD2b, u_add, v_add, w_add, ← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    ring
  simp only [marginD2b, e]
  ring

/-- Auxiliary lemma for `lem:23` (Second variation of `F_C`). -/
lemma marginD2b_smul_right (θ h k : Param G m) (s : ℝ) (p : G × G) (c : G) :
    marginD2b θ h (s • k) p c = s * marginD2b θ h k p c := by
  have e : ∀ a b c : G, logitD2b θ h (s • k) a b c = s * logitD2b θ h k a b c := fun a b c ↦ by
    simp only [logitD2b, u_smul, v_smul, w_smul, mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    ring
  simp only [marginD2b, e]
  ring

/-- Auxiliary lemma for `lem:23` (Second variation of `F_C`). -/
lemma abs_logitD2b_self_le (h k : Param G m) (a b c : G) :
    |logitD2b k h k a b c| ≤ 12 * m * (‖h‖ * ‖k‖ ^ 2) := by
  unfold logitD2b
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ i : Fin m, |(u h i a + v h i b) * (u k i a + v k i b) * w k i c
      + (u k i a + v k i b) * (u h i a + v h i b) * w k i c
      + (u k i a + v k i b) * (u k i a + v k i b) * w h i c| ≤ 12 * (‖h‖ * ‖k‖ ^ 2) := by
    intro i
    have h1 := abs_uv_le h i a b; have h2 := abs_uv_le k i a b
    have h3 := abs_w_le h i c; have h4 := abs_w_le k i c
    have n1 := norm_nonneg h; have n2 := norm_nonneg k
    have e1 : |(u h i a + v h i b) * (u k i a + v k i b) * w k i c|
        ≤ (2 * ‖h‖) * (2 * ‖k‖) * ‖k‖ := by rw [abs_mul, abs_mul]; gcongr
    have e2 : |(u k i a + v k i b) * (u h i a + v h i b) * w k i c|
        ≤ (2 * ‖k‖) * (2 * ‖h‖) * ‖k‖ := by rw [abs_mul, abs_mul]; gcongr
    have e3 : |(u k i a + v k i b) * (u k i a + v k i b) * w h i c|
        ≤ (2 * ‖k‖) * (2 * ‖k‖) * ‖h‖ := by rw [abs_mul, abs_mul]; gcongr
    calc _ ≤ _ := abs_add_three _ _ _
      _ ≤ _ := add_le_add (add_le_add e1 e2) e3
      _ = 12 * (‖h‖ * ‖k‖ ^ 2) := by ring
  calc ∑ i, _ ≤ ∑ _i : Fin m, 12 * (‖h‖ * ‖k‖ ^ 2) := sum_le_sum fun i _ ↦ hterm i
    _ = 12 * m * (‖h‖ * ‖k‖ ^ 2) := by simp; ring

/-- `k ↦ 2 D₂b(θ; h, k)` as a continuous linear map. -/
def marginD1DerivL (θ h : Param G m) (p : G × G) (c : G) : Param G m →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun k ↦ 2 * marginD2b θ h k p c
      map_add' := fun k₁ k₂ ↦ by rw [marginD2b_add_right]; ring
      map_smul' := fun s k ↦ by simp [marginD2b_smul_right]; ring }

/-- The derivative of `θ ↦ D₁q(θ, h)` is `k ↦ 2 D₂b(θ; h, k)`.
Used for `lem:23` (Second variation of `F_C`). -/
lemma hasFDerivAt_marginD1 (θ h : Param G m) (p : G × G) (c : G) :
    HasFDerivAt (fun θ ↦ marginD1 θ h p c) (marginD1DerivL θ h p c) θ := by
  refine hasFDerivAt_of_sq_remainder (K := 24 * m * ‖h‖) fun k _ ↦ ?_
  have e : marginD1 (θ + k) h p c - marginD1 θ h p c - marginD1DerivL θ h p c k
      = marginD2b k h k p c := by
    simp only [marginD1DerivL, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, marginD1_add_left]
    ring
  rw [e, marginD2b]
  have := abs_sub _ _ |>.trans (add_le_add (abs_logitD2b_self_le h k p.1 p.2 (p.1 * p.2))
    (abs_logitD2b_self_le h k p.1 p.2 c))
  linarith

/-- The explicit form of the polarization: `⟨h, K_C k⟩ = 2⟪h,k⟫ − 2μ₀ Σ_𝒜 D₂b(θ;h,k)
+ (2μ₀/C) Σ_𝒜 (D₁q_x(h) − D̄₁(h))(D₁q_x(k) − D̄₁(k))`.
Used for `lem:23` (Second variation of `F_C`). -/
lemma KCbil_eq (μ₀ C : ℝ) (A : Finset ((G × G) × G)) (θ h k : Param G m) :
    KCbil μ₀ C A θ h k = 2 * inner ℝ h k - 2 * μ₀ * ∑ x ∈ A, marginD2b θ h k x.1 x.2
      + 2 * μ₀ / C * ∑ x ∈ A, (marginD1 θ h x.1 x.2 - (∑ y ∈ A, marginD1 θ h y.1 y.2) / A.card)
          * (marginD1 θ k x.1 x.2 - (∑ y ∈ A, marginD1 θ k y.1 y.2) / A.card) := by
  simp only [KCbil, Qform, marginD1_add, marginD2_add, sum_add_distrib, norm_add_sq_real,
    add_div, mul_add, ← mul_sum]
  have : ∀ x ∈ A, (marginD1 θ h x.1 x.2 + marginD1 θ k x.1 x.2
      - ((∑ y ∈ A, marginD1 θ h y.1 y.2) / A.card + (∑ y ∈ A, marginD1 θ k y.1 y.2) / A.card)) ^ 2
      = (marginD1 θ h x.1 x.2 - (∑ y ∈ A, marginD1 θ h y.1 y.2) / A.card) ^ 2
        + (marginD1 θ k x.1 x.2 - (∑ y ∈ A, marginD1 θ k y.1 y.2) / A.card) ^ 2
        + 2 * ((marginD1 θ h x.1 x.2 - (∑ y ∈ A, marginD1 θ h y.1 y.2) / A.card)
          * (marginD1 θ k x.1 x.2 - (∑ y ∈ A, marginD1 θ k y.1 y.2) / A.card)) :=
    fun x _ ↦ by ring
  rw [sum_congr rfl this, sum_add_distrib, sum_add_distrib, ← mul_sum]
  ring

/-- **`lem:23`, tangent directions:** if `θ = Φ(p)` lies on a differentiable family `Φ` of KKT
points with uniform multiplier `μ₀` on `𝒜` and active margins `1` (near `p`), then
`K_C(p) DΦ(p) = 0`, i.e. `⟨h, K_C DΦ(p) w⟩ = 0` for all `h` and `w`. -/
theorem KCbil_fderiv_eq_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {μ₀ C : ℝ}
    {A : Finset ((G × G) × G)} {Φ : F → Param G m} {D : F →L[ℝ] Param G m} {p : F}
    (hΦ : HasFDerivAt Φ D p) (h1 : ∀ᶠ q in 𝓝 p, ∀ x ∈ A, margin (Φ q) x.1 x.2 = 1)
    (hkkt : ∀ᶠ q in 𝓝 p, ∀ h, μ₀ * ∑ x ∈ A, marginD1 (Φ q) h x.1 x.2 = 2 * inner ℝ (Φ q) h)
    (h' : Param G m) (w' : F) :
    KCbil μ₀ C A (Φ p) h' (D w') = 0 := by
  -- the active margins are constant along the family: `D₁q_x(Φ p, DΦ w) = 0`
  have hD1 : ∀ x ∈ A, marginD1 (Φ p) (D w') x.1 x.2 = 0 := by
    intro x hx
    have hd : HasFDerivAt (fun q ↦ margin (Φ q) x.1 x.2) ((marginD1L (Φ p) x.1 x.2).comp D) p :=
      (hasFDerivAt_margin (Φ p) x.1 x.2).comp p hΦ
    have hc : HasFDerivAt (fun q ↦ margin (Φ q) x.1 x.2) (0 : F →L[ℝ] ℝ) p :=
      (hasFDerivAt_const (1 : ℝ) p).congr_of_eventuallyEq (h1.mono fun q hq ↦ hq x hx)
    have := congrArg (fun L : F →L[ℝ] ℝ ↦ L w') (hd.unique hc)
    simpa using this
  -- differentiating the KKT identity along the family: `μ₀ Σ D₂b(θ; h, DΦ w) = ⟪DΦ w, h⟫`
  have hD2 : μ₀ * ∑ x ∈ A, marginD2b (Φ p) h' (D w') x.1 x.2 = inner ℝ (D w') h' := by
    have hd : HasFDerivAt (fun q ↦ μ₀ * ∑ x ∈ A, marginD1 (Φ q) h' x.1 x.2
        - 2 * innerSL ℝ h' (Φ q))
        (μ₀ • ∑ x ∈ A, (marginD1DerivL (Φ p) h' x.1 x.2).comp D
          - (2 : ℝ) • (innerSL ℝ h').comp D) p :=
      ((HasFDerivAt.fun_sum fun x _ ↦ (hasFDerivAt_marginD1 (Φ p) h' x.1 x.2).comp p hΦ).const_mul
        μ₀).sub (((innerSL ℝ h').hasFDerivAt.comp p hΦ).const_mul 2)
    have hc : HasFDerivAt (fun q ↦ μ₀ * ∑ x ∈ A, marginD1 (Φ q) h' x.1 x.2
        - 2 * innerSL ℝ h' (Φ q)) (0 : F →L[ℝ] ℝ) p :=
      (hasFDerivAt_const (0 : ℝ) p).congr_of_eventuallyEq (hkkt.mono fun q hq ↦ by
        beta_reduce
        rw [hq h', innerSL_apply_apply, real_inner_comm]; ring)
    have := congrArg (fun L : F →L[ℝ] ℝ ↦ L w') (hd.unique hc)
    simp only [marginD1DerivL] at this
    simp at this
    rw [← mul_sum, real_inner_comm] at this
    linarith
  have hmean : (∑ y ∈ A, marginD1 (Φ p) (D w') y.1 y.2) = 0 := sum_eq_zero hD1
  rw [KCbil_eq, hmean, zero_div, mul_assoc 2 μ₀, hD2]
  rw [sum_eq_zero (s := A) (f := fun x ↦ (marginD1 (Φ p) h' x.1 x.2
      - (∑ y ∈ A, marginD1 (Φ p) h' y.1 y.2) / A.card) * (marginD1 (Φ p) (D w') x.1 x.2 - 0))
    fun x hx ↦ by simp [hD1 x hx]]
  rw [real_inner_comm]
  ring

/-- **`lem:23`, `K_C θ = −2θ`**, in bilinear form: `⟨h, K_C θ⟩ = −2⟪θ, h⟫` for all `h` (a
restatement of `Qform_add_smul_self`). -/
theorem KCbil_self_right {μ₀ C : ℝ} {A : Finset ((G × G) × G)} (hA : A.Nonempty)
    {θ : Param G m} (h1 : ∀ x ∈ A, margin θ x.1 x.2 = 1)
    (hkkt : ∀ h, μ₀ * ∑ x ∈ A, marginD1 θ h x.1 x.2 = 2 * inner ℝ θ h) (h : Param G m) :
    KCbil μ₀ C A θ h θ = -2 * inner ℝ θ h := by
  have e1 := Qform_add_smul_self (C := C) hA h1 hkkt h 1
  have e2 := Qform_add_smul_self (C := C) hA h1 hkkt 0 1
  simp only [one_smul, zero_add] at e1 e2
  have hQ0 : Qform μ₀ C A θ 0 = 0 := by
    simp [Qform, marginD2_zero_right, marginD1_zero_right]
  rw [KCbil, e1, e2, hQ0]
  simp only [inner_zero_right]
  ring

/-- **Lemma `lem:23` (Second variation of `F_C`), the statements at one point.** Let `θ` be a
KKT point with uniform multiplier `μ₀ > 0` on `𝒜 ≠ ∅` and `q_k(θ) = 1` for `k ∈ 𝒜`, and `C > 0`.
Then `F_C(θ) = |μ| = μ₀|𝒜|`; `∇F_C(θ) = 2θ`; the Riemannian Hessian of `F_C` on the sphere
`{‖·‖ = ‖θ‖}` at `θ` is `−K_C` on `θ^⟂`; `K_C θ = −2θ`; and the expansion `(eq:FCexp)` holds for
`‖h‖ ≤ 1` with the explicit constant `C_r = CrC μ₀ C ‖θ‖ 𝒜 m`. The family statement
`K_C(p) DΦ(p) = 0` is `KCbil_fderiv_eq_zero`. -/
theorem secondVariation_FC {μ₀ C : ℝ} (hμ : 0 < μ₀) (hC : 0 < C) {A : Finset ((G × G) × G)}
    (hA : A.Nonempty) {θ : Param G m} (h1 : ∀ x ∈ A, margin θ x.1 x.2 = 1)
    (hkkt : ∀ h, μ₀ * ∑ x ∈ A, marginD1 θ h x.1 x.2 = 2 * inner ℝ θ h) :
    FC μ₀ C A θ = μ₀ * A.card ∧
    HasGradientAt (FC μ₀ C A) ((2 : ℝ) • θ) θ ∧
    (∀ v, inner ℝ θ v = 0 → sphereHess (FC μ₀ C A) θ v = -Qform μ₀ C A θ v) ∧
    (∀ h, KCbil μ₀ C A θ h θ = -2 * inner ℝ θ h) ∧
    (∀ h, ‖h‖ ≤ 1 → FC μ₀ C A (θ + h) ≤ μ₀ * A.card + 2 * inner ℝ θ h + ‖h‖ ^ 2
      - Qform μ₀ C A θ h / 2 + CrC μ₀ C ‖θ‖ A m * ‖h‖ ^ 3) :=
  ⟨FC_eq_of_active h1, hasGradientAt_FC hA h1 hkkt,
    fun _ hv ↦ sphereHess_FC hμ hA h1 hkkt hv, KCbil_self_right hA h1 hkkt,
    fun h hh ↦ FC_expansion hμ hC hA rfl h1 hkkt h hh⟩

end O56

end MAIS05
