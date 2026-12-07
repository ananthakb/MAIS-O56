module

public import MAIS05Research.O56Refute.RadialMono

/-!
# O56 refutation, part 3: the two phases of Theorem T

`paper/o56.tex` §5.4 and Appendix A.1 (Theorem 5.6, Capture, called Theorem T in the Lean docstrings;
Lemma L2 is Lemma 5.3, Radial monotonicity). Along a gradient trajectory
`θ' = −∇L_λ(θ) = −∇CE(θ) − 2λθ`:

* **Phase 1** (`O56.phase1`): on an interval `[0, T]` where `r' ≥ 0` (`radialRate ≥ 0`), the norm
  and the smoothed margin `S` are nondecreasing. The time derivative of `S ∘ θ` is
  nonnegative by Lemma L2 (`radial_mono`) and Cauchy–Schwarz (`phase1_inner_nonneg`).
* **Phase 2** estimates at a time `t₁` with `r'(t₁) = 0`: Euler's identity gives
  `−Dℒ(θ)θ ≥ (3/2) q_min ℒ` (`neg_fderiv_smoothedLoss_self_ge`) and
  `−Dℒ(θ)θ ≤ 3|G|²(|G|−1) q_min e^{−q_min}` (`neg_fderiv_smoothedLoss_self_le`).
* `O56.phase2_real`: the real-variable estimate that turns these into the sublevel barrier.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set
open scoped Classical

set_option linter.unusedSectionVars false

namespace MAIS05

namespace O56

variable {G : Type} [Group G] [Fintype G] {m : ℕ}

/-- `Dℒ(x)v = |G|² ⟨∇CE(x), v⟩`. -/
lemma fderiv_smoothedLoss_apply (x v : Param G m) :
    fderiv ℝ smoothedLoss x v =
      (Fintype.card G : ℝ) ^ 2 * inner ℝ (gradient (crossEntropy .quad : Param G m → ℝ) x) v := by
  rw [smoothedLoss_eq_fun, fderiv_const_mul
    ((contDiff_crossEntropy (n := 1)).differentiable one_ne_zero x)]
  change (Fintype.card G : ℝ) ^ 2 * fderiv ℝ (crossEntropy .quad : Param G m → ℝ) x v = _
  rw [fderiv_apply_eq_inner_gradient]

/-- The velocity `θ' = −∇CE(θ) − 2λθ` of the `λ`-flow at `θ`. -/
def velocity (lam : ℝ) (x : Param G m) : Param G m :=
  -gradient (crossEntropy .quad : Param G m → ℝ) x - (2 * lam) • x

/-- `r r' = ⟨θ, θ'⟩`. -/
def radialRate (lam : ℝ) (x : Param G m) : ℝ := inner ℝ x (velocity lam x)

lemma neg_gradient_loss (lam : ℝ) (x : Param G m) :
    -gradient (loss G .quad m lam) x = velocity lam x := by
  rw [gradient_loss, neg_add', velocity]

lemma continuous_velocity (lam : ℝ) : Continuous (velocity (G := G) (m := m) lam) := by
  have := (continuous_gradient_of_contDiff (contDiff_crossEntropy (G := G) (m := m) (n := 1)))
  unfold velocity
  fun_prop

lemma continuous_radialRate (lam : ℝ) : Continuous (radialRate (G := G) (m := m) lam) :=
  continuous_id.inner (continuous_velocity lam)

lemma _root_.MAIS05.IsGradTraj.hasDerivAt_velocity {lam : ℝ} {γ : ℝ → Param G m}
    (hγ : IsGradTraj (loss G .quad m lam) γ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt γ (velocity lam (γ t)) t := by
  rw [← neg_gradient_loss]
  exact hγ.hasDerivAt ht

/-! ## Phase 1 -/

variable [Nontrivial G]

/-- The time derivative of `S ∘ θ` (in the form produced by the quotient rule). -/
def smDeriv (lam : ℝ) (x : Param G m) : ℝ :=
  ((-(Real.exp (smoothedLoss x) * fderiv ℝ smoothedLoss x (velocity lam x)) / zeta x) * ‖x‖ ^ 3 -
      -Real.log (zeta x) * (3 * ‖x‖ ^ 2 * (inner ℝ x (velocity lam x) / ‖x‖))) / (‖x‖ ^ 3) ^ 2

lemma hasDerivAt_smoothedMargin_comp {lam : ℝ} {γ : ℝ → Param G m}
    (hγ : IsGradTraj (loss G .quad m lam) γ) {t : ℝ} (ht : 0 < t) (hne : γ t ≠ 0) :
    HasDerivAt (fun s ↦ smoothedMargin (γ s)) (smDeriv lam (γ t)) t := by
  have hv := hγ.hasDerivAt_velocity ht
  have hd := (contDiff_smoothedLoss (G := G) (m := m) (n := 1)).differentiable one_ne_zero
  have hL : HasDerivAt (fun s ↦ smoothedLoss (γ s))
      (fderiv ℝ smoothedLoss (γ t) (velocity lam (γ t))) t :=
    (hd (γ t)).hasFDerivAt.comp_hasDerivAt t hv
  have hu : HasDerivAt (fun s ↦ -Real.log (zeta (γ s)))
      (-(Real.exp (smoothedLoss (γ t)) * fderiv ℝ smoothedLoss (γ t) (velocity lam (γ t))) /
        zeta (γ t)) t := by
    have := ((hL.exp.sub_const 1).log (zeta_pos (γ t)).ne').neg
    refine this.congr_deriv ?_
    simp only [zeta]
    ring
  have hN2 := hv.norm_sq
  have hn0 : ‖γ t‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hne)
  have hN := hN2.sqrt hn0
  have hw := hN.pow 3
  have hw0 : (fun s ↦ √(‖γ s‖ ^ 2)) t ^ 3 ≠ 0 := by
    simp only [Real.sqrt_sq (norm_nonneg _)]
    exact pow_ne_zero 3 (norm_ne_zero_iff.2 hne)
  have h := hu.div hw hw0
  have hfun : (fun s ↦ smoothedMargin (γ s)) =
      (fun s ↦ -Real.log (zeta (γ s))) / fun s ↦ √(‖γ s‖ ^ 2) ^ 3 := by
    funext s
    simp only [Pi.div_apply, Real.sqrt_sq (norm_nonneg _), smoothedMargin]
  rw [hfun]
  refine h.congr_deriv ?_
  simp only [Real.sqrt_sq (norm_nonneg _), smDeriv]
  norm_num
  ring

lemma smDeriv_nonneg {lam : ℝ} {x : Param G m} (hx : x ≠ 0) (hr : 0 ≤ radialRate lam x) :
    0 ≤ smDeriv lam x := by
  set g := gradient (crossEntropy .quad : Param G m → ℝ) x
  set n2 := (Fintype.card G : ℝ) ^ 2
  have hN : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hZ := zeta_pos x
  have hL2 := radial_mono x
  rw [fderiv_smoothedLoss_apply] at hL2
  have key := phase1_inner_nonneg g x (A := Real.exp (smoothedLoss x) * n2)
    (B := -3 * zeta x * Real.log (zeta x)) (lam := lam) (by positivity) (by linarith) hr
  unfold smDeriv
  refine div_nonneg ?_ (sq_nonneg _)
  rw [fderiv_smoothedLoss_apply]
  have e : -(Real.exp (smoothedLoss x) * (n2 * inner ℝ g (velocity lam x))) / zeta x * ‖x‖ ^ 3 -
      -Real.log (zeta x) * (3 * ‖x‖ ^ 2 * (inner ℝ x (velocity lam x) / ‖x‖)) =
      ‖x‖ / zeta x * (-(Real.exp (smoothedLoss x) * n2) * inner ℝ g (-g - (2 * lam) • x) *
        ‖x‖ ^ 2 - -3 * zeta x * Real.log (zeta x) * inner ℝ x (-g - (2 * lam) • x)) := by
    simp only [velocity]
    field_simp
    ring
  rw [e]
  positivity

/-- **Phase 1.** On `[0, T]`, if `r' ≥ 0` on `(0, T)`, then `‖θ‖` and `S(θ)` are nondecreasing. -/
theorem phase1 {lam : ℝ} {γ : ℝ → Param G m} (hγ : IsGradTraj (loss G .quad m lam) γ)
    (h0 : γ 0 ≠ 0) {T : ℝ} (hT : 0 ≤ T) (hr : ∀ t ∈ Ioo 0 T, 0 ≤ radialRate lam (γ t)) :
    ∀ t ∈ Icc 0 T, ‖γ 0‖ ≤ ‖γ t‖ ∧ smoothedMargin (γ 0) ≤ smoothedMargin (γ t) := by
  have hc : ContinuousOn γ (Icc 0 T) := hγ.continuousOn.mono Icc_subset_Ici_self
  have hmono : MonotoneOn (fun t ↦ ‖γ t‖ ^ 2) (Icc 0 T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T) (hc.norm.pow 2)
      (f' := fun t ↦ 2 * radialRate lam (γ t)) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · rw [interior_Icc] at ht
      exact (hγ.hasDerivAt_velocity ht.1).norm_sq.hasDerivWithinAt
    · rw [interior_Icc] at ht
      have := hr t ht
      positivity
  have hnorm : ∀ t ∈ Icc 0 T, ‖γ 0‖ ≤ ‖γ t‖ := fun t ht ↦
    (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
      (hmono (left_mem_Icc.2 hT) ht ht.1)
  have hne : ∀ t ∈ Icc 0 T, γ t ≠ 0 := fun t ht ↦
    norm_pos_iff.1 ((norm_pos_iff.2 h0).trans_le (hnorm t ht))
  have hS : MonotoneOn (fun t ↦ smoothedMargin (γ t)) (Icc 0 T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T)
      (fun t ht ↦ (continuousAt_smoothedMargin (hne t ht)).comp_continuousWithinAt (hc t ht))
      (f' := fun t ↦ smDeriv lam (γ t)) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · rw [interior_Icc] at ht
      exact (hasDerivAt_smoothedMargin_comp hγ ht.1
        (hne t (Ioo_subset_Icc_self ht))).hasDerivWithinAt
    · rw [interior_Icc] at ht
      exact smDeriv_nonneg (hne t (Ioo_subset_Icc_self ht)) (hr t ht)
  exact fun t ht ↦ ⟨hnorm t ht, hS (left_mem_Icc.2 hT) ht ht.1⟩

/-! ## Phase 2: per-point estimates -/

/-- `x ↦ x e^{−x}` is antitone on `[1, ∞)`. -/
lemma mul_exp_neg_le {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    b * Real.exp (-b) ≤ a * Real.exp (-a) := by
  have h1 : b ≤ a * Real.exp (b - a) := by
    have := Real.add_one_le_exp (b - a)
    nlinarith
  have e : Real.exp (-a) = Real.exp (-b) * Real.exp (b - a) := by
    rw [← Real.exp_add]; ring_nf
  rw [e]
  have := Real.exp_pos (-b)
  nlinarith

/-- **Euler lower bound.** If all margins are `≥ q ≥ 0` and every `E_p ≤ 1`, then
`−Dℒ(θ)θ ≥ (3/2) q ℒ(θ)`. -/
lemma neg_fderiv_smoothedLoss_self_ge (θ : Param G m) {q : ℝ} (hq : 0 ≤ q)
    (hm : ∀ p, ∀ c ∈ rivals p, q ≤ margin θ p c) (hE : ∀ p, expSum θ p ≤ 1) :
    3 / 2 * q * smoothedLoss θ ≤ -fderiv ℝ smoothedLoss θ θ := by
  rw [fderiv_smoothedLoss_self, smoothedLoss]
  have key : ∀ p, q / 2 * Real.log (1 + expSum θ p) ≤ qexpSum θ p / (1 + expSum θ p) := by
    intro p
    have hE0 := expSum_nonneg θ p
    have h1 : q * expSum θ p ≤ qexpSum θ p := by
      rw [expSum, Finset.mul_sum]
      exact Finset.sum_le_sum fun c hc ↦
        mul_le_mul_of_nonneg_right (hm p c hc) (Real.exp_pos _).le
    have h2 : Real.log (1 + expSum θ p) ≤ expSum θ p := by
      have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + expSum θ p); linarith
    have h3 : Real.log (1 + expSum θ p) * (1 + expSum θ p) ≤ expSum θ p * 2 :=
      mul_le_mul h2 (by linarith [hE p]) (by linarith) hE0
    rw [le_div_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left h3 hq]
  have := Finset.sum_le_sum fun p (_ : p ∈ (Finset.univ : Finset (G × G))) ↦ key p
  rw [← Finset.mul_sum] at this
  linarith

/-- **Euler upper bound.** If `q_min ≥ 1`, then
`−Dℒ(θ)θ ≤ 3 |G|²(|G|−1) q_min e^{−q_min}`. -/
lemma neg_fderiv_smoothedLoss_self_le (θ : Param G m) (hq : 1 ≤ qmin θ) :
    -fderiv ℝ smoothedLoss θ θ ≤ 3 * ((Fintype.card G : ℝ) ^ 2 * (Fintype.card G - 1 : ℝ)) *
      (qmin θ * Real.exp (-qmin θ)) := by
  rw [fderiv_smoothedLoss_self]
  have hD : ∀ p, 0 ≤ qexpSum θ p ∧
      qexpSum θ p ≤ (Fintype.card G - 1 : ℝ) * (qmin θ * Real.exp (-qmin θ)) := by
    intro p
    constructor
    · exact Finset.sum_nonneg fun c hc ↦
        mul_nonneg (by linarith [qmin_le θ hc]) (Real.exp_pos _).le
    · have h1 : qexpSum θ p ≤ ∑ _c ∈ rivals p, qmin θ * Real.exp (-qmin θ) :=
        Finset.sum_le_sum fun c hc ↦ mul_exp_neg_le hq (qmin_le θ hc)
      rw [Finset.sum_const, card_rivals, nsmul_eq_mul, Nat.cast_sub Fintype.card_pos,
        Nat.cast_one] at h1
      exact h1
  have h : ∑ p : G × G, qexpSum θ p / (1 + expSum θ p) ≤
      ∑ _p : G × G, (Fintype.card G - 1 : ℝ) * (qmin θ * Real.exp (-qmin θ)) :=
    Finset.sum_le_sum fun p _ ↦ (div_le_self (hD p).1 (by linarith [expSum_nonneg θ p])).trans
      (hD p).2
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul] at h
  push_cast at h
  nlinarith

/-- On the "unsafe" set `q_min(θ) ≤ ‖θ‖³ g`, the loss is at least
`|G|⁻² log(1 + e^{−‖θ‖³ g}) + λ‖θ‖²`. -/
lemma loss_ge_of_qmin_le (lam : ℝ) {θ : Param G m} {g : ℝ} (h : qmin θ ≤ ‖θ‖ ^ 3 * g) :
    1 / (Fintype.card G : ℝ) ^ 2 * Real.log (1 + Real.exp (-(‖θ‖ ^ 3 * g))) + lam * ‖θ‖ ^ 2 ≤
      loss G .quad m lam θ := by
  have h1 := log_one_add_exp_neg_qmin_le θ
  have h2 : Real.log (1 + Real.exp (-(‖θ‖ ^ 3 * g))) ≤ Real.log (1 + Real.exp (-qmin θ)) :=
    Real.log_le_log (by positivity) (by linarith [Real.exp_le_exp.2 (neg_le_neg h)])
  rw [smoothedLoss_eq] at h1
  have hn : (0 : ℝ) < (Fintype.card G : ℝ) ^ 2 := by positivity
  unfold loss
  have : 1 / (Fintype.card G : ℝ) ^ 2 * Real.log (1 + Real.exp (-(‖θ‖ ^ 3 * g))) ≤
      crossEntropy .quad θ := by
    rw [one_div_mul_eq_div, div_le_iff₀ hn]
    linarith
  linarith

/-! ## Phase 2: the real-variable barrier estimate -/

/-- For `0 ≤ g < S₀` there is `R*` such that for `r ≥ R*` (with `x = r³S₀`): `x ≥ 4`, and
whenever `λ r² ≤ K x e^{−x}` and `c ≤ λ r² (1 + 4/(3x))`, every `ρ ≥ 0` has
`c < N⁻¹ log(1 + e^{−ρ³ g}) + λ ρ²`. (In Theorem T: `N = |G|²`, `K = (3/2)(|G| − 1)`.) -/
lemma phase2_real {N K S₀ g : ℝ} (hN : 0 < N) (hg : 0 ≤ g) (hgS : g < S₀) :
    ∃ R > 0, ∀ r ≥ R, 4 ≤ r ^ 3 * S₀ ∧ ∀ lam c : ℝ, 0 < lam →
      lam * r ^ 2 ≤ K * (r ^ 3 * S₀ * Real.exp (-(r ^ 3 * S₀))) →
      c ≤ lam * r ^ 2 * (1 + 4 / (3 * (r ^ 3 * S₀))) →
      ∀ ρ, 0 ≤ ρ → c < 1 / N * Real.log (1 + Real.exp (-(ρ ^ 3 * g))) + lam * ρ ^ 2 := by
  have hS₀ : 0 < S₀ := hg.trans_lt hgS
  set κ := (S₀ - g) / S₀ with hκdef
  have hκ : 0 < κ := div_pos (by linarith) hS₀
  set C := 8 / 3 * N * K * Real.exp 3
  have hx : Tendsto (fun x : ℝ ↦ C * (x * Real.exp (-(κ * x)))) atTop (𝓝 0) := by
    have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (Tendsto.const_mul_atTop hκ tendsto_id)
    have h2 := h1.const_mul (C / κ)
    rw [mul_zero] at h2
    refine h2.congr fun x ↦ ?_
    simp only [Function.comp_apply, id, pow_one]
    field_simp
  have hr : Tendsto (fun r : ℝ ↦ r ^ 3 * S₀) atTop atTop :=
    (tendsto_pow_atTop three_ne_zero).atTop_mul_const hS₀
  obtain ⟨R, hR⟩ := eventually_atTop.1
    (((hx.comp hr).eventually (gt_mem_nhds one_pos)).and (hr.eventually (eventually_ge_atTop 4)))
  refine ⟨max R 1, by positivity, fun r hr' ↦ ?_⟩
  obtain ⟨h1, h4⟩ := hR r (le_of_max_le_left hr')
  simp only [Function.comp_apply] at h1
  have hr1 : 1 ≤ r := le_of_max_le_right hr'
  have hr0 : 0 < r := by linarith
  refine ⟨h4, fun lam c hlam hlamb hc ρ hρ ↦ ?_⟩
  set x := r ^ 3 * S₀ with hxdef
  set ε := 4 / (3 * x) with hεdef
  have hx0 : 0 < x := by linarith
  have hε0 : 0 ≤ ε := by positivity
  have hε1 : ε ≤ 1 / 3 := by
    rw [hεdef, div_le_iff₀ (by positivity)]; linarith
  have hlogpos : 0 < Real.log (1 + Real.exp (-(ρ ^ 3 * g))) :=
    Real.log_pos (by linarith [Real.exp_pos (-(ρ ^ 3 * g))])
  by_cases hcase : c < lam * ρ ^ 2
  · have : 0 < 1 / N * Real.log (1 + Real.exp (-(ρ ^ 3 * g))) := by positivity
    linarith
  push Not at hcase
  -- `ρ` is not much larger than `r`
  have hρ2 : ρ ^ 2 ≤ r ^ 2 * (1 + ε) := by
    have : lam * ρ ^ 2 ≤ lam * (r ^ 2 * (1 + ε)) := by nlinarith
    exact le_of_mul_le_mul_left this hlam
  have hρ1 : ρ ≤ r * (1 + ε / 2) := by
    refine (pow_le_pow_iff_left₀ hρ (by positivity) two_ne_zero).1 ?_
    nlinarith [sq_nonneg (r * ε)]
  have hρ3 : ρ ^ 3 ≤ r ^ 3 * (1 + 2 * ε) := by
    have := pow_le_pow_left₀ hρ hρ1 3
    have e2 : ε * ε ≤ ε / 3 := by nlinarith
    have e3 : ε * ε * ε ≤ ε / 9 := by nlinarith
    have h' : (1 + ε / 2) ^ 3 ≤ 1 + 2 * ε := by nlinarith
    calc ρ ^ 3 ≤ (r * (1 + ε / 2)) ^ 3 := this
      _ = r ^ 3 * (1 + ε / 2) ^ 3 := by ring
      _ ≤ r ^ 3 * (1 + 2 * ε) := mul_le_mul_of_nonneg_left h' (by positivity)
  have hrε : r ^ 3 * ε = 4 / (3 * S₀) := by
    rw [hεdef, hxdef]; field_simp
  have hgS' : g * (8 / (3 * S₀)) ≤ 3 := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  have hρg : ρ ^ 3 * g ≤ r ^ 3 * g + 3 := by
    have := mul_le_mul_of_nonneg_right hρ3 hg
    have e : r ^ 3 * (1 + 2 * ε) * g = r ^ 3 * g + 2 * g * (r ^ 3 * ε) := by ring
    rw [hrε] at e
    have e' : 2 * g * (4 / (3 * S₀)) = g * (8 / (3 * S₀)) := by ring
    linarith
  -- the exponential lower bound
  set y := Real.exp (-(ρ ^ 3 * g))
  have hy0 : 0 < y := Real.exp_pos _
  have hy1 : y ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [pow_nonneg hρ 3])
  have hylog : y / 2 ≤ Real.log (1 + y) := by
    have := Real.one_sub_inv_le_log_of_pos (by linarith : 0 < 1 + y)
    have e : 1 - (1 + y)⁻¹ = y / (1 + y) := by field_simp; ring
    rw [e] at this
    refine le_trans ?_ this
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]
    nlinarith
  have hyB : Real.exp (-(r ^ 3 * g + 3)) ≤ y := Real.exp_le_exp.2 (by linarith)
  -- the bound on `c`
  set A := x * Real.exp (-x)
  have hA : 0 ≤ A := by positivity
  have hcA : c ≤ 4 / 3 * K * A := by
    have : lam * r ^ 2 * (1 + ε) ≤ lam * r ^ 2 * (4 / 3) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith
  set B := Real.exp (r ^ 3 * g + 3)
  have hB : 0 < B := Real.exp_pos _
  have hκx : Real.exp (-(κ * x)) * Real.exp 3 = Real.exp (-x) * B := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    rw [hκdef, hxdef]
    field_simp
    ring
  have hCAB : 8 / 3 * N * K * A * B < 1 := by
    have e1 : C * (x * Real.exp (-(κ * x))) =
        8 / 3 * N * K * x * (Real.exp (-(κ * x)) * Real.exp 3) := by
      simp only [C]; ring
    rw [e1, hκx] at h1
    have e2 : 8 / 3 * N * K * A * B = 8 / 3 * N * K * x * (Real.exp (-x) * B) := by
      simp only [A]; ring
    linarith
  have hBinv : Real.exp (-(r ^ 3 * g + 3)) = B⁻¹ := by rw [Real.exp_neg]
  have hfinal : 4 / 3 * K * A < 1 / N * (B⁻¹ / 2) := by
    rw [show 1 / N * (B⁻¹ / 2) = 1 / (2 * N * B) by field_simp]
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  have : 1 / N * (B⁻¹ / 2) ≤ 1 / N * Real.log (1 + y) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← hBinv]
    linarith
  have hlam2 : 0 ≤ lam * ρ ^ 2 := by positivity
  linarith

end O56

end MAIS05
