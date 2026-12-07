module

public import MAIS05Research.O56Refute.Structure.Aliasing

/-!
# Prop. `prop:nogo` (*No-go for invariant penalties*)

Paper `paper/o56.tex`, §9 (statement) and Appendix F.4 `sec:structure` (proof).

* `torus p` is the torus action `L_p` on `Θ₁₀` of §`sec:torus` (neuron by neuron on std
  coordinates: `X ↦ R_α X R_{t_j}ᵀ`, `Y ↦ R_{t_j} Y R_βᵀ`, `Z ↦ R_α Z R_βᵀ`, trivial and sign parts
  fixed), and `torus_fam : L_p θ⋆ = Φ(p)`.
* `Var θ = Σ_{k∈A} μ₀ (q_k − q̄)²`; `Gam θ = μ₀ JᵀJ` (the constraint Gram matrix, `J` the centred
  active Jacobian) and `kerGam p = ker Γ(p)` at `Φ(p)`; `Wsub = Σ_p L_p⁻¹ ker Γ(p)`, written as
  `⨆ p, (ker Γ(p)).comap L_p` (the preimage `L_p⁻¹(K)`).
* `InvariantPenalty P U c` collects the hypotheses: `U` an open neighbourhood of `𝓜 = Φ(𝕋⁷)`, `P`
  `C²` on `U`, `P ≥ 0` on `U`, `P = 0` on `𝓜`, `P (L_p θ) = P θ` whenever `θ, L_p θ ∈ U`, and
  `P ≤ c · Var` on `U`.
* `nogo`: `𝒲 ≤ ker ∇²P(θ⋆)`, with `∇²P(θ⋆) = fderiv ℝ (fderiv ℝ P) θ⋆`.
* `nogo_certificate`: hence `H + ∇²P(θ⋆) ≻ 0` on `N` forces `H ≻ 0` on `𝒲 ∩ N`.

The proof follows the paper but avoids second-order Taylor expansions in `Θ₁₀`: along a line
`t ↦ θ⋆ + t h` with `L_p h ∈ ker Γ(p)`, invariance turns `P` into `P(Φ(p) + t L_p h)`, which is
`≤ c Var = O(|t|³)` (the margins are cubic and equal `1` on `𝓜`, `Var_le_cube`); a one-variable
argument (`deriv2_nonpos`, `deriv2_nonneg`) gives `∇²P(θ⋆)[h, h] = 0`, and positive semidefiniteness
plus symmetry of `∇²P(θ⋆)` (Mathlib's `ContDiffAt.isSymmSndFDerivAt`) give `∇²P(θ⋆) h = 0`.

Differences from the paper: invariance is assumed only where both `θ` and `L_p θ` lie in `U`
(weaker than `P ∘ L_p = P`); "near `𝓜`" is the same `U`.
-/

@[expose] public noncomputable section

open Finset Real Filter Topology Set

set_option linter.unusedSectionVars false

namespace MAIS05

namespace O56

open Alias

namespace NoGo

/-! ## 1. One-variable second-order facts -/

/-- If `φ(0) = φ'(0) = 0` and `φ'` has derivative `a` at `0`, then for every `b < a`,
`φ(t) ≥ (b/2) t²` for all small `t > 0`. -/
lemma lower_quad {φ φ' : ℝ → ℝ} {a b : ℝ} (hb : b < a)
    (hφ : ∀ᶠ t in 𝓝 0, HasDerivAt φ (φ' t) t) (hφ' : HasDerivAt φ' a 0) (h0 : φ 0 = 0)
    (h0' : φ' 0 = 0) : ∀ᶠ t in 𝓝[>] 0, b / 2 * t ^ 2 ≤ φ t := by
  have ho := (hasDerivAt_iff_isLittleO.1 hφ').def (sub_pos.2 hb)
  obtain ⟨ε, hε, hall⟩ := Metric.eventually_nhds_iff.1 (hφ.and ho)
  filter_upwards [Ioo_mem_nhdsGT hε] with t ht
  have hD : ∀ s ∈ Icc 0 t, HasDerivAt (fun s ↦ φ s - b / 2 * s ^ 2) (φ' s - b * s) s := by
    intro s hs
    have hs' : dist s 0 < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]; exact lt_of_le_of_lt hs.2 ht.2
    have := ((hall hs').1).sub ((hasDerivAt_pow 2 s).const_mul (b / 2))
    convert this using 1; ring
  have hcont : ContinuousOn (fun s ↦ φ s - b / 2 * s ^ 2) (Icc 0 t) :=
    fun s hs ↦ (hD s hs).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope (fun s ↦ φ s - b / 2 * s ^ 2)
    (fun s ↦ φ' s - b * s) ht.1 hcont (fun s hs ↦ hD s (Ioo_subset_Icc_self hs))
  have hcd : dist c 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hc.1]; exact hc.2.trans ht.2
  have hbound := (hall hcd).2
  simp only [h0', sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_of_pos hc.1] at hbound
  have hder : 0 ≤ φ' c - b * c := by
    have h1 := neg_abs_le (φ' c - c * a)
    have e : (a - b) * c = a * c - b * c := by ring
    linarith
  have : 0 ≤ (φ t - b / 2 * t ^ 2 - (φ 0 - b / 2 * 0 ^ 2)) / (t - 0) := by rw [← hc']; exact hder
  rw [h0] at this
  have ht0 : 0 < t := ht.1
  rw [le_div_iff₀ (by linarith)] at this
  linarith

/-- A function that is `≥ 0` near `0` with `φ(0) = φ'(0) = 0` has `φ''(0) ≥ 0`. -/
lemma deriv2_nonneg {φ φ' : ℝ → ℝ} {a : ℝ} (hφ : ∀ᶠ t in 𝓝 0, HasDerivAt φ (φ' t) t)
    (hφ' : HasDerivAt φ' a 0) (h0 : φ 0 = 0) (h0' : φ' 0 = 0) (hge : ∀ᶠ t in 𝓝 0, 0 ≤ φ t) :
    0 ≤ a := by
  by_contra ha
  replace ha := not_le.mp ha
  have hneg : ∀ᶠ t in 𝓝 0, HasDerivAt (fun s ↦ -φ s) (-φ' t) t := hφ.mono fun t ht ↦ ht.neg
  have h := lower_quad (φ := fun s ↦ -φ s) (φ' := fun s ↦ -φ' s) (a := -a) (b := -a / 2)
    (by linarith) hneg hφ'.neg (by simp [h0]) (by simp [h0'])
  obtain ⟨t, ht1, ht2, ht3⟩ :=
    (h.and ((hge.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin)).exists
  have : 0 < -a / 2 / 2 * t ^ 2 := mul_pos (by linarith) (pow_pos ht3 2)
  linarith

/-- A function with `φ(t) ≤ C |t|³` near `0` and `φ(0) = φ'(0) = 0` has `φ''(0) ≤ 0`. -/
lemma deriv2_nonpos {φ φ' : ℝ → ℝ} {a C : ℝ} (hφ : ∀ᶠ t in 𝓝 0, HasDerivAt φ (φ' t) t)
    (hφ' : HasDerivAt φ' a 0) (h0 : φ 0 = 0) (h0' : φ' 0 = 0)
    (hle : ∀ᶠ t in 𝓝 0, φ t ≤ C * |t| ^ 3) : a ≤ 0 := by
  by_contra ha
  replace ha := not_le.mp ha
  have h := lower_quad (b := a / 2) (by linarith) hφ hφ' h0 h0'
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < a / (4 * (|C| + 1)) := by
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < a / (4 * (|C| + 1)))] with t ht
    exact ht.2
  obtain ⟨t, ht1, ht2, ht3, ht4⟩ :=
    (h.and ((hle.filter_mono nhdsWithin_le_nhds).and (hsmall.and self_mem_nhdsWithin))).exists
  have ht0 : (0 : ℝ) < t := ht4
  rw [abs_of_pos ht0] at ht2
  have hCt : |C| * t < a / 4 := by
    rw [lt_div_iff₀ (by positivity)] at ht3
    have e : t * (4 * (|C| + 1)) = 4 * (|C| * t) + 4 * t := by ring
    linarith
  have h3 : C * t ^ 3 ≤ |C| * t * t ^ 2 := by
    rw [show |C| * t * t ^ 2 = |C| * t ^ 3 by ring]
    exact mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
  have h4 : |C| * t * t ^ 2 < a / 4 * t ^ 2 := mul_lt_mul_of_pos_right hCt (by positivity)
  have e : a / 2 / 2 * t ^ 2 = a / 4 * t ^ 2 := by ring
  linarith

/-! ## 2. Second derivatives along lines -/

section Lines

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma line_hasDerivAt {P : E → ℝ} {U : Set E} (hU : IsOpen U) (hP : ContDiffOn ℝ 2 P U)
    {θ : E} (hθ : θ ∈ U) (h : E) :
    (∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun t ↦ P (θ + t • h)) (fderiv ℝ P (θ + t • h) h) t) ∧
      HasDerivAt (fun t : ℝ ↦ fderiv ℝ P (θ + t • h) h) (fderiv ℝ (fderiv ℝ P) θ h h) 0 := by
  have hline : ∀ t : ℝ, HasDerivAt (fun t : ℝ ↦ θ + t • h) h t := fun t ↦ by
    simpa using ((hasDerivAt_id t).smul_const h).const_add θ
  have hcont : Continuous (fun t : ℝ ↦ θ + t • h) := by fun_prop
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), θ + t • h ∈ U :=
    hcont.continuousAt.preimage_mem_nhds (by simpa using hU.mem_nhds hθ)
  refine ⟨hev.mono fun t ht ↦ ?_, ?_⟩
  · have hd : DifferentiableAt ℝ P (θ + t • h) :=
      ((hP.differentiableOn two_ne_zero) _ ht).differentiableAt (hU.mem_nhds ht)
    exact hd.hasFDerivAt.comp_hasDerivAt t (hline t)
  · have hc : ContDiffAt ℝ 2 P θ := hP.contDiffAt (hU.mem_nhds hθ)
    have hc1 : ContDiffAt ℝ 1 (fderiv ℝ P) θ := hc.fderiv_right (by norm_num)
    have hd : HasFDerivAt (fderiv ℝ P) (fderiv ℝ (fderiv ℝ P) θ) (θ + (0 : ℝ) • h) := by
      simpa using (hc1.differentiableAt (by norm_num)).hasFDerivAt
    have := (ContinuousLinearMap.apply ℝ ℝ h).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (hd.comp_hasDerivAt (0 : ℝ) (hline 0))
    exact this

lemma line_mem {U : Set E} (hU : IsOpen U) {θ : E} (hθ : θ ∈ U) (h : E) :
    ∀ᶠ t in 𝓝 (0 : ℝ), θ + t • h ∈ U := by
  have hcont : Continuous (fun t : ℝ ↦ θ + t • h) := by fun_prop
  exact hcont.continuousAt.preimage_mem_nhds (by simpa using hU.mem_nhds hθ)

/-- A symmetric positive semidefinite bilinear form vanishes on the isotropic vectors. -/
lemma bilin_eq_zero_of_psd {B : E →L[ℝ] E →L[ℝ] ℝ} (hsymm : ∀ v w, B v w = B w v)
    (hpsd : ∀ v, 0 ≤ B v v) {h : E} (hh : B h h = 0) : B h = 0 := by
  ext k
  set b := B h k
  set q := B k k
  have hq : 0 ≤ q := hpsd k
  have key : ∀ t : ℝ, 0 ≤ 2 * t * b + t ^ 2 * q := fun t ↦ by
    have := hpsd (h + t • k)
    have e1 : B (h + t • k) (h + t • k) = B h h + t * B h k + t * B k h + t ^ 2 * B k k := by
      simp [map_add, map_smul]; ring
    rw [e1, hh, hsymm k h] at this
    linarith
  have := key (-b / (q + 1))
  have hq1 : 0 < q + 1 := by linarith
  have e : 2 * (-b / (q + 1)) * b + (-b / (q + 1)) ^ 2 * q = -b ^ 2 * (q + 2) / (q + 1) ^ 2 := by
    field_simp; ring
  rw [e] at this
  have hb : b ^ 2 * (q + 2) ≤ 0 := by
    have := (div_nonneg_iff.1 this)
    rcases this with ⟨h1, _⟩ | ⟨_, h2⟩
    · linarith
    · exact absurd h2 (not_le.2 (by positivity))
  have : b ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg b]) (sq_nonneg b)
  simpa using pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this

end Lines

/-! ## 3. The torus action `L_p` on `Θ₁₀` -/

/-- The left angle of `L_p` on slot `k` of neuron `i` (pair `j`): `α` (`u`), `t_j` (`v`), `α` (`w`). -/
def torL (p : EuclideanSpace ℝ (Fin 7)) (i : Fin 10) (k : Fin 3) : ℝ :=
  (![p 0, p (tIdx (pairIdx i).1), p 0] : Fin 3 → ℝ) k

/-- The right angle of `L_p` on slot `k` of neuron `i`: `t_j` (`u`), `β` (`v`), `β` (`w`). -/
def torR (p : EuclideanSpace ℝ (Fin 7)) (i : Fin 10) (k : Fin 3) : ℝ :=
  (![p (tIdx (pairIdx i).1), p 1, p 1] : Fin 3 → ℝ) k

/-- The torus action on coordinate functions. -/
def torusF (p : EuclideanSpace ℝ (Fin 7)) (f : Fin 10 × Fin 3 × S3 → ℝ) :
    Fin 10 × Fin 3 × S3 → ℝ :=
  fun x ↦ slotLR (rotM (torL p x.1 x.2.1)) (rotM (torR p x.1 x.2.1)) (fun y ↦ f (x.1, x.2.1, y)) x.2.2

/-- **The torus action `L_p`** (paper §`sec:torus`): on the std coordinates of the neurons of pair
`j`, `X ↦ R_α X R_{t_j}ᵀ` (`u`), `Y ↦ R_{t_j} Y R_βᵀ` (`v`), `Z ↦ R_α Z R_βᵀ` (`w`); trivial and
sign parts fixed. -/
def torus (p : EuclideanSpace ℝ (Fin 7)) : Param S3 10 →ₗ[ℝ] Param S3 10 where
  toFun θ := WithLp.toLp 2 (torusF p θ.ofLp)
  map_add' θ θ' := by
    ext x; simp only [torusF, WithLp.ofLp_add, Pi.add_apply]
    exact slotLR_add _ _ _ _ _
  map_smul' r θ := by
    ext x; simp only [torusF, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply]
    exact slotLR_smul _ _ _ _ _

/-- (Toward Prop. `prop:nogo`, *No-go for invariant penalties*.) `Φ(p) = L_p θ⋆`. -/
theorem torus_fam (p : EuclideanSpace ℝ (Fin 7)) : torus p (fam 0) = fam p := by
  ext ⟨i, k, a⟩
  change slotLR _ _ (fun y ↦ famUVW 0 (pairIdx i) y k) a = famUVW p (pairIdx i) a k
  fin_cases k
  · have : (fun y ↦ famUVW 0 (pairIdx i) y 0) = fun y ↦
        frob (κ • Matrix.vecMulVec (pvec 0 (pairIdx i).1) (qvec 0 (pairIdx i).2)) (rho y) := by
      funext y; rw [← bil_eq_frob]; simp [famUVW]
    simp only [Fin.zero_eta, this, slotLR_frob]
    rw [pvec, qvec, frob_famG_aux]
    simp [famUVW, torL, torR, pvec, qvec]
  · have : (fun y ↦ famUVW 0 (pairIdx i) y 1) = fun y ↦
        frob (κ • Matrix.vecMulVec (qvec 0 (pairIdx i).2) (rvec 0 (pairIdx i).1)) (rho y) := by
      funext y; rw [← bil_eq_frob]; simp [famUVW]
    simp only [Fin.mk_one, this, slotLR_frob]
    rw [rvec, qvec, frob_famG_aux]
    simp [famUVW, torL, torR, rvec, qvec]
  · have : (fun y ↦ famUVW 0 (pairIdx i) y 2) = fun y ↦
        frob (κ • Matrix.vecMulVec (pvec 0 (pairIdx i).1) (rvec 0 (pairIdx i).1)) (rho y) := by
      funext y; rw [← bil_eq_frob]; simp [famUVW]
    simp only [Fin.reduceFinMk, this, slotLR_frob]
    rw [rvec, pvec, frob_famG_aux]
    simp [famUVW, torL, torR, rvec, pvec]

/-! ## 4. The variance and the constraint Gram matrix -/

/-- The mean active margin `q̄(θ) = (1/|A|) Σ_{k ∈ A} q_k(θ)`. -/
def qbar (θ : Param S3 10) : ℝ := (∑ y ∈ Afam, margin θ y.1 y.2) / Afam.card

/-- **The variance** `Var(θ) = Σ_{k ∈ A} μ₀ (q_k(θ) − q̄(θ))²`. -/
def Var (θ : Param S3 10) : ℝ := ∑ x ∈ Afam, μ₀ * (margin θ x.1 x.2 - qbar θ) ^ 2

/-- The centred linear margin `(J(θ) h)_k = D q_k(θ) h − mean`. -/
def cD1 (θ h : Param S3 10) (x : (S3 × S3) × S3) : ℝ :=
  marginD1 θ h x.1 x.2 - (∑ y ∈ Afam, marginD1 θ h y.1 y.2) / Afam.card

/-- **The constraint Gram matrix** `Γ(θ) = μ₀ J(θ)ᵀ J(θ)` as a bilinear form. -/
def Gam (θ h k : Param S3 10) : ℝ := μ₀ * ∑ x ∈ Afam, cD1 θ h x * cD1 θ k x

lemma cD1_add (θ h h' : Param S3 10) x : cD1 θ (h + h') x = cD1 θ h x + cD1 θ h' x := by
  simp only [cD1, marginD1_add, sum_add_distrib]; ring

lemma cD1_smul (θ h : Param S3 10) (r : ℝ) x : cD1 θ (r • h) x = r * cD1 θ h x := by
  simp only [cD1, marginD1_smul, ← mul_sum]; ring

/-- **`ker Γ(p)`** at the point `Φ(p)` of the family. -/
def kerGam (p : EuclideanSpace ℝ (Fin 7)) : Submodule ℝ (Param S3 10) where
  carrier := {h | ∀ k, Gam (fam p) h k = 0}
  add_mem' {h h'} hh hh' k := by
    have e : Gam (fam p) (h + h') k = Gam (fam p) h k + Gam (fam p) h' k := by
      simp only [Gam, cD1_add, add_mul, sum_add_distrib]; ring
    rw [e, hh k, hh' k, add_zero]
  zero_mem' k := by
    have : ∀ x, cD1 (fam p) 0 x = 0 := fun x ↦ by
      simpa using cD1_smul (fam p) 0 0 x
    simp [Gam, this]
  smul_mem' r h hh k := by
    have e : Gam (fam p) (r • h) k = r * Gam (fam p) h k := by
      simp only [Gam, cD1_smul, mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
    show Gam (fam p) (r • h) k = 0
    rw [e, hh k, mul_zero]

lemma cD1_eq_zero_of_mem {p : EuclideanSpace ℝ (Fin 7)} {h : Param S3 10} (hh : h ∈ kerGam p)
    {x} (hx : x ∈ Afam) : cD1 (fam p) h x = 0 := by
  have h0 : Gam (fam p) h h = 0 := hh h
  have hs : ∑ x ∈ Afam, cD1 (fam p) h x * cD1 (fam p) h x = 0 := by
    have := μ₀_pos
    rcases mul_eq_zero.1 h0 with h1 | h1
    · linarith
    · exact h1
  have := (sum_eq_zero_iff_of_nonneg (fun x _ ↦ mul_self_nonneg (cD1 (fam p) h x))).1 hs x hx
  exact mul_self_eq_zero.1 this

lemma logit_smul (h : Param S3 10) (t : ℝ) (a b c : S3) :
    logit .quad (t • h) a b c = t ^ 3 * logit .quad h a b c := by
  simp only [logit, Activation.fn_quad, u_smul, v_smul, w_smul, mul_sum]
  exact sum_congr rfl fun _ _ ↦ by ring

lemma margin_smul (h : Param S3 10) (t : ℝ) (p : S3 × S3) (c : S3) :
    margin (t • h) p c = t ^ 3 * margin h p c := by
  simp only [margin, logitVec, logit_smul]; ring

/-- Along a line through `Φ(p)` in the direction of `h`, the centred margins are
`t J h + t² (D₂ − mean) + t³ (q(h) − mean)`. -/
lemma margin_sub_qbar (p : EuclideanSpace ℝ (Fin 7)) (h : Param S3 10) (t : ℝ)
    {x : (S3 × S3) × S3} (hx : x ∈ Afam) :
    margin (fam p + t • h) x.1 x.2 - qbar (fam p + t • h)
      = t * cD1 (fam p) h x
        + t ^ 2 * (marginD2 (fam p) h x.1 x.2 - (∑ y ∈ Afam, marginD2 (fam p) h y.1 y.2) / Afam.card)
        + t ^ 3 * (margin h x.1 x.2 - (∑ y ∈ Afam, margin h y.1 y.2) / Afam.card) := by
  have hN : (Afam.card : ℝ) ≠ 0 := by rw [Afam_card]; norm_num
  have hm : ∀ y ∈ Afam, margin (fam p + t • h) y.1 y.2
      = 1 + t * marginD1 (fam p) h y.1 y.2 + t ^ 2 * marginD2 (fam p) h y.1 y.2
        + t ^ 3 * margin h y.1 y.2 := fun y hy ↦ by
    rw [margin_add, marginD1_smul, marginD2_smul, margin_smul, margin_fam_of_mem_Afam p hy]
  have hq : qbar (fam p + t • h) = 1 + t * (∑ y ∈ Afam, marginD1 (fam p) h y.1 y.2) / Afam.card
      + t ^ 2 * (∑ y ∈ Afam, marginD2 (fam p) h y.1 y.2) / Afam.card
      + t ^ 3 * (∑ y ∈ Afam, margin h y.1 y.2) / Afam.card := by
    rw [qbar, sum_congr rfl hm]
    simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one]
    field_simp
  rw [hm x hx, hq, cD1]
  ring

/-- **The variance vanishes to third order along `ker Γ(p)`**: `Var(Φ(p) + t h) ≤ B |t|³` for
`|t| ≤ 1`. -/
lemma Var_le_cube (p : EuclideanSpace ℝ (Fin 7)) {h : Param S3 10} (hh : h ∈ kerGam p) :
    ∃ B, ∀ t : ℝ, |t| ≤ 1 → Var (fam p + t • h) ≤ B * |t| ^ 3 := by
  set d : (S3 × S3) × S3 → ℝ := fun x ↦
    marginD2 (fam p) h x.1 x.2 - (∑ y ∈ Afam, marginD2 (fam p) h y.1 y.2) / Afam.card
  set e : (S3 × S3) × S3 → ℝ := fun x ↦
    margin h x.1 x.2 - (∑ y ∈ Afam, margin h y.1 y.2) / Afam.card
  refine ⟨∑ x ∈ Afam, μ₀ * (2 * d x ^ 2 + 2 * e x ^ 2), fun t ht ↦ ?_⟩
  have hμ := μ₀_pos
  rw [Var, mul_comm, mul_sum]
  refine sum_le_sum fun x hx ↦ ?_
  rw [margin_sub_qbar p h t hx, cD1_eq_zero_of_mem hh hx]
  have ht2 : t ^ 2 ≤ 1 := by
    rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg t) ht
  have ht4 : t ^ 4 ≤ |t| ^ 3 := by
    rw [show t ^ 4 = |t| ^ 3 * |t| by
      rw [show |t| ^ 3 * |t| = |t| ^ 4 by ring, Even.pow_abs ⟨2, rfl⟩]]
    exact mul_le_of_le_one_right (by positivity) ht
  have hsq : (t ^ 2 * d x + t ^ 3 * e x) ^ 2 ≤ t ^ 4 * (2 * d x ^ 2 + 2 * e x ^ 2) := by
    have h1 : (t ^ 2 * d x + t ^ 3 * e x) ^ 2 = t ^ 4 * (d x + t * e x) ^ 2 := by ring
    have h2 : (d x + t * e x) ^ 2 ≤ 2 * d x ^ 2 + 2 * e x ^ 2 := by
      nlinarith [sq_nonneg (d x - t * e x), mul_le_mul_of_nonneg_right ht2 (sq_nonneg (e x))]
    rw [h1]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have hpos : 0 ≤ 2 * d x ^ 2 + 2 * e x ^ 2 := by positivity
  calc μ₀ * (t * 0 + t ^ 2 * d x + t ^ 3 * e x) ^ 2
      = μ₀ * (t ^ 2 * d x + t ^ 3 * e x) ^ 2 := by ring
    _ ≤ μ₀ * (t ^ 4 * (2 * d x ^ 2 + 2 * e x ^ 2)) := mul_le_mul_of_nonneg_left hsq hμ.le
    _ ≤ μ₀ * (|t| ^ 3 * (2 * d x ^ 2 + 2 * e x ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht4 hpos) hμ.le
    _ = |t| ^ 3 * (μ₀ * (2 * d x ^ 2 + 2 * e x ^ 2)) := by ring

/-! ## 5. The no-go proposition -/

/-- The hypotheses of Prop. `prop:nogo` on a penalty `P`: on an open neighbourhood `U` of
`𝓜 = Φ(𝕋⁷)`, `P` is `C²`, `P ≥ 0`, `P = 0` on `𝓜`, `P ∘ L_p = P` (wherever both sides are in `U`),
and `P ≤ c_P · Var`. -/
structure InvariantPenalty (P : Param S3 10 → ℝ) (U : Set (Param S3 10)) (c : ℝ) : Prop where
  isOpen : IsOpen U
  fam_mem : ∀ p, fam p ∈ U
  contDiffOn : ContDiffOn ℝ 2 P U
  nonneg : ∀ θ ∈ U, 0 ≤ P θ
  zero_on_fam : ∀ p, P (fam p) = 0
  invariant : ∀ p, ∀ θ ∈ U, torus p θ ∈ U → P (torus p θ) = P θ
  le_var : ∀ θ ∈ U, P θ ≤ c * Var θ

/-- The subspace `𝒲 = Σ_{p ∈ 𝕋⁷} L_p⁻¹ ker Γ(p)` (`L_p⁻¹ K` is the preimage of `K` under `L_p`). -/
def Wsub : Submodule ℝ (Param S3 10) := ⨆ p, (kerGam p).comap (torus p)

lemma Var_nonneg (θ : Param S3 10) : 0 ≤ Var θ :=
  sum_nonneg fun _ _ ↦ mul_nonneg μ₀_pos.le (sq_nonneg _)

/-- **Prop. `prop:nogo` (No-go for invariant penalties).** If `P` is an invariant penalty
(`InvariantPenalty P U c`), then `ker ∇²P(θ⋆) ⊇ 𝒲 = Σ_p L_p⁻¹ ker Γ(p)`, where `θ⋆ = Φ(0)` and
`∇²P(θ⋆)` is the second Fréchet derivative, viewed as the map `h ↦ ∇²P(θ⋆) h`. -/
theorem nogo {P : Param S3 10 → ℝ} {U : Set (Param S3 10)} {c : ℝ}
    (hP : InvariantPenalty P U c) :
    Wsub ≤ LinearMap.ker
      (fderiv ℝ (fderiv ℝ P) (fam 0) : Param S3 10 →ₗ[ℝ] (Param S3 10 →L[ℝ] ℝ)) := by
  set θ := fam 0 with hθdef
  set D := fderiv ℝ (fderiv ℝ P) θ
  have hθU : θ ∈ U := hP.fam_mem 0
  have hmin : IsLocalMin P θ := by
    filter_upwards [hP.isOpen.mem_nhds hθU] with y hy
    rw [hP.zero_on_fam 0]; exact hP.nonneg y hy
  have hgrad : fderiv ℝ P θ = 0 := hmin.fderiv_eq_zero
  have h00 : ∀ v : Param S3 10, P (θ + (0 : ℝ) • v) = 0 := fun v ↦ by simp [θ, hP.zero_on_fam 0]
  have h00' : ∀ v : Param S3 10, fderiv ℝ P (θ + (0 : ℝ) • v) v = 0 := fun v ↦ by simp [hgrad]
  have hpsd : ∀ v, 0 ≤ D v v := fun v ↦ by
    obtain ⟨hd1, hd2⟩ := line_hasDerivAt hP.isOpen hP.contDiffOn hθU v
    refine deriv2_nonneg hd1 hd2 (h00 v) (h00' v) ?_
    filter_upwards [line_mem hP.isOpen hθU v] with t ht using hP.nonneg _ ht
  have hsymm : ∀ v w, D v w = D w v :=
    (hP.contDiffOn.contDiffAt (hP.isOpen.mem_nhds hθU)).isSymmSndFDerivAt (by simp)
  refine iSup_le fun p h hh ↦ ?_
  replace hh : torus p h ∈ kerGam p := hh
  obtain ⟨B, hB⟩ := Var_le_cube p hh
  have hle : D h h ≤ 0 := by
    obtain ⟨hd1, hd2⟩ := line_hasDerivAt hP.isOpen hP.contDiffOn hθU h
    refine deriv2_nonpos (C := max c 0 * B) hd1 hd2 (h00 h) (h00' h) ?_
    filter_upwards [line_mem hP.isOpen hθU h, line_mem hP.isOpen (hP.fam_mem p) (torus p h),
      Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with t h1 h2 h3
    have heq : torus p (θ + t • h) = fam p + t • torus p h := by
      rw [map_add, map_smul, hθdef, torus_fam]
    have ht1 : |t| ≤ 1 := abs_le.2 ⟨h3.1.le, h3.2.le⟩
    rw [← hP.invariant p _ h1 (heq ▸ h2), heq]
    calc P (fam p + t • torus p h) ≤ c * Var (fam p + t • torus p h) := hP.le_var _ h2
      _ ≤ max c 0 * Var (fam p + t • torus p h) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Var_nonneg _)
      _ ≤ max c 0 * (B * |t| ^ 3) := mul_le_mul_of_nonneg_left (hB t ht1) (le_max_right _ _)
      _ = max c 0 * B * |t| ^ 3 := by ring
  exact LinearMap.mem_ker.2 (bilin_eq_zero_of_psd hsymm hpsd (le_antisymm hle (hpsd h)))

/-- **Prop. `prop:nogo`, consequence**: any second-order certificate of the form
"`H + ∇²P(θ⋆) ≻ 0` on `N`" (here `N` is any set of directions, e.g. the normal space `N_{θ⋆}`)
requires `H ≻ 0` on `𝒲 ∩ N`. -/
theorem nogo_certificate {P : Param S3 10 → ℝ} {U : Set (Param S3 10)} {c : ℝ}
    (hP : InvariantPenalty P U c) (H : Param S3 10 → Param S3 10 → ℝ) (N : Set (Param S3 10))
    (hcert : ∀ h ∈ N, h ≠ 0 → 0 < H h h + fderiv ℝ (fderiv ℝ P) (fam 0) h h) :
    ∀ h ∈ Wsub, h ∈ N → h ≠ 0 → 0 < H h h := by
  intro h hW hN h0
  have hk : fderiv ℝ (fderiv ℝ P) (fam 0) h = 0 := LinearMap.mem_ker.1 (nogo hP hW)
  simpa [hk] using hcert h hN h0

end NoGo

end O56

end MAIS05
