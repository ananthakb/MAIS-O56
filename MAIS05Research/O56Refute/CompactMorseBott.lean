module

public import MAIS05Research.O56Refute.SphereHessian

/-!
# O56 refutation: the compact Morse–Bott lemma on a round sphere (paper `lem:4U`)

Paper, Lemma `lem:4U` (*Compact Morse–Bott*): let `S` be a round sphere in a Euclidean space,
`𝓜 ⊂ S` a compact embedded submanifold, and `F ∈ C³(S)` with `F ≡ F₀` and `grad_S F = 0` on
`𝓜` and `Hess_S F ≤ −m₀ < 0` on every normal space of `𝓜` in `S`. Then there is `δ > 0` with
`F < F₀` on `{y ∈ S : 0 < dist(y, 𝓜) < δ}`.

Mathlib has no embedded submanifolds of a Euclidean space, no Riemannian gradient or Hessian,
and no exponential map of the sphere. `compact_morseBott` is stated extrinsically, with exactly the
data the proof uses:

* `S = sphere 0 R`, `R > 0`, in a finite-dimensional real inner product space `E`;
* `𝓜 ⊆ S` is any compact set, with a "tangent space" `T x` at each `x ∈ 𝓜`, required only to
  consist of velocities `c'(0)` of curves `c` with `c(0) = x` that stay in `𝓜` near `t = 0`.
  For a compact embedded `C¹` submanifold and `T x = T_x𝓜` this holds (every tangent vector is
  such a velocity), so the paper's lemma is the special case; images of `C¹` maps
  `Φ : ℝᵏ → E` with `T_{Φ p} ∋ DΦ(p)w` are covered too (`compact_morseBott_range`);
* `F : E → ℝ` is `C²` on an open set `U ⊇ S` (the paper assumes `C³`; a `C^k` function on `S`
  is the restriction of a `C^k` function on a neighbourhood of `S`, e.g. `F(R y/‖y‖)`);
* `grad_S F(x) = 0` means `DF(x) v = 0` for all `v ⊥ x` (the tangent space of `S` at `x`);
* `Hess_S F(x)[ν,ν] = sphereHess F x ν`, the second derivative of `F` along the great circle
  (geodesic) through `x` with velocity `ν` (`SphereHessian.lean`); the normal space of `𝓜` in `S`
  at `x` is `{ν : ν ⊥ x, ν ⊥ T x}`, and `Hess_S F ≤ −m₀` on it means
  `sphereHess F x ν ≤ −m₀ ‖ν‖²`;
* `dist(y, 𝓜)` is the Euclidean (chordal) distance `infDist y 𝓜`, as in the paper's conclusion
  (the paper remarks that chordal and geodesic tubes coincide).

The proof is the paper's: a nearest point `x ∈ 𝓜`, the great circle from `x` to `y`, whose
initial direction is normal to `𝓜` by the first-variation argument, and a uniform second-order
bound along great circles (from compactness; this replaces the paper's bound `|g'''| ≤ C₃`, which
is why `C²` suffices).
-/

@[expose] public noncomputable section

open Set Filter Topology Metric

set_option linter.unusedSectionVars false

namespace MAIS05

namespace O56

/-! ## A one-dimensional lemma -/

/-- If `g'(0) = 0` and `g'' ≤ −c` on `[0, s₀]`, then `g(s) ≤ g(0) − (c/2) s²` on `[0, s₀]`.
Used for `lem:4U` (Compact Morse–Bott). -/
lemma le_sub_sq_of_deriv2_le {g g1 g2 : ℝ → ℝ} {s₀ c : ℝ}
    (hg : ∀ t, HasDerivAt g (g1 t) t) (hg1 : ∀ t, HasDerivAt g1 (g2 t) t) (h0 : g1 0 = 0)
    (hle : ∀ t ∈ Icc 0 s₀, g2 t ≤ -c) : ∀ s ∈ Icc 0 s₀, g s ≤ g 0 - c / 2 * s ^ 2 := by
  have hk : ∀ t, HasDerivAt (fun t ↦ g1 t + c * t) (g2 t + c) t := fun t ↦
    (hg1 t).add ((hasDerivAt_id t).const_mul c |>.congr_deriv (by simp))
  have hkanti : AntitoneOn (fun t ↦ g1 t + c * t) (Icc 0 s₀) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 s₀)
      (fun t _ ↦ (hk t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hk t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [(hk t).deriv]
    rw [interior_Icc] at ht
    linarith [hle t (Ioo_subset_Icc_self ht)]
  have hl : ∀ t, HasDerivAt (fun t ↦ g t + c / 2 * t ^ 2) (g1 t + c * t) t := fun t ↦
    (hg t).add (((hasDerivAt_pow 2 t).const_mul (c / 2)).congr_deriv (by simp; ring))
  have hlanti : AntitoneOn (fun t ↦ g t + c / 2 * t ^ 2) (Icc 0 s₀) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 s₀)
      (fun t _ ↦ (hl t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hl t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [(hl t).deriv]
    rw [interior_Icc] at ht
    have h0s : (0 : ℝ) ∈ Icc 0 s₀ := ⟨le_rfl, ht.1.le.trans ht.2.le⟩
    have := hkanti h0s (Ioo_subset_Icc_self ht) ht.1.le
    simp only [h0, mul_zero, add_zero] at this
    linarith
  intro s hs
  have h0s : (0 : ℝ) ∈ Icc 0 s₀ := ⟨le_rfl, hs.1.trans hs.2⟩
  have := hlanti h0s hs hs.1
  simp at this
  linarith

/-! ## Great circles through a point of the sphere of radius `R` with a unit direction -/

section Sphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The unit-speed great circle `t ↦ cos(t/R) x + R sin(t/R) e` (for `‖x‖ = R`, `‖e‖ = 1`). -/
def gcUnit (R : ℝ) (x e : E) (t : ℝ) : E := Real.cos (t / R) • x + (R * Real.sin (t / R)) • e

/-- Its velocity. -/
def gcUnitVel (R : ℝ) (x e : E) (t : ℝ) : E :=
  (-(1 / R * Real.sin (t / R))) • x + Real.cos (t / R) • e

/-- Auxiliary lemma for `lem:4U` (Compact Morse–Bott). -/
lemma gcRate_eq {R : ℝ} {x e : E} (hx : ‖x‖ = R) (he : ‖e‖ = 1) : gcRate x e = 1 / R := by
  simp [gcRate, hx, he]

/-- Auxiliary lemma for `lem:4U` (Compact Morse–Bott). -/
lemma greatCircle_eq_gcUnit {R : ℝ} {x e : E} (hx : ‖x‖ = R) (he : ‖e‖ = 1) :
    greatCircle x e = gcUnit R x e := by
  funext t
  simp only [greatCircle, gcUnit, gcRate_eq hx he, hx, he, div_one, mul_one_div]

/-- Auxiliary lemma for `lem:4U` (Compact Morse–Bott). -/
lemma greatCircleVel_eq_gcUnitVel {R : ℝ} (hR : 0 < R) {x e : E} (hx : ‖x‖ = R)
    (he : ‖e‖ = 1) : greatCircleVel x e = gcUnitVel R x e := by
  funext t
  simp only [greatCircleVel, gcUnitVel, gcRate_eq hx he, hx, he, div_one, mul_one_div]
  congr 2
  field_simp

/-- Auxiliary lemma for `lem:4U` (Compact Morse–Bott). -/
lemma continuous_gcUnit (R : ℝ) : Continuous fun z : (E × E) × ℝ ↦ gcUnit R z.1.1 z.1.2 z.2 := by
  unfold gcUnit; fun_prop

/-- Auxiliary lemma for `lem:4U` (Compact Morse–Bott). -/
lemma continuous_gcUnitVel (R : ℝ) :
    Continuous fun z : (E × E) × ℝ ↦ gcUnitVel R z.1.1 z.1.2 z.2 := by
  unfold gcUnitVel; fun_prop

/-- The second derivative of `F` along `gcUnit`. -/
def gcPsi (R : ℝ) (F : E → ℝ) (z : (E × E) × ℝ) : ℝ :=
  fderiv ℝ (fderiv ℝ F) (gcUnit R z.1.1 z.1.2 z.2) (gcUnitVel R z.1.1 z.1.2 z.2)
      (gcUnitVel R z.1.1 z.1.2 z.2)
    + fderiv ℝ F (gcUnit R z.1.1 z.1.2 z.2) ((-((1 / R) ^ 2)) • gcUnit R z.1.1 z.1.2 z.2)

end Sphere

/-! ## The lemma -/

/-- **Lemma `lem:4U` (Compact Morse–Bott), extrinsic form.** Let `S = sphere 0 R` in a
finite-dimensional real inner product space, `𝓜 ⊆ S` compact, and `T x` (`x ∈ 𝓜`) sets of
velocities of curves in `𝓜` through `x` (the tangent spaces of `𝓜`). Let `F` be `C²` on an open
set `U ⊇ S`, with `F ≡ F₀` and `grad_S F = 0` on `𝓜`, and `Hess_S F(x)[ν,ν] ≤ −m₀‖ν‖²` for every
`x ∈ 𝓜` and every `ν` in the normal space `{ν ⊥ x, ν ⊥ T x}` of `𝓜` in `S` at `x`. Then there
is `δ > 0` with `F < F₀` on `{y ∈ S : 0 < dist(y, 𝓜) < δ}`. -/
theorem compact_morseBott {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {R : ℝ} (hR : 0 < R) {M : Set E} (hMc : IsCompact M)
    (hMS : M ⊆ sphere 0 R) (T : E → Set E)
    (hT : ∀ x ∈ M, ∀ v ∈ T x, ∃ c : ℝ → E, c 0 = x ∧ HasDerivAt c v 0 ∧ ∀ᶠ t in 𝓝 0, c t ∈ M)
    {U : Set E} (hU : IsOpen U) (hSU : sphere (0 : E) R ⊆ U) {F : E → ℝ}
    (hF : ContDiffOn ℝ 2 F U) {F₀ m₀ : ℝ} (hm₀ : 0 < m₀) (hF₀ : ∀ x ∈ M, F x = F₀)
    (hgrad : ∀ x ∈ M, ∀ v, inner ℝ x v = 0 → fderiv ℝ F x v = 0)
    (hHess : ∀ x ∈ M, ∀ ν, inner ℝ x ν = 0 → (∀ v ∈ T x, inner ℝ ν v = 0) →
      sphereHess F x ν ≤ -m₀ * ‖ν‖ ^ 2) :
    ∃ δ > 0, ∀ y ∈ sphere (0 : E) R, 0 < infDist y M → infDist y M < δ → F y < F₀ := by
  have hRne : R ≠ 0 := hR.ne'
  have hxR : ∀ x ∈ M, ‖x‖ = R := fun x hx ↦ by simpa using hMS hx
  -- the compact set of (point, unit tangent direction, time)
  set K : Set ((E × E) × ℝ) := ((M ×ˢ sphere (0 : E) 1) ×ˢ Icc 0 1) ∩
    {z | inner ℝ z.1.1 z.1.2 = 0} with hKdef
  have hKc : IsCompact K :=
    ((hMc.prod (isCompact_sphere 0 1)).prod isCompact_Icc).inter_right
      (isClosed_eq (continuous_fst.comp continuous_fst |>.inner
        (continuous_snd.comp continuous_fst)) continuous_const)
  have hgcS : ∀ z ∈ K, gcUnit R z.1.1 z.1.2 z.2 ∈ U := by
    rintro z ⟨⟨⟨hx, he⟩, -⟩, hxe⟩
    have hx' := hxR _ hx
    have he' : ‖z.1.2‖ = 1 := by simpa using he
    apply hSU
    rw [← greatCircle_eq_gcUnit hx' he', ← hx']
    exact greatCircle_mem_sphere hxe _
  have hPsi : ContinuousOn (gcPsi R F) K := by
    have h2 := (continuousOn_fderiv_fderiv_of_contDiffOn hU hF).comp
      (continuous_gcUnit R).continuousOn hgcS
    have h1 := (continuousOn_fderiv_of_contDiffOn hU hF).comp
      (continuous_gcUnit R).continuousOn hgcS
    have hv := (continuous_gcUnitVel (E := E) R).continuousOn (s := K)
    have hw : ContinuousOn (fun z : (E × E) × ℝ ↦ (-((1 / R) ^ 2)) • gcUnit R z.1.1 z.1.2 z.2) K :=
      (continuous_const.smul (continuous_gcUnit R)).continuousOn
    exact ((h2.clm_apply hv).clm_apply hv).add (h1.clm_apply hw)
  obtain ⟨η, hη, hηK⟩ := Metric.uniformContinuousOn_iff.1
    (hKc.uniformContinuousOn_of_continuous hPsi) (m₀ / 2) (by positivity)
  set s₀ := min 1 (η / 2) with hs₀
  have hs₀pos : 0 < s₀ := lt_min one_pos (by positivity)
  -- second derivative along great circles, and its value at `0`
  have hderiv : ∀ x ∈ M, ∀ e : E, ‖e‖ = 1 → inner ℝ x e = 0 →
      (∀ t, HasDerivAt (fun t ↦ F (greatCircle x e t))
        (deriv (fun t ↦ F (greatCircle x e t)) t) t) ∧
      (∀ t, HasDerivAt (deriv fun t ↦ F (greatCircle x e t)) (gcPsi R F ((x, e), t)) t) := by
    intro x hx e he hxe
    have hx' := hxR x hx
    have hSU' : sphere (0 : E) ‖x‖ ⊆ U := hx' ▸ hSU
    refine ⟨fun t ↦ (hasDerivAt_comp_greatCircle hU hF hxe hSU' t).differentiableAt.hasDerivAt,
      fun t ↦ ?_⟩
    refine (hasDerivAt_deriv_comp_greatCircle hU hF hxe hSU' t).congr_deriv ?_
    rw [greatCircle_eq_gcUnit hx' he, greatCircleVel_eq_gcUnitVel hR hx' he, gcRate_eq hx' he]
    rfl
  -- the uniform bound `Ψ ≤ −m₀/2` on `[0, s₀]` along normal directions
  have hbound : ∀ x ∈ M, ∀ e : E, ‖e‖ = 1 → inner ℝ x e = 0 → (∀ v ∈ T x, inner ℝ e v = 0) →
      ∀ t ∈ Icc 0 s₀, gcPsi R F ((x, e), t) ≤ -(m₀ / 2) := by
    intro x hx e he hxe heT t ht
    have hz0 : ((x, e), (0 : ℝ)) ∈ K :=
      ⟨⟨⟨hx, by simpa using he⟩, ⟨le_rfl, zero_le_one⟩⟩, hxe⟩
    have hzt : ((x, e), t) ∈ K :=
      ⟨⟨⟨hx, by simpa using he⟩, ⟨ht.1, ht.2.trans (min_le_left _ _)⟩⟩, hxe⟩
    have hdist : dist ((x, e), t) ((x, e), (0 : ℝ)) < η := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      exact max_lt hη (ht.2.trans (min_le_right _ _) |>.trans_lt (by linarith))
    have h1 := hηK _ hzt _ hz0 hdist
    have h0 : gcPsi R F ((x, e), 0) = sphereHess F x e := by
      rw [sphereHess, ((hderiv x hx e he hxe).2 0).deriv]
    have hH := hHess x hx e hxe heT
    rw [he, one_pow, mul_one] at hH
    rw [Real.dist_eq] at h1
    have := (abs_lt.1 h1).2
    linarith
  -- the radius
  refine ⟨min R (s₀ / 2), lt_min hR (by positivity), fun y hy hd0 hd ↦ ?_⟩
  have hyR : ‖y‖ = R := by simpa using hy
  have hne : M.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h, infDist_empty] at hd0
    exact lt_irrefl _ hd0
  obtain ⟨x, hx, hxd⟩ := hMc.exists_infDist_eq_dist hne y
  have hx' := hxR x hx
  set d := ‖y - x‖ with hd_def
  have hdd : infDist y M = d := by rw [hxd, dist_eq_norm]
  rw [hdd] at hd0 hd
  have hdR : d < R := hd.trans_le (min_le_left _ _)
  have hds : d < s₀ / 2 := hd.trans_le (min_le_right _ _)
  -- the cosine of the angle
  set a := inner ℝ x y / R ^ 2 with ha
  have hR2 : (0 : ℝ) < R ^ 2 := by positivity
  have hd2 : d ^ 2 = 2 * R ^ 2 - 2 * inner ℝ x y := by
    rw [hd_def, norm_sub_sq_real, hyR, hx', real_inner_comm]; ring
  have hxy : inner ℝ x y = a * R ^ 2 := by rw [ha]; field_simp
  have ha1 : a = 1 - d ^ 2 / (2 * R ^ 2) := by
    rw [ha]; field_simp; linarith
  have ha_lt : a < 1 := by
    rw [ha1]; have : 0 < d ^ 2 / (2 * R ^ 2) := by positivity
    linarith
  have ha_gt : 1 / 2 < a := by
    rw [ha1]
    have : d ^ 2 / (2 * R ^ 2) < 1 / 2 := by
      rw [div_lt_iff₀ (by positivity)]; nlinarith
    linarith
  -- the unit normal direction from `x` towards `y`
  set w := y - a • x with hw
  have hxw : inner ℝ x w = 0 := by
    rw [hw, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hx', hxy]; ring
  have hw2 : ‖w‖ ^ 2 = R ^ 2 * (1 - a ^ 2) := by
    rw [hw, norm_sub_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      hyR, hx', real_inner_comm, hxy]; ring
  have hwpos : 0 < ‖w‖ := by
    have : 0 < ‖w‖ ^ 2 := by rw [hw2]; apply mul_pos hR2; nlinarith
    rcases (norm_nonneg w).eq_or_lt with h | h
    · rw [← h] at this; simp at this
    · exact h
  set e := ‖w‖⁻¹ • w with he_def
  have he1 : ‖e‖ = 1 := by
    rw [he_def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hwpos.ne']
  have hxe : inner ℝ x e = 0 := by rw [he_def, inner_smul_right, hxw, mul_zero]
  -- `e` is normal to `𝓜` at `x` (first variation)
  have heT : ∀ v ∈ T x, inner ℝ e v = 0 := by
    intro v hv
    obtain ⟨c, hc0, hcd, hcM⟩ := hT x hx v hv
    have hxv : inner ℝ x v = 0 := by
      have h1 : HasDerivAt (fun t ↦ ‖c t‖ ^ 2) (2 * inner ℝ (c 0) v) 0 := by
        simpa using hcd.norm_sq
      have h2 : HasDerivAt (fun t ↦ ‖c t‖ ^ 2) 0 0 :=
        (hasDerivAt_const (0 : ℝ) (R ^ 2)).congr_of_eventuallyEq
          (hcM.mono fun t ht ↦ by show ‖c t‖ ^ 2 = R ^ 2; rw [hxR _ ht])
      have := h1.unique h2
      rw [hc0] at this; linarith
    have hyv : inner ℝ (x - y) v = 0 := by
      have h1 : HasDerivAt (fun t ↦ ‖c t - y‖ ^ 2) (2 * inner ℝ (c 0 - y) v) 0 := by
        simpa using (hcd.sub_const y).norm_sq
      have hmin : IsLocalMin (fun t ↦ ‖c t - y‖ ^ 2) 0 := by
        filter_upwards [hcM] with t ht
        have h3 : infDist y M ≤ dist y (c t) := infDist_le_dist_of_mem ht
        rw [hdd, dist_eq_norm, ← norm_neg, neg_sub] at h3
        rw [hc0, ← norm_neg, neg_sub]
        exact pow_le_pow_left₀ (norm_nonneg _) h3 2
      have := hmin.hasDerivAt_eq_zero h1
      rw [hc0] at this; linarith
    have hyv' : inner ℝ y v = 0 := by
      rw [inner_sub_left, hxv] at hyv; linarith
    rw [he_def, inner_smul_left, hw, inner_sub_left, inner_smul_left, hyv', hxv]
    simp
  -- the angle and the arc length
  set φ := Real.arccos a with hφ
  have hcos : Real.cos φ = a := Real.cos_arccos (by linarith) ha_lt.le
  have hφ0 : 0 < φ := Real.arccos_pos.2 ha_lt
  have hφπ : φ ≤ Real.pi := Real.arccos_le_pi a
  have hsin : R * Real.sin φ = ‖w‖ := by
    have hs0 : 0 ≤ Real.sin φ := Real.sin_nonneg_of_nonneg_of_le_pi hφ0.le hφπ
    have hsq : (R * Real.sin φ) ^ 2 = ‖w‖ ^ 2 := by
      rw [hw2, mul_pow, Real.sin_sq, hcos]
    exact (pow_left_inj₀ (mul_nonneg hR.le hs0) (norm_nonneg _) two_ne_zero).1 hsq
  set s := R * φ with hs_def
  have hs0 : 0 < s := mul_pos hR hφ0
  have hys : gcUnit R x e s = y := by
    rw [gcUnit, hs_def, mul_div_cancel_left₀ _ hRne, hcos, hsin, he_def, smul_smul,
      mul_inv_cancel₀ hwpos.ne', one_smul, hw]
    abel
  -- `s ≤ s₀` by Jordan's inequality
  have hss : s ≤ s₀ := by
    have hJ := Real.mul_le_sin (x := φ / 2) (by positivity) (by linarith)
    have hsin2 : Real.sin (φ / 2) ^ 2 = d ^ 2 / (4 * R ^ 2) := by
      have h := Real.cos_sq_add_sin_sq (φ / 2)
      have h2 : Real.cos φ = 2 * Real.cos (φ / 2) ^ 2 - 1 := by
        rw [← Real.cos_two_mul]; ring_nf
      rw [hcos, ha1] at h2
      field_simp
      nlinarith
    have hpi := Real.pi_pos
    have h1 : (2 / Real.pi * (φ / 2)) ^ 2 ≤ (d / (2 * R)) ^ 2 := by
      rw [div_pow, show (2 * R) ^ 2 = 4 * R ^ 2 by ring, ← hsin2]
      exact pow_le_pow_left₀ (by positivity) hJ 2
    have h2 : 2 / Real.pi * (φ / 2) ≤ d / (2 * R) :=
      (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h1
    have h3 : φ ≤ Real.pi * d / (2 * R) := by
      rw [show 2 / Real.pi * (φ / 2) = φ / Real.pi by field_simp] at h2
      rw [div_le_iff₀ hpi] at h2
      calc φ ≤ d / (2 * R) * Real.pi := h2
        _ = Real.pi * d / (2 * R) := by ring
    have h4 : s ≤ Real.pi * d / 2 := by
      rw [hs_def]
      calc R * φ ≤ R * (Real.pi * d / (2 * R)) := by gcongr
        _ = Real.pi * d / 2 := by field_simp
    have := Real.pi_le_four
    nlinarith [hd0]
  -- conclude along the great circle
  obtain ⟨hg, hg1⟩ := hderiv x hx e he1 hxe
  have hg10 : deriv (fun t ↦ F (greatCircle x e t)) 0 = 0 := by
    rw [(hasDerivAt_comp_greatCircle hU hF hxe (hx' ▸ hSU) 0).deriv, greatCircle_zero,
      greatCircleVel_zero (by rintro rfl; simp at hx'; exact hRne hx'.symm) e]
    exact hgrad x hx e hxe
  have key := le_sub_sq_of_deriv2_le hg hg1 hg10 (hbound x hx e he1 hxe heT) s ⟨hs0.le, hss⟩
  rw [greatCircle_zero, hF₀ x hx, greatCircle_eq_gcUnit hx' he1, hys] at key
  have : 0 < m₀ / 2 / 2 * s ^ 2 := by positivity
  linarith

/-- **Lemma `lem:4U` for a parametrized family.** The case `𝓜 = range Φ` of a map
`Φ : F → E` (e.g. `F = ℝᵏ`) differentiable everywhere with compact range in the sphere, with the
tangent directions `T_{Φ p} = ⋃_{Φ q = Φ p} range DΦ(q)`; the normal-space condition is required for
`ν ⊥ Φ p` orthogonal to all `DΦ(q) w` with `Φ q = Φ p`. (No immersion hypothesis is needed.) -/
theorem compact_morseBott_range {E F' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F'] [NormedSpace ℝ F'] {R : ℝ} (hR : 0 < R)
    {Φ : F' → E} {D : F' → F' →L[ℝ] E} (hΦ : ∀ p, HasFDerivAt Φ (D p) p)
    (hc : IsCompact (range Φ)) (hS : ∀ p, ‖Φ p‖ = R)
    {U : Set E} (hU : IsOpen U) (hSU : sphere (0 : E) R ⊆ U) {F : E → ℝ}
    (hF : ContDiffOn ℝ 2 F U) {F₀ m₀ : ℝ} (hm₀ : 0 < m₀) (hF₀ : ∀ p, F (Φ p) = F₀)
    (hgrad : ∀ p, ∀ v, inner ℝ (Φ p) v = 0 → fderiv ℝ F (Φ p) v = 0)
    (hHess : ∀ p, ∀ ν, inner ℝ (Φ p) ν = 0 → (∀ q w, Φ q = Φ p → inner ℝ ν (D q w) = 0) →
      sphereHess F (Φ p) ν ≤ -m₀ * ‖ν‖ ^ 2) :
    ∃ δ > 0, ∀ y ∈ sphere (0 : E) R, 0 < infDist y (range Φ) → infDist y (range Φ) < δ →
      F y < F₀ := by
  refine compact_morseBott hR hc (fun _ ⟨p, hp⟩ ↦ by rw [← hp]; simpa using hS p)
    (fun x ↦ {v | ∃ q w, Φ q = x ∧ v = D q w}) ?_ hU hSU hF hm₀ ?_ ?_ ?_
  · rintro x - v ⟨q, w, rfl, rfl⟩
    refine ⟨fun t ↦ Φ (q + t • w), by simp, ?_, Eventually.of_forall fun t ↦ ⟨_, rfl⟩⟩
    have h : HasDerivAt (fun t : ℝ ↦ q + t • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add q
    have hΦ' : HasFDerivAt Φ (D q) (q + (0 : ℝ) • w) := by simpa using hΦ q
    exact hΦ'.comp_hasDerivAt (0 : ℝ) h
  · rintro _ ⟨p, rfl⟩; exact hF₀ p
  · rintro _ ⟨p, rfl⟩; exact hgrad p
  · rintro _ ⟨p, rfl⟩ ν hν hT
    exact hHess p ν hν fun q w hq ↦ hT _ ⟨q, w, hq, rfl⟩

end O56

end MAIS05
