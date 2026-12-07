module

public import MAIS05Research.Existence

/-!
# O56 refutation, part 1: margins and the smoothed margin (`paper/o56.tex` §2.2–2.3 and §5.2)

For a finite group `G` and `σ = x²`:

* `O56.margin θ p c = f_θ(a,b,ab) − f_θ(a,b,c)` for a pair `p = (a,b)` and a rival `c ≠ ab`
  (`O56.rivals p`); margins are cubic-homogeneous (`margin_smul`);
* `O56.expSum θ p = E_p = ∑_{c ≠ ab} e^{−q_{p,c}}` and
  `O56.smoothedLoss θ = ℒ = ∑_p log(1 + E_p)`, which equals `|G|²·CE` (`smoothedLoss_eq`);
* `O56.qmin θ = min_k q_k(θ)` (nontrivial `G`), `O56.gammaBar θ = qmin θ / ‖θ‖³`;
  `γ̄(θ) > 0` forces `ℓ̃_θ ≠ 0` (`centeredLogit_ne_zero_of_gammaBar_pos`, Lemma 3.3(b) of the paper);
* `O56.smoothedMargin θ = S(θ) = −log(e^ℒ − 1) / ‖θ‖³` (the smoothed margin `γ̃` of the paper), with the
  two-sided comparison `smoothedMargin_le_gammaBar` and `smoothedMargin_ge` (Lemma 5.1 of the paper);
* Euler's identity for `ℒ` (`fderiv_smoothedLoss_self`; Lemma 5.2 of the paper):
  `Dℒ(θ)θ = −3 ∑_p (∑_c q e^{−q}) / (1 + E_p)`.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set
open scoped Classical

set_option linter.unusedSectionVars false

namespace MAIS05

namespace O56

variable {G : Type} [Group G] [Fintype G] {m : ℕ}

/-! ## Margins -/

/-- The margin `q_{(a,b),c}(θ) = f_θ(a,b,ab) − f_θ(a,b,c)`. -/
def margin (θ : Param G m) (p : G × G) (c : G) : ℝ :=
  logitVec θ (p.1, p.2, p.1 * p.2) - logitVec θ (p.1, p.2, c)

/-- The rivals `c ≠ ab` of the pair `p = (a, b)`. -/
def rivals (p : G × G) : Finset G := Finset.univ.erase (p.1 * p.2)

/-- `E_p(θ) = ∑_{c ≠ ab} e^{−q_{p,c}(θ)}`. -/
def expSum (θ : Param G m) (p : G × G) : ℝ := ∑ c ∈ rivals p, Real.exp (-margin θ p c)

/-- The total (unnormalized) loss `ℒ(θ) = ∑_{a,b} log(1 + E_{ab}(θ)) = |G|² CE(θ)`. -/
def smoothedLoss (θ : Param G m) : ℝ := ∑ p : G × G, Real.log (1 + expSum θ p)

/-- `D_p(θ) = ∑_{c ≠ ab} q_{p,c} e^{−q_{p,c}}` (minus one third of the radial derivative of
`E_p`). -/
def qexpSum (θ : Param G m) (p : G × G) : ℝ :=
  ∑ c ∈ rivals p, margin θ p c * Real.exp (-margin θ p c)

lemma margin_smul (s : ℝ) (θ : Param G m) (p : G × G) (c : G) :
    margin (s • θ) p c = s ^ 3 * margin θ p c := by
  simp only [margin, logitVec_smul, Pi.smul_apply, smul_eq_mul]
  ring

lemma card_rivals (p : G × G) : (rivals p).card = Fintype.card G - 1 := by
  simp [rivals]

lemma rivals_nonempty [Nontrivial G] (p : G × G) : (rivals p).Nonempty := by
  obtain ⟨c, hc⟩ := exists_ne (p.1 * p.2)
  exact ⟨c, by simp [rivals, hc]⟩

lemma expSum_nonneg (θ : Param G m) (p : G × G) : 0 ≤ expSum θ p :=
  Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le

lemma exp_neg_margin_le_expSum (θ : Param G m) {p : G × G} {c : G} (hc : c ∈ rivals p) :
    Real.exp (-margin θ p c) ≤ expSum θ p :=
  Finset.single_le_sum (f := fun c ↦ Real.exp (-margin θ p c)) (fun _ _ ↦ (Real.exp_pos _).le) hc

lemma log_one_add_expSum_nonneg (θ : Param G m) (p : G × G) :
    0 ≤ Real.log (1 + expSum θ p) :=
  Real.log_nonneg (by linarith [expSum_nonneg θ p])

lemma log_one_add_expSum_le (θ : Param G m) (p : G × G) :
    Real.log (1 + expSum θ p) ≤ smoothedLoss θ :=
  Finset.single_le_sum (f := fun p ↦ Real.log (1 + expSum θ p))
    (fun p _ ↦ log_one_add_expSum_nonneg θ p) (Finset.mem_univ p)

lemma smoothedLoss_nonneg (θ : Param G m) : 0 ≤ smoothedLoss θ :=
  Finset.sum_nonneg fun p _ ↦ log_one_add_expSum_nonneg θ p

/-! ## `ℒ = |G|² CE` -/

lemma sum_exp_logitVec (θ : Param G m) (p : G × G) :
    ∑ c, Real.exp (logitVec θ (p.1, p.2, c)) =
      Real.exp (logitVec θ (p.1, p.2, p.1 * p.2)) * (1 + expSum θ p) := by
  rw [mul_add, mul_one, expSum, Finset.mul_sum, rivals,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (p.1 * p.2))]
  congr 1
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [← Real.exp_add]
  congr 1
  simp only [margin]
  ring

lemma log_sum_exp_sub (θ : Param G m) (p : G × G) :
    Real.log (∑ c, Real.exp (logitVec θ (p.1, p.2, c))) - logitVec θ (p.1, p.2, p.1 * p.2) =
      Real.log (1 + expSum θ p) := by
  rw [sum_exp_logitVec, Real.log_mul (Real.exp_pos _).ne'
    (by linarith [expSum_nonneg θ p] : (1 + expSum θ p) ≠ 0), Real.log_exp]
  ring

/-- `ℒ = |G|² CE`. -/
lemma smoothedLoss_eq (θ : Param G m) :
    smoothedLoss θ = (Fintype.card G : ℝ) ^ 2 * crossEntropy .quad θ := by
  rw [crossEntropy_quad_eq, Function.comp_apply, ceOf, smoothedLoss, ← mul_assoc,
    mul_one_div_cancel (by positivity), one_mul, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  exact (log_sum_exp_sub θ (a, b)).symm

lemma smoothedLoss_eq_fun :
    (smoothedLoss : Param G m → ℝ) =
      fun θ ↦ (Fintype.card G : ℝ) ^ 2 * crossEntropy .quad θ :=
  funext smoothedLoss_eq

lemma contDiff_smoothedLoss {n : ℕ∞} : ContDiff ℝ n (smoothedLoss : Param G m → ℝ) := by
  rw [smoothedLoss_eq_fun]
  exact contDiff_const.mul contDiff_crossEntropy

lemma continuous_smoothedLoss : Continuous (smoothedLoss : Param G m → ℝ) :=
  (contDiff_smoothedLoss (n := 0)).continuous

/-! ## The minimal margin -/

variable (G) in
/-- All margin indices `((a,b),c)` with `c ≠ ab`. -/
def marginSet : Finset ((G × G) × G) := Finset.univ.filter fun x ↦ x.2 ≠ x.1.1 * x.1.2

lemma mem_marginSet {x : (G × G) × G} : x ∈ marginSet G ↔ x.2 ∈ rivals x.1 := by
  simp [marginSet, rivals]

lemma marginSet_nonempty [Nontrivial G] : (marginSet G).Nonempty := by
  obtain ⟨c, hc⟩ := rivals_nonempty ((1 : G), (1 : G))
  exact ⟨((1, 1), c), mem_marginSet.2 hc⟩

variable [Nontrivial G]

/-- The minimal margin `q_min(θ) = min_{c ≠ ab} q_{(a,b),c}(θ)`. -/
def qmin (θ : Param G m) : ℝ := (marginSet G).inf' marginSet_nonempty fun x ↦ margin θ x.1 x.2

/-- The normalized margin `γ̄(θ) = q_min(θ) / ‖θ‖³`. -/
def gammaBar (θ : Param G m) : ℝ := qmin θ / ‖θ‖ ^ 3

lemma qmin_le (θ : Param G m) {p : G × G} {c : G} (hc : c ∈ rivals p) :
    qmin θ ≤ margin θ p c :=
  Finset.inf'_le (s := marginSet G) (fun x ↦ margin θ x.1 x.2) (b := (p, c)) (mem_marginSet.2 hc)

lemma exists_margin_eq_qmin (θ : Param G m) :
    ∃ p : G × G, ∃ c ∈ rivals p, margin θ p c = qmin θ := by
  obtain ⟨x, hx, h⟩ := Finset.exists_mem_eq_inf' (marginSet_nonempty (G := G))
    (fun x ↦ margin θ x.1 x.2)
  exact ⟨x.1, x.2, mem_marginSet.1 hx, h.symm⟩

lemma le_qmin {θ : Param G m} {a : ℝ} (h : ∀ p, ∀ c ∈ rivals p, a ≤ margin θ p c) :
    a ≤ qmin θ :=
  Finset.le_inf' _ _ fun x hx ↦ h x.1 x.2 (mem_marginSet.1 hx)

/-- **Lemma 3.3(b)**: if `γ̄(θ) > 0` then `ℓ̃_θ ≠ 0`. If `ℓ̃_θ = 0`, each `f_θ(a,b)(·)` is
constant, so every margin is `0`, and so is `q_min(θ)`. -/
theorem centeredLogit_ne_zero_of_gammaBar_pos {θ : Param G m} (h : 0 < gammaBar θ) :
    centeredLogit .quad θ ≠ 0 := by
  intro h0
  have hm : ∀ p c, margin θ p c = 0 := fun p c ↦ by
    have h1 := congrFun h0 (p.1, p.2, p.1 * p.2)
    have h2 := congrFun h0 (p.1, p.2, c)
    simp only [centeredLogit, Pi.zero_apply] at h1 h2
    simp only [margin, logitVec]
    linarith
  obtain ⟨p, c, -, hq⟩ := exists_margin_eq_qmin θ
  rw [gammaBar, ← hq, hm, zero_div] at h
  exact lt_irrefl _ h

lemma qmin_smul {s : ℝ} (hs : 0 ≤ s) (θ : Param G m) : qmin (s • θ) = s ^ 3 * qmin θ := by
  have hs3 : 0 ≤ s ^ 3 := pow_nonneg hs 3
  refine le_antisymm ?_ (le_qmin fun p c hc ↦ ?_)
  · obtain ⟨p, c, hc, h⟩ := exists_margin_eq_qmin θ
    rw [← h, ← margin_smul]
    exact qmin_le _ hc
  · rw [margin_smul]
    exact mul_le_mul_of_nonneg_left (qmin_le θ hc) hs3

lemma qmin_zero : qmin (0 : Param G m) = 0 := by
  have := qmin_smul (le_refl 0) (0 : Param G m)
  simpa using this

lemma continuous_margin (p : G × G) (c : G) : Continuous fun θ : Param G m ↦ margin θ p c := by
  have h := (contDiff_logitVec (G := G) (m := m) (n := 0)).continuous
  have h1 : ∀ x, Continuous fun θ : Param G m ↦ logitVec θ x := fun x ↦ (continuous_apply x).comp h
  exact (h1 _).sub (h1 _)

lemma continuous_qmin : Continuous (qmin : Param G m → ℝ) := by
  have : (qmin : Param G m → ℝ) = fun θ ↦ (marginSet G).inf' marginSet_nonempty
      fun x ↦ margin θ x.1 x.2 := rfl
  rw [this]
  exact Continuous.finset_inf'_apply _ fun x _ ↦ continuous_margin x.1 x.2

lemma exp_neg_qmin_le_expSum (θ : Param G m) :
    ∃ p, Real.exp (-qmin θ) ≤ expSum θ p := by
  obtain ⟨p, c, hc, h⟩ := exists_margin_eq_qmin θ
  exact ⟨p, h ▸ exp_neg_margin_le_expSum θ hc⟩

/-- `ℒ ≥ log(1 + e^{−q_min})`. -/
lemma log_one_add_exp_neg_qmin_le (θ : Param G m) :
    Real.log (1 + Real.exp (-qmin θ)) ≤ smoothedLoss θ := by
  obtain ⟨p, hp⟩ := exp_neg_qmin_le_expSum θ
  exact (Real.log_le_log (by positivity) (by linarith)).trans (log_one_add_expSum_le θ p)

lemma smoothedLoss_pos (θ : Param G m) : 0 < smoothedLoss θ :=
  (Real.log_pos (by linarith [Real.exp_pos (-qmin θ)])).trans_le
    (log_one_add_exp_neg_qmin_le θ)

lemma expSum_le (θ : Param G m) (p : G × G) :
    expSum θ p ≤ (Fintype.card G - 1 : ℝ) * Real.exp (-qmin θ) := by
  have h1 : expSum θ p ≤ ∑ _c ∈ rivals p, Real.exp (-qmin θ) :=
    Finset.sum_le_sum fun c hc ↦ Real.exp_le_exp.2 (neg_le_neg (qmin_le θ hc))
  rw [Finset.sum_const, card_rivals, nsmul_eq_mul] at h1
  rwa [Nat.cast_sub Fintype.card_pos, Nat.cast_one] at h1

/-- `ℒ ≤ |G|²(|G| − 1) e^{−q_min}`. -/
lemma smoothedLoss_le (θ : Param G m) :
    smoothedLoss θ ≤
      (Fintype.card G : ℝ) ^ 2 * (Fintype.card G - 1 : ℝ) * Real.exp (-qmin θ) := by
  have h : smoothedLoss θ ≤ ∑ _p : G × G, (Fintype.card G - 1 : ℝ) * Real.exp (-qmin θ) := by
    refine Finset.sum_le_sum fun p _ ↦ ?_
    have := Real.log_le_sub_one_of_pos (by linarith [expSum_nonneg θ p] : 0 < 1 + expSum θ p)
    linarith [expSum_le θ p]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul] at h
  convert h using 1
  push_cast
  ring

/-! ## The smoothed margin -/

/-- `Z(θ) = e^{ℒ(θ)} − 1 = ∏_p (1 + E_p) − 1`. -/
def zeta (θ : Param G m) : ℝ := Real.exp (smoothedLoss θ) - 1

/-- The Lyu–Li smoothed margin `S(θ) = −log Z(θ) / ‖θ‖³`. -/
def smoothedMargin (θ : Param G m) : ℝ := -Real.log (zeta θ) / ‖θ‖ ^ 3

lemma zeta_pos (θ : Param G m) : 0 < zeta θ := by
  have := Real.add_one_lt_exp (smoothedLoss_pos θ).ne'
  simp only [zeta]
  linarith [smoothedLoss_pos θ]

lemma le_zeta_of_log_le {θ : Param G m} {y : ℝ} (hy : 0 ≤ y)
    (h : Real.log (1 + y) ≤ smoothedLoss θ) : y ≤ zeta θ := by
  have := Real.exp_le_exp.2 h
  rw [Real.exp_log (by linarith)] at this
  simp only [zeta]
  linarith

lemma exp_neg_qmin_le_zeta (θ : Param G m) : Real.exp (-qmin θ) ≤ zeta θ :=
  le_zeta_of_log_le (Real.exp_pos _).le (log_one_add_exp_neg_qmin_le θ)

lemma expSum_le_zeta (θ : Param G m) (p : G × G) : expSum θ p ≤ zeta θ :=
  le_zeta_of_log_le (expSum_nonneg θ p) (log_one_add_expSum_le θ p)

/-- `−log Z ≤ q_min`. -/
lemma neg_log_zeta_le_qmin (θ : Param G m) : -Real.log (zeta θ) ≤ qmin θ := by
  have := Real.log_le_log (Real.exp_pos _) (exp_neg_qmin_le_zeta θ)
  rw [Real.log_exp] at this
  linarith

/-- `S ≤ γ̄`. -/
lemma smoothedMargin_le_gammaBar (θ : Param G m) : smoothedMargin θ ≤ gammaBar θ :=
  div_le_div_of_nonneg_right (neg_log_zeta_le_qmin θ) (by positivity)

/-- `q_min(θ) ≥ ‖θ‖³ S(θ)` for `θ ≠ 0`. -/
lemma pow_mul_smoothedMargin_le_qmin {θ : Param G m} (hθ : θ ≠ 0) :
    ‖θ‖ ^ 3 * smoothedMargin θ ≤ qmin θ := by
  have h3 : 0 < ‖θ‖ ^ 3 := pow_pos (norm_pos_iff.2 hθ) 3
  rw [smoothedMargin, mul_div_cancel₀ _ h3.ne']
  exact neg_log_zeta_le_qmin θ

/-- `S > 0` forces `Z < 1`. -/
lemma zeta_lt_one {θ : Param G m} (hS : 0 < smoothedMargin θ) : zeta θ < 1 := by
  have h : 0 < -Real.log (zeta θ) := by
    by_contra h
    push Not at h
    have : smoothedMargin θ ≤ 0 := div_nonpos_of_nonpos_of_nonneg h (by positivity)
    linarith
  have := (Real.log_neg_iff (zeta_pos θ)).1 (by linarith)
  exact this

/-- Lower comparison: if `|G|²(|G|−1) e^{−q_min} ≤ 1`, then
`S ≥ (q_min − log(2|G|²(|G|−1))) / ‖θ‖³`. -/
lemma smoothedMargin_ge {θ : Param G m}
    (h : (Fintype.card G : ℝ) ^ 2 * (Fintype.card G - 1 : ℝ) * Real.exp (-qmin θ) ≤ 1) :
    (qmin θ - Real.log (2 * ((Fintype.card G : ℝ) ^ 2 * (Fintype.card G - 1 : ℝ)))) /
      ‖θ‖ ^ 3 ≤ smoothedMargin θ := by
  set M := (Fintype.card G : ℝ) ^ 2 * (Fintype.card G - 1 : ℝ)
  have hM : 0 < M := by
    have : (2 : ℝ) ≤ Fintype.card G := by exact_mod_cast Fintype.one_lt_card
    simp only [M]
    have : (0 : ℝ) < Fintype.card G - 1 := by linarith
    positivity
  have hL := smoothedLoss_le θ
  have hL0 := smoothedLoss_nonneg θ
  have hZ : zeta θ ≤ 2 * M * Real.exp (-qmin θ) := by
    have h1 := Real.abs_exp_sub_one_le (x := smoothedLoss θ) (by
      rw [abs_of_nonneg hL0]; linarith)
    rw [abs_of_nonneg hL0, abs_of_nonneg (by linarith [Real.add_one_le_exp (smoothedLoss θ)])]
      at h1
    simp only [zeta]
    linarith
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have := Real.log_le_log (zeta_pos θ) hZ
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at this
  linarith

lemma continuousAt_smoothedMargin {θ : Param G m} (hθ : θ ≠ 0) :
    ContinuousAt smoothedMargin θ := by
  have hz : Continuous (zeta : Param G m → ℝ) :=
    (Real.continuous_exp.comp continuous_smoothedLoss).sub continuous_const
  refine ((hz.continuousAt.log (zeta_pos θ).ne').neg).div (continuous_norm.pow 3).continuousAt
    (pow_ne_zero 3 (norm_ne_zero_iff.2 hθ))

/-! ## Euler's identity for `ℒ` -/

lemma smoothedLoss_smul (s : ℝ) (θ : Param G m) :
    smoothedLoss (s • θ) =
      ∑ p : G × G, Real.log (1 + ∑ c ∈ rivals p, Real.exp (-(s ^ 3 * margin θ p c))) := by
  simp only [smoothedLoss, expSum, margin_smul]

omit [Group G] [Fintype G] [Nontrivial G] in
lemma hasDerivAt_log_one_add_sum_exp {ι : Type*} (t : Finset ι) (q : ι → ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.log (1 + ∑ c ∈ t, Real.exp (-(s ^ 3 * q c))))
      (-3 * (∑ c ∈ t, q c * Real.exp (-q c)) / (1 + ∑ c ∈ t, Real.exp (-q c))) 1 := by
  have hc : ∀ c ∈ t, HasDerivAt (fun s : ℝ ↦ Real.exp (-(s ^ 3 * q c)))
      (-3 * (q c * Real.exp (-q c))) 1 := by
    intro c _
    refine ((((hasDerivAt_pow 3 (1 : ℝ)).mul_const (q c)).neg).exp).congr_deriv ?_
    simp only [one_pow, one_mul, Nat.cast_ofNat, Pi.neg_apply]
    norm_num
    ring
  have h := ((HasDerivAt.fun_sum hc).const_add 1).log
    (by positivity : (1 : ℝ) + ∑ c ∈ t, Real.exp (-((1 : ℝ) ^ 3 * q c)) ≠ 0)
  refine h.congr_deriv ?_
  simp [Finset.mul_sum]

/-- The radial derivative of `ℒ`. -/
lemma hasDerivAt_smoothedLoss_ray (θ : Param G m) :
    HasDerivAt (fun s : ℝ ↦ smoothedLoss (s • θ))
      (-3 * ∑ p : G × G, qexpSum θ p / (1 + expSum θ p)) 1 := by
  simp_rw [smoothedLoss_smul]
  have h := HasDerivAt.fun_sum (u := (Finset.univ : Finset (G × G))) fun p _ ↦
    hasDerivAt_log_one_add_sum_exp (rivals p) (margin θ p)
  refine h.congr_deriv ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [qexpSum, expSum]
  ring

/-- **Euler's identity for `ℒ`:** `Dℒ(θ)θ = −3 ∑_p D_p / (1 + E_p)`. -/
lemma fderiv_smoothedLoss_self (θ : Param G m) :
    fderiv ℝ smoothedLoss θ θ = -3 * ∑ p : G × G, qexpSum θ p / (1 + expSum θ p) := by
  have hd := (contDiff_smoothedLoss (G := G) (m := m) (n := 1)).differentiable one_ne_zero
  have h1 : HasDerivAt (fun s : ℝ ↦ smoothedLoss (s • θ))
      (fderiv ℝ smoothedLoss ((1 : ℝ) • θ) ((1 : ℝ) • θ)) 1 := by
    have := (hd ((1 : ℝ) • θ)).hasFDerivAt.comp_hasDerivAt (1 : ℝ)
      ((hasDerivAt_id (1 : ℝ)).smul_const θ)
    simpa [Function.comp_def] using this
  have := h1.unique (hasDerivAt_smoothedLoss_ray θ)
  simpa using this

end O56

end MAIS05
