module

public import MAIS05Research.O56Refute.Expansion

/-!
# O56 refutation, part 8: from the second-order condition to a strict local maximum

* `morseBott_sphere` (**Lemma 4U, abstract and one-sided**; Lemma 7.7 of `paper/o56.tex`, Nearest-point
  Morse–Bott): let `Φ` parametrize a compact family on
  the sphere of radius `R`, and let `F` satisfy a uniform expansion
  `F(Φ p + h) ≤ F₀ + 2⟪Φ p, h⟫ + ‖h‖² − Q_p(h)/2 + C_r ‖h‖³` with `Q_p(h) ≥ m₀‖h‖² − B⟪Φ p, h⟫²` for
  `h ⟂ range DΦ(p)`. Then `F < F₀` at every point of the sphere near the family but off it. The
  proof uses a nearest point of the family (its first-order condition gives `h ⟂ range DΦ(p)`)
  and the sphere identity `2⟪Φ p, h⟫ = −‖h‖²`. No manifold theory or normal bundle is needed.
* `FC`, `Qform`: the variance-penalized Lagrangian `F_C` of the paper and its second variation;
  `FC_expansion`: the uniform cubic-remainder expansion of `F_C` at a KKT point with all active
  margins equal to `1`, from the exact cubic expansion of the margins (`Expansion.lean`).
* `qmin_le_FC` (**Lemma 1 for margins**; Corollary 7.2 of the paper): on `V_C`, `μ₀|A| q_min ≤ F_C`.
* `strictMaxModulo_of_secondOrder` (**assembly**): a compact family of KKT points with active margins
  `1`, slack `≥ C` elsewhere, and the second-order condition gives `StrictMaxModulo`.
-/

@[expose] public noncomputable section

open Finset Metric Set Filter Topology

set_option linter.unusedSectionVars false

namespace MAIS05

namespace O56

/-! ## 1. Abstract one-sided Morse–Bott lemma on a sphere -/

theorem morseBott_sphere {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {k : ℕ} (Φ : EuclideanSpace ℝ (Fin k) → E)
    (T : EuclideanSpace ℝ (Fin k) → (EuclideanSpace ℝ (Fin k) →L[ℝ] E))
    (hΦ : ∀ p, HasFDerivAt Φ (T p) p) (hc : IsCompact (range Φ)) {R : ℝ}
    (hn : ∀ p, ‖Φ p‖ = R) (F : E → ℝ) (F₀ : ℝ) (Q : EuclideanSpace ℝ (Fin k) → E → ℝ)
    {m₀ B Cr r₀ : ℝ} (hm₀ : 0 < m₀) (hr₀ : 0 < r₀)
    (hexp : ∀ p h, ‖h‖ ≤ r₀ →
      F (Φ p + h) ≤ F₀ + 2 * inner ℝ (Φ p) h + ‖h‖ ^ 2 - Q p h / 2 + Cr * ‖h‖ ^ 3)
    (hQ : ∀ p h, (∀ v, inner ℝ h (T p v) = 0) →
      m₀ * ‖h‖ ^ 2 ≤ Q p h + B * inner ℝ (Φ p) h ^ 2) :
    ∃ r > 0, ∀ y : E, ‖y‖ = R → infDist y (range Φ) < r → y ∉ range Φ → F y < F₀ := by
  set K : ℝ := |B| / 8 + |Cr| with hK
  have hK0 : 0 ≤ K := by positivity
  set r : ℝ := min r₀ (min 1 (m₀ / (2 * K + 2))) with hr
  have hr0 : 0 < r := lt_min hr₀ (lt_min one_pos (by positivity))
  refine ⟨r, hr0, fun y hy hd hyM ↦ ?_⟩
  -- a nearest point of the family
  obtain ⟨x, hxM, hxd⟩ := hc.exists_infDist_eq_dist (range_nonempty Φ) y
  obtain ⟨p, rfl⟩ := hxM
  set h : E := y - Φ p with hh
  have hy' : y = Φ p + h := by rw [hh]; abel
  have hs : ‖h‖ = infDist y (range Φ) := by rw [hxd, dist_eq_norm]
  have hpos : 0 < ‖h‖ := by
    rcases (norm_nonneg h).eq_or_lt with h0 | h0
    · exact absurd ⟨p, by rw [hy', norm_eq_zero.1 h0.symm, add_zero]⟩ hyM
    · exact h0
  have hsr : ‖h‖ < r := hs ▸ hd
  have hs1 : ‖h‖ ≤ 1 := (hsr.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le
  have hsr₀ : ‖h‖ ≤ r₀ := (hsr.trans_le (min_le_left _ _)).le
  have hsm : ‖h‖ < m₀ / (2 * K + 2) :=
    hsr.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  -- first-order condition at the nearest point: `h ⟂ range (T p)`
  have horth : ∀ v, inner ℝ h (T p v) = 0 := by
    have hmin : IsLocalMin (fun q ↦ ‖Φ q - y‖ ^ 2) p := by
      refine Filter.Eventually.of_forall fun q ↦ ?_
      have h1 : infDist y (range Φ) ≤ dist y (Φ q) := infDist_le_dist_of_mem (mem_range_self q)
      rw [hxd] at h1
      have h2 : ‖Φ p - y‖ ≤ ‖Φ q - y‖ := by
        rw [← dist_eq_norm, ← dist_eq_norm, dist_comm, dist_comm (Φ q)]; exact h1
      exact pow_le_pow_left₀ (norm_nonneg _) h2 2
    have hder : HasFDerivAt (fun q ↦ ‖Φ q - y‖ ^ 2)
        (2 • (innerSL ℝ (Φ p - y)).comp (T p)) p :=
      ((hΦ p).sub_const y).norm_sq
    have hz := hmin.hasFDerivAt_eq_zero hder
    intro v
    have := congrArg (fun L ↦ L v) hz
    simp at this
    have h3 : inner ℝ (Φ p - y) (T p v) = 0 := by rw [inner_sub_left]; exact this
    have h4 : Φ p - y = -h := by rw [hh]; abel
    rw [h4, inner_neg_left, neg_eq_zero] at h3
    exact h3
  -- the sphere identity `2⟪Φ p, h⟫ = −‖h‖²`
  have hsph : 2 * inner ℝ (Φ p) h = -‖h‖ ^ 2 := by
    have h1 : ‖Φ p + h‖ ^ 2 = ‖Φ p‖ ^ 2 + 2 * inner ℝ (Φ p) h + ‖h‖ ^ 2 := norm_add_sq_real _ _
    rw [← hy', hy, hn p] at h1
    linarith
  have hin : inner ℝ (Φ p) h = -‖h‖ ^ 2 / 2 := by linarith
  have hQh := hQ p h horth
  have hF := hexp p h hsr₀
  rw [← hy'] at hF
  rw [hin] at hQh
  set s := ‖h‖ with hsdef
  -- combine: `F y ≤ F₀ − s²(m₀/2 − K s) < F₀`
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
    have : F y ≤ F₀ + 2 * (-s ^ 2 / 2) + s ^ 2 - Q p h / 2 + Cr * s ^ 3 := by
      rw [← hin]; exact hF
    nlinarith
  nlinarith

/-! ## 2. The variance-penalized Lagrangian and its expansion -/

variable {G : Type} [Group G] [Fintype G] {m : ℕ}

/-- The mean of the active margins. -/
def qbarA (A : Finset ((G × G) × G)) (θ : Param G m) : ℝ :=
  (∑ x ∈ A, margin θ x.1 x.2) / A.card

/-- The variance-penalized Lagrangian `F_C(θ) = μ₀ Σ_A q − (μ₀/C) Σ_A (q − q̄)²`. -/
def FC (μ₀ C : ℝ) (A : Finset ((G × G) × G)) (θ : Param G m) : ℝ :=
  μ₀ * ∑ x ∈ A, margin θ x.1 x.2 - μ₀ / C * ∑ x ∈ A, (margin θ x.1 x.2 - qbarA A θ) ^ 2

/-- The second variation `Q(h) = hᵀ K_C h`, `K_C = H + (2/C) G`:
`Q(h) = 2‖h‖² − 2 μ₀ Σ_A D₂ + (2 μ₀ / C) Σ_A (D₁ − D̄₁)²`. -/
def Qform (μ₀ C : ℝ) (A : Finset ((G × G) × G)) (θ h : Param G m) : ℝ :=
  2 * ‖h‖ ^ 2 - 2 * μ₀ * ∑ x ∈ A, marginD2 θ h x.1 x.2
    + 2 * μ₀ / C * ∑ x ∈ A, (marginD1 θ h x.1 x.2 - (∑ y ∈ A, marginD1 θ h y.1 y.2) / A.card) ^ 2

/-- The explicit cubic-remainder constant. -/
def CrC (μ₀ C R : ℝ) (A : Finset ((G × G) × G)) (m : ℕ) : ℝ :=
  μ₀ * A.card * (8 * m) + 2 * μ₀ / C * A.card * ((48 * m * R ^ 2) * (2 * (24 * m * R + 8 * m)))

lemma sum_sub_mean_sq_ge {ι : Type*} (s : Finset ι) (α β : ι → ℝ) :
    ∑ x ∈ s, α x ^ 2 - 2 * ∑ x ∈ s, |α x| * |β x| ≤ ∑ x ∈ s, (α x + β x) ^ 2 := by
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_le_sum fun x _ ↦ ?_
  have : -(|α x| * |β x|) ≤ α x * β x := by
    rw [← abs_mul]; exact neg_abs_le _
  nlinarith [sq_nonneg (β x)]

/-- **The expansion of `F_C` at a KKT point with all active margins `1`**, with a uniform cubic
remainder for `‖h‖ ≤ 1`. -/
theorem FC_expansion {μ₀ C : ℝ} (hμ : 0 < μ₀) (hC : 0 < C) {A : Finset ((G × G) × G)}
    (hA : A.Nonempty) {θ : Param G m} {R : ℝ} (hθ : ‖θ‖ = R)
    (h1 : ∀ x ∈ A, margin θ x.1 x.2 = 1)
    (hkkt : ∀ h, μ₀ * ∑ x ∈ A, marginD1 θ h x.1 x.2 = 2 * inner ℝ θ h) (h : Param G m)
    (hh : ‖h‖ ≤ 1) :
    FC μ₀ C A (θ + h) ≤ μ₀ * A.card + 2 * inner ℝ θ h + ‖h‖ ^ 2 - Qform μ₀ C A θ h / 2
      + CrC μ₀ C R A m * ‖h‖ ^ 3 := by
  set n : ℝ := (A.card : ℝ) with hn
  have hn0 : 0 < n := by rw [hn]; exact_mod_cast hA.card_pos
  set a : (G × G) × G → ℝ := fun x ↦ marginD1 θ h x.1 x.2
  set b : (G × G) × G → ℝ := fun x ↦ marginD2 θ h x.1 x.2
  set c : (G × G) × G → ℝ := fun x ↦ margin h x.1 x.2
  have hq : ∀ x ∈ A, margin (θ + h) x.1 x.2 = 1 + a x + b x + c x := fun x hx ↦ by
    rw [margin_add, h1 x hx]
  set abar := (∑ x ∈ A, a x) / n
  set bcbar := (∑ x ∈ A, (b x + c x)) / n
  have hqbar : qbarA A (θ + h) = 1 + abar + bcbar := by
    simp only [qbarA, ← hn]
    rw [sum_congr rfl hq]
    have : ∑ x ∈ A, (1 + a x + b x + c x) = n + ∑ x ∈ A, a x + ∑ x ∈ A, (b x + c x) := by
      rw [show (fun x ↦ 1 + a x + b x + c x) = fun x ↦ 1 + a x + (b x + c x) by funext; ring,
        sum_add_distrib, sum_add_distrib, sum_const, nsmul_one, ← hn]
    rw [this, add_div, add_div, div_self hn0.ne']
  -- the decomposition `q − q̄ = α + β`
  set α : (G × G) × G → ℝ := fun x ↦ a x - abar
  set β : (G × G) × G → ℝ := fun x ↦ (b x + c x) - bcbar
  have hdev : ∀ x ∈ A, margin (θ + h) x.1 x.2 - qbarA A (θ + h) = α x + β x := fun x hx ↦ by
    rw [hq x hx, hqbar]; simp only [α, β]; ring
  have hvar := sum_sub_mean_sq_ge A α β
  have hdev2 : ∑ x ∈ A, (margin (θ + h) x.1 x.2 - qbarA A (θ + h)) ^ 2
      = ∑ x ∈ A, (α x + β x) ^ 2 := sum_congr rfl fun x hx ↦ by rw [hdev x hx]
  rw [← hdev2] at hvar
  -- bounds
  have hR : 0 ≤ R := hθ ▸ norm_nonneg θ
  have hs0 := norm_nonneg h
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have ha : ∀ x, |a x| ≤ 24 * m * R ^ 2 * ‖h‖ := fun x ↦ by
    have := abs_marginD1_le θ h x.1 x.2; rw [hθ] at this; linarith
  have hb : ∀ x, |b x| ≤ 24 * m * R * ‖h‖ ^ 2 := fun x ↦ by
    have := abs_marginD2_le θ h x.1 x.2; rw [hθ] at this; linarith
  have hc' : ∀ x, |c x| ≤ 8 * m * ‖h‖ ^ 3 := fun x ↦ abs_margin_le h x.1 x.2
  have hh32 : ‖h‖ ^ 3 ≤ ‖h‖ ^ 2 := by
    have := pow_le_pow_of_le_one hs0 hh (show 2 ≤ 3 by norm_num); simpa using this
  have hbc : ∀ x, |b x + c x| ≤ (24 * m * R + 8 * m) * ‖h‖ ^ 2 := fun x ↦ by
    have := abs_add_le (b x) (c x)
    nlinarith [hb x, hc' x, mul_le_mul_of_nonneg_left hh32 (by positivity : (0:ℝ) ≤ 8 * m)]
  have hmean_le : ∀ (f : (G × G) × G → ℝ) (M : ℝ), (∀ x, |f x| ≤ M) →
      |(∑ x ∈ A, f x) / n| ≤ M := fun f M hf ↦ by
    rw [abs_div, abs_of_pos hn0, div_le_iff₀ hn0]
    calc |∑ x ∈ A, f x| ≤ ∑ x ∈ A, |f x| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x ∈ A, M := sum_le_sum fun x _ ↦ hf x
      _ = M * n := by rw [sum_const, nsmul_eq_mul, hn, mul_comm]
  have hα : ∀ x, |α x| ≤ 48 * m * R ^ 2 * ‖h‖ := fun x ↦ by
    have := abs_sub (a x) abar
    have := hmean_le a _ ha
    linarith [ha x]
  have hβ : ∀ x, |β x| ≤ 2 * (24 * m * R + 8 * m) * ‖h‖ ^ 2 := fun x ↦ by
    have := abs_sub (b x + c x) bcbar
    have := hmean_le (fun x ↦ b x + c x) _ hbc
    linarith [hbc x]
  have hαβ : ∑ x ∈ A, |α x| * |β x|
      ≤ n * ((48 * m * R ^ 2) * (2 * (24 * m * R + 8 * m))) * ‖h‖ ^ 3 := by
    calc ∑ x ∈ A, |α x| * |β x|
        ≤ ∑ _x ∈ A, (48 * m * R ^ 2 * ‖h‖) * (2 * (24 * m * R + 8 * m) * ‖h‖ ^ 2) :=
          sum_le_sum fun x _ ↦ mul_le_mul (hα x) (hβ x) (abs_nonneg _) (by positivity)
      _ = _ := by rw [sum_const, nsmul_eq_mul, ← hn]; ring
  have hcsum : ∑ x ∈ A, c x ≤ n * (8 * m) * ‖h‖ ^ 3 := by
    calc ∑ x ∈ A, c x ≤ ∑ _x ∈ A, 8 * m * ‖h‖ ^ 3 :=
          sum_le_sum fun x _ ↦ (le_abs_self _).trans (hc' x)
      _ = _ := by rw [sum_const, nsmul_eq_mul, ← hn]; ring
  -- assemble
  have hsumq : ∑ x ∈ A, margin (θ + h) x.1 x.2
      = n + ∑ x ∈ A, a x + ∑ x ∈ A, b x + ∑ x ∈ A, c x := by
    rw [sum_congr rfl hq, sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_const, nsmul_one]
  have hk := hkkt h
  have hQdef : Qform μ₀ C A θ h = 2 * ‖h‖ ^ 2 - 2 * μ₀ * ∑ x ∈ A, b x
      + 2 * μ₀ / C * ∑ x ∈ A, α x ^ 2 := by
    simp only [Qform, α, abar, a, b, hn]
  have hμC : 0 < μ₀ / C := div_pos hμ hC
  unfold FC
  rw [hsumq, hQdef]
  simp only [CrC, ← hn]
  have e1 : μ₀ * (n + ∑ x ∈ A, a x + ∑ x ∈ A, b x + ∑ x ∈ A, c x)
      = μ₀ * n + 2 * inner ℝ θ h + μ₀ * ∑ x ∈ A, b x + μ₀ * ∑ x ∈ A, c x := by
    have : μ₀ * ∑ x ∈ A, a x = 2 * inner ℝ θ h := hk
    linarith [this]
  rw [e1]
  have hv : μ₀ / C * (∑ x ∈ A, α x ^ 2 - 2 * ∑ x ∈ A, |α x| * |β x|)
      ≤ μ₀ / C * ∑ x ∈ A, (margin (θ + h) x.1 x.2 - qbarA A (θ + h)) ^ 2 :=
    mul_le_mul_of_nonneg_left hvar hμC.le
  have hc2 : μ₀ * ∑ x ∈ A, c x ≤ μ₀ * (n * (8 * m) * ‖h‖ ^ 3) :=
    mul_le_mul_of_nonneg_left hcsum hμ.le
  have hab2 : μ₀ / C * (2 * ∑ x ∈ A, |α x| * |β x|)
      ≤ μ₀ / C * (2 * (n * ((48 * m * R ^ 2) * (2 * (24 * m * R + 8 * m))) * ‖h‖ ^ 3)) :=
    mul_le_mul_of_nonneg_left (by linarith) hμC.le
  have : 2 * μ₀ / C = 2 * (μ₀ / C) := by ring
  rw [this]
  nlinarith [hv, hc2, hab2]

/-! ## 3. Lemma 1 for margins -/

variable [Nontrivial G]

/-- **Lemma 1** on `V_C`: if every active margin is within `C/2` of `1` and every inactive margin
exceeds `1 + C/2`, then `μ₀ |A| q_min ≤ F_C`. -/
theorem qmin_le_FC {μ₀ C : ℝ} (hμ : 0 < μ₀) (hC : 0 < C) {A : Finset ((G × G) × G)}
    (hA : A.Nonempty) (hAM : A ⊆ marginSet G) {θ : Param G m}
    (hact : ∀ x ∈ A, |margin θ x.1 x.2 - 1| < C / 2)
    (hina : ∀ x ∈ marginSet G, x ∉ A → 1 + C / 2 < margin θ x.1 x.2) :
    μ₀ * A.card * qmin θ ≤ FC μ₀ C A θ := by
  -- the minimum is attained on `A`
  obtain ⟨x₀, hx₀, hx₀eq⟩ := (marginSet G).exists_mem_eq_inf' marginSet_nonempty
    (fun x ↦ margin θ x.1 x.2)
  have hqmin : qmin θ = margin θ x₀.1 x₀.2 := hx₀eq
  have hx₀A : x₀ ∈ A := by
    by_contra hn
    obtain ⟨y, hy⟩ := hA
    have h1 := hina x₀ hx₀ hn
    have h2 : qmin θ ≤ margin θ y.1 y.2 := (marginSet G).inf'_le _ (hAM hy)
    have h3 := hact y hy
    rw [abs_lt] at h3
    linarith
  have hlo : 1 - C / 2 < qmin θ := by
    have := hact x₀ hx₀A; rw [abs_lt] at this; linarith
  have hq : ∀ x ∈ A, qmin θ ≤ margin θ x.1 x.2 ∧ margin θ x.1 x.2 ≤ qmin θ + C := fun x hx ↦
    ⟨(marginSet G).inf'_le _ (hAM hx), by have := hact x hx; rw [abs_lt] at this; linarith⟩
  have hn0 : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hbar : (∑ x ∈ A, μ₀) * qbarA A θ = ∑ x ∈ A, μ₀ * margin θ x.1 x.2 := by
    rw [sum_const, nsmul_eq_mul, qbarA, ← mul_sum]; field_simp
  have := variance_penalty_bound A (fun _ ↦ μ₀) (fun x ↦ margin θ x.1 x.2) hC
    (fun _ _ ↦ hμ.le) hq hbar
  simp only [sum_const, nsmul_eq_mul] at this
  unfold FC
  rw [mul_sum, mul_sum] at *
  have e : ∀ x ∈ A, 1 / C * (μ₀ * (margin θ x.1 x.2 - qbarA A θ) ^ 2)
      = μ₀ / C * (margin θ x.1 x.2 - qbarA A θ) ^ 2 := fun x _ ↦ by ring
  rw [sum_congr rfl e] at this
  linarith

/-! ## 4. Assembly: a strict local maximum modulo the normalized family -/

lemma qmin_eq_one_of {θ : Param G m} {A : Finset ((G × G) × G)} (hA : A.Nonempty)
    (hAM : A ⊆ marginSet G) (h1 : ∀ x ∈ A, margin θ x.1 x.2 = 1)
    (hge : ∀ x ∈ marginSet G, 1 ≤ margin θ x.1 x.2) : qmin θ = 1 := by
  obtain ⟨y, hy⟩ := hA
  unfold qmin
  refine le_antisymm ?_ ?_
  · exact ((marginSet G).inf'_le (fun x : (G × G) × G ↦ margin θ x.1 x.2) (hAM hy)).trans
      (h1 y hy).le
  · exact (marginSet G).le_inf' marginSet_nonempty _ fun x hx ↦ hge x hx

/-- **Assembly.** A compact family `Φ` of KKT points on the sphere of radius `R`, with all active
margins `1`, inactive margins `≥ 1 + C`, and the second-order condition `Qform ≥ m₀‖h‖² − B⟪Φ p,h⟫²`
on `range DΦ(p)^⟂`, gives a strict local maximum of `γ̄` modulo the normalized family. -/
theorem strictMaxModulo_of_secondOrder {k : ℕ} (Φ : EuclideanSpace ℝ (Fin k) → Param G m)
    (T : EuclideanSpace ℝ (Fin k) → (EuclideanSpace ℝ (Fin k) →L[ℝ] Param G m))
    (hΦ : ∀ p, HasFDerivAt Φ (T p) p) (hc : IsCompact (range Φ)) {R : ℝ} (hR : 0 < R)
    (hn : ∀ p, ‖Φ p‖ = R) {A : Finset ((G × G) × G)} (hA : A.Nonempty) (hAM : A ⊆ marginSet G)
    {μ₀ C m₀ B : ℝ} (hμ : 0 < μ₀) (hC : 0 < C) (hm₀ : 0 < m₀)
    (h1 : ∀ p, ∀ x ∈ A, margin (Φ p) x.1 x.2 = 1)
    (hslack : ∀ p, ∀ x ∈ marginSet G, x ∉ A → 1 + C ≤ margin (Φ p) x.1 x.2)
    (hkkt : ∀ p h, μ₀ * ∑ x ∈ A, marginD1 (Φ p) h x.1 x.2 = 2 * inner ℝ (Φ p) h)
    (hsosc : ∀ p h, (∀ v, inner ℝ h (T p v) = 0) →
      m₀ * ‖h‖ ^ 2 ≤ Qform μ₀ C A (Φ p) h + B * inner ℝ (Φ p) h ^ 2) :
    StrictMaxModulo G m ((fun θ ↦ R⁻¹ • θ) '' range Φ) (1 / R ^ 3) := by
  classical
  -- the Morse–Bott step for `F_C`
  obtain ⟨r, hr, hMB⟩ := morseBott_sphere Φ T hΦ hc hn (FC μ₀ C A) (μ₀ * A.card)
    (fun p h ↦ Qform μ₀ C A (Φ p) h) hm₀ one_pos
    (fun p h hh ↦ FC_expansion hμ hC hA (hn p) (h1 p) (hkkt p) h hh) hsosc
  have hR3 : 0 < R ^ 3 := pow_pos hR 3
  -- values on the family
  have hq1 : ∀ p, qmin (Φ p) = 1 := fun p ↦ qmin_eq_one_of hA hAM (h1 p) fun x hx ↦ by
    by_cases hxA : x ∈ A
    · exact (h1 p x hxA).ge
    · linarith [hslack p x hx hxA]
  have hnorm1 : ∀ θ : Param G m, ‖θ‖ = R → ‖R⁻¹ • θ‖ = 1 := fun θ hθ ↦ by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hR, hθ, inv_mul_cancel₀ hR.ne']
  have hqs : ∀ θ : Param G m, qmin (R⁻¹ • θ) = qmin θ / R ^ 3 := fun θ ↦ by
    rw [qmin_smul (inv_nonneg.2 hR.le), inv_pow, inv_mul_eq_div]
  -- the open neighbourhood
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
  set V : Set (Param G m) := (fun φ ↦ R • φ) ⁻¹' (VC ∩ {y | infDist y (range Φ) < r}) with hV
  have hVo : IsOpen V := (hVCo.inter (isOpen_lt (continuous_infDist_pt _) continuous_const)).preimage
    (continuous_const_smul R)
  refine ⟨hc.image (continuous_const_smul _), (range_nonempty Φ).image _, ?_, by positivity, ?_,
    V, hVo, ?_, ?_⟩
  · rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
    rw [mem_sphere_zero_iff_norm]
    exact hnorm1 _ (hn p)
  · rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
    rw [gammaBar_of_norm_eq_one (hnorm1 _ (hn p)), hqs, hq1]
  · rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
    have e : R • R⁻¹ • Φ p = Φ p := by rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
    refine ⟨⟨fun x hx ↦ ?_, fun x hx hxA ↦ ?_⟩, ?_⟩
    · rw [show (fun φ ↦ R • φ) (R⁻¹ • Φ p) = Φ p from e, h1 p x hx]; simp; positivity
    · show 1 + C / 2 < margin (R • R⁻¹ • Φ p) x.1 x.2
      rw [e]; linarith [hslack p x hx hxA]
    · show infDist (R • R⁻¹ • Φ p) (range Φ) < r
      rw [e, infDist_zero_of_mem (mem_range_self p)]; exact hr
  · rintro φ ⟨⟨hVC', hd⟩, hφ⟩ hφM
    have hφ1 : ‖φ‖ = 1 := by simpa using hφ
    set y := R • φ with hy
    have hyR : ‖y‖ = R := by rw [hy, norm_smul, Real.norm_eq_abs, abs_of_pos hR, hφ1, mul_one]
    have hyM : y ∉ range Φ := by
      rintro ⟨p, hp⟩
      apply hφM
      refine ⟨Φ p, mem_range_self p, ?_⟩
      show R⁻¹ • Φ p = φ
      rw [hp, hy, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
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

end O56

end MAIS05
