module

public import MAIS05Research.Clarke

/-!
# Milestone 4: Grönwall bounds with a time-dependent rate

If `‖z'(t)‖ ≤ r(t) ‖z(t)‖` on `[a, b]` and `A' = r`, then

* `‖z(b)‖ ≤ ‖z(a)‖ · exp (A b - A a)` (`gronwall_upper`), and
* `‖z(a)‖ · exp (A a - A b) ≤ ‖z(b)‖` (`gronwall_lower`).

The proof differentiates `‖z‖² exp (∓2A)`; it needs no integrals, so a rate `r` that is integrable
on `[a, ∞)` is handled by choosing its explicit primitive `A` (e.g. `r = K e^{-ct}`,
`A = -(K/c) e^{-ct}`).
-/

@[expose] public noncomputable section

open Filter Topology Set

namespace MAIS05

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma inner_ge_of_norm_le {x y : E} {r : ℝ} (h : ‖y‖ ≤ r * ‖x‖) :
    -(r * ‖x‖ ^ 2) ≤ inner ℝ x y := by
  have h1 := abs_real_inner_le_norm x y
  have h2 : ‖x‖ * ‖y‖ ≤ r * ‖x‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_left h (norm_nonneg x)
    nlinarith
  linarith [neg_abs_le (inner ℝ x y)]

private lemma inner_le_of_norm_le {x y : E} {r : ℝ} (h : ‖y‖ ≤ r * ‖x‖) :
    inner ℝ x y ≤ r * ‖x‖ ^ 2 := by
  have h1 := abs_real_inner_le_norm x y
  have h2 : ‖x‖ * ‖y‖ ≤ r * ‖x‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_left h (norm_nonneg x)
    nlinarith
  linarith [le_abs_self (inner ℝ x y)]

/-- Grönwall, squared lower form: `‖z‖² e^{2A}` is nondecreasing. -/
lemma gronwall_sq_lower {z z' : ℝ → E} {A r : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hz : ContinuousOn z (Icc a b)) (hz' : ∀ t ∈ Ioo a b, HasDerivAt z (z' t) t)
    (hA : ContinuousOn A (Icc a b)) (hA' : ∀ t ∈ Ioo a b, HasDerivAt A (r t) t)
    (hbd : ∀ t ∈ Ioo a b, ‖z' t‖ ≤ r t * ‖z t‖) :
    ‖z a‖ ^ 2 * Real.exp (2 * A a) ≤ ‖z b‖ ^ 2 * Real.exp (2 * A b) := by
  have hmono : MonotoneOn (fun t ↦ ‖z t‖ ^ 2 * Real.exp (2 * A t)) (Icc a b) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
      (f' := fun t ↦ 2 * inner ℝ (z t) (z' t) * Real.exp (2 * A t) +
        ‖z t‖ ^ 2 * (Real.exp (2 * A t) * (2 * r t))) ?_ ?_ ?_
    · exact ((hz.norm.pow 2).mul ((continuous_const.mul continuous_id).rexp.comp_continuousOn
        hA |>.congr fun _ _ ↦ rfl))
    · intro t ht
      rw [interior_Icc] at ht
      have h1 := (hz' t ht).norm_sq
      have h2 := ((hA' t ht).const_mul 2).exp
      exact (h1.mul h2).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have h := inner_ge_of_norm_le (hbd t ht)
      have he := Real.exp_pos (2 * A t)
      have : 0 ≤ 2 * (inner ℝ (z t) (z' t) + r t * ‖z t‖ ^ 2) := by linarith
      nlinarith
  exact hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

/-- Grönwall, squared upper form: `‖z‖² e^{-2A}` is nonincreasing. -/
lemma gronwall_sq_upper {z z' : ℝ → E} {A r : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hz : ContinuousOn z (Icc a b)) (hz' : ∀ t ∈ Ioo a b, HasDerivAt z (z' t) t)
    (hA : ContinuousOn A (Icc a b)) (hA' : ∀ t ∈ Ioo a b, HasDerivAt A (r t) t)
    (hbd : ∀ t ∈ Ioo a b, ‖z' t‖ ≤ r t * ‖z t‖) :
    ‖z b‖ ^ 2 * Real.exp (-(2 * A b)) ≤ ‖z a‖ ^ 2 * Real.exp (-(2 * A a)) := by
  have hanti : AntitoneOn (fun t ↦ ‖z t‖ ^ 2 * Real.exp (-(2 * A t))) (Icc a b) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
      (f' := fun t ↦ 2 * inner ℝ (z t) (z' t) * Real.exp (-(2 * A t)) +
        ‖z t‖ ^ 2 * (Real.exp (-(2 * A t)) * -(2 * r t))) ?_ ?_ ?_
    · exact ((hz.norm.pow 2).mul ((continuous_const.mul continuous_id).neg.rexp.comp_continuousOn
        hA |>.congr fun _ _ ↦ rfl))
    · intro t ht
      rw [interior_Icc] at ht
      have h1 := (hz' t ht).norm_sq
      have h2 := ((hA' t ht).const_mul 2).neg.exp
      exact (h1.mul h2).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have h := inner_le_of_norm_le (hbd t ht)
      have he := Real.exp_pos (-(2 * A t))
      have : 2 * (inner ℝ (z t) (z' t) - r t * ‖z t‖ ^ 2) ≤ 0 := by linarith
      nlinarith
  exact hanti ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

/-- **Grönwall upper bound with rate `r = A'`.** -/
theorem gronwall_upper {z z' : ℝ → E} {A r : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hz : ContinuousOn z (Icc a b)) (hz' : ∀ t ∈ Ioo a b, HasDerivAt z (z' t) t)
    (hA : ContinuousOn A (Icc a b)) (hA' : ∀ t ∈ Ioo a b, HasDerivAt A (r t) t)
    (hbd : ∀ t ∈ Ioo a b, ‖z' t‖ ≤ r t * ‖z t‖) :
    ‖z b‖ ≤ ‖z a‖ * Real.exp (A b - A a) := by
  have h := gronwall_sq_upper hab hz hz' hA hA' hbd
  have h2 : ‖z b‖ ^ 2 ≤ (‖z a‖ * Real.exp (A b - A a)) ^ 2 := by
    have e1 : Real.exp (-(2 * A b)) * Real.exp (2 * A b) = 1 := by
      rw [← Real.exp_add]; simp
    have e2 : (‖z a‖ * Real.exp (A b - A a)) ^ 2 =
        ‖z a‖ ^ 2 * Real.exp (-(2 * A a)) * Real.exp (2 * A b) := by
      rw [mul_pow, ← Real.exp_natCast_mul, mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring
    rw [e2]
    calc ‖z b‖ ^ 2 = ‖z b‖ ^ 2 * Real.exp (-(2 * A b)) * Real.exp (2 * A b) := by
          rw [mul_assoc, e1, mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h2

/-- **Grönwall lower bound with rate `r = A'`.** -/
theorem gronwall_lower {z z' : ℝ → E} {A r : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hz : ContinuousOn z (Icc a b)) (hz' : ∀ t ∈ Ioo a b, HasDerivAt z (z' t) t)
    (hA : ContinuousOn A (Icc a b)) (hA' : ∀ t ∈ Ioo a b, HasDerivAt A (r t) t)
    (hbd : ∀ t ∈ Ioo a b, ‖z' t‖ ≤ r t * ‖z t‖) :
    ‖z a‖ * Real.exp (A a - A b) ≤ ‖z b‖ := by
  have h := gronwall_sq_lower hab hz hz' hA hA' hbd
  have h2 : (‖z a‖ * Real.exp (A a - A b)) ^ 2 ≤ ‖z b‖ ^ 2 := by
    have e1 : Real.exp (2 * A b) * Real.exp (-(2 * A b)) = 1 := by
      rw [← Real.exp_add]; simp
    have e2 : (‖z a‖ * Real.exp (A a - A b)) ^ 2 =
        ‖z a‖ ^ 2 * Real.exp (2 * A a) * Real.exp (-(2 * A b)) := by
      rw [mul_pow, ← Real.exp_natCast_mul, mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring
    rw [e2]
    calc _ ≤ ‖z b‖ ^ 2 * Real.exp (2 * A b) * Real.exp (-(2 * A b)) :=
          mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
      _ = ‖z b‖ ^ 2 := by rw [mul_assoc, e1, mul_one]
  exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 h2

/-- Grönwall with a constant rate `K` (both directions). -/
theorem gronwall_const {z z' : ℝ → E} {K a b : ℝ} (hab : a ≤ b)
    (hz : ContinuousOn z (Icc a b)) (hz' : ∀ t ∈ Ioo a b, HasDerivAt z (z' t) t)
    (hbd : ∀ t ∈ Ioo a b, ‖z' t‖ ≤ K * ‖z t‖) :
    ‖z b‖ ≤ ‖z a‖ * Real.exp (K * (b - a)) ∧ ‖z a‖ * Real.exp (-(K * (b - a))) ≤ ‖z b‖ := by
  have hA : ContinuousOn (fun t ↦ K * t) (Icc a b) := by fun_prop
  have hA' : ∀ t ∈ Ioo a b, HasDerivAt (fun t ↦ K * t) K t := fun t _ ↦ by
    simpa using (hasDerivAt_id t).const_mul K
  constructor
  · have := gronwall_upper hab hz hz' hA hA' hbd
    rwa [show K * b - K * a = K * (b - a) by ring] at this
  · have := gronwall_lower hab hz hz' hA hA' hbd
    rwa [show K * a - K * b = -(K * (b - a)) by ring] at this

end MAIS05
