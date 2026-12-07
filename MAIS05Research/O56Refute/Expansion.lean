module

public import MAIS05Research.O56Refute.Abstract

/-!
# O56 refutation, part 7: the exact cubic expansion of logits and margins

For the quadratic activation the logit `f_θ(a,b)(c) = Σᵢ (uᵢ(a) + vᵢ(b))² wᵢ(c)` is a homogeneous
cubic form in `θ`, so its Taylor expansion at any point is **exact** and has three terms:

  `f_{θ+h} = f_θ + D₁(θ,h) + D₂(θ,h) + f_h`,

with `D₁` linear and `D₂` quadratic in `h` (`logit_add`, `margin_add`; equation (3) of `paper/o56.tex`).
This replaces the calculus (second derivatives, Taylor remainders) of the second-variation and
Morse–Bott lemmas, Lemmas 7.6 and 7.7 of the paper, by algebra. The explicit
bounds `|D₁| ≤ 12 m ‖θ‖²‖h‖`, `|D₂| ≤ 12 m ‖θ‖‖h‖²` and `|f_h| ≤ 4 m ‖h‖³` (and twice these for
margins) give the uniform cubic remainder used in the Morse–Bott argument.
-/

@[expose] public noncomputable section

open Finset

set_option linter.unusedSectionVars false

namespace MAIS05

namespace O56

variable {G : Type} [Group G] [Fintype G] {m : ℕ}

/-! ## Definitions -/

/-- The part of `f_{θ+h}(a,b)(c)` linear in `h`. -/
def logitD1 (θ h : Param G m) (a b c : G) : ℝ :=
  ∑ i, (2 * (u θ i a + v θ i b) * (u h i a + v h i b) * w θ i c + (u θ i a + v θ i b) ^ 2 * w h i c)

/-- The part of `f_{θ+h}(a,b)(c)` quadratic in `h`. -/
def logitD2 (θ h : Param G m) (a b c : G) : ℝ :=
  ∑ i, ((u h i a + v h i b) ^ 2 * w θ i c + 2 * (u θ i a + v θ i b) * (u h i a + v h i b) * w h i c)

/-- The part of the margin `q_{(a,b),c}(θ+h)` linear in `h`. -/
def marginD1 (θ h : Param G m) (p : G × G) (c : G) : ℝ :=
  logitD1 θ h p.1 p.2 (p.1 * p.2) - logitD1 θ h p.1 p.2 c

/-- The part of the margin `q_{(a,b),c}(θ+h)` quadratic in `h`. -/
def marginD2 (θ h : Param G m) (p : G × G) (c : G) : ℝ :=
  logitD2 θ h p.1 p.2 (p.1 * p.2) - logitD2 θ h p.1 p.2 c

/-! ## The exact expansions -/

@[simp] lemma u_add (θ h : Param G m) (i : Fin m) (a : G) : u (θ + h) i a = u θ i a + u h i a := rfl
@[simp] lemma v_add (θ h : Param G m) (i : Fin m) (a : G) : v (θ + h) i a = v θ i a + v h i a := rfl
@[simp] lemma w_add (θ h : Param G m) (i : Fin m) (a : G) : w (θ + h) i a = w θ i a + w h i a := rfl
@[simp] lemma u_smul (s : ℝ) (h : Param G m) (i : Fin m) (a : G) : u (s • h) i a = s * u h i a := rfl
@[simp] lemma v_smul (s : ℝ) (h : Param G m) (i : Fin m) (a : G) : v (s • h) i a = s * v h i a := rfl
@[simp] lemma w_smul (s : ℝ) (h : Param G m) (i : Fin m) (a : G) : w (s • h) i a = s * w h i a := rfl

/-- **Exact expansion of the logit.** -/
theorem logit_add (θ h : Param G m) (a b c : G) :
    logit .quad (θ + h) a b c
      = logit .quad θ a b c + logitD1 θ h a b c + logitD2 θ h a b c + logit .quad h a b c := by
  simp only [logit, logitD1, logitD2, Activation.fn_quad, u_add, v_add, w_add, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  ring

/-- **Exact expansion of the margin.** -/
theorem margin_add (θ h : Param G m) (p : G × G) (c : G) :
    margin (θ + h) p c = margin θ p c + marginD1 θ h p c + marginD2 θ h p c + margin h p c := by
  simp only [margin, logitVec, marginD1, marginD2, logit_add]
  ring

/-! ## Homogeneity in `h` -/

lemma logitD1_smul (θ h : Param G m) (s : ℝ) (a b c : G) :
    logitD1 θ (s • h) a b c = s * logitD1 θ h a b c := by
  simp only [logitD1, u_smul, v_smul, w_smul, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  ring

lemma logitD2_smul (θ h : Param G m) (s : ℝ) (a b c : G) :
    logitD2 θ (s • h) a b c = s ^ 2 * logitD2 θ h a b c := by
  simp only [logitD2, u_smul, v_smul, w_smul, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  ring

lemma logitD1_add (θ h₁ h₂ : Param G m) (a b c : G) :
    logitD1 θ (h₁ + h₂) a b c = logitD1 θ h₁ a b c + logitD1 θ h₂ a b c := by
  simp only [logitD1, u_add, v_add, w_add, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  ring

lemma marginD1_smul (θ h : Param G m) (s : ℝ) (p : G × G) (c : G) :
    marginD1 θ (s • h) p c = s * marginD1 θ h p c := by
  simp only [marginD1, logitD1_smul]; ring

lemma marginD2_smul (θ h : Param G m) (s : ℝ) (p : G × G) (c : G) :
    marginD2 θ (s • h) p c = s ^ 2 * marginD2 θ h p c := by
  simp only [marginD2, logitD2_smul]; ring

lemma marginD1_add (θ h₁ h₂ : Param G m) (p : G × G) (c : G) :
    marginD1 θ (h₁ + h₂) p c = marginD1 θ h₁ p c + marginD1 θ h₂ p c := by
  simp only [marginD1, logitD1_add]; ring

/-! ## Bounds -/

lemma abs_coord_le (θ : Param G m) (x : Fin m × Fin 3 × G) : |θ x| ≤ ‖θ‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le θ x

lemma abs_u_le (θ : Param G m) (i : Fin m) (a : G) : |u θ i a| ≤ ‖θ‖ := abs_coord_le θ _
lemma abs_v_le (θ : Param G m) (i : Fin m) (a : G) : |v θ i a| ≤ ‖θ‖ := abs_coord_le θ _
lemma abs_w_le (θ : Param G m) (i : Fin m) (a : G) : |w θ i a| ≤ ‖θ‖ := abs_coord_le θ _

lemma abs_uv_le (θ : Param G m) (i : Fin m) (a b : G) : |u θ i a + v θ i b| ≤ 2 * ‖θ‖ := by
  have := abs_add_le (u θ i a) (v θ i b)
  linarith [abs_u_le θ i a, abs_v_le θ i b]

lemma abs_logitD1_le (θ h : Param G m) (a b c : G) :
    |logitD1 θ h a b c| ≤ 12 * m * (‖θ‖ ^ 2 * ‖h‖) := by
  unfold logitD1
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ i : Fin m, |2 * (u θ i a + v θ i b) * (u h i a + v h i b) * w θ i c
      + (u θ i a + v θ i b) ^ 2 * w h i c| ≤ 12 * (‖θ‖ ^ 2 * ‖h‖) := by
    intro i
    have h1 := abs_uv_le θ i a b; have h2 := abs_uv_le h i a b
    have h3 := abs_w_le θ i c; have h4 := abs_w_le h i c
    have n1 := norm_nonneg θ; have n2 := norm_nonneg h
    have e1 : |2 * (u θ i a + v θ i b) * (u h i a + v h i b) * w θ i c|
        ≤ 2 * (2 * ‖θ‖) * (2 * ‖h‖) * ‖θ‖ := by
      rw [abs_mul, abs_mul, abs_mul, abs_two]
      gcongr
    have e2 : |(u θ i a + v θ i b) ^ 2 * w h i c| ≤ (2 * ‖θ‖) ^ 2 * ‖h‖ := by
      rw [abs_mul, abs_pow]
      gcongr
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ 2 * (2 * ‖θ‖) * (2 * ‖h‖) * ‖θ‖ + (2 * ‖θ‖) ^ 2 * ‖h‖ := add_le_add e1 e2
      _ = 12 * (‖θ‖ ^ 2 * ‖h‖) := by ring
  calc ∑ i, _ ≤ ∑ _i : Fin m, 12 * (‖θ‖ ^ 2 * ‖h‖) := sum_le_sum fun i _ ↦ hterm i
    _ = 12 * m * (‖θ‖ ^ 2 * ‖h‖) := by simp; ring

lemma abs_logitD2_le (θ h : Param G m) (a b c : G) :
    |logitD2 θ h a b c| ≤ 12 * m * (‖θ‖ * ‖h‖ ^ 2) := by
  unfold logitD2
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ i : Fin m, |(u h i a + v h i b) ^ 2 * w θ i c
      + 2 * (u θ i a + v θ i b) * (u h i a + v h i b) * w h i c| ≤ 12 * (‖θ‖ * ‖h‖ ^ 2) := by
    intro i
    have h1 := abs_uv_le θ i a b; have h2 := abs_uv_le h i a b
    have h3 := abs_w_le θ i c; have h4 := abs_w_le h i c
    have n1 := norm_nonneg θ; have n2 := norm_nonneg h
    have e1 : |(u h i a + v h i b) ^ 2 * w θ i c| ≤ (2 * ‖h‖) ^ 2 * ‖θ‖ := by
      rw [abs_mul, abs_pow]
      gcongr
    have e2 : |2 * (u θ i a + v θ i b) * (u h i a + v h i b) * w h i c|
        ≤ 2 * (2 * ‖θ‖) * (2 * ‖h‖) * ‖h‖ := by
      rw [abs_mul, abs_mul, abs_mul, abs_two]
      gcongr
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ (2 * ‖h‖) ^ 2 * ‖θ‖ + 2 * (2 * ‖θ‖) * (2 * ‖h‖) * ‖h‖ := add_le_add e1 e2
      _ = 12 * (‖θ‖ * ‖h‖ ^ 2) := by ring
  calc ∑ i, _ ≤ ∑ _i : Fin m, 12 * (‖θ‖ * ‖h‖ ^ 2) := sum_le_sum fun i _ ↦ hterm i
    _ = 12 * m * (‖θ‖ * ‖h‖ ^ 2) := by simp; ring

lemma abs_logit_le (h : Param G m) (a b c : G) : |logit .quad h a b c| ≤ 4 * m * ‖h‖ ^ 3 := by
  unfold logit
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ i : Fin m, |Activation.quad.fn (u h i a + v h i b) * w h i c| ≤ 4 * ‖h‖ ^ 3 := by
    intro i
    have h2 := abs_uv_le h i a b; have h4 := abs_w_le h i c; have n2 := norm_nonneg h
    rw [Activation.fn_quad, abs_mul, abs_pow]
    calc _ ≤ (2 * ‖h‖) ^ 2 * ‖h‖ := by gcongr
      _ = 4 * ‖h‖ ^ 3 := by ring
  calc ∑ i, _ ≤ ∑ _i : Fin m, 4 * ‖h‖ ^ 3 := sum_le_sum fun i _ ↦ hterm i
    _ = 4 * m * ‖h‖ ^ 3 := by simp; ring

lemma abs_marginD1_le (θ h : Param G m) (p : G × G) (c : G) :
    |marginD1 θ h p c| ≤ 24 * m * (‖θ‖ ^ 2 * ‖h‖) := by
  unfold marginD1
  have := abs_sub _ _ |>.trans (add_le_add (abs_logitD1_le θ h p.1 p.2 (p.1 * p.2))
    (abs_logitD1_le θ h p.1 p.2 c))
  linarith

lemma abs_marginD2_le (θ h : Param G m) (p : G × G) (c : G) :
    |marginD2 θ h p c| ≤ 24 * m * (‖θ‖ * ‖h‖ ^ 2) := by
  unfold marginD2
  have := abs_sub _ _ |>.trans (add_le_add (abs_logitD2_le θ h p.1 p.2 (p.1 * p.2))
    (abs_logitD2_le θ h p.1 p.2 c))
  linarith

lemma abs_margin_le (h : Param G m) (p : G × G) (c : G) : |margin h p c| ≤ 8 * m * ‖h‖ ^ 3 := by
  unfold margin logitVec
  have := abs_sub _ _ |>.trans (add_le_add (abs_logit_le h p.1 p.2 (p.1 * p.2))
    (abs_logit_le h p.1 p.2 c))
  linarith

end O56

end MAIS05
