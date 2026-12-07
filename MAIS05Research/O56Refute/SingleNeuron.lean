module

public import MAIS05Research.O56Refute.Expansion

/-!
# O56 refutation: the single-neuron bound (paper `lem:single`)

For a single neuron `ω = (u, v, w)`, i.e. a parameter of width `1`, every margin satisfies
`|q_k(ω)| ≤ C_s ‖ω‖³` with the constant `C_s = 8 / (3√3)` (`abs_margin_single_le`).
The proof is the one of the paper: `|f_ω(a,b)(c)| ≤ 2 X √Y` with `X = u(a)² + v(b)²`,
`Y = w(c)²`, `X + Y ≤ ‖ω‖²`, and `X √(1 − X) ≤ 2/(3√3)` on `[0,1]`; we use the equivalent
polynomial form `27 X² Y ≤ 4 (X + Y)³`, i.e. `4(X+Y)³ − 27X²Y = (X − 2Y)²(4X + Y) ≥ 0`.
-/

@[expose] public noncomputable section

open Finset

set_option linter.unusedSectionVars false

namespace MAIS05

namespace O56

variable {G : Type} [Group G] [Fintype G]

/-- The single-neuron constant `C_s = 8 / (3√3)` of the paper (`lem:single`). -/
def singleNeuronConst : ℝ := 8 / (3 * Real.sqrt 3)

/-- Three distinct coordinates of a single neuron contribute at most `‖ω‖²`.
Used for `lem:single` (Single-neuron bound). -/
lemma sq_u_add_sq_v_add_sq_w_le (ω : Param G 1) (a b c : G) :
    u ω 0 a ^ 2 + v ω 0 b ^ 2 + w ω 0 c ^ 2 ≤ ‖ω‖ ^ 2 := by
  classical
  rw [EuclideanSpace.real_norm_sq_eq]
  set s : Finset (Fin 1 × Fin 3 × G) :=
    {((0 : Fin 1), (0 : Fin 3), a), ((0 : Fin 1), (1 : Fin 3), b),
    ((0 : Fin 1), (2 : Fin 3), c)}
  have hs : ∑ x ∈ s, ω x ^ 2 = u ω 0 a ^ 2 + v ω 0 b ^ 2 + w ω 0 c ^ 2 := by
    rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
    simp only [u, v, w]
    ring
  rw [← hs]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun _ _ _ ↦ sq_nonneg _

/-- The elementary inequality behind `max_{[0,1]} X √(1 − X) = 2/(3√3)`, in polynomial form:
`27 X² Y ≤ 4 (X + Y)³` for `X, Y ≥ 0`. Used for `lem:single` (Single-neuron bound). -/
lemma sq_mul_le_cube {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) : 27 * (X ^ 2 * Y) ≤ 4 * (X + Y) ^ 3 := by
  nlinarith [mul_nonneg (sq_nonneg (X - 2 * Y)) (by positivity : (0 : ℝ) ≤ 4 * X + Y)]

/-- **Single-neuron logit bound** (the first step of the proof of `lem:single`):
`|f_ω(a,b)(c)| ≤ (4 / (3√3)) ‖ω‖³` for a parameter `ω` of width `1`. -/
theorem abs_logit_single_le (ω : Param G 1) (a b c : G) :
    |logit .quad ω a b c| ≤ 4 / (3 * Real.sqrt 3) * ‖ω‖ ^ 3 := by
  have hf : logit .quad ω a b c = (u ω 0 a + v ω 0 b) ^ 2 * w ω 0 c := by
    simp [logit]
  set X := u ω 0 a ^ 2 + v ω 0 b ^ 2 with hXdef
  set Y := w ω 0 c ^ 2 with hYdef
  set N := ‖ω‖ with hNdef
  have hX : 0 ≤ X := by positivity
  have hY : 0 ≤ Y := by positivity
  have hN : 0 ≤ N := norm_nonneg ω
  have hXY : X + Y ≤ N ^ 2 := sq_u_add_sq_v_add_sq_w_le ω a b c
  -- `|f| ≤ 2 X |w(c)|`
  have h1 : |logit .quad ω a b c| ≤ 2 * X * |w ω 0 c| := by
    rw [hf, abs_mul, abs_pow, sq_abs]
    have : (u ω 0 a + v ω 0 b) ^ 2 ≤ 2 * X := by nlinarith [sq_nonneg (u ω 0 a - v ω 0 b)]
    exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
  -- `(2 X |w(c)|)² = 4 X² Y ≤ (16/27) N⁶`
  have h2 : (2 * X * |w ω 0 c|) ^ 2 ≤ (4 / (3 * Real.sqrt 3) * N ^ 3) ^ 2 := by
    have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hs3' : 0 < Real.sqrt 3 := by positivity
    have e1 : (2 * X * |w ω 0 c|) ^ 2 = 4 * (X ^ 2 * Y) := by
      rw [hYdef, mul_pow, mul_pow, sq_abs]; ring
    have e2 : (4 / (3 * Real.sqrt 3) * N ^ 3) ^ 2 = 16 / 27 * (N ^ 2) ^ 3 := by
      rw [mul_pow, div_pow, mul_pow, hs3]; ring
    rw [e1, e2]
    have h3 : (X + Y) ^ 3 ≤ (N ^ 2) ^ 3 := pow_le_pow_left₀ (by positivity) hXY 3
    nlinarith [sq_mul_le_cube hX hY]
  have h4 : 2 * X * |w ω 0 c| ≤ 4 / (3 * Real.sqrt 3) * N ^ 3 :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h2
  exact h1.trans h4

/-- **Lemma `lem:single` (Single-neuron bound).** For a single neuron `ω = (u, v, w)` (a parameter
of width `1`) and every margin index `k = ((a,b),c)`, `|q_k(ω)| ≤ C_s ‖ω‖³` with
`C_s = 8 / (3√3)`, for every finite group `G`. (The bound is stated for every `c`; for `c = ab`
the margin is `0`.) -/
theorem abs_margin_single_le (ω : Param G 1) (p : G × G) (c : G) :
    |margin ω p c| ≤ singleNeuronConst * ‖ω‖ ^ 3 := by
  have h1 := abs_logit_single_le ω p.1 p.2 (p.1 * p.2)
  have h2 := abs_logit_single_le ω p.1 p.2 c
  have e : margin ω p c = logit .quad ω p.1 p.2 (p.1 * p.2) - logit .quad ω p.1 p.2 c := rfl
  rw [e, singleNeuronConst]
  calc _ ≤ |logit .quad ω p.1 p.2 (p.1 * p.2)| + |logit .quad ω p.1 p.2 c| := abs_sub _ _
    _ ≤ _ := by
      have : 8 / (3 * Real.sqrt 3) = 4 / (3 * Real.sqrt 3) + 4 / (3 * Real.sqrt 3) := by ring
      rw [this, add_mul]; exact add_le_add h1 h2

/-- `C_s = 8/(3√3) ≈ 1.54`; in particular `C_s < 8`, so `lem:single` is stronger than the bound
`8 m ‖ω‖³` (`abs_margin_le` at `m = 1`) used by the Lean padding proof. -/
lemma singleNeuronConst_lt_eight : singleNeuronConst < 8 := by
  rw [singleNeuronConst, div_lt_iff₀ (by positivity)]
  have : (1 : ℝ) < Real.sqrt 3 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  nlinarith

end O56

end MAIS05
