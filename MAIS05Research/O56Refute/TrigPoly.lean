module

public import MAIS05Research.O56Refute.Expansion

/-!
# Two-variable trigonometric polynomials and exact sampling (DFT)

A function `f : ℝ → ℝ → ℂ` is a *trigonometric polynomial of degree `≤ N` in each variable*
(`TrigPoly2 N f`) if
  `f α β = Σ_{|k|,|l| ≤ N} c k l · exp(i(kα + lβ))`
for some coefficients `c : ℤ → ℤ → ℂ` (only the values on `trigIdx N = [-N, N]` matter).
`TrigPoly2R N g` is the same predicate for real-valued `g`, viewed in `ℂ`.

## Main results

* Closure: constants, `cos`/`sin` of `a + t` or `b + t` (degree 1), sums, negation, differences,
  scalar multiples, `Finset` sums, monotonicity in `N` (`TrigPoly2.mono`) and **products**, with
  degrees adding (`TrigPoly2.mul`); the same for `TrigPoly2R`.
* Orthogonality of roots of unity: `sum_range_exp_samplePt`,
  `Σ_{a<M} exp(i j 2πa/M) = if M ∣ j then M else 0`.
* Exact sampling: for `2N < M`, the 2-D DFT `dft2 M f k l` of the samples on the `M × M` grid
  returns the coefficients exactly (`dft2_eq_coeff`, `TrigPoly2.dft2_eq`), and `f` is reconstructed
  from its samples everywhere (`TrigPoly2.eq_sum_dft2`).
* Matrix-valued version: `dft2Mat`, `eq_sum_dft2Mat`, `map_ofReal_eq_sum_dft2Mat`.
-/

@[expose] public noncomputable section

open Finset

set_option linter.unusedSectionVars false

namespace MAIS05

namespace O56

/-! ## Definitions -/

/-- The frequency window `{-N, …, N}`. -/
abbrev trigIdx (N : ℕ) : Finset ℤ := Icc (-(N : ℤ)) N

/-- The basis character `(α, β) ↦ exp(i(kα + lβ))`. -/
def trigBasis (k l : ℤ) (α β : ℝ) : ℂ := Complex.exp (Complex.I * (k * α + l * β))

/-- `f` is a trigonometric polynomial of degree `≤ N` in each of its two variables. -/
def TrigPoly2 (N : ℕ) (f : ℝ → ℝ → ℂ) : Prop :=
  ∃ c : ℤ → ℤ → ℂ, ∀ α β, f α β = ∑ k ∈ trigIdx N, ∑ l ∈ trigIdx N, c k l * trigBasis k l α β

/-- Real-valued version of `TrigPoly2`. -/
def TrigPoly2R (N : ℕ) (g : ℝ → ℝ → ℝ) : Prop := TrigPoly2 N (fun a b ↦ (g a b : ℂ))

/-! ## Basic facts about the basis -/

lemma mem_trigIdx {N : ℕ} {k : ℤ} : k ∈ trigIdx N ↔ |k| ≤ N := by
  simp [trigIdx, abs_le]

lemma trigBasis_mul (k l k' l' : ℤ) (α β : ℝ) :
    trigBasis k l α β * trigBasis k' l' α β = trigBasis (k + k') (l + l') α β := by
  simp only [trigBasis, ← Complex.exp_add]
  congr 1
  push_cast
  ring

@[simp] lemma trigBasis_zero_zero (α β : ℝ) : trigBasis 0 0 α β = 1 := by
  simp [trigBasis]

/-! ## Closure properties -/

namespace TrigPoly2

variable {N M : ℕ} {f g : ℝ → ℝ → ℂ}

lemma congr (hf : TrigPoly2 N f) (h : ∀ a b, f a b = g a b) : TrigPoly2 N g := by
  obtain ⟨c, hc⟩ := hf
  exact ⟨c, fun α β ↦ by rw [← h]; exact hc α β⟩

lemma basis {k l : ℤ} (hk : |k| ≤ N) (hl : |l| ≤ N) : TrigPoly2 N (trigBasis k l) := by
  refine ⟨fun k' l' ↦ if k' = k ∧ l' = l then 1 else 0, fun α β ↦ ?_⟩
  simp [ite_and, mem_trigIdx.2 hk, mem_trigIdx.2 hl]

lemma zero : TrigPoly2 N (fun _ _ ↦ 0) := ⟨0, fun _ _ ↦ by simp⟩

lemma add (hf : TrigPoly2 N f) (hg : TrigPoly2 N g) :
    TrigPoly2 N (fun a b ↦ f a b + g a b) := by
  obtain ⟨c, hc⟩ := hf
  obtain ⟨d, hd⟩ := hg
  exact ⟨c + d, fun α β ↦ by simp only [hc, hd, Pi.add_apply, add_mul, sum_add_distrib]⟩

lemma const_mul (z : ℂ) (hf : TrigPoly2 N f) : TrigPoly2 N (fun a b ↦ z * f a b) := by
  obtain ⟨c, hc⟩ := hf
  exact ⟨fun k l ↦ z * c k l, fun α β ↦ by simp only [hc, mul_sum, mul_assoc]⟩

lemma smul (z : ℂ) (hf : TrigPoly2 N f) : TrigPoly2 N (z • f) := hf.const_mul z

lemma neg (hf : TrigPoly2 N f) : TrigPoly2 N (fun a b ↦ -f a b) :=
  (hf.const_mul (-1)).congr fun _ _ ↦ by ring

lemma sub (hf : TrigPoly2 N f) (hg : TrigPoly2 N g) :
    TrigPoly2 N (fun a b ↦ f a b - g a b) :=
  (hf.add hg.neg).congr fun _ _ ↦ by ring

lemma sum {ι : Type*} (s : Finset ι) {F : ι → ℝ → ℝ → ℂ} (h : ∀ i ∈ s, TrigPoly2 N (F i)) :
    TrigPoly2 N (fun a b ↦ ∑ i ∈ s, F i a b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero : TrigPoly2 N _)
  | insert i s hi ih =>
    exact ((h i (mem_insert_self _ _)).add (ih fun j hj ↦ h j (mem_insert_of_mem hj))).congr
      fun _ _ ↦ by rw [sum_insert hi]

/-- Any finite combination of characters with frequencies in `[-N, N]` is a `TrigPoly2 N`. -/
lemma sum_basis {s t : Finset ℤ} (c : ℤ → ℤ → ℂ) (hs : ∀ k ∈ s, |k| ≤ N)
    (ht : ∀ l ∈ t, |l| ≤ N) :
    TrigPoly2 N (fun α β ↦ ∑ k ∈ s, ∑ l ∈ t, c k l * trigBasis k l α β) :=
  sum s fun k hk ↦ sum t fun l hl ↦ (basis (hs k hk) (ht l hl)).const_mul (c k l)

lemma const (z : ℂ) : TrigPoly2 N (fun _ _ ↦ z) :=
  ((basis (k := 0) (l := 0) (N := N) (by simp) (by simp)).const_mul z).congr fun _ _ ↦ by simp

lemma mono (hNM : N ≤ M) (hf : TrigPoly2 N f) : TrigPoly2 M f := by
  obtain ⟨c, hc⟩ := hf
  have hle : ∀ k ∈ trigIdx N, |k| ≤ M := fun k hk ↦
    (mem_trigIdx.1 hk).trans (by exact_mod_cast hNM)
  exact (sum_basis c hle hle).congr fun α β ↦ (hc α β).symm

/-- Products of trigonometric polynomials: degrees add. -/
lemma mul (hf : TrigPoly2 N f) (hg : TrigPoly2 M g) :
    TrigPoly2 (N + M) (fun a b ↦ f a b * g a b) := by
  obtain ⟨c, hc⟩ := hf
  obtain ⟨d, hd⟩ := hg
  have key : TrigPoly2 (N + M) (fun α β ↦ ∑ k ∈ trigIdx N, ∑ l ∈ trigIdx N,
      ∑ k' ∈ trigIdx M, ∑ l' ∈ trigIdx M,
        (c k l * d k' l') * trigBasis (k + k') (l + l') α β) := by
    refine sum _ fun k hk ↦ sum _ fun l hl ↦ sum _ fun k' hk' ↦ sum _ fun l' hl' ↦ ?_
    refine (basis ?_ ?_).const_mul _
    · refine (abs_add_le _ _).trans ?_
      have := mem_trigIdx.1 hk; have := mem_trigIdx.1 hk'; push_cast; omega
    · refine (abs_add_le _ _).trans ?_
      have := mem_trigIdx.1 hl; have := mem_trigIdx.1 hl'; push_cast; omega
  refine key.congr fun α β ↦ ?_
  rw [hc, hd, sum_mul]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [sum_mul]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun k' _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun l' _ ↦ ?_
  rw [← trigBasis_mul]
  ring

/-- `cos (a + t)` is a trigonometric polynomial of degree `1` (in the first variable). -/
lemma cos_add_fst (t : ℝ) : TrigPoly2 1 (fun a _ ↦ (Real.cos (a + t) : ℂ)) := by
  refine ((((basis (k := 1) (l := 0) (by simp) (by simp)).const_mul
    (Complex.exp (t * Complex.I) / 2)).add ((basis (k := -1) (l := 0) (by simp) (by simp)).const_mul
    (Complex.exp (-t * Complex.I) / 2)))).congr fun a b ↦ ?_
  simp only [trigBasis, Complex.ofReal_cos, Complex.cos]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← Complex.exp_add, ← Complex.exp_add, ← add_div]
  congr 3 <;> push_cast <;> ring

/-- `sin (a + t)` is a trigonometric polynomial of degree `1` (in the first variable). -/
lemma sin_add_fst (t : ℝ) : TrigPoly2 1 (fun a _ ↦ (Real.sin (a + t) : ℂ)) := by
  refine ((((basis (k := -1) (l := 0) (by simp) (by simp)).const_mul
    (Complex.exp (-t * Complex.I) * Complex.I / 2)).sub
    ((basis (k := 1) (l := 0) (by simp) (by simp)).const_mul
    (Complex.exp (t * Complex.I) * Complex.I / 2)))).congr fun a b ↦ ?_
  simp only [trigBasis, Complex.ofReal_sin, Complex.sin]
  have e1 : Complex.exp (-(↑(a + t) : ℂ) * Complex.I) = Complex.exp (-t * Complex.I) *
      Complex.exp (Complex.I * (((-1 : ℤ) : ℂ) * a + ((0 : ℤ) : ℂ) * b)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have e2 : Complex.exp ((↑(a + t) : ℂ) * Complex.I) = Complex.exp (t * Complex.I) *
      Complex.exp (Complex.I * (((1 : ℤ) : ℂ) * a + ((0 : ℤ) : ℂ) * b)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [e1, e2]
  ring

/-- `cos (b + t)` is a trigonometric polynomial of degree `1` (in the second variable). -/
lemma cos_add_snd (t : ℝ) : TrigPoly2 1 (fun _ b ↦ (Real.cos (b + t) : ℂ)) := by
  refine ((((basis (k := 0) (l := 1) (by simp) (by simp)).const_mul
    (Complex.exp (t * Complex.I) / 2)).add ((basis (k := 0) (l := -1) (by simp) (by simp)).const_mul
    (Complex.exp (-t * Complex.I) / 2)))).congr fun a b ↦ ?_
  simp only [trigBasis, Complex.ofReal_cos, Complex.cos]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← Complex.exp_add, ← Complex.exp_add, ← add_div]
  congr 3 <;> push_cast <;> ring

/-- `sin (b + t)` is a trigonometric polynomial of degree `1` (in the second variable). -/
lemma sin_add_snd (t : ℝ) : TrigPoly2 1 (fun _ b ↦ (Real.sin (b + t) : ℂ)) := by
  refine ((((basis (k := 0) (l := -1) (by simp) (by simp)).const_mul
    (Complex.exp (-t * Complex.I) * Complex.I / 2)).sub
    ((basis (k := 0) (l := 1) (by simp) (by simp)).const_mul
    (Complex.exp (t * Complex.I) * Complex.I / 2)))).congr fun a b ↦ ?_
  simp only [trigBasis, Complex.ofReal_sin, Complex.sin]
  have e1 : Complex.exp (-(↑(b + t) : ℂ) * Complex.I) = Complex.exp (-t * Complex.I) *
      Complex.exp (Complex.I * (((0 : ℤ) : ℂ) * a + ((-1 : ℤ) : ℂ) * b)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have e2 : Complex.exp ((↑(b + t) : ℂ) * Complex.I) = Complex.exp (t * Complex.I) *
      Complex.exp (Complex.I * (((0 : ℤ) : ℂ) * a + ((1 : ℤ) : ℂ) * b)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [e1, e2]
  ring

lemma cos_fst : TrigPoly2 1 (fun a _ ↦ (Real.cos a : ℂ)) := by
  simpa using cos_add_fst 0

lemma sin_fst : TrigPoly2 1 (fun a _ ↦ (Real.sin a : ℂ)) := by
  simpa using sin_add_fst 0

lemma cos_snd : TrigPoly2 1 (fun _ b ↦ (Real.cos b : ℂ)) := by
  simpa using cos_add_snd 0

lemma sin_snd : TrigPoly2 1 (fun _ b ↦ (Real.sin b : ℂ)) := by
  simpa using sin_add_snd 0

end TrigPoly2

/-! ## Closure properties, real-valued version -/

namespace TrigPoly2R

variable {N M : ℕ} {f g : ℝ → ℝ → ℝ}

lemma congr (hf : TrigPoly2R N f) (h : ∀ a b, f a b = g a b) : TrigPoly2R N g :=
  TrigPoly2.congr hf fun a b ↦ by rw [h]

lemma zero : TrigPoly2R N (fun _ _ ↦ 0) := (TrigPoly2.zero (N := N)).congr fun _ _ ↦ by simp

lemma const (z : ℝ) : TrigPoly2R N (fun _ _ ↦ z) := TrigPoly2.const (z : ℂ)

lemma add (hf : TrigPoly2R N f) (hg : TrigPoly2R N g) :
    TrigPoly2R N (fun a b ↦ f a b + g a b) :=
  (TrigPoly2.add hf hg).congr fun _ _ ↦ by push_cast; rfl

lemma const_mul (z : ℝ) (hf : TrigPoly2R N f) : TrigPoly2R N (fun a b ↦ z * f a b) :=
  (TrigPoly2.const_mul (z : ℂ) hf).congr fun _ _ ↦ by push_cast; rfl

lemma smul (z : ℝ) (hf : TrigPoly2R N f) : TrigPoly2R N (z • f) := hf.const_mul z

lemma neg (hf : TrigPoly2R N f) : TrigPoly2R N (fun a b ↦ -f a b) :=
  (TrigPoly2.neg hf).congr fun _ _ ↦ by push_cast; rfl

lemma sub (hf : TrigPoly2R N f) (hg : TrigPoly2R N g) :
    TrigPoly2R N (fun a b ↦ f a b - g a b) :=
  (TrigPoly2.sub hf hg).congr fun _ _ ↦ by push_cast; rfl

lemma sum {ι : Type*} (s : Finset ι) {F : ι → ℝ → ℝ → ℝ} (h : ∀ i ∈ s, TrigPoly2R N (F i)) :
    TrigPoly2R N (fun a b ↦ ∑ i ∈ s, F i a b) :=
  (TrigPoly2.sum s h).congr fun _ _ ↦ by push_cast; rfl

lemma mul (hf : TrigPoly2R N f) (hg : TrigPoly2R M g) :
    TrigPoly2R (N + M) (fun a b ↦ f a b * g a b) :=
  (TrigPoly2.mul hf hg).congr fun _ _ ↦ by push_cast; rfl

lemma mono (hNM : N ≤ M) (hf : TrigPoly2R N f) : TrigPoly2R M f := TrigPoly2.mono hNM hf

lemma cos_add_fst (t : ℝ) : TrigPoly2R 1 (fun a _ ↦ Real.cos (a + t)) := TrigPoly2.cos_add_fst t
lemma sin_add_fst (t : ℝ) : TrigPoly2R 1 (fun a _ ↦ Real.sin (a + t)) := TrigPoly2.sin_add_fst t
lemma cos_add_snd (t : ℝ) : TrigPoly2R 1 (fun _ b ↦ Real.cos (b + t)) := TrigPoly2.cos_add_snd t
lemma sin_add_snd (t : ℝ) : TrigPoly2R 1 (fun _ b ↦ Real.sin (b + t)) := TrigPoly2.sin_add_snd t
lemma cos_fst : TrigPoly2R 1 (fun a _ ↦ Real.cos a) := TrigPoly2.cos_fst
lemma sin_fst : TrigPoly2R 1 (fun a _ ↦ Real.sin a) := TrigPoly2.sin_fst
lemma cos_snd : TrigPoly2R 1 (fun _ b ↦ Real.cos b) := TrigPoly2.cos_snd
lemma sin_snd : TrigPoly2R 1 (fun _ b ↦ Real.sin b) := TrigPoly2.sin_snd

end TrigPoly2R

/-! ## Exact sampling -/

/-- The `a`-th point `2πa/M` of the uniform grid with `M` points on the circle. -/
def samplePt (M a : ℕ) : ℝ := 2 * Real.pi * a / M

/-- The two-dimensional discrete Fourier coefficient of the samples of `f` on the `M × M` grid:
`(1/M²) Σ_{a,b<M} f(2πa/M, 2πb/M) exp(-i(k·2πa/M + l·2πb/M))`. -/
def dft2 (M : ℕ) (f : ℝ → ℝ → ℂ) (k l : ℤ) : ℂ :=
  (1 / (M : ℂ) ^ 2) * ∑ a ∈ range M, ∑ b ∈ range M,
    f (samplePt M a) (samplePt M b) *
      Complex.exp (-(Complex.I * (k * samplePt M a + l * samplePt M b)))

/-- Orthogonality of the `M`-th roots of unity. -/
theorem sum_range_exp_samplePt {M : ℕ} (hM : 0 < M) (j : ℤ) :
    ∑ a ∈ range M, Complex.exp (Complex.I * (j * samplePt M a)) =
      if (M : ℤ) ∣ j then (M : ℂ) else 0 := by
  have hM0 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * j / M) with hζ
  have hterm : ∀ a : ℕ, Complex.exp (Complex.I * (j * samplePt M a)) = ζ ^ a := by
    intro a
    rw [hζ, ← Complex.exp_natCast_mul]
    congr 1
    simp only [samplePt]
    push_cast
    ring
  simp only [hterm]
  split_ifs with hdvd
  · obtain ⟨q, rfl⟩ := hdvd
    have : ζ = 1 := by
      rw [hζ]
      convert Complex.exp_int_mul_two_pi_mul_I q using 2
      push_cast
      field_simp
    simp [this]
  · have hζ1 : ζ ≠ 1 := by
      intro h1
      rw [hζ, Complex.exp_eq_one_iff] at h1
      obtain ⟨n, hn⟩ := h1
      apply hdvd
      refine ⟨n, ?_⟩
      have : (j : ℂ) = (M : ℂ) * n := by
        field_simp at hn
        linear_combination hn
      exact_mod_cast this
    have hζM : ζ ^ M = 1 := by
      rw [hζ, ← Complex.exp_natCast_mul]
      convert Complex.exp_int_mul_two_pi_mul_I j using 2
      field_simp
    rw [geom_sum_eq hζ1, hζM, sub_self, zero_div]

/-- Orthogonality for frequencies `|j| < M`: only `j = 0` survives. -/
theorem sum_range_exp_samplePt_of_abs_lt {M : ℕ} {j : ℤ} (hj : |j| < M) :
    ∑ a ∈ range M, Complex.exp (Complex.I * (j * samplePt M a)) =
      if j = 0 then (M : ℂ) else 0 := by
  have hM : 0 < M := by have := abs_nonneg j; omega
  rw [sum_range_exp_samplePt hM]
  by_cases h : j = 0
  · simp [h]
  · have : ¬ (M : ℤ) ∣ j := fun hd ↦ h (Int.eq_zero_of_abs_lt_dvd hd hj)
    simp [h, this]

lemma dft2_sum {M : ℕ} {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℝ → ℂ) (k l : ℤ) :
    dft2 M (fun α β ↦ ∑ i ∈ s, F i α β) k l = ∑ i ∈ s, dft2 M (F i) k l := by
  simp only [dft2, sum_mul, mul_sum]
  exact (sum_congr rfl fun _ _ ↦ sum_comm).trans sum_comm

lemma dft2_const_mul {M : ℕ} (z : ℂ) (f : ℝ → ℝ → ℂ) (k l : ℤ) :
    dft2 M (fun α β ↦ z * f α β) k l = z * dft2 M f k l := by
  simp only [dft2, mul_sum]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

/-- DFT of a single character, for frequency differences smaller than `M`. -/
theorem dft2_trigBasis {M : ℕ} {k l k' l' : ℤ} (hk : |k' - k| < M) (hl : |l' - l| < M) :
    dft2 M (trigBasis k' l') k l = if k' = k ∧ l' = l then 1 else 0 := by
  have hM : 0 < M := by have := abs_nonneg (k' - k); omega
  have hM0 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hsplit : ∀ a b : ℕ, trigBasis k' l' (samplePt M a) (samplePt M b) *
      Complex.exp (-(Complex.I * (k * samplePt M a + l * samplePt M b))) =
      Complex.exp (Complex.I * (((k' - k : ℤ) : ℂ) * samplePt M a)) *
        Complex.exp (Complex.I * (((l' - l : ℤ) : ℂ) * samplePt M b)) := by
    intro a b
    simp only [trigBasis, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp only [dft2, hsplit, ← mul_sum, ← sum_mul, sum_range_exp_samplePt_of_abs_lt hk,
    sum_range_exp_samplePt_of_abs_lt hl, sub_eq_zero]
  by_cases h1 : k' = k <;> by_cases h2 : l' = l <;> simp [h1, h2]
  field_simp

/-- **Exact sampling.** If `f = Σ_{|k|,|l| ≤ N} c k l · exp(i(kα + lβ))` and `2N < M`, the DFT of the
samples of `f` on the `M × M` grid recovers the coefficients `c k l` for `|k|, |l| ≤ N`. -/
theorem dft2_eq_coeff {N M : ℕ} (hM : 2 * N < M) {f : ℝ → ℝ → ℂ} {c : ℤ → ℤ → ℂ}
    (hc : ∀ α β, f α β = ∑ k ∈ trigIdx N, ∑ l ∈ trigIdx N, c k l * trigBasis k l α β)
    {k l : ℤ} (hk : |k| ≤ N) (hl : |l| ≤ N) : dft2 M f k l = c k l := by
  have hf : f = fun α β ↦ ∑ k ∈ trigIdx N, ∑ l ∈ trigIdx N, c k l * trigBasis k l α β :=
    funext fun α ↦ funext fun β ↦ hc α β
  have hlt : ∀ {x y : ℤ}, |x| ≤ N → |y| ≤ N → |x - y| < M := fun hx hy ↦
    (abs_sub _ _).trans_lt (by omega)
  rw [hf, dft2_sum]
  calc ∑ k' ∈ trigIdx N, dft2 M (fun α β ↦ ∑ l' ∈ trigIdx N, c k' l' * trigBasis k' l' α β) k l
      = ∑ k' ∈ trigIdx N, ∑ l' ∈ trigIdx N, c k' l' * (if k' = k ∧ l' = l then 1 else 0) := by
        refine sum_congr rfl fun k' hk' ↦ ?_
        rw [dft2_sum]
        refine sum_congr rfl fun l' hl' ↦ ?_
        rw [dft2_const_mul,
          dft2_trigBasis (hlt (mem_trigIdx.1 hk') hk) (hlt (mem_trigIdx.1 hl') hl)]
    _ = c k l := by
        simp [ite_and, mem_trigIdx.2 hk, mem_trigIdx.2 hl]

/-- **Exact sampling**, predicate form: the coefficients of a `TrigPoly2 N` are its DFT
coefficients on any grid with `M > 2N` points per side. -/
theorem TrigPoly2.dft2_eq {N M : ℕ} {f : ℝ → ℝ → ℂ} (hM : 2 * N < M) {c : ℤ → ℤ → ℂ}
    (hc : ∀ α β, f α β = ∑ k ∈ trigIdx N, ∑ l ∈ trigIdx N, c k l * trigBasis k l α β)
    {k l : ℤ} (hk : k ∈ trigIdx N) (hl : l ∈ trigIdx N) : dft2 M f k l = c k l :=
  dft2_eq_coeff hM hc (mem_trigIdx.1 hk) (mem_trigIdx.1 hl)

/-- **Reconstruction formula.** A `TrigPoly2 N` is determined everywhere by its samples on an
`M × M` grid with `2N < M`:  `f α β = Σ_{|k|,|l| ≤ N} dft2 M f k l · exp(i(kα + lβ))`. -/
theorem TrigPoly2.eq_sum_dft2 {N M : ℕ} {f : ℝ → ℝ → ℂ} (hf : TrigPoly2 N f) (hM : 2 * N < M)
    (α β : ℝ) :
    f α β = ∑ k ∈ trigIdx N, ∑ l ∈ trigIdx N, dft2 M f k l * trigBasis k l α β := by
  obtain ⟨c, hc⟩ := hf
  rw [hc α β]
  exact sum_congr rfl fun k hk ↦ sum_congr rfl fun l hl ↦ by
    rw [TrigPoly2.dft2_eq hM hc hk hl]

/-- Reconstruction formula for real-valued trigonometric polynomials. -/
theorem TrigPoly2R.eq_sum_dft2 {N M : ℕ} {g : ℝ → ℝ → ℝ} (hg : TrigPoly2R N g) (hM : 2 * N < M)
    (α β : ℝ) :
    (g α β : ℂ) = ∑ k ∈ trigIdx N, ∑ l ∈ trigIdx N,
      dft2 M (fun a b ↦ (g a b : ℂ)) k l * trigBasis k l α β :=
  TrigPoly2.eq_sum_dft2 hg hM α β

/-! ## Matrix-valued functions -/

/-- Entrywise DFT coefficients of a matrix-valued function. -/
def dft2Mat {ι κ : Type*} (M : ℕ) (F : ℝ → ℝ → Matrix ι κ ℂ) (k l : ℤ) : Matrix ι κ ℂ :=
  Matrix.of fun i j ↦ dft2 M (fun α β ↦ F α β i j) k l

/-- Reconstruction formula for matrix-valued trigonometric polynomials. -/
theorem eq_sum_dft2Mat {ι κ : Type*} {N M : ℕ} {F : ℝ → ℝ → Matrix ι κ ℂ}
    (hF : ∀ i j, TrigPoly2 N (fun α β ↦ F α β i j)) (hM : 2 * N < M) (α β : ℝ) :
    F α β = ∑ k ∈ trigIdx N, ∑ l ∈ trigIdx N, trigBasis k l α β • dft2Mat M F k l := by
  ext i j
  rw [(hF i j).eq_sum_dft2 hM α β]
  simp only [Matrix.sum_apply, Matrix.smul_apply, dft2Mat, Matrix.of_apply, smul_eq_mul, mul_comm]

/-- Reconstruction formula for real matrix-valued functions whose entries are all `TrigPoly2R N`:
`F(α,β) = Σ_{|k|,|l| ≤ N} exp(i(kα + lβ)) • C_{k,l}` as complex matrices, where `C_{k,l}` is the
entrywise DFT of the samples of `F`. -/
theorem map_ofReal_eq_sum_dft2Mat {ι κ : Type*} {N M : ℕ} {F : ℝ → ℝ → Matrix ι κ ℝ}
    (hF : ∀ i j, TrigPoly2R N (fun α β ↦ F α β i j)) (hM : 2 * N < M) (α β : ℝ) :
    (F α β).map ((↑) : ℝ → ℂ) = ∑ k ∈ trigIdx N, ∑ l ∈ trigIdx N,
      trigBasis k l α β • dft2Mat M (fun a b ↦ (F a b).map ((↑) : ℝ → ℂ)) k l :=
  eq_sum_dft2Mat (F := fun a b ↦ (F a b).map ((↑) : ℝ → ℂ)) (fun i j ↦ hF i j) hM α β

end O56

end MAIS05
