module

public import MAIS05Research.O56Refute.Expansion

/-!
# O56 refutation, part 8: the concrete trap family `𝓜 = Φ(ℝ⁷)` (Prop. F and Lemma K)

`paper/o56.tex` §4.2, Proposition 4.1 (Pentagon family). "Prop. F" and "Lemma K" in the Lean docstrings
are Proposition 4.1 of the paper; Lemma K is its part (d), the KKT identity with a uniform multiplier.
For `p = (α, β, t₀, …, t₄) ∈ ℝ⁷` the width-10 parameter
`Φ(p) = fam p` has, for the pair `(j, s)` (neuron `i`, `j = i / 2`, `s = i % 2`),
`u(a) = κ p_jᵀρ(a)q`, `v(b) = κ qᵀρ(b)r_j`, `w(c) = κ p_jᵀρ(c)r_j`, with `κ = 5^{-1/3}`,
`p_j = e(α + jπ/5)`, `r_j = e(β + 3jπ/5)`, `q = e(t_j + sπ/2)`, `e(x) = (cos x, sin x)`, and `ρ` the
standard representation of `S₃` in the orthonormal basis `(1,−1,0)/√2`, `(1,1,−2)/√6`.

* §1: `rho` is an orthogonal representation (`rho_mul`, `rho_one`, `rho_inv`) with character
  `χstd = tr ∘ rho` (`χstd_one`, `χstd_of_isSwap`, `χstd_of_isThreeCycle`), and the orthogonality
  relations `rho_sum`, `rho_sum_swap`, `rho_schur`, proved by counting over `S₃` with `decide`.
* §2–3: the simplex identities `simplex_sums` (`Σ_j M_j = 0`, `Σ_j M_j ⊗ M_j = (5/4) Id` for
  `M_j = p_j r_jᵀ`), from the vanishing of sums over nontrivial fifth roots of unity.
* (F1) `logit_fam`: `f_{Φ(p)}(a,b)(c) = (5/2) κ³ χ_std(abc⁻¹)`.
* (F2) `margin_fam`, `margin_fam'`, `Afam`, `Afam_subset`, `Afam_card`: margins `1` on the 108
  constraints with `abc⁻¹` a transposition, `3/2` on the 72 with `abc⁻¹` a 3-cycle.
* (F3) `norm_fam`: `‖Φ(p)‖² = 90 κ²`.
* (F4) `kkt_fam` (Lemma K): `(1/(9κ)) Σ_{k ∈ A} Dq_k(Φ(p))h = 2⟪Φ(p), h⟫`.
* (F5) `classWeight_fam_sgn`, `centeredLogit_fam_ne`.
* (F6) `continuous_fam`, `contDiff_fam`, `hasFDerivAt_fam`, `isCompact_range_fam`.
-/

@[expose] public noncomputable section

open Finset Real

namespace MAIS05

namespace O56

/-! ## 1. The standard representation of `S₃` -/

instance decIsSwapS3 : DecidablePred (Equiv.Perm.IsSwap : S3 → Prop) := fun g ↦
  decidable_of_iff (∃ x y : Fin 3, x ≠ y ∧ g = Equiv.swap x y) Iff.rfl

/-- The orthonormal basis `e₁ = (1,−1,0)/√2`, `e₂ = (1,1,−2)/√6` of `{x ∈ ℝ³ : Σ x = 0}`. -/
def ebas : Fin 2 → Fin 3 → ℝ := ![![1 / √2, -1 / √2, 0], ![1 / √6, 1 / √6, -2 / √6]]

lemma sqrt_two_mul_self' : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
lemma sqrt_six_mul_self' : √6 * √6 = 6 := Real.mul_self_sqrt (by norm_num)

lemma ebas_sum (i : Fin 2) : ∑ k, ebas i k = 0 := by
  fin_cases i <;> simp [ebas, Fin.sum_univ_three] <;> ring

lemma ebas_orth (i j : Fin 2) : ∑ k, ebas i k * ebas j k = if i = j then 1 else 0 := by
  have h2 : √2 ≠ 0 := by positivity
  have h6 : √6 ≠ 0 := by positivity
  fin_cases i <;> fin_cases j <;> simp [ebas, Fin.sum_univ_three] <;> field_simp <;>
    nlinarith [sqrt_two_mul_self', sqrt_six_mul_self']

/-- Completeness: `Σ_l e_l(x) e_l(z)` is the projection onto sum-zero vectors. -/
lemma ebas_proj (F : Fin 3 → ℝ) (z : Fin 3) :
    ∑ l, (∑ x, F x * ebas l x) * ebas l z = F z - (1 / 3) * ∑ x, F x := by
  have h2 : √2 ≠ 0 := by positivity
  have h6 : √6 ≠ 0 := by positivity
  have s2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have s6 : √6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  fin_cases z <;> simp [ebas, Fin.sum_univ_three, Fin.sum_univ_two] <;> field_simp <;>
    simp only [s2, s6] <;> ring

/-- The standard representation `ρ(g)_{ij} = ⟨e_i, P_g e_j⟩ = Σ_k e_i(g k) e_j(k)`. -/
def rho (g : S3) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ ∑ k, ebas i (g k) * ebas j k

lemma rho_apply (g : S3) (i j : Fin 2) : rho g i j = ∑ k, ebas i (g k) * ebas j k := rfl

lemma rho_mul (g h : S3) : rho (g * h) = rho g * rho h := by
  ext i j
  simp only [Matrix.mul_apply, rho_apply, Equiv.Perm.mul_apply]
  have : ∀ l, (∑ x, ebas i (g x) * ebas l x) * (∑ y, ebas l (h y) * ebas j y)
      = ∑ y, ebas j y * ((∑ x, ebas i (g x) * ebas l x) * ebas l (h y)) := by
    intro l
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ ↦ by ring
  simp only [this]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, ebas_proj]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ebas_sum, zero_mul, sub_zero]
  exact Finset.sum_congr rfl fun y _ ↦ by ring

lemma rho_one : rho 1 = 1 := by
  ext i j
  simp only [rho_apply, Equiv.Perm.one_apply, ebas_orth, Matrix.one_apply]

lemma rho_inv (g : S3) : rho g⁻¹ = (rho g).transpose := by
  ext i j
  simp only [rho_apply, Matrix.transpose_apply]
  rw [← Equiv.sum_comp g]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_comm]

lemma rho_mul_transpose (g : S3) : rho g * (rho g).transpose = 1 := by
  rw [← rho_inv, ← rho_mul, mul_inv_cancel, rho_one]

lemma rho_transpose_mul (g : S3) : (rho g).transpose * rho g = 1 := by
  rw [← rho_inv, ← rho_mul, inv_mul_cancel, rho_one]

/-- The standard character `χ_std(g) = tr ρ(g)`. -/
def χstd (g : S3) : ℝ := Matrix.trace (rho g)

/-- The number of fixed points of `g`. -/
def nfix (g : S3) : ℕ := (Finset.univ.filter fun k ↦ g k = k).card

lemma χstd_eq (g : S3) : χstd g = (nfix g : ℝ) - 1 := by
  simp only [χstd, Matrix.trace, Matrix.diag, rho_apply]
  rw [Finset.sum_comm]
  have : ∀ k : Fin 3, ∑ i, ebas i (g k) * ebas i k = (if g k = k then 1 else 0) - 1 / 3 := by
    intro k
    have := ebas_proj (fun x ↦ if x = g k then 1 else 0) k
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at this
    rw [this]
    simp [eq_comm]
  simp only [this, Finset.sum_sub_distrib, nfix]
  simp [Finset.sum_boole]

/-! ### Counting over `S₃` -/

lemma card_apply_eq : ∀ x m : Fin 3, (Finset.univ.filter fun g : S3 ↦ g x = m).card = 2 := by
  decide

lemma card_apply_eq₂ : ∀ x y m m' : Fin 3, x ≠ y →
    (Finset.univ.filter fun g : S3 ↦ (g x, g y) = (m, m')).card = if m = m' then 0 else 1 := by
  decide

lemma card_swap_apply_eq : ∀ x m : Fin 3,
    ((Finset.univ.filter fun g : S3 ↦ g.IsSwap).filter fun g ↦ g x = m).card = 1 := by
  decide

lemma sum_apply_perm (x : Fin 3) (f : Fin 3 → ℝ) : ∑ g : S3, f (g x) = 2 * ∑ m, f m := by
  rw [← Finset.sum_fiberwise Finset.univ (fun g : S3 ↦ g x), Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_congr rfl fun g hg ↦ by rw [(Finset.mem_filter.1 hg).2], Finset.sum_const,
    card_apply_eq, nsmul_eq_mul]
  norm_num

lemma sum_apply_perm₂ {x y : Fin 3} (hxy : x ≠ y) (F : Fin 3 → Fin 3 → ℝ) :
    ∑ g : S3, F (g x) (g y) = ∑ m, ∑ m', F m m' - ∑ m, F m m := by
  rw [← Finset.sum_fiberwise Finset.univ (fun g : S3 ↦ (g x, g y))]
  have : ∀ z : Fin 3 × Fin 3,
      ∑ g ∈ Finset.univ.filter (fun g : S3 ↦ (g x, g y) = z), F (g x) (g y)
        = if z.1 = z.2 then 0 else F z.1 z.2 := by
    rintro ⟨m, m'⟩
    rw [Finset.sum_congr rfl fun g hg ↦ by
      obtain ⟨h1, h2⟩ := Prod.mk.inj (Finset.mem_filter.1 hg).2
      rw [h1, h2]]
    rw [Finset.sum_const, card_apply_eq₂ x y m m' hxy, nsmul_eq_mul]
    split_ifs <;> simp_all
  simp only [this, Fintype.sum_prod_type, Fin.sum_univ_three]
  simp
  ring

lemma sum_swap_apply (x : Fin 3) (f : Fin 3 → ℝ) :
    ∑ g ∈ Finset.univ.filter (fun g : S3 ↦ g.IsSwap), f (g x) = ∑ m, f m := by
  rw [← Finset.sum_fiberwise _ (fun g : S3 ↦ g x)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_congr rfl fun g hg ↦ by rw [(Finset.mem_filter.1 hg).2], Finset.sum_const,
    card_swap_apply_eq, one_smul]

/-! ### Orthogonality relations of `ρ` -/

lemma rho_sum (i j : Fin 2) : ∑ g : S3, rho g i j = 0 := by
  simp only [rho_apply]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul]
  simp [sum_apply_perm, ebas_sum]

lemma rho_sum_swap (i j : Fin 2) :
    ∑ g ∈ Finset.univ.filter (fun g : S3 ↦ g.IsSwap), rho g i j = 0 := by
  simp only [rho_apply]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul]
  simp [sum_swap_apply, ebas_sum]

lemma sum_ebas_pair (k k' : Fin 2) (x y : Fin 3) :
    ∑ g : S3, ebas k (g x) * ebas k' (g y)
      = ((if x = y then 3 else 0) - 1) * (if k = k' then 1 else 0) := by
  by_cases hxy : x = y
  · subst hxy
    rw [sum_apply_perm x (fun m ↦ ebas k m * ebas k' m), ebas_orth]
    simp; norm_num
  · rw [sum_apply_perm₂ hxy (fun m m' ↦ ebas k m * ebas k' m'), ebas_orth]
    simp only [← Finset.mul_sum, ← Finset.sum_mul, ebas_sum]
    by_cases hk : k = k' <;> simp [hk, hxy]

/-- Schur orthogonality for `ρ`: `Σ_g ρ(g)_{kl} ρ(g)_{k'l'} = 3 δ_{kk'} δ_{ll'}`. -/
lemma rho_schur (k l k' l' : Fin 2) :
    ∑ g : S3, rho g k l * rho g k' l'
      = 3 * (if k = k' then 1 else 0) * (if l = l' then 1 else 0) := by
  simp only [rho_apply, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  have : ∀ x : Fin 3, ∑ g : S3, ∑ y, ebas k (g x) * ebas l x * (ebas k' (g y) * ebas l' y)
      = ∑ y, ebas l x * ebas l' y * ∑ g : S3, ebas k (g x) * ebas k' (g y) := by
    intro x
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun g _ ↦ by ring
  simp only [this, sum_ebas_pair]
  have h2 : √2 ≠ 0 := by positivity
  have h6 : √6 ≠ 0 := by positivity
  have s2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have s6 : √6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  by_cases hk : k = k' <;> simp only [hk, ite_true, ite_false, mul_zero, Finset.sum_const_zero,
    mul_one, zero_mul]
  fin_cases l <;> fin_cases l' <;> simp [ebas, Fin.sum_univ_three] <;> field_simp <;>
    (try simp only [s2, s6]) <;> ring

/-! ## 2. Trigonometric sums over fifth roots of unity -/

lemma exp_root_ne_one (k : ℤ) (hk : ¬ (5 : ℤ) ∣ k) :
    Complex.exp (((2 * π * k / 5 : ℝ) : ℂ) * Complex.I) ≠ 1 := by
  intro h
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h
  have him := congrArg Complex.im hn
  simp at him
  have hπ : π ≠ 0 := Real.pi_ne_zero
  have hk' : (k : ℝ) = 5 * n := by
    field_simp at him
    linarith
  exact hk ⟨n, by exact_mod_cast hk'⟩

lemma sum_exp_root (k : ℤ) (hk : ¬ (5 : ℤ) ∣ k) (φ : ℝ) :
    ∑ j : Fin 5, Complex.exp (((φ + (j : ℕ) * (2 * π * k / 5) : ℝ) : ℂ) * Complex.I) = 0 := by
  set ω := Complex.exp (((2 * π * k / 5 : ℝ) : ℂ) * Complex.I) with hω
  have hterm : ∀ j : Fin 5, Complex.exp (((φ + (j : ℕ) * (2 * π * k / 5) : ℝ) : ℂ) * Complex.I)
      = Complex.exp ((φ : ℂ) * Complex.I) * ω ^ (j : ℕ) := by
    intro j
    rw [hω, ← Complex.exp_natCast_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have h5 : ω ^ 5 = 1 := by
    rw [hω, ← Complex.exp_natCast_mul]
    have : ((5 : ℕ) : ℂ) * (((2 * π * k / 5 : ℝ) : ℂ) * Complex.I) = k * (2 * π * Complex.I) := by
      push_cast
      ring
    rw [this, Complex.exp_int_mul_two_pi_mul_I]
  have hgeom : ∑ j : Fin 5, ω ^ (j : ℕ) = 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ ω ^ i), geom_sum_eq (exp_root_ne_one k hk) 5, h5]
    simp
  simp only [hterm, ← Finset.mul_sum, hgeom, mul_zero]

lemma sum_cos_root (k : ℤ) (hk : ¬ (5 : ℤ) ∣ k) (φ : ℝ) (f : Fin 5 → ℝ)
    (hf : ∀ j : Fin 5, f j = φ + (j : ℕ) * (2 * π * k / 5)) : ∑ j, Real.cos (f j) = 0 := by
  have := congrArg Complex.re (sum_exp_root k hk φ)
  simp only [Complex.re_sum, Complex.exp_ofReal_mul_I_re, Complex.zero_re] at this
  simpa [hf] using this

lemma sum_sin_root (k : ℤ) (hk : ¬ (5 : ℤ) ∣ k) (φ : ℝ) (f : Fin 5 → ℝ)
    (hf : ∀ j : Fin 5, f j = φ + (j : ℕ) * (2 * π * k / 5)) : ∑ j, Real.sin (f j) = 0 := by
  have := congrArg Complex.im (sum_exp_root k hk φ)
  simp only [Complex.im_sum, Complex.exp_ofReal_mul_I_im, Complex.zero_im] at this
  simpa [hf] using this

lemma sum_comb {f g F : Fin 5 → ℝ} {a b c : ℝ} (hf : ∑ j, f j = 0) (hg : ∑ j, g j = 0)
    (hF : ∀ j, F j = a + b * f j + c * g j) : ∑ j, F j = 5 * a := by
  simp only [hF, Finset.sum_add_distrib, ← Finset.mul_sum, hf, hg]
  simp

/-! ## 3. The simplex identities -/

/-- `e(x) = (cos x, sin x)`. -/
def ev (x : ℝ) : Fin 2 → ℝ := ![Real.cos x, Real.sin x]

/-- The bilinear form `Pᵀ X Q`. -/
def bil (P : Fin 2 → ℝ) (X : Matrix (Fin 2) (Fin 2) ℝ) (Q : Fin 2 → ℝ) : ℝ :=
  ∑ k, ∑ l, P k * X k l * Q l

/-- The Frobenius inner product `⟨X, Y⟩_F`. -/
def frob (X Y : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := ∑ k, ∑ l, X k l * Y k l

/-- `p_j = e(α + jπ/5)`. -/
def pvec (α : ℝ) (j : Fin 5) : Fin 2 → ℝ := ev (α + (j : ℕ) * π / 5)

/-- `r_j = e(β + 3jπ/5)`. -/
def rvec (β : ℝ) (j : Fin 5) : Fin 2 → ℝ := ev (β + 3 * (j : ℕ) * π / 5)

/-- Shifting the angle by `n π` multiplies `e(x)` by `(-1)^n`. -/
lemma ev_add_nat_mul_pi (x : ℝ) (n : ℕ) : ev (x + n * π) = (-1 : ℝ) ^ n • ev x := by
  ext i; fin_cases i <;> simp [ev, cos_add_nat_mul_pi, sin_add_nat_mul_pi]

/-- **Pentagon and pentagram.** With `w_k = e(2πk/5)` (a regular pentagon), the frame matrix
`M_j = p_j r_jᵀ` equals `e(α + 2π·3j/5) e(β + 2π·4j/5)ᵀ`: after reversing the signs of `p_j` and `r_j`
for odd `j` (which does not change `M_j`), the vectors `r_j` run once around a regular pentagon and the
`p_j` run around the same pentagon three steps at a time, i.e. along a pentagram. -/
theorem pvec_rvec_pentagon (α β : ℝ) (j : Fin 5) :
    Matrix.vecMulVec (pvec α j) (rvec β j) =
      Matrix.vecMulVec (ev (α + 2 * π * (3 * (j : ℕ)) / 5)) (ev (β + 2 * π * (4 * (j : ℕ)) / 5)) := by
  have hp : α + 2 * π * (3 * (j : ℕ)) / 5 = (α + (j : ℕ) * π / 5) + (j : ℕ) * π := by ring
  have hr : β + 2 * π * (4 * (j : ℕ)) / 5 = (β + 3 * (j : ℕ) * π / 5) + (j : ℕ) * π := by ring
  rw [hp, hr, ev_add_nat_mul_pi, ev_add_nat_mul_pi]
  ext a b
  simp only [Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul, pvec, rvec]
  have : ((-1 : ℝ) ^ (j : ℕ)) * (-1) ^ (j : ℕ) = 1 := by rw [← pow_add, ← two_mul, pow_mul]; simp
  calc ev (α + (j : ℕ) * π / 5) a * ev (β + 3 * (j : ℕ) * π / 5) b
      = ((-1 : ℝ) ^ (j : ℕ) * (-1) ^ (j : ℕ)) *
          (ev (α + (j : ℕ) * π / 5) a * ev (β + 3 * (j : ℕ) * π / 5) b) := by rw [this, one_mul]
    _ = _ := by ring

lemma bil_ev (a b : ℝ) (X : Matrix (Fin 2) (Fin 2) ℝ) :
    bil (ev a) X (ev b) = (1 / 2) * (X 0 0 * (Real.cos (a - b) + Real.cos (a + b))
      + X 0 1 * (Real.sin (a + b) - Real.sin (a - b))
      + X 1 0 * (Real.sin (a + b) + Real.sin (a - b))
      + X 1 1 * (Real.cos (a - b) - Real.cos (a + b))) := by
  simp only [bil, ev, Fin.sum_univ_two, Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub]
  simp
  ring

lemma alg_simplex (cx sx cy sy : Fin 5 → ℝ)
    (h1 : ∑ j, cx j = 0) (h2 : ∑ j, sx j = 0) (h3 : ∑ j, cy j = 0) (h4 : ∑ j, sy j = 0)
    (h5 : ∑ j, cx j ^ 2 = 5 / 2) (h6 : ∑ j, sx j ^ 2 = 5 / 2) (h7 : ∑ j, cx j * sx j = 0)
    (h8 : ∑ j, cy j ^ 2 = 5 / 2) (h9 : ∑ j, sy j ^ 2 = 5 / 2) (h10 : ∑ j, cy j * sy j = 0)
    (h11 : ∑ j, cx j * cy j = 0) (h12 : ∑ j, cx j * sy j = 0) (h13 : ∑ j, sx j * cy j = 0)
    (h14 : ∑ j, sx j * sy j = 0) (X Y : Matrix (Fin 2) (Fin 2) ℝ) :
    let B : Matrix (Fin 2) (Fin 2) ℝ → Fin 5 → ℝ := fun X j ↦ (1 / 2) * (X 0 0 * (cx j + cy j)
      + X 0 1 * (sy j - sx j) + X 1 0 * (sy j + sx j) + X 1 1 * (cx j - cy j))
    (∑ j, B X j = 0) ∧ ∑ j, B X j * B Y j = (5 / 4) * frob X Y := by
  intro B
  simp only [B, frob, Fin.sum_univ_two, Fin.sum_univ_five] at *
  set A := X 0 0 + X 1 1
  set Bx := X 1 0 - X 0 1
  set C := X 0 0 - X 1 1
  set D := X 0 1 + X 1 0
  set A' := Y 0 0 + Y 1 1
  set B' := Y 1 0 - Y 0 1
  set C' := Y 0 0 - Y 1 1
  set D' := Y 0 1 + Y 1 0
  constructor
  · linear_combination (1 / 2) * ((X 0 0 + X 1 1) * h1 + (X 1 0 - X 0 1) * h2
      + (X 0 0 - X 1 1) * h3 + (X 0 1 + X 1 0) * h4)
  · linear_combination (1 / 4) * ((X 0 0 + X 1 1) * (Y 0 0 + Y 1 1) * h5
      + (X 1 0 - X 0 1) * (Y 1 0 - Y 0 1) * h6
      + ((X 0 0 + X 1 1) * (Y 1 0 - Y 0 1) + (X 1 0 - X 0 1) * (Y 0 0 + Y 1 1)) * h7
      + (X 0 0 - X 1 1) * (Y 0 0 - Y 1 1) * h8 + (X 0 1 + X 1 0) * (Y 0 1 + Y 1 0) * h9
      + ((X 0 0 - X 1 1) * (Y 0 1 + Y 1 0) + (X 0 1 + X 1 0) * (Y 0 0 - Y 1 1)) * h10
      + ((X 0 0 + X 1 1) * (Y 0 0 - Y 1 1) + (X 0 0 - X 1 1) * (Y 0 0 + Y 1 1)) * h11
      + ((X 0 0 + X 1 1) * (Y 0 1 + Y 1 0) + (X 0 1 + X 1 0) * (Y 0 0 + Y 1 1)) * h12
      + ((X 1 0 - X 0 1) * (Y 0 0 - Y 1 1) + (X 0 0 - X 1 1) * (Y 1 0 - Y 0 1)) * h13
      + ((X 1 0 - X 0 1) * (Y 0 1 + Y 1 0) + (X 0 1 + X 1 0) * (Y 1 0 - Y 0 1)) * h14)

/-- **The simplex identities.** For `M_j = p_j r_jᵀ`: `Σ_j ⟨M_j, X⟩ = 0` and
`Σ_j ⟨M_j, X⟩⟨M_j, Y⟩ = (5/4)⟨X, Y⟩_F`, for all `α, β`. -/
theorem simplex_sums (α β : ℝ) (X Y : Matrix (Fin 2) (Fin 2) ℝ) :
    (∑ j, bil (pvec α j) X (rvec β j) = 0) ∧
      ∑ j, bil (pvec α j) X (rvec β j) * bil (pvec α j) Y (rvec β j) = (5 / 4) * frob X Y := by
  set u : Fin 5 → ℝ := fun j ↦ (α + (j : ℕ) * π / 5) - (β + 3 * (j : ℕ) * π / 5) with hu
  set v : Fin 5 → ℝ := fun j ↦ (α + (j : ℕ) * π / 5) + (β + 3 * (j : ℕ) * π / 5) with hv
  have hb : ∀ Z j, bil (pvec α j) Z (rvec β j)
      = (1 / 2) * (Z 0 0 * (Real.cos (u j) + Real.cos (v j))
      + Z 0 1 * (Real.sin (v j) - Real.sin (u j)) + Z 1 0 * (Real.sin (v j) + Real.sin (u j))
      + Z 1 1 * (Real.cos (u j) - Real.cos (v j))) := fun Z j ↦ bil_ev _ _ _
  have k1 : ¬ (5 : ℤ) ∣ -1 := by decide
  have k2 : ¬ (5 : ℤ) ∣ 2 := by decide
  have k3 : ¬ (5 : ℤ) ∣ -2 := by decide
  have k4 : ¬ (5 : ℤ) ∣ 4 := by decide
  have k5 : ¬ (5 : ℤ) ∣ 1 := by decide
  have k6 : ¬ (5 : ℤ) ∣ 3 := by decide
  have eu : ∀ j : Fin 5, u j = (α - β) + (j : ℕ) * (2 * π * ((-1 : ℤ) : ℝ) / 5) := fun j ↦ by
    simp only [hu]; push_cast; ring
  have ev' : ∀ j : Fin 5, v j = (α + β) + (j : ℕ) * (2 * π * ((2 : ℤ) : ℝ) / 5) := fun j ↦ by
    simp only [hv]; push_cast; ring
  have e2u : ∀ j : Fin 5, 2 * u j = 2 * (α - β) + (j : ℕ) * (2 * π * ((-2 : ℤ) : ℝ) / 5) :=
    fun j ↦ by simp only [hu]; push_cast; ring
  have e2v : ∀ j : Fin 5, 2 * v j = 2 * (α + β) + (j : ℕ) * (2 * π * ((4 : ℤ) : ℝ) / 5) :=
    fun j ↦ by simp only [hv]; push_cast; ring
  have epl : ∀ j : Fin 5, u j + v j = 2 * α + (j : ℕ) * (2 * π * ((1 : ℤ) : ℝ) / 5) :=
    fun j ↦ by simp only [hu, hv]; push_cast; ring
  have emi : ∀ j : Fin 5, v j - u j = 2 * β + (j : ℕ) * (2 * π * ((3 : ℤ) : ℝ) / 5) :=
    fun j ↦ by simp only [hu, hv]; push_cast; ring
  have c2u := sum_cos_root _ k3 _ (fun j ↦ 2 * u j) e2u
  have s2u := sum_sin_root _ k3 _ (fun j ↦ 2 * u j) e2u
  have c2v := sum_cos_root _ k4 _ (fun j ↦ 2 * v j) e2v
  have s2v := sum_sin_root _ k4 _ (fun j ↦ 2 * v j) e2v
  have cpl := sum_cos_root _ k5 _ (fun j ↦ u j + v j) epl
  have spl := sum_sin_root _ k5 _ (fun j ↦ u j + v j) epl
  have cmi := sum_cos_root _ k6 _ (fun j ↦ v j - u j) emi
  have smi := sum_sin_root _ k6 _ (fun j ↦ v j - u j) emi
  have h1 := sum_cos_root _ k1 _ u eu
  have h2 := sum_sin_root _ k1 _ u eu
  have h3 := sum_cos_root _ k2 _ v ev'
  have h4 := sum_sin_root _ k2 _ v ev'
  have h5 : ∑ j, Real.cos (u j) ^ 2 = 5 / 2 := by
    rw [sum_comb c2u c2u (a := 1 / 2) (b := 1 / 2) (c := 0) fun j ↦ by rw [Real.cos_sq]; ring]
    norm_num
  have h6 : ∑ j, Real.sin (u j) ^ 2 = 5 / 2 := by
    rw [sum_comb c2u c2u (a := 1 / 2) (b := -1 / 2) (c := 0) fun j ↦ by
      rw [Real.sin_sq, Real.cos_sq]; ring]
    norm_num
  have h7 : ∑ j, Real.cos (u j) * Real.sin (u j) = 0 := by
    rw [sum_comb s2u s2u (a := 0) (b := 1 / 2) (c := 0) fun j ↦ by rw [Real.sin_two_mul]; ring]
    norm_num
  have h8 : ∑ j, Real.cos (v j) ^ 2 = 5 / 2 := by
    rw [sum_comb c2v c2v (a := 1 / 2) (b := 1 / 2) (c := 0) fun j ↦ by rw [Real.cos_sq]; ring]
    norm_num
  have h9 : ∑ j, Real.sin (v j) ^ 2 = 5 / 2 := by
    rw [sum_comb c2v c2v (a := 1 / 2) (b := -1 / 2) (c := 0) fun j ↦ by
      rw [Real.sin_sq, Real.cos_sq]; ring]
    norm_num
  have h10 : ∑ j, Real.cos (v j) * Real.sin (v j) = 0 := by
    rw [sum_comb s2v s2v (a := 0) (b := 1 / 2) (c := 0) fun j ↦ by rw [Real.sin_two_mul]; ring]
    norm_num
  have h11 : ∑ j, Real.cos (u j) * Real.cos (v j) = 0 := by
    rw [sum_comb cpl cmi (a := 0) (b := 1 / 2) (c := 1 / 2) fun j ↦ by
      simp only [Real.cos_add, Real.cos_sub]; ring]
    norm_num
  have h12 : ∑ j, Real.cos (u j) * Real.sin (v j) = 0 := by
    rw [sum_comb spl smi (a := 0) (b := 1 / 2) (c := 1 / 2) fun j ↦ by
      simp only [Real.sin_add, Real.sin_sub]; ring]
    norm_num
  have h13 : ∑ j, Real.sin (u j) * Real.cos (v j) = 0 := by
    rw [sum_comb spl smi (a := 0) (b := 1 / 2) (c := -1 / 2) fun j ↦ by
      simp only [Real.sin_add, Real.sin_sub]; ring]
    norm_num
  have h14 : ∑ j, Real.sin (u j) * Real.sin (v j) = 0 := by
    rw [sum_comb cpl cmi (a := 0) (b := -1 / 2) (c := 1 / 2) fun j ↦ by
      simp only [Real.cos_add, Real.cos_sub]; ring]
    norm_num
  have key := alg_simplex (fun j ↦ Real.cos (u j)) (fun j ↦ Real.sin (u j))
    (fun j ↦ Real.cos (v j)) (fun j ↦ Real.sin (v j)) h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
    h14 X Y
  simp only [hb]
  exact key

/-! ## 4. The family `Φ` -/

/-- `κ = 5^{-1/3}`. -/
def κ : ℝ := (5 : ℝ) ^ (-(1 / 3 : ℝ))

lemma κ_pos : 0 < κ := Real.rpow_pos_of_pos (by norm_num) _

lemma κ_cube : κ ^ 3 = 1 / 5 := by
  rw [κ, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

/-- The hidden directions `q ∈ {e(t), e(t + π/2)}`. -/
def qvec (t : ℝ) (s : Fin 2) : Fin 2 → ℝ := ev (t + (s : ℕ) * π / 2)

/-- The coordinate `t_j = p_{j+2}`. -/
def tIdx (j : Fin 5) : Fin 7 := ⟨(j : ℕ) + 2, by omega⟩

/-- The three embeddings `(u, v, w)` of the neuron `(j, s)` of `Φ(p)`. -/
def famUVW (p : EuclideanSpace ℝ (Fin 7)) (js : Fin 5 × Fin 2) (g : S3) : Fin 3 → ℝ :=
  ![κ * bil (pvec (p 0) js.1) (rho g) (qvec (p (tIdx js.1)) js.2),
    κ * bil (qvec (p (tIdx js.1)) js.2) (rho g) (rvec (p 1) js.1),
    κ * bil (pvec (p 0) js.1) (rho g) (rvec (p 1) js.1)]

/-- Neuron `i ∈ Fin 10` corresponds to the pair `(j, s) = (i / 2, i % 2)`. -/
def pairIdx : Fin 10 ≃ Fin 5 × Fin 2 := (finProdFinEquiv (m := 5) (n := 2)).symm

lemma pairIdx_val (i : Fin 10) : ((pairIdx i).1 : ℕ) = i / 2 ∧ ((pairIdx i).2 : ℕ) = i % 2 := by
  simp [pairIdx, finProdFinEquiv]

/-- **The family** `Φ : ℝ⁷ → Θ₁₀`, `p = (α, β, t₀, …, t₄)`. Neuron `i ∈ Fin 10` is the pair index
`(j, s) = (i / 2, i % 2)` (`pairIdx`), with `u(a) = κ p_jᵀρ(a)q`,
`v(b) = κ qᵀρ(b)r_j`, `w(c) = κ p_jᵀρ(c)r_j`, `q = e(t_j + sπ/2)`. -/
def fam (p : EuclideanSpace ℝ (Fin 7)) : Param S3 10 :=
  WithLp.toLp 2 fun x ↦ famUVW p (pairIdx x.1) x.2.2 x.2.1

lemma fam_apply (p : EuclideanSpace ℝ (Fin 7)) (x : Fin 10 × Fin 3 × S3) :
    fam p x = famUVW p (pairIdx x.1) x.2.2 x.2.1 := rfl

lemma u_fam (p : EuclideanSpace ℝ (Fin 7)) (i : Fin 10) (a : S3) :
    u (fam p) i a = κ * bil (pvec (p 0) (pairIdx i).1) (rho a)
      (qvec (p (tIdx (pairIdx i).1)) (pairIdx i).2) := rfl

lemma v_fam (p : EuclideanSpace ℝ (Fin 7)) (i : Fin 10) (b : S3) :
    v (fam p) i b = κ * bil (qvec (p (tIdx (pairIdx i).1)) (pairIdx i).2)
      (rho b) (rvec (p 1) (pairIdx i).1) := rfl

lemma w_fam (p : EuclideanSpace ℝ (Fin 7)) (i : Fin 10) (c : S3) :
    w (fam p) i c = κ * bil (pvec (p 0) (pairIdx i).1) (rho c)
      (rvec (p 1) (pairIdx i).1) := rfl

/-- Sums over the ten neurons are sums over the pairs `(j, s)`. -/
lemma sum_neurons (F : Fin 5 × Fin 2 → ℝ) :
    ∑ i : Fin 10, F (pairIdx i) = ∑ j : Fin 5, ∑ s : Fin 2, F (j, s) := by
  rw [Equiv.sum_comp pairIdx F, Fintype.sum_prod_type]

/-! ## 5. (F1) The logits -/

lemma ev_norm (x : ℝ) : ev x 0 ^ 2 + ev x 1 ^ 2 = 1 := by
  simp [ev, Real.cos_sq_add_sin_sq]

/-- **The pair identity.** For orthogonal `A, B`, unit `P, R` and the orthonormal pair `q_s`:
`Σ_s (Pᵀ A q_s + q_sᵀ B R)² = 2 + 2 Pᵀ(AB)R`. -/
lemma pair_sum (A B : Matrix (Fin 2) (Fin 2) ℝ) (hA : A * A.transpose = 1)
    (hB : B.transpose * B = 1) (P R : Fin 2 → ℝ) (hP : P 0 ^ 2 + P 1 ^ 2 = 1)
    (hR : R 0 ^ 2 + R 1 ^ 2 = 1) (t : ℝ) :
    ∑ s : Fin 2, (bil P A (qvec t s) + bil (qvec t s) B R) ^ 2 = 2 + 2 * bil P (A * B) R := by
  have a00 := congrFun (congrFun hA 0) 0
  have a01 := congrFun (congrFun hA 0) 1
  have a11 := congrFun (congrFun hA 1) 1
  have b00 := congrFun (congrFun hB 0) 0
  have b01 := congrFun (congrFun hB 0) 1
  have b11 := congrFun (congrFun hB 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at a00 a01 a11 b00 b01 b11
  have hcs := Real.cos_sq_add_sin_sq t
  simp only [bil, qvec, ev, Fin.sum_univ_two, Matrix.mul_apply]
  simp [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  linear_combination
    ((P 0 * A 0 0 + P 1 * A 1 0 + B 0 0 * R 0 + B 0 1 * R 1) ^ 2
      + (P 0 * A 0 1 + P 1 * A 1 1 + B 1 0 * R 0 + B 1 1 * R 1) ^ 2) * hcs
    + P 0 ^ 2 * a00 + 2 * P 0 * P 1 * a01 + P 1 ^ 2 * a11 + hP
    + R 0 ^ 2 * b00 + 2 * R 0 * R 1 * b01 + R 1 ^ 2 * b11 + hR

lemma frob_rho (g h : S3) : frob (rho g) (rho h) = χstd (g * h⁻¹) := by
  rw [χstd, rho_mul, rho_inv]
  simp [frob, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]

lemma logit_fam_pairs (p : EuclideanSpace ℝ (Fin 7)) (a b c : S3) :
    logit .quad (fam p) a b c = ∑ j : Fin 5, ∑ s : Fin 2,
      (κ * bil (pvec (p 0) j) (rho a) (qvec (p (tIdx j)) s)
        + κ * bil (qvec (p (tIdx j)) s) (rho b) (rvec (p 1) j)) ^ 2
        * (κ * bil (pvec (p 0) j) (rho c) (rvec (p 1) j)) := by
  rw [← sum_neurons (fun js ↦ (κ * bil (pvec (p 0) js.1) (rho a) (qvec (p (tIdx js.1)) js.2)
        + κ * bil (qvec (p (tIdx js.1)) js.2) (rho b) (rvec (p 1) js.1)) ^ 2
        * (κ * bil (pvec (p 0) js.1) (rho c) (rvec (p 1) js.1)))]
  rfl

/-- **(F1)** `f_{Φ(p)}(a,b)(c) = (5/2) κ³ χ_std(a b c⁻¹)` for every `p`. -/
theorem logit_fam (p : EuclideanSpace ℝ (Fin 7)) (a b c : S3) :
    logit .quad (fam p) a b c = (5 / 2) * κ ^ 3 * χstd (a * b * c⁻¹) := by
  rw [logit_fam_pairs]
  have hpair : ∀ j : Fin 5, ∑ s : Fin 2,
      (κ * bil (pvec (p 0) j) (rho a) (qvec (p (tIdx j)) s)
        + κ * bil (qvec (p (tIdx j)) s) (rho b) (rvec (p 1) j)) ^ 2
        * (κ * bil (pvec (p 0) j) (rho c) (rvec (p 1) j))
      = 2 * κ ^ 3 * bil (pvec (p 0) j) (rho c) (rvec (p 1) j)
        + 2 * κ ^ 3 * (bil (pvec (p 0) j) (rho (a * b)) (rvec (p 1) j)
          * bil (pvec (p 0) j) (rho c) (rvec (p 1) j)) := by
    intro j
    have h := pair_sum (rho a) (rho b) (rho_mul_transpose a) (rho_transpose_mul b)
      (pvec (p 0) j) (rvec (p 1) j) (ev_norm _) (ev_norm _) (p (tIdx j))
    rw [← rho_mul] at h
    calc _ = κ ^ 3 * bil (pvec (p 0) j) (rho c) (rvec (p 1) j) * ∑ s : Fin 2,
          (bil (pvec (p 0) j) (rho a) (qvec (p (tIdx j)) s)
            + bil (qvec (p (tIdx j)) s) (rho b) (rvec (p 1) j)) ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun s _ ↦ by ring
      _ = _ := by rw [h]; ring
  simp only [hpair, Finset.sum_add_distrib, ← Finset.mul_sum,
    (simplex_sums (p 0) (p 1) (rho c) (rho c)).1,
    (simplex_sums (p 0) (p 1) (rho (a * b)) (rho c)).2,
    frob_rho]
  ring

/-! ## 6. (F2) Margins and the active set -/

lemma nfix_one : nfix 1 = 3 := by decide

lemma nfix_of_isSwap : ∀ g : S3, g.IsSwap → nfix g = 1 := by decide

lemma nfix_add_card_support : ∀ g : S3, nfix g + g.support.card = 3 := by decide

lemma nfix_of_ne_one_of_not_isSwap : ∀ g : S3, g ≠ 1 → ¬ g.IsSwap → nfix g = 0 := by decide

lemma χstd_one : χstd 1 = 2 := by rw [χstd_eq, nfix_one]; norm_num

lemma χstd_of_isSwap {g : S3} (hg : g.IsSwap) : χstd g = 0 := by
  rw [χstd_eq, nfix_of_isSwap g hg]; norm_num

lemma χstd_of_isThreeCycle {g : S3} (hg : g.IsThreeCycle) : χstd g = -1 := by
  have h := nfix_add_card_support g
  rw [hg.card_support] at h
  rw [χstd_eq, show nfix g = 0 by omega]; norm_num

lemma margin_fam_eq (p : EuclideanSpace ℝ (Fin 7)) (x : (S3 × S3) × S3) :
    margin (fam p) x.1 x.2 = (1 / 2) * (2 - χstd (x.1.1 * x.1.2 * x.2⁻¹)) := by
  simp only [margin, logitVec, logit_fam, mul_inv_cancel, χstd_one, κ_cube]
  ring

/-- **(F2)** On `Φ(p)` every margin `q_{(a,b),c}` equals `1` if `a b c⁻¹` is a transposition and
`3/2` if it is a 3-cycle. -/
theorem margin_fam (p : EuclideanSpace ℝ (Fin 7)) (x : (S3 × S3) × S3)
    (_hx : x ∈ marginSet S3) :
    ((x.1.1 * x.1.2 * x.2⁻¹).IsSwap → margin (fam p) x.1 x.2 = 1) ∧
      ((x.1.1 * x.1.2 * x.2⁻¹).IsThreeCycle → margin (fam p) x.1 x.2 = 3 / 2) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [margin_fam_eq, χstd_of_isSwap h]; norm_num
  · rw [margin_fam_eq, χstd_of_isThreeCycle h]; norm_num

lemma mul_inv_ne_one_of_mem_marginSet {x : (S3 × S3) × S3} (hx : x ∈ marginSet S3) :
    x.1.1 * x.1.2 * x.2⁻¹ ≠ 1 := by
  have h1 := mem_marginSet.1 hx
  simp only [rivals, Finset.mem_erase] at h1
  rw [Ne, mul_inv_eq_one]
  exact fun h ↦ h1.1 h.symm

/-- **(F2)**, dichotomy form: on `marginSet` every margin of `Φ(p)` is `1` or `3/2`. -/
theorem margin_fam' (p : EuclideanSpace ℝ (Fin 7)) (x : (S3 × S3) × S3)
    (hx : x ∈ marginSet S3) :
    margin (fam p) x.1 x.2 = if (x.1.1 * x.1.2 * x.2⁻¹).IsSwap then 1 else 3 / 2 := by
  rw [margin_fam_eq]
  split_ifs with h
  · rw [χstd_of_isSwap h]; norm_num
  · rw [χstd_eq, nfix_of_ne_one_of_not_isSwap _ (mul_inv_ne_one_of_mem_marginSet hx) h]; norm_num

/-- The active set `A`: the `108` margins with `a b c⁻¹` a transposition. -/
def Afam : Finset ((S3 × S3) × S3) :=
  Finset.univ.filter fun x ↦ (x.1.1 * x.1.2 * x.2⁻¹).IsSwap

lemma isSwap_ne_one : ∀ g : S3, g.IsSwap → g ≠ 1 := by decide

theorem Afam_subset : Afam ⊆ marginSet S3 := by
  intro x hx
  have h := isSwap_ne_one _ (Finset.mem_filter.1 hx).2
  simp only [marginSet, Finset.mem_filter, Finset.mem_univ, true_and]
  intro hc
  exact h (by rw [hc, mul_inv_cancel])

set_option maxRecDepth 100000 in
theorem Afam_card : Afam.card = 108 := by decide

lemma margin_fam_of_mem_Afam (p : EuclideanSpace ℝ (Fin 7)) {x : (S3 × S3) × S3}
    (hx : x ∈ Afam) : margin (fam p) x.1 x.2 = 1 :=
  (margin_fam p x (Afam_subset hx)).1 (Finset.mem_filter.1 hx).2

lemma Afam_nonempty : Afam.Nonempty :=
  Finset.card_pos.1 (by rw [Afam_card]; norm_num)

/-- The inactive margins equal `3/2` (slack `1/2`). -/
lemma margin_fam_of_not_mem_Afam (p : EuclideanSpace ℝ (Fin 7)) {x : (S3 × S3) × S3}
    (hx : x ∈ marginSet S3) (hA : x ∉ Afam) : margin (fam p) x.1 x.2 = 3 / 2 := by
  have h : ¬ (x.1.1 * x.1.2 * x.2⁻¹).IsSwap := fun h ↦ hA (Finset.mem_filter.2 ⟨mem_univ _, h⟩)
  rw [margin_fam' p x hx]; simp [h]

/-! ## 7. (F3) The norm -/

lemma sum_rho_bil (P R : Fin 2 → ℝ) : ∑ g : S3, bil P (rho g) R = 0 := by
  simp only [bil, Fin.sum_univ_two, Finset.sum_add_distrib]
  simp only [← Finset.sum_mul, ← Finset.mul_sum, rho_sum]
  ring

/-- `Σ_g (Pᵀρ(g)Q)(P'ᵀρ(g)Q') = 3 (P·P')(Q·Q')`. -/
lemma sum_bil_mul (P Q P' Q' : Fin 2 → ℝ) :
    ∑ g : S3, bil P (rho g) Q * bil P' (rho g) Q'
      = 3 * (∑ k, P k * P' k) * (∑ l, Q l * Q' l) := by
  have : ∀ g : S3, bil P (rho g) Q * bil P' (rho g) Q' = ∑ k, ∑ l, ∑ k', ∑ l',
      (P k * Q l * P' k' * Q' l') * (rho g k l * rho g k' l') := by
    intro g
    simp only [bil, Fin.sum_univ_two]
    ring
  simp only [this]
  simp only [Fin.sum_univ_two, Finset.sum_add_distrib, ← Finset.mul_sum, rho_schur]
  simp
  ring

lemma sum_bil_sq (P Q : Fin 2 → ℝ) (hP : P 0 ^ 2 + P 1 ^ 2 = 1) (hQ : Q 0 ^ 2 + Q 1 ^ 2 = 1) :
    ∑ g : S3, (κ * bil P (rho g) Q) ^ 2 = 3 * κ ^ 2 := by
  have h := sum_bil_mul P Q P Q
  simp only [Fin.sum_univ_two] at h
  calc _ = κ ^ 2 * ∑ g : S3, bil P (rho g) Q * bil P (rho g) Q := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun g _ ↦ by ring
    _ = _ := by
        rw [h]
        linear_combination (3 * κ ^ 2 * (Q 0 * Q 0 + Q 1 * Q 1)) * hP + 3 * κ ^ 2 * hQ

/-- **(F3)** `‖Φ(p)‖² = 90 κ²`. -/
theorem norm_fam (p : EuclideanSpace ℝ (Fin 7)) : ‖fam p‖ ^ 2 = 90 * κ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [Fintype.sum_prod_type, fam_apply, Fin.sum_univ_three]
  simp only [famUVW, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  simp only [sum_bil_sq _ _ (ev_norm _) (ev_norm _), pvec, qvec, rvec]
  simp
  ring

lemma norm_fam_eq (p : EuclideanSpace ℝ (Fin 7)) : ‖fam p‖ = √90 * κ := by
  rw [← Real.sqrt_sq (norm_nonneg (fam p)), norm_fam, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq κ_pos.le]

/-! ## 8. (F5) Class weights -/

lemma sum_mul_inv_reindex (g : S3) (F : S3 → ℝ) : ∑ c : S3, F (g * c⁻¹) = ∑ h, F h :=
  Fintype.sum_equiv ((Equiv.inv S3).trans (Equiv.mulLeft g)) _ _ fun c ↦ by simp

lemma sum_mul_inv_reindexℂ (g : S3) (F : S3 → ℂ) : ∑ c : S3, F (g * c⁻¹) = ∑ h, F h :=
  Fintype.sum_equiv ((Equiv.inv S3).trans (Equiv.mulLeft g)) _ _ fun c ↦ by simp

lemma sum_χstd : ∑ g : S3, χstd g = 0 := by
  simp only [χstd, Matrix.trace, Matrix.diag]
  rw [Finset.sum_comm]
  simp [rho_sum]

lemma centeredLogit_fam (p : EuclideanSpace ℝ (Fin 7)) (x : S3 × S3 × S3) :
    centeredLogit .quad (fam p) x = (5 / 2) * κ ^ 3 * χstd (x.1 * x.2.1 * x.2.2⁻¹) := by
  simp only [centeredLogit, logit_fam, ← Finset.mul_sum,
    sum_mul_inv_reindex (x.1 * x.2.1) χstd, sum_χstd]
  ring

lemma sum_χstd_sgn : ∑ g : S3, (χstd g : ℂ) * (starRingEnd ℂ) (sgnChar g) = 0 := by
  have h : ∑ g : S3, (((nfix g : ℤ) - 1) * (Equiv.Perm.sign g : ℤ)) = 0 := by decide
  have h' : ∑ g : S3, (χstd g : ℂ) * (starRingEnd ℂ) (sgnChar g)
      = ((∑ g : S3, (((nfix g : ℤ) - 1) * (Equiv.Perm.sign g : ℤ)) : ℤ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    simp [χstd_eq, sgnChar]
  rw [h', h]
  simp

lemma beta_fam_sgn (p : EuclideanSpace ℝ (Fin 7)) : beta .quad (fam p) sgnChar = 0 := by
  unfold beta
  split_ifs
  · rfl
  · have : l2inner (fun x ↦ (centeredLogit .quad (fam p) x : ℂ)) (psi sgnChar) = 0 := by
      simp only [l2inner, psi, centeredLogit_fam, Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
      set F : S3 → ℂ := fun g ↦
        ((5 / 2 : ℂ) * (κ : ℂ) ^ 3) * ((χstd g : ℂ) * (starRingEnd ℂ) (sgnChar g))
      calc _ = ∑ c : S3, F (a * b * c⁻¹) := Finset.sum_congr rfl fun c _ ↦ by
            simp only [F]; push_cast; ring
        _ = 0 := by rw [sum_mul_inv_reindexℂ, ← Finset.mul_sum, sum_χstd_sgn, mul_zero]
    rw [this, zero_div]

lemma conj_sgnChar : (fun g ↦ (starRingEnd ℂ) (sgnChar g)) = sgnChar := by
  funext g
  simp [sgnChar]

/-- **(F5)** The sign class has weight `0` along the family. -/
theorem classWeight_fam_sgn (p : EuclideanSpace ℝ (Fin 7)) :
    classWeight .quad (fam p) sgnClass = 0 := by
  rw [classWeight, sgnClass, conjClass, conj_sgnChar, Set.pair_eq_singleton,
    finsum_mem_singleton, beta_fam_sgn]
  simp

/-- **(F5)** The centred logits of `Φ(p)` are nonzero. -/
theorem centeredLogit_fam_ne (p : EuclideanSpace ℝ (Fin 7)) : centeredLogit .quad (fam p) ≠ 0 := by
  intro h
  have := congrFun h (1, 1, 1)
  rw [centeredLogit_fam] at this
  simp only [mul_one, inv_one, χstd_one, κ_cube, Pi.zero_apply] at this
  norm_num at this

/-! ## 9. (F6) Regularity and compactness of the family -/

lemma contDiff_fam {n : WithTop ℕ∞} : ContDiff ℝ n fam := by
  refine contDiff_piLp' 2 fun x ↦ ?_
  obtain ⟨i, k, g⟩ := x
  show ContDiff ℝ n fun p ↦ famUVW p (pairIdx i) g k
  fin_cases k <;> simp [famUVW, bil, pvec, qvec, rvec, ev, Fin.sum_univ_two] <;> fun_prop

/-- **(F6)** `Φ` is continuous. -/
theorem continuous_fam : Continuous fam := contDiff_fam (n := 0).continuous

/-- **(F6)** `Φ` is differentiable everywhere. -/
theorem hasFDerivAt_fam :
    ∃ T : EuclideanSpace ℝ (Fin 7) → (EuclideanSpace ℝ (Fin 7) →L[ℝ] Param S3 10),
    ∀ p, HasFDerivAt fam (T p) p :=
  ⟨fun p ↦ fderiv ℝ fam p, fun p ↦
    ((contDiff_fam (n := 1)).differentiable one_ne_zero p).hasFDerivAt⟩

lemma fam_eq_of_cos_sin {p p' : EuclideanSpace ℝ (Fin 7)}
    (hc : ∀ k, Real.cos (p k) = Real.cos (p' k)) (hs : ∀ k, Real.sin (p k) = Real.sin (p' k)) :
    fam p = fam p' := by
  ext x
  simp only [fam_apply, famUVW, bil, pvec, qvec, rvec, ev, Real.cos_add, Real.sin_add, hc, hs]

/-- **(F6)** The family `𝓜 = Φ(ℝ⁷)` is compact (`Φ` is `2π`-periodic in each coordinate). -/
theorem isCompact_range_fam : IsCompact (Set.range fam) := by
  set S : Set (EuclideanSpace ℝ (Fin 7)) :=
    WithLp.toLp 2 '' Set.pi Set.univ fun _ ↦ Set.Icc 0 (2 * π) with hS
  have hSc : IsCompact S :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).image (PiLp.continuous_toLp 2 _)
  have : Set.range fam = fam '' S := by
    refine Set.Subset.antisymm ?_ (Set.image_subset_range _ _)
    rintro _ ⟨p, rfl⟩
    refine ⟨WithLp.toLp 2 fun k ↦ toIcoMod Real.two_pi_pos 0 (p k), ⟨_, ?_, rfl⟩, ?_⟩
    · intro k _
      exact Set.Ico_subset_Icc_self (by simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 (p k))
    · refine fam_eq_of_cos_sin (fun k ↦ ?_) (fun k ↦ ?_)
      · simp only [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul,
          Real.cos_sub_int_mul_two_pi]
      · simp only [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul,
          Real.sin_sub_int_mul_two_pi]
  rw [this]
  exact hSc.image continuous_fam

/-! ## 10. (F4) The KKT identity (Lemma K) -/

/-- `ν(g) = 3[g = 1] − [g a transposition]`, so that
`Σ_{k ∈ A} q_k = Σ_{a,b,c} ν(abc⁻¹) f(a,b,c)`. -/
def nu (g : S3) : ℝ := (if g = 1 then 3 else 0) - (if g.IsSwap then 1 else 0)

lemma card_isSwap : (Finset.univ.filter fun g : S3 ↦ g.IsSwap).card = 3 := by decide

lemma card_isSwap_mul_inv :
    ∀ g : S3, (Finset.univ.filter fun c : S3 ↦ (g * c⁻¹).IsSwap).card = 3 := by
  decide

lemma sum_nu : ∑ g : S3, nu g = 0 := by
  simp only [nu, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_boole, card_isSwap]
  norm_num

lemma sum_nu_b (a c : S3) : ∑ b : S3, nu (a * b * c⁻¹) = 0 := by
  rw [← sum_nu]
  exact Fintype.sum_equiv ((Equiv.mulLeft a).trans (Equiv.mulRight c⁻¹)) _ _ fun b ↦ by simp

lemma sum_nu_a (b c : S3) : ∑ a : S3, nu (a * b * c⁻¹) = 0 := by
  rw [← sum_nu]
  exact Fintype.sum_equiv (Equiv.mulRight (b * c⁻¹)) _ _ fun a ↦ by simp [mul_assoc]

lemma sum_nu_smul_rho : ∑ g : S3, nu g • rho g = (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext m k
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, nu, sub_mul, ite_mul, zero_mul,
    one_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, rho_one]
  rw [← Finset.sum_filter, rho_sum_swap, sub_zero]

lemma bil_sum_smul (P R : Fin 2 → ℝ) (w : S3 → ℝ) (X : S3 → Matrix (Fin 2) (Fin 2) ℝ) :
    ∑ h, w h * bil P (X h) R = bil P (∑ h, w h • X h) R := by
  simp only [bil, Fin.sum_univ_two, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun h _ ↦ by ring

lemma bil_mul_left (P R : Fin 2 → ℝ) (X Y : Matrix (Fin 2) (Fin 2) ℝ) :
    bil P (X * Y) R = bil (fun m ↦ ∑ k, P k * X k m) Y R := by
  simp only [bil, Fin.sum_univ_two, Matrix.mul_apply]; ring

lemma bil_mul_right (P R : Fin 2 → ℝ) (X Y : Matrix (Fin 2) (Fin 2) ℝ) :
    bil P (X * Y) R = bil P X (fun m ↦ ∑ l, Y m l * R l) := by
  simp only [bil, Fin.sum_univ_two, Matrix.mul_apply]; ring

lemma bil_transpose (P Q : Fin 2 → ℝ) (X : Matrix (Fin 2) (Fin 2) ℝ) :
    bil P X.transpose Q = bil Q X P := by
  simp only [bil, Fin.sum_univ_two, Matrix.transpose_apply]; ring

lemma bil_three_one (P Q : Fin 2 → ℝ) :
    bil P ((3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) Q = 3 * ∑ k, P k * Q k := by
  simp [bil, Fin.sum_univ_two, Matrix.one_apply]; ring

/-- `Σ_c ν(g c⁻¹) Pᵀρ(c)R = 3 Pᵀρ(g)R`. -/
lemma sum_nu_bil (g : S3) (P R : Fin 2 → ℝ) :
    ∑ c : S3, nu (g * c⁻¹) * bil P (rho c) R = 3 * bil P (rho g) R := by
  have e : ∑ c : S3, nu (g * c⁻¹) * bil P (rho c) R
      = ∑ h : S3, nu h * bil (fun m ↦ ∑ l, rho g m l * R l) (rho h) P :=
    Fintype.sum_equiv ((Equiv.inv S3).trans (Equiv.mulLeft g)) _ _ fun c ↦ by
      have : rho c = (rho (g * c⁻¹)).transpose * rho g := by
        rw [← rho_inv, ← rho_mul]; group
      simp only [Equiv.trans_apply, Equiv.inv_apply, Equiv.coe_mulLeft]
      rw [this]
      simp only [bil, Fin.sum_univ_two, Matrix.mul_apply, Matrix.transpose_apply]
      ring
  rw [e, bil_sum_smul, sum_nu_smul_rho, bil_three_one]
  simp only [bil, Fin.sum_univ_two]; ring

/-- `Σ_a ν(a b c⁻¹) Pᵀρ(a)R = 3 Pᵀρ(c b⁻¹)R`. -/
lemma sum_nu_bil' (b c : S3) (P R : Fin 2 → ℝ) :
    ∑ a : S3, nu (a * b * c⁻¹) * bil P (rho a) R = 3 * bil P (rho (c * b⁻¹)) R := by
  have e : ∑ a : S3, nu (a * b * c⁻¹) * bil P (rho a) R
      = ∑ h : S3, nu h * bil P (rho h) (fun m ↦ ∑ l, rho (c * b⁻¹) m l * R l) :=
    Fintype.sum_equiv (Equiv.mulRight (b * c⁻¹)) _ _ fun a ↦ by
      have : rho a = rho (a * (b * c⁻¹)) * rho (c * b⁻¹) := by
        rw [← rho_mul]; group
      simp only [Equiv.coe_mulRight, ← mul_assoc]
      rw [this, bil_mul_right, mul_assoc]
  rw [e, bil_sum_smul, sum_nu_smul_rho, bil_three_one]
  simp only [bil, Fin.sum_univ_two]; ring

/-! ### The three gradient identities for one rank-one std neuron -/

section Neuron

variable (P Q R : Fin 2 → ℝ)

/-- `∂/∂u(a)`: `Σ_{b,c} ν(abc⁻¹)(u(a)+v(b))w(c) = 9κ u(a)`. -/
lemma kkt_u (hR : R 0 ^ 2 + R 1 ^ 2 = 1) (a : S3) :
    ∑ b : S3, ∑ c : S3, nu (a * b * c⁻¹) * ((κ * bil P (rho a) Q + κ * bil Q (rho b) R)
      * (κ * bil P (rho c) R)) = 9 * κ * (κ * bil P (rho a) Q) := by
  have h1 : ∀ b, ∑ c : S3, nu (a * b * c⁻¹) * ((κ * bil P (rho a) Q + κ * bil Q (rho b) R)
      * (κ * bil P (rho c) R)) = (κ * bil P (rho a) Q + κ * bil Q (rho b) R) * κ
        * ∑ c : S3, nu (a * b * c⁻¹) * bil P (rho c) R := by
    intro b; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ ↦ by ring
  have h2 : ∀ b, (κ * bil P (rho a) Q + κ * bil Q (rho b) R) * κ * (3 * bil P (rho (a * b)) R)
      = (3 * κ * (κ * bil P (rho a) Q)) * bil (fun m ↦ ∑ k, P k * rho a k m) (rho b) R
        + 3 * κ ^ 2 * (bil Q (rho b) R * bil (fun m ↦ ∑ k, P k * rho a k m) (rho b) R) := by
    intro b; rw [rho_mul, bil_mul_left]; ring
  simp only [h1, sum_nu_bil, h2, Finset.sum_add_distrib, ← Finset.mul_sum, sum_rho_bil,
    sum_bil_mul]
  simp only [bil, Fin.sum_univ_two]
  linear_combination (9 * κ ^ 2 * (Q 0 * (P 0 * rho a 0 0 + P 1 * rho a 1 0)
    + Q 1 * (P 0 * rho a 0 1 + P 1 * rho a 1 1))) * hR

/-- `∂/∂v(b)`: `Σ_{a,c} ν(abc⁻¹)(u(a)+v(b))w(c) = 9κ v(b)`. -/
lemma kkt_v (hP : P 0 ^ 2 + P 1 ^ 2 = 1) (b : S3) :
    ∑ a : S3, ∑ c : S3, nu (a * b * c⁻¹) * ((κ * bil P (rho a) Q + κ * bil Q (rho b) R)
      * (κ * bil P (rho c) R)) = 9 * κ * (κ * bil Q (rho b) R) := by
  have h1 : ∀ a, ∑ c : S3, nu (a * b * c⁻¹) * ((κ * bil P (rho a) Q + κ * bil Q (rho b) R)
      * (κ * bil P (rho c) R)) = (κ * bil P (rho a) Q + κ * bil Q (rho b) R) * κ
        * ∑ c : S3, nu (a * b * c⁻¹) * bil P (rho c) R := by
    intro a; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ ↦ by ring
  have h2 : ∀ a, (κ * bil P (rho a) Q + κ * bil Q (rho b) R) * κ * (3 * bil P (rho (a * b)) R)
      = 3 * κ ^ 2 * (bil P (rho a) Q * bil P (rho a) (fun m ↦ ∑ l, rho b m l * R l))
        + (3 * κ * (κ * bil Q (rho b) R)) * bil P (rho a) (fun m ↦ ∑ l, rho b m l * R l) := by
    intro a; rw [rho_mul, bil_mul_right]; ring
  simp only [h1, sum_nu_bil, h2, Finset.sum_add_distrib, ← Finset.mul_sum, sum_rho_bil,
    sum_bil_mul]
  simp only [bil, Fin.sum_univ_two]
  linear_combination (9 * κ ^ 2 * (Q 0 * (rho b 0 0 * R 0 + rho b 0 1 * R 1)
    + Q 1 * (rho b 1 0 * R 0 + rho b 1 1 * R 1))) * hP

/-- `∂/∂w(c)`: `Σ_{a,b} ν(abc⁻¹)(u(a)+v(b))² = 18κ w(c)`. -/
lemma kkt_w (hQ : Q 0 ^ 2 + Q 1 ^ 2 = 1) (c : S3) :
    ∑ a : S3, ∑ b : S3, nu (a * b * c⁻¹) * (κ * bil P (rho a) Q + κ * bil Q (rho b) R) ^ 2
      = 18 * κ * (κ * bil P (rho c) R) := by
  have hsplit : ∑ a : S3, ∑ b : S3,
        nu (a * b * c⁻¹) * (κ * bil P (rho a) Q + κ * bil Q (rho b) R) ^ 2
      = ∑ a : S3, ∑ b : S3, κ ^ 2 * bil P (rho a) Q ^ 2 * nu (a * b * c⁻¹)
        + ∑ a : S3, ∑ b : S3, κ ^ 2 * bil Q (rho b) R ^ 2 * nu (a * b * c⁻¹)
        + ∑ a : S3, ∑ b : S3,
            2 * κ ^ 2 * bil Q (rho b) R * (nu (a * b * c⁻¹) * bil P (rho a) Q) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ ↦ by ring
  have t1 : ∑ a : S3, ∑ b : S3, κ ^ 2 * bil P (rho a) Q ^ 2 * nu (a * b * c⁻¹) = 0 := by
    simp only [← Finset.mul_sum, sum_nu_b, mul_zero, Finset.sum_const_zero]
  have t2 : ∑ a : S3, ∑ b : S3, κ ^ 2 * bil Q (rho b) R ^ 2 * nu (a * b * c⁻¹) = 0 := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, sum_nu_a, mul_zero, Finset.sum_const_zero]
  have h3 : ∀ b : S3, 2 * κ ^ 2 * bil Q (rho b) R * (3 * bil P (rho (c * b⁻¹)) Q)
      = 6 * κ ^ 2 * (bil Q (rho b) R * bil Q (rho b) (fun m ↦ ∑ k, P k * rho c k m)) := by
    intro b
    rw [rho_mul, rho_inv, bil_mul_left, bil_transpose]
    ring
  have t3 : ∑ a : S3, ∑ b : S3, 2 * κ ^ 2 * bil Q (rho b) R * (nu (a * b * c⁻¹) * bil P (rho a) Q)
      = 18 * κ * (κ * bil P (rho c) R) := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, sum_nu_bil', h3, sum_bil_mul]
    simp only [bil, Fin.sum_univ_two]
    linear_combination (18 * κ ^ 2 * (R 0 * (P 0 * rho c 0 0 + P 1 * rho c 1 0)
      + R 1 * (P 0 * rho c 0 1 + P 1 * rho c 1 1))) * hQ
  rw [hsplit, t1, t2, t3]
  ring

end Neuron

/-! ### Assembling Lemma K -/

/-- `Σ_{k ∈ A} (F(a,b,ab) − F(a,b,c)) = Σ_{a,b,c} ν(abc⁻¹) F(a,b,c)`. -/
lemma sum_Afam (F : S3 × S3 → S3 → ℝ) :
    ∑ x ∈ Afam, (F x.1 (x.1.1 * x.1.2) - F x.1 x.2)
      = ∑ a : S3, ∑ b : S3, ∑ c : S3, nu (a * b * c⁻¹) * F (a, b) c := by
  rw [Afam, Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  have hcount : ∑ c : S3, (if (a * b * c⁻¹).IsSwap then (1 : ℝ) else 0) = 3 := by
    rw [Finset.sum_boole, card_isSwap_mul_inv]; norm_num
  calc _ = ∑ c : S3, ((if (a * b * c⁻¹).IsSwap then (1 : ℝ) else 0) * F (a, b) (a * b)
        - (if (a * b * c⁻¹).IsSwap then F (a, b) c else 0)) :=
        Finset.sum_congr rfl fun c _ ↦ by split_ifs <;> ring
    _ = 3 * F (a, b) (a * b) - ∑ c : S3, (if (a * b * c⁻¹).IsSwap then F (a, b) c else 0) := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hcount]
    _ = _ := by
        simp only [nu, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
          mul_inv_eq_one, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

lemma sum_D1_split (ν' : S3 → S3 → S3 → ℝ) (U V W Uh Vh Wh : S3 → ℝ) :
    ∑ a, ∑ b, ∑ c, ν' a b c * (2 * (U a + V b) * (Uh a + Vh b) * W c + (U a + V b) ^ 2 * Wh c)
      = ∑ a, Uh a * (2 * ∑ b, ∑ c, ν' a b c * ((U a + V b) * W c))
        + ∑ b, Vh b * (2 * ∑ a, ∑ c, ν' a b c * ((U a + V b) * W c))
        + ∑ c, Wh c * ∑ a, ∑ b, ν' a b c * (U a + V b) ^ 2 := by
  have : ∀ a b c, ν' a b c * (2 * (U a + V b) * (Uh a + Vh b) * W c + (U a + V b) ^ 2 * Wh c)
      = Uh a * (2 * (ν' a b c * ((U a + V b) * W c)))
        + Vh b * (2 * (ν' a b c * ((U a + V b) * W c)))
        + Wh c * (ν' a b c * (U a + V b) ^ 2) := by
    intros; ring
  simp only [this, Finset.sum_add_distrib]
  congr 1
  congr 1
  · simp only [← Finset.mul_sum]
  · rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
  · calc _ = ∑ a, ∑ c, ∑ b, Wh c * (ν' a b c * (U a + V b) ^ 2) :=
          Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
      _ = ∑ c, ∑ a, ∑ b, Wh c * (ν' a b c * (U a + V b) ^ 2) := Finset.sum_comm
      _ = _ := by simp only [← Finset.mul_sum]

lemma inner_param (θ h : Param S3 10) :
    inner ℝ θ h
      = ∑ i, (∑ a, u θ i a * u h i a + ∑ b, v θ i b * v h i b + ∑ c, w θ i c * w h i c) := by
  simp only [PiLp.inner_apply, Fintype.sum_prod_type, Fin.sum_univ_three, u, v, w]
  simp [mul_comm]

lemma sum_comm4 (F : S3 → S3 → S3 → Fin 10 → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ i, F a b c i = ∑ i, ∑ a, ∑ b, ∑ c, F a b c i :=
  calc _ = ∑ a, ∑ b, ∑ i, ∑ c, F a b c i :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ a, ∑ i, ∑ b, ∑ c, F a b c i := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- **(F4, Lemma K)** With the multipliers `μ_k = 1/(9κ)` on the active set `A`,
`Σ_{k ∈ A} μ_k ∇q_k(Φ(p)) = 2Φ(p)`, tested against an arbitrary direction `h`. -/
theorem kkt_fam (p : EuclideanSpace ℝ (Fin 7)) (h : Param S3 10) :
    (1 / (9 * κ)) * ∑ x ∈ Afam, marginD1 (fam p) h x.1 x.2 = 2 * inner ℝ (fam p) h := by
  have step1 : ∑ x ∈ Afam, marginD1 (fam p) h x.1 x.2
      = ∑ a : S3, ∑ b : S3, ∑ c : S3, nu (a * b * c⁻¹) * logitD1 (fam p) h a b c :=
    sum_Afam (fun ab c ↦ logitD1 (fam p) h ab.1 ab.2 c)
  have step2 : ∑ a : S3, ∑ b : S3, ∑ c : S3, nu (a * b * c⁻¹) * logitD1 (fam p) h a b c
      = ∑ i, ∑ a : S3, ∑ b : S3, ∑ c : S3, nu (a * b * c⁻¹) *
        (2 * (u (fam p) i a + v (fam p) i b) * (u h i a + v h i b) * w (fam p) i c
          + (u (fam p) i a + v (fam p) i b) ^ 2 * w h i c) := by
    rw [← sum_comm4]
    simp only [logitD1, Finset.mul_sum]
  have step3 : ∀ i, ∑ a : S3, ∑ b : S3, ∑ c : S3, nu (a * b * c⁻¹) *
        (2 * (u (fam p) i a + v (fam p) i b) * (u h i a + v h i b) * w (fam p) i c
          + (u (fam p) i a + v (fam p) i b) ^ 2 * w h i c)
      = 18 * κ * (∑ a, u (fam p) i a * u h i a + ∑ b, v (fam p) i b * v h i b
          + ∑ c, w (fam p) i c * w h i c) := by
    intro i
    refine (sum_D1_split (fun a b c ↦ nu (a * b * c⁻¹)) (u (fam p) i) (v (fam p) i) (w (fam p) i)
      (u h i) (v h i) (w h i)).trans ?_
    simp only [u_fam, v_fam, w_fam]
    have k1 := kkt_u (pvec (p 0) (pairIdx i).1) (qvec (p (tIdx (pairIdx i).1)) (pairIdx i).2)
      (rvec (p 1) (pairIdx i).1) (ev_norm _)
    have k2 := kkt_v (pvec (p 0) (pairIdx i).1) (qvec (p (tIdx (pairIdx i).1)) (pairIdx i).2)
      (rvec (p 1) (pairIdx i).1) (ev_norm _)
    have k3 := kkt_w (pvec (p 0) (pairIdx i).1) (qvec (p (tIdx (pairIdx i).1)) (pairIdx i).2)
      (rvec (p 1) (pairIdx i).1) (ev_norm _)
    simp only [k1, k2, k3]
    rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    congr 1
    congr 1
    all_goals exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [step1, step2, Finset.sum_congr rfl fun i _ ↦ step3 i, inner_param, ← Finset.mul_sum]
  field_simp [κ_pos.ne']
  ring

end O56

end MAIS05
