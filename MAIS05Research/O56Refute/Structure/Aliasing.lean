module

public import MAIS05Research.O56Refute.Certificate

/-!
# Prop. `prop:alias` (*Aliasing*), for `S₃`

Paper `paper/o56.tex`, §9 "Beyond S₃" (statement) and Appendix F.4 `sec:structure` (proof).

The paper states the proposition for a general group `G`, a faithful real-type `ρ`, the family of
Theorem `thm:config`(6) and an active set `A_S` (`S` a union of conjugacy classes), and specializes
to `S₃` ("In particular …"). The Lean development of the certificate is specific to `S₃` and to the
extended pair model, and so is this file: here `G = S₃`, `ρ` the standard representation `rho`,
`S` = the transpositions (`Afam`), the model is the extended pair model of `ExtModel.lean`
(the paper's proof notes that the argument applies to it verbatim), and the family is the one of
`Kfam`. For general `G` only the `V_[ρ]`-part is formalized, in `Dihedral.lean` (`gramG_relG`,
`relG_left_embV`).

## Statements (`S₃`)

* `relT_mem_Afam`, `relT_relT_inv`: the relabelling `a ↦ g⁻¹a`, `b ↦ b h`, `c ↦ g⁻¹ c h` permutes the
  active set.
* `relabel_eq_frameGen_twist`: on parameters it equals `L(ρ(g), ρ(h)) ∘ P_{g,h}`, where the sign
  twist `P_{g,h}` (`twist`) acts only on the sign components (`stdMat_sgnTw`, `sum_sgnTw`), is an
  orthogonal involution (`twist_twist`, `inner_twist`) and fixes `x₀` and `T₀` (`twist_x₀E`,
  `twist_Tvec`). So on the `V_[ρ]`-coordinates the relabelling agrees with `L(ρ(g), I)` (and
  `L(I, ρ(h))` on the right).
* `Ktil_rho_mul`, `KtilMat_rho_mul`: `K̃_C(ρ(g) L, ρ(h) R) = P K̃_C(L, R) Pᵀ` for the transported
  operator; `Gtil_rho_mul` for the transported Gram form. (The paper relabels on the left and says
  "similarly on the right"; here both sides at once, for arbitrary `2 × 2` matrices `L, R`.)
* `rho_finRotate`, `twist_of_sgn`: for the `3`-cycle `r`, `ρ(r) = R_{2π/3}` and `P_r = I`.
* `Kfam_add_left/right`, `GamMat_add_left/right`: `𝕂` and `Γ̃` are `2π/3`-periodic in `α` and `β`.
* `cfMat_Kfam_eq_zero`, `cfMat_GamMat_eq_zero`: their exact Fourier coefficients vanish outside
  `(3ℤ)²`; with the Fourier-degree proposition `prop:Fp` (`Kfam_trigPoly`), `Kfam_eq_sum_freq36`, `GamMat_eq_sum_freq36`: the support is in
  `{0, ±3, ±6}²`.

`Γ̃` is formalized as `GamMat = L(α,β)ᵀ J_extᵀ J_ext L(α,β)` without the factor `μ₀`
(`Kfam = H̃ + 2 Γ̃ + augmentation`, `Kfam_eq_gram`, matching Definition `def:Kfam`).
-/

@[expose] public noncomputable section

open Finset Real

set_option linter.unusedSectionVars false

namespace MAIS05

namespace O56

namespace Alias

/-! ## 1. Harmonic analysis on `S₃` -/

/-- The sign of a permutation of `Fin 3`, as an integer. -/
def sgnZ (x : S3) : ℤ := if x.IsSwap then -1 else 1

lemma sgnZ_mul : ∀ a b : S3, sgnZ (a * b) = sgnZ a * sgnZ b := by decide

lemma sgnZ_inv : ∀ a : S3, sgnZ a⁻¹ = sgnZ a := by decide

lemma sum_sgnZ : ∑ x : S3, sgnZ x = 0 := by decide

/-- The coefficient identity behind Fourier inversion on `S₃`:
`1 + sgn z sgn y + 2 χ_std(z y⁻¹) = 6 [y = z]` (with `χ_std = nfix − 1`). -/
lemma inv_coeff : ∀ y z : S3,
    1 + sgnZ z * sgnZ y + 2 * ((nfix (z * y⁻¹) : ℤ) - 1) = if y = z then 6 else 0 := by
  decide

lemma isSwap_conj : ∀ g x : S3, (g⁻¹ * x * g).IsSwap ↔ x.IsSwap := by decide

lemma sgnS3_eq (x : S3) : sgnS3 x = (sgnZ x : ℝ) := by
  unfold sgnS3 sgnZ; split_ifs <;> simp

lemma sgnS3_mul (a b : S3) : sgnS3 (a * b) = sgnS3 a * sgnS3 b := by
  simp only [sgnS3_eq, sgnZ_mul a b]; push_cast; ring

lemma sgnS3_inv (a : S3) : sgnS3 a⁻¹ = sgnS3 a := by simp only [sgnS3_eq, sgnZ_inv]

lemma sgnS3_one : sgnS3 1 = 1 := by simp [sgnS3_eq, sgnZ]; decide

lemma sgnS3_mul_self (a : S3) : sgnS3 a * sgnS3 a = 1 := by unfold sgnS3; split_ifs <;> norm_num

lemma sum_sgnS3 : ∑ x : S3, sgnS3 x = 0 := by
  simp only [sgnS3_eq]; exact_mod_cast sum_sgnZ

lemma sum_sgnS3_mul_self : ∑ x : S3, sgnS3 x * sgnS3 x = 6 := by
  simp only [sgnS3_mul_self, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin]
  norm_num [Nat.factorial]

lemma frob_stdMat_rho (f : S3 → ℝ) (z : S3) :
    frob (stdMat f) (rho z) = (1 / 3) * ∑ y, f y * χstd (z * y⁻¹) := by
  have h := sum_mul_frob f (rho z)
  simp only [frob_rho] at h
  rw [frob_comm]
  linarith

/-- (Toward Prop. `prop:alias`, *Aliasing*.) **Fourier inversion on `S₃`**: every `f : S₃ → ℝ` is the sum of its trivial, sign and std
parts, `f(z) = (1/6) Σ f + (1/6) sgn(z) Σ sgn·f + ⟨A(f), ρ(z)⟩_F`. -/
theorem s3_inversion (f : S3 → ℝ) (z : S3) :
    f z = (1 / 6) * ∑ y, f y + (1 / 6) * sgnS3 z * ∑ y, sgnS3 y * f y
      + frob (stdMat f) (rho z) := by
  rw [frob_stdMat_rho]
  have key : ∀ y, (1 / 6) * f y + (1 / 6) * sgnS3 z * (sgnS3 y * f y)
      + (1 / 3) * (f y * χstd (z * y⁻¹))
      = f y * (((1 + sgnZ z * sgnZ y + 2 * ((nfix (z * y⁻¹) : ℤ) - 1) : ℤ) : ℝ) / 6) := by
    intro y; rw [χstd_eq, sgnS3_eq, sgnS3_eq]; push_cast; ring
  have e : (1 / 6) * ∑ y, f y + (1 / 6) * sgnS3 z * ∑ y, sgnS3 y * f y
      + (1 / 3) * ∑ y, f y * χstd (z * y⁻¹)
      = ∑ y, f y * (((1 + sgnZ z * sgnZ y + 2 * ((nfix (z * y⁻¹) : ℤ) - 1) : ℤ) : ℝ) / 6) := by
    simp only [mul_sum, ← sum_add_distrib, key]
  rw [e]
  simp only [inv_coeff]
  rw [Finset.sum_eq_single z (fun y _ hy ↦ by simp [hy]) (by simp)]
  simp

lemma frob_conj (A M Y N : Matrix (Fin 2) (Fin 2) ℝ) :
    frob A (M.transpose * Y * N) = frob (M * A * N.transpose) Y := by
  simp only [frob, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]; ring

lemma frob_rho_relabel (A : Matrix (Fin 2) (Fin 2) ℝ) (g h x : S3) :
    frob A (rho (g⁻¹ * x * h)) = frob (rho g * A * (rho h).transpose) (rho x) := by
  rw [rho_mul, rho_mul, rho_inv, frob_conj]

/-! ## 2. The sign twist -/

/-- Multiply the sign component of `f : S₃ → ℝ` by `s` (trivial and std parts fixed):
`f ↦ f + ((s − 1)/6) sgn(·) Σ_y sgn(y) f(y)`. -/
def sgnTw (s : ℝ) (f : S3 → ℝ) : S3 → ℝ :=
  fun x ↦ f x + (s - 1) / 6 * sgnS3 x * ∑ y, sgnS3 y * f y

lemma sum_sgn_rho (k l : Fin 2) : ∑ x, sgnS3 x * rho x k l = 0 := by
  have hsplit : ∑ x, sgnS3 x * rho x k l
      = ∑ x, rho x k l - 2 * ∑ x ∈ univ.filter (fun g : S3 ↦ g.IsSwap), rho x k l := by
    rw [Finset.sum_filter, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun x _ ↦ by unfold sgnS3; split_ifs <;> ring
  rw [hsplit, rho_sum, rho_sum_swap]; ring

/-- (Toward Prop. `prop:alias`, *Aliasing*.) The sign twist does not change the std part. -/
theorem stdMat_sgnTw (s : ℝ) (f : S3 → ℝ) : stdMat (sgnTw s f) = stdMat f := by
  ext k l
  simp only [stdMat, Matrix.of_apply, sgnTw, add_mul, sum_add_distrib]
  have : ∑ x, (s - 1) / 6 * sgnS3 x * (∑ y, sgnS3 y * f y) * rho x k l
      = ((s - 1) / 6 * ∑ y, sgnS3 y * f y) * ∑ x, sgnS3 x * rho x k l := by
    rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
  rw [this, sum_sgn_rho]; ring

/-- (Toward Prop. `prop:alias`, *Aliasing*.) The sign twist does not change the trivial part. -/
theorem sum_sgnTw (s : ℝ) (f : S3 → ℝ) : ∑ x, sgnTw s f x = ∑ x, f x := by
  simp only [sgnTw, sum_add_distrib]
  have : ∑ x, (s - 1) / 6 * sgnS3 x * ∑ y, sgnS3 y * f y
      = ((s - 1) / 6 * ∑ y, sgnS3 y * f y) * ∑ x, sgnS3 x := by
    rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
  rw [this, sum_sgnS3]; ring

/-- (Toward Prop. `prop:alias`, *Aliasing*.) The sign twist multiplies the sign part by `s`. -/
theorem sum_sgn_sgnTw (s : ℝ) (f : S3 → ℝ) :
    ∑ x, sgnS3 x * sgnTw s f x = s * ∑ x, sgnS3 x * f x := by
  simp only [sgnTw, mul_add, sum_add_distrib]
  have : ∑ x, sgnS3 x * ((s - 1) / 6 * sgnS3 x * ∑ y, sgnS3 y * f y)
      = (s - 1) / 6 * (∑ y, sgnS3 y * f y) * ∑ x, sgnS3 x * sgnS3 x := by
    rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
  rw [this, sum_sgnS3_mul_self]; ring

lemma sgnTw_sgnTw (s t : ℝ) (f : S3 → ℝ) : sgnTw s (sgnTw t f) = sgnTw (s * t) f := by
  funext x
  rw [sgnTw, sum_sgn_sgnTw]
  simp only [sgnTw]
  ring

lemma sgnTw_one (f : S3 → ℝ) : sgnTw 1 f = f := by
  funext x; simp [sgnTw]

lemma sum_sgnTw_mul (s : ℝ) (f g : S3 → ℝ) :
    ∑ x, sgnTw s f x * g x = ∑ x, f x * g x
      + (s - 1) / 6 * (∑ y, sgnS3 y * f y) * ∑ y, sgnS3 y * g y := by
  simp only [sgnTw, add_mul, sum_add_distrib]
  congr 1
  rw [mul_sum]
  exact sum_congr rfl fun _ _ ↦ by ring

/-- The sign twist is self-adjoint. -/
lemma sum_sgnTw_mul_comm (s : ℝ) (f g : S3 → ℝ) :
    ∑ x, sgnTw s f x * g x = ∑ x, f x * sgnTw s g x := by
  rw [sum_sgnTw_mul]
  simp_rw [mul_comm (f _) (sgnTw s g _)]
  rw [sum_sgnTw_mul]
  simp_rw [mul_comm (g _) (f _)]
  ring

/-- The sign twist commutes with the slot action `A ↦ L A Rᵀ` on the std part. -/
lemma slotLR_sgnTw (L R : Matrix (Fin 2) (Fin 2) ℝ) (s : ℝ) (f : S3 → ℝ) :
    slotLR L R (sgnTw s f) = sgnTw s (slotLR L R f) := by
  funext x
  have h1 : sgnTw s (slotLR L R f) x
      = slotLR L R f x + (s - 1) / 6 * sgnS3 x * ∑ y, sgnS3 y * f y := by
    rw [sgnTw, sum_sgn_slotLR]
  rw [h1]
  simp only [slotLR, stdMat_sgnTw, sgnTw]
  ring

/-- (Toward Prop. `prop:alias`, *Aliasing*.) **Relabelling one slot.** For `g, h ∈ S₃` and `f : S₃ → ℝ`, the relabelled function
`x ↦ f(g⁻¹ x h)` is obtained from `f` by the std action `A ↦ ρ(g) A ρ(h)ᵀ` after multiplying the
sign part by `sgn(g) sgn(h)` (the trivial part is unchanged). -/
theorem relabel_slot (g h : S3) (f : S3 → ℝ) (x : S3) :
    f (g⁻¹ * x * h) = slotLR (rho g) (rho h) (sgnTw (sgnS3 g * sgnS3 h) f) x := by
  rw [slotLR_sgnTw, sgnTw, sum_sgn_slotLR]
  have hx := s3_inversion f x
  rw [s3_inversion f (g⁻¹ * x * h), frob_rho_relabel]
  simp only [slotLR, frob_sub_left, sgnS3_mul, sgnS3_inv]
  linear_combination -hx

/-! ## 3. Relabelling the data -/

/-- The left relabelling element of slot `k`: `g` on the `u`- and `w`-slots (and `ε`), `1` on `v`. -/
def lft (g : S3) (k : Fin 3) : S3 := if k = 1 then 1 else g
/-- The right relabelling element of slot `k`: `h` on the `v`- and `w`-slots (and `ε`), `1` on `u`. -/
def rgt (h : S3) (k : Fin 3) : S3 := if k = 0 then 1 else h

/-- The relabelled argument of slot `k`: `a ↦ g⁻¹ a` (`u`), `b ↦ b h` (`v`), `c ↦ g⁻¹ c h`
(`w`, `ε`). -/
def relS (g h : S3) (k : Fin 3) (x : S3) : S3 := (lft g k)⁻¹ * x * rgt h k

/-- The inverse of `relS g h k`. -/
def relS' (g h : S3) (k : Fin 3) (x : S3) : S3 := lft g k * x * (rgt h k)⁻¹

@[simp] lemma relS_zero (g h x : S3) : relS g h 0 x = g⁻¹ * x := by simp [relS, lft, rgt]
@[simp] lemma relS_one (g h x : S3) : relS g h 1 x = x * h := by simp [relS, lft, rgt]
@[simp] lemma relS_two (g h x : S3) : relS g h 2 x = g⁻¹ * x * h := by simp [relS, lft, rgt]

/-- The relabelling of coordinates. -/
def relIdxF (g h : S3) : ExtIdx → ExtIdx
  | Sum.inl (i, k, x) => Sum.inl (i, k, relS g h k x)
  | Sum.inr (j, x) => Sum.inr (j, relS g h 2 x)

/-- The inverse relabelling of coordinates. -/
def relIdxF' (g h : S3) : ExtIdx → ExtIdx
  | Sum.inl (i, k, x) => Sum.inl (i, k, relS' g h k x)
  | Sum.inr (j, x) => Sum.inr (j, relS' g h 2 x)

/-- The relabelling of coordinates as a permutation of the index set. -/
def relIdx (g h : S3) : ExtIdx ≃ ExtIdx where
  toFun := relIdxF g h
  invFun := relIdxF' g h
  left_inv := by
    rintro (⟨i, k, x⟩ | ⟨j, x⟩) <;> simp [relIdxF, relIdxF', relS, relS', mul_assoc]
  right_inv := by
    rintro (⟨i, k, x⟩ | ⟨j, x⟩) <;> simp [relIdxF, relIdxF', relS, relS', mul_assoc]

/-- **The relabelling of the data** `a ↦ g⁻¹ a`, `b ↦ b h`, `c ↦ g⁻¹ c h` acting on the extended
parameter space: `(Λ_{g,h} θ)(i, k, x) = θ(i, k, relS g h k x)` (and the same on `ε_j`, like `w`).
It is a permutation of coordinates, hence a linear isometry. -/
def relabel (g h : S3) : ExtE ≃ₗᵢ[ℝ] ExtE :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (relIdx g h).symm

lemma relabel_apply (g h : S3) (θ : ExtE) (x : ExtIdx) :
    relabel g h θ x = θ (relIdxF g h x) := by
  simp [relabel, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply, relIdx]

variable (g h : S3)

@[simp] lemma uE_relabel (θ : ExtE) j s a : uE (relabel g h θ) j s a = uE θ j s (g⁻¹ * a) := by
  simp [uE, relabel_apply, relIdxF]
@[simp] lemma vE_relabel (θ : ExtE) j s b : vE (relabel g h θ) j s b = vE θ j s (b * h) := by
  simp [vE, relabel_apply, relIdxF]
@[simp] lemma wE_relabel (θ : ExtE) j s c : wE (relabel g h θ) j s c = wE θ j s (g⁻¹ * c * h) := by
  simp [wE, relabel_apply, relIdxF]
@[simp] lemma eE_relabel (θ : ExtE) j c : eE (relabel g h θ) j c = eE θ j (g⁻¹ * c * h) := by
  simp [eE, relabel_apply, relIdxF]

lemma pairTri_relabel (θ θ' θ'' : ExtE) (j : Fin 5) (a b c : S3) :
    pairTri (relabel g h θ) (relabel g h θ') (relabel g h θ'') j a b c
      = pairTri θ θ' θ'' j (g⁻¹ * a) (b * h) (g⁻¹ * c * h) := by
  simp only [pairTri, zE, uE_relabel, vE_relabel, wE_relabel, eE_relabel]

lemma D1ext_relabel (θ θ' : ExtE) (a b c : S3) :
    D1ext (relabel g h θ) (relabel g h θ') a b c = D1ext θ θ' (g⁻¹ * a) (b * h) (g⁻¹ * c * h) := by
  simp only [D1ext, pairTri_relabel]

lemma D2bil_relabel (θ θ' θ'' : ExtE) (a b c : S3) :
    D2bil (relabel g h θ) (relabel g h θ') (relabel g h θ'') a b c
      = D2bil θ θ' θ'' (g⁻¹ * a) (b * h) (g⁻¹ * c * h) := by
  simp only [D2bil, pairTri_relabel]

/-- The induced map on constraints `((a, b), c) ↦ ((g⁻¹ a, b h), g⁻¹ c h)`. -/
def relT (x : (S3 × S3) × S3) : (S3 × S3) × S3 := ((g⁻¹ * x.1.1, x.1.2 * h), g⁻¹ * x.2 * h)

lemma relT_relT_inv (x : (S3 × S3) × S3) : relT g⁻¹ h⁻¹ (relT g h x) = x := by
  simp [relT, mul_assoc]

lemma relT_inv_relT (x : (S3 × S3) × S3) : relT g h (relT g⁻¹ h⁻¹ x) = x := by
  simp [relT, mul_assoc]

/-- The relabelling conjugates `a b c⁻¹` by `g`. -/
lemma relT_word (x : (S3 × S3) × S3) :
    (relT g h x).1.1 * (relT g h x).1.2 * (relT g h x).2⁻¹ = g⁻¹ * (x.1.1 * x.1.2 * x.2⁻¹) * g := by
  simp only [relT, mul_inv_rev, inv_inv]
  group

/-- (Toward Prop. `prop:alias`, *Aliasing*.) **The relabelling permutes the active set** `A = {abc⁻¹ a transposition}`. -/
theorem relT_mem_Afam (x : (S3 × S3) × S3) : relT g h x ∈ Afam ↔ x ∈ Afam := by
  simp only [Afam, mem_filter, mem_univ, true_and]
  rw [relT_word, isSwap_conj]

lemma sum_Afam_relT (F : (S3 × S3) × S3 → ℝ) :
    ∑ x ∈ Afam, F (relT g h x) = ∑ x ∈ Afam, F x :=
  Finset.sum_nbij' (relT g h) (relT g⁻¹ h⁻¹) (fun x hx ↦ (relT_mem_Afam g h x).2 hx)
    (fun x hx ↦ (relT_mem_Afam g⁻¹ h⁻¹ x).2 hx) (fun x _ ↦ relT_relT_inv g h x)
    (fun x _ ↦ relT_inv_relT g h x) (fun _ _ ↦ rfl)

lemma marginD1Ext_relabel (θ θ' : ExtE) (x : (S3 × S3) × S3) :
    marginD1Ext (relabel g h θ) (relabel g h θ') x.1 x.2
      = marginD1Ext θ θ' (relT g h x).1 (relT g h x).2 := by
  simp only [marginD1Ext, D1ext_relabel, relT]
  rw [show g⁻¹ * (x.1.1 * x.1.2) * h = g⁻¹ * x.1.1 * (x.1.2 * h) by group]

lemma marginD2Bil_relabel (θ θ' θ'' : ExtE) (x : (S3 × S3) × S3) :
    marginD2Bil (relabel g h θ) (relabel g h θ') (relabel g h θ'') x.1 x.2
      = marginD2Bil θ θ' θ'' (relT g h x).1 (relT g h x).2 := by
  simp only [marginD2Bil, D2bil_relabel, relT]
  rw [show g⁻¹ * (x.1.1 * x.1.2) * h = g⁻¹ * x.1.1 * (x.1.2 * h) by group]

lemma cD1Ext_relabel (θ θ' : ExtE) (x : (S3 × S3) × S3) :
    cD1Ext Afam (relabel g h θ) (relabel g h θ') x = cD1Ext Afam θ θ' (relT g h x) := by
  simp only [cD1Ext, marginD1Ext_relabel]
  rw [sum_Afam_relT g h (fun y ↦ marginD1Ext θ θ' y.1 y.2)]

/-- (Toward Prop. `prop:alias`, *Aliasing*.) **Invariance of the extended second variation under relabelling** (the active set is
permuted, the centring is a symmetric function of the active rows). -/
theorem QbilExt_relabel (μ C : ℝ) (θ θ' θ'' : ExtE) :
    QbilExt μ C Afam (relabel g h θ) (relabel g h θ') (relabel g h θ'')
      = QbilExt μ C Afam θ θ' θ'' := by
  simp only [QbilExt, LinearIsometryEquiv.inner_map_map, marginD2Bil_relabel, cD1Ext_relabel]
  rw [sum_Afam_relT g h (fun y ↦ marginD2Bil θ θ' θ'' y.1 y.2),
    sum_Afam_relT g h (fun y ↦ cD1Ext Afam θ θ' y * cD1Ext Afam θ θ'' y)]

/-- The (unnormalized) Gram form of the centred active Jacobian of the extended margins,
`J_extᵀ J_ext`: `(h, k) ↦ Σ_{x ∈ A} (D₁q_x h − mean)(D₁q_x k − mean)` at `θ`. -/
def gramExt (θ θ' θ'' : ExtE) : ℝ := ∑ x ∈ Afam, cD1Ext Afam θ θ' x * cD1Ext Afam θ θ'' x

/-- (Toward Prop. `prop:alias`, *Aliasing*.) The transported Gram form is invariant under relabelling. -/
theorem gramExt_relabel (θ θ' θ'' : ExtE) :
    gramExt (relabel g h θ) (relabel g h θ') (relabel g h θ'') = gramExt θ θ' θ'' := by
  simp only [gramExt, cD1Ext_relabel]
  rw [sum_Afam_relT g h (fun y ↦ cD1Ext Afam θ θ' y * cD1Ext Afam θ θ'' y)]

variable {g h}

/-! ## 4. The frame action for arbitrary `2 × 2` matrices, and the sign twist on `E` -/

/-- The left matrix acting on slot `k`: `L` on `u`, `w` (and `ε`), `1` on `v`. -/
def lftM (L : Matrix (Fin 2) (Fin 2) ℝ) (k : Fin 3) : Matrix (Fin 2) (Fin 2) ℝ :=
  if k = 1 then 1 else L
/-- The right matrix acting on slot `k`: `R` on `v`, `w` (and `ε`), `1` on `u`. -/
def rgtM (R : Matrix (Fin 2) (Fin 2) ℝ) (k : Fin 3) : Matrix (Fin 2) (Fin 2) ℝ :=
  if k = 0 then 1 else R

/-- The frame action `L(L, R)` on coordinate functions, for arbitrary matrices: on the std part of
each slot `X ↦ L X` (`u`), `Y ↦ Y Rᵀ` (`v`), `Z ↦ L Z Rᵀ` (`w` and every `ε_j`); trivial and
sign parts fixed. -/
def frameGenF (L R : Matrix (Fin 2) (Fin 2) ℝ) (f : ExtIdx → ℝ) : ExtIdx → ℝ
  | Sum.inl (i, k, x) => slotLR (lftM L k) (rgtM R k) (fun y ↦ f (Sum.inl (i, k, y))) x
  | Sum.inr (j, x) => slotLR (lftM L 2) (rgtM R 2) (fun y ↦ f (Sum.inr (j, y))) x

lemma frameGenF_add (L R : Matrix (Fin 2) (Fin 2) ℝ) (f f' : ExtIdx → ℝ) :
    frameGenF L R (f + f') = frameGenF L R f + frameGenF L R f' := by
  funext x
  rcases x with ⟨i, k, g⟩ | ⟨j, g⟩ <;> simp only [frameGenF, Pi.add_apply] <;>
    exact slotLR_add _ _ _ _ _

lemma frameGenF_smul (L R : Matrix (Fin 2) (Fin 2) ℝ) (r : ℝ) (f : ExtIdx → ℝ) :
    frameGenF L R (r • f) = r • frameGenF L R f := by
  funext x
  rcases x with ⟨i, k, g⟩ | ⟨j, g⟩ <;> simp only [frameGenF, Pi.smul_apply, smul_eq_mul] <;>
    exact slotLR_smul _ _ _ _ _

/-- **The frame action `L(L, R)`** on the extended space, for arbitrary `2 × 2` matrices (the
paper's `L(R₁, R₂)`, `R₁, R₂ ∈ O(2)`); for rotations it is `frameMap` (`frameMap_eq_frameGen`). -/
def frameGen (L R : Matrix (Fin 2) (Fin 2) ℝ) : ExtE →ₗ[ℝ] ExtE where
  toFun θ := WithLp.toLp 2 (frameGenF L R θ.ofLp)
  map_add' θ θ' := by simp [frameGenF_add]
  map_smul' r θ := by simp [frameGenF_smul]

lemma frameGen_apply (L R : Matrix (Fin 2) (Fin 2) ℝ) (θ : ExtE) (x : ExtIdx) :
    frameGen L R θ x = frameGenF L R θ.ofLp x := rfl

/-- (Toward Prop. `prop:alias`, *Aliasing*.) For rotations, `L(R_α, R_β)` is the frame map `L(α, β)` of the certified family. -/
theorem frameMap_eq_frameGen (α β : ℝ) (θ : ExtE) :
    frameMap α β θ = frameGen (rotM α) (rotM β) θ := by
  ext x
  rw [frameMap_apply, frameGen_apply]
  rcases x with ⟨i, k, x⟩ | ⟨j, x⟩
  · fin_cases k <;> simp [frameF, frameSlot, frameGenF, frameA, frameB, lftM, rgtM, rotM_zero]
  · simp [frameF, frameSlot, frameGenF, frameA, frameB, lftM, rgtM]

lemma lftM_mul (L L' : Matrix (Fin 2) (Fin 2) ℝ) (k : Fin 3) :
    lftM (L * L') k = lftM L k * lftM L' k := by
  unfold lftM; split_ifs <;> simp

lemma rgtM_mul (R R' : Matrix (Fin 2) (Fin 2) ℝ) (k : Fin 3) :
    rgtM (R * R') k = rgtM R k * rgtM R' k := by
  unfold rgtM; split_ifs <;> simp

/-- (Toward Prop. `prop:alias`, *Aliasing*.) `L(L, R) L(L', R') = L(L L', R R')`. -/
theorem frameGen_frameGen (L R L' R' : Matrix (Fin 2) (Fin 2) ℝ) (θ : ExtE) :
    frameGen L R (frameGen L' R' θ) = frameGen (L * L') (R * R') θ := by
  ext x
  simp only [frameGen_apply]
  rcases x with ⟨i, k, x⟩ | ⟨j, x⟩ <;>
    simp only [frameGenF, frameGen_apply, slotLR_slotLR, lftM_mul, rgtM_mul]

/-- The sign factor of slot `k` under the relabelling by `(g, h)`. -/
def twS (g h : S3) (k : Fin 3) : ℝ := sgnS3 (lft g k) * sgnS3 (rgt h k)

lemma twS_mul_self (g h : S3) (k : Fin 3) : twS g h k * twS g h k = 1 := by
  unfold twS
  linear_combination (sgnS3 (rgt h k) * sgnS3 (rgt h k)) * sgnS3_mul_self (lft g k)
    + sgnS3_mul_self (rgt h k)

lemma twS_of_sgn (hg : sgnS3 g = 1) (hh : sgnS3 h = 1) (k : Fin 3) : twS g h k = 1 := by
  unfold twS lft rgt; split_ifs <;> simp [hg, hh, sgnS3_one]

/-- The sign twist `P_{g,h}` on coordinate functions: on each slot the sign part is multiplied by
`twS g h k ∈ {±1}`. -/
def twistF (g h : S3) (f : ExtIdx → ℝ) : ExtIdx → ℝ
  | Sum.inl (i, k, x) => sgnTw (twS g h k) (fun y ↦ f (Sum.inl (i, k, y))) x
  | Sum.inr (j, x) => sgnTw (twS g h 2) (fun y ↦ f (Sum.inr (j, y))) x

lemma twistF_add (g h : S3) (f f' : ExtIdx → ℝ) :
    twistF g h (f + f') = twistF g h f + twistF g h f' := by
  funext x
  rcases x with ⟨i, k, y⟩ | ⟨j, y⟩ <;> simp only [twistF, sgnTw, Pi.add_apply, mul_add,
    sum_add_distrib] <;> ring

lemma twistF_smul (g h : S3) (r : ℝ) (f : ExtIdx → ℝ) :
    twistF g h (r • f) = r • twistF g h f := by
  funext x
  rcases x with ⟨i, k, y⟩ | ⟨j, y⟩ <;> simp only [twistF, sgnTw, Pi.smul_apply, smul_eq_mul] <;>
    simp only [mul_left_comm _ r, ← mul_sum] <;> ring

/-- **The orthogonal map `P_{g,h}`**: it multiplies the sign component of every slot by
`± 1`, fixing the trivial and std (`V_[ρ]`) components. -/
def twist (g h : S3) : ExtE →ₗ[ℝ] ExtE where
  toFun θ := WithLp.toLp 2 (twistF g h θ.ofLp)
  map_add' θ θ' := by simp [twistF_add]
  map_smul' r θ := by simp [twistF_smul]

lemma twist_apply (g h : S3) (θ : ExtE) (x : ExtIdx) : twist g h θ x = twistF g h θ.ofLp x := rfl

lemma rho_lft (g : S3) (k : Fin 3) : rho (lft g k) = lftM (rho g) k := by
  unfold lft lftM; split_ifs <;> simp [rho_one]

lemma rho_rgt (h : S3) (k : Fin 3) : rho (rgt h k) = rgtM (rho h) k := by
  unfold rgt rgtM; split_ifs <;> simp [rho_one]

/-- **Prop. `prop:alias`, first part (for `S₃`)**: the relabelling of the data by `(g, h)` acts on
parameters as the frame action `L(ρ(g), ρ(h))` composed with the sign twist `P_{g,h}`; in
particular it agrees with `L(ρ(g), ρ(h))` on the `V_[ρ]`-coordinates. -/
theorem relabel_eq_frameGen_twist (g h : S3) (θ : ExtE) :
    relabel g h θ = frameGen (rho g) (rho h) (twist g h θ) := by
  ext x
  rw [relabel_apply, frameGen_apply]
  rcases x with ⟨i, k, x⟩ | ⟨j, x⟩
  · simp only [relIdxF, frameGenF, relS, twist_apply, twistF, twS]
    rw [relabel_slot (lft g k) (rgt h k) (fun y ↦ θ (Sum.inl (i, k, y))) x, rho_lft, rho_rgt]
  · simp only [relIdxF, frameGenF, relS, twist_apply, twistF, twS]
    rw [relabel_slot (lft g 2) (rgt h 2) (fun y ↦ θ (Sum.inr (j, y))) x, rho_lft, rho_rgt]

/-- (Toward Prop. `prop:alias`, *Aliasing*.) The twist is trivial for relabellings by even permutations (for `S₃`: by `3`-cycles). -/
theorem twist_of_sgn (hg : sgnS3 g = 1) (hh : sgnS3 h = 1) (θ : ExtE) : twist g h θ = θ := by
  ext x
  rw [twist_apply]
  rcases x with ⟨i, k, y⟩ | ⟨j, y⟩ <;> simp only [twistF, twS_of_sgn hg hh, sgnTw_one]

/-- (Toward Prop. `prop:alias`, *Aliasing*.) `P_{g,h}` is an involution. -/
theorem twist_twist (g h : S3) (θ : ExtE) : twist g h (twist g h θ) = θ := by
  ext x
  rw [twist_apply]
  rcases x with ⟨i, k, y⟩ | ⟨j, y⟩ <;>
    simp only [twistF, twist_apply, twistF, sgnTw_sgnTw, twS_mul_self, sgnTw_one]

/-- (Toward Prop. `prop:alias`, *Aliasing*.) `P_{g,h}` is self-adjoint (hence, being an involution, orthogonal). -/
theorem inner_twist (g h : S3) (θ θ' : ExtE) :
    inner ℝ (twist g h θ) θ' = inner ℝ θ (twist g h θ') := by
  rw [inner_eq_sum, inner_eq_sum]
  simp only [twist_apply]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type]
  congr 1
  · refine sum_congr rfl fun i _ ↦ sum_congr rfl fun k _ ↦ ?_
    exact sum_sgnTw_mul_comm _ _ _
  · refine sum_congr rfl fun j _ ↦ ?_
    exact sum_sgnTw_mul_comm _ _ _

/-- (Toward Prop. `prop:alias`, *Aliasing*.) `P_{g,h}` commutes with every frame action `L(L, R)`. -/
theorem frameGen_twist (L R : Matrix (Fin 2) (Fin 2) ℝ) (θ : ExtE) :
    frameGen L R (twist g h θ) = twist g h (frameGen L R θ) := by
  ext x
  rw [frameGen_apply, twist_apply]
  rcases x with ⟨i, k, y⟩ | ⟨j, y⟩ <;> simp only [frameGenF, twistF] <;>
    exact congrFun (slotLR_sgnTw _ _ _ _) y

/-! ## 5. `P_{g,h}` fixes `span(x₀, T₀)` -/

lemma sgnTw_of_sum_sgn {s : ℝ} {f : S3 → ℝ} (hf : ∑ y, sgnS3 y * f y = 0) : sgnTw s f = f := by
  funext x; simp [sgnTw, hf]

lemma sum_sgn_bil (c : ℝ) (P Q : Fin 2 → ℝ) : ∑ y, sgnS3 y * (c * bil P (rho y) Q) = 0 := by
  have e : ∀ y, c * bil P (rho y) Q = frob (c • Matrix.vecMulVec P Q) (rho y) := fun y ↦ by
    simp only [frob, bil, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
  simp only [e]
  exact sum_sgn_frob_rho _

lemma sum_sgn_bil2 (c a b : ℝ) (P Q P' Q' : Fin 2 → ℝ) :
    ∑ y, sgnS3 y * (c * (a * bil P (rho y) Q + b * bil P' (rho y) Q')) = 0 := by
  have e : ∀ y, sgnS3 y * (c * (a * bil P (rho y) Q + b * bil P' (rho y) Q'))
      = sgnS3 y * ((c * a) * bil P (rho y) Q) + sgnS3 y * ((c * b) * bil P' (rho y) Q') :=
    fun y ↦ by ring
  simp only [e, sum_add_distrib, sum_sgn_bil, add_zero]

/-- (Toward Prop. `prop:alias`, *Aliasing*.) `P_{g,h}` fixes the base point `x₀` (its slot functions are pure std). -/
theorem twist_x₀E (g h : S3) : twist g h x₀E = x₀E := by
  ext x
  rw [twist_apply]
  rcases x with ⟨i, k, y⟩ | ⟨j, y⟩
  · simp only [twistF]
    rw [sgnTw_of_sum_sgn]
    show ∑ y, sgnS3 y * famUVW 0 (pairIdx i) y k = 0
    fin_cases k
    · exact sum_sgn_bil _ _ _
    · exact sum_sgn_bil _ _ _
    · exact sum_sgn_bil _ _ _
  · simp only [twistF]
    rw [sgnTw_of_sum_sgn]
    simp [x₀E]

/-- `P_{g,h}` fixes every embedded parameter whose slot functions have no sign part. -/
lemma twist_extEmb (g h : S3) (θ : Param S3 10) (hθ : ∀ i k, ∑ y, sgnS3 y * θ (i, k, y) = 0) :
    twist g h (extEmb θ) = extEmb θ := by
  ext x
  rw [twist_apply]
  rcases x with ⟨i, k, y⟩ | ⟨j, y⟩
  · simp only [twistF]
    rw [sgnTw_of_sum_sgn]
    exact hθ i k
  · simp only [twistF]
    rw [sgnTw_of_sum_sgn]
    simp

lemma sum_sgn_famDir (m : Fin 7) (i : Fin 10) (k : Fin 3) :
    ∑ y, sgnS3 y * famDir 0 (EuclideanSpace.single m 1) (i, k, y) = 0 := by
  fin_cases k <;>
  · simp only [famDir, PiLp.toLp_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact sum_sgn_bil2 _ _ _ _ _ _ _

/-- (Toward Prop. `prop:alias`, *Aliasing*.) `P_{g,h}` fixes the seven tangent vectors `T₀`. -/
theorem twist_Tvec (g h : S3) (m : Fin 7) : twist g h (Tvec m) = Tvec m :=
  twist_extEmb g h _ (sum_sgn_famDir m)

/-! ## 6. The transported operator -/

/-- (Toward Prop. `prop:alias`, *Aliasing*.) The relabelling in the frame: `L(ρ(g) L, ρ(h) R) y = Λ_{g,h} L(L, R) P_{g,h} y`. -/
theorem frameGen_rho_mul (g h : S3) (L R : Matrix (Fin 2) (Fin 2) ℝ) (y : ExtE) :
    frameGen (rho g * L) (rho h * R) y = relabel g h (frameGen L R (twist g h y)) := by
  rw [← frameGen_frameGen, relabel_eq_frameGen_twist, ← frameGen_twist L R (twist g h y),
    twist_twist]

/-- **The transported operator** `K̃_C(L, R) = L(L,R)ᵀ K_C(L(L,R) x₀) L(L,R)` of the extended model,
as a bilinear form: `(v, w) ↦ QbilExt(L x₀; L v, L w)`. With `μ = μ₀`, `C = μ₀` and rotations
`L = R_α`, `R = R_β` it is the matrix `Qmat μ₀ α β`, so `Kfam = K̃ + augmentation`. -/
def Ktil (μ C : ℝ) (L R : Matrix (Fin 2) (Fin 2) ℝ) (v w : ExtE) : ℝ :=
  QbilExt μ C Afam (frameGen L R x₀E) (frameGen L R v) (frameGen L R w)

/-- **The transported Gram form** `Γ̃(L, R) = L(L,R)ᵀ J_extᵀ J_ext L(L,R)` (`J_ext` the centred
active Jacobian of the extended margins at `L(L,R) x₀`). -/
def Gtil (L R : Matrix (Fin 2) (Fin 2) ℝ) (v w : ExtE) : ℝ :=
  gramExt (frameGen L R x₀E) (frameGen L R v) (frameGen L R w)

/-- **Prop. `prop:alias` (Aliasing), `S₃` instance, transported operator.** For every
`g, h ∈ S₃` and all matrices `L, R`,
`K̃_C(ρ(g) L, ρ(h) R)(v, w) = K̃_C(L, R)(P v, P w)` with `P = P_{g,h}` the sign twist: an orthogonal
involution (`twist_twist`, `inner_twist`) acting only on the sign components, i.e. outside
`V_[ρ]` (`stdMat_sgnTw`, `sum_sgnTw`), and fixing `x₀` and `T₀` (`twist_x₀E`, `twist_Tvec`). -/
theorem Ktil_rho_mul (μ C : ℝ) (g h : S3) (L R : Matrix (Fin 2) (Fin 2) ℝ) (v w : ExtE) :
    Ktil μ C (rho g * L) (rho h * R) v w = Ktil μ C L R (twist g h v) (twist g h w) := by
  simp only [Ktil, frameGen_rho_mul, twist_x₀E, QbilExt_relabel]

/-- **Prop. `prop:alias` (Aliasing), `S₃` instance, transported Gram matrix.** -/
theorem Gtil_rho_mul (g h : S3) (L R : Matrix (Fin 2) (Fin 2) ℝ) (v w : ExtE) :
    Gtil (rho g * L) (rho h * R) v w = Gtil L R (twist g h v) (twist g h w) := by
  simp only [Gtil, frameGen_rho_mul, twist_x₀E, gramExt_relabel]

/-! ### Matrix form -/

/-- The matrix of `Ktil` in the coordinate basis. -/
def KtilMat (μ C : ℝ) (L R : Matrix (Fin 2) (Fin 2) ℝ) : Matrix ExtIdx ExtIdx ℝ :=
  Matrix.of fun i j ↦ Ktil μ C L R (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

/-- The matrix `P_g` of the sign twist. -/
def twistMat (g h : S3) : Matrix ExtIdx ExtIdx ℝ :=
  Matrix.of fun a i ↦ twist g h (EuclideanSpace.single i 1) a

lemma twistMat_symm (g h : S3) : (twistMat g h).transpose = twistMat g h := by
  ext a i
  simp only [twistMat, Matrix.transpose_apply, Matrix.of_apply]
  have := inner_twist g h (EuclideanSpace.single a 1) (EuclideanSpace.single i 1)
  simp only [EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_left] at this
  simpa using this

lemma eq_sum_single (y : ExtE) : y = ∑ a, y a • EuclideanSpace.single a (1 : ℝ) := by
  conv_lhs => rw [← (EuclideanSpace.basisFun ExtIdx ℝ).sum_repr y]
  simp

lemma Ktil_expand (μ C : ℝ) (L R : Matrix (Fin 2) (Fin 2) ℝ) (v w : ExtE) :
    Ktil μ C L R v w = ∑ a, ∑ b, v a * w b * KtilMat μ C L R a b := by
  have hB : Ktil μ C L R v w = QbilExtL μ C Afam (frameGen L R x₀E)
      (frameGen L R (∑ a, v a • EuclideanSpace.single a (1 : ℝ)))
      (frameGen L R (∑ b, w b • EuclideanSpace.single b (1 : ℝ))) := by
    rw [← eq_sum_single, ← eq_sum_single]; rfl
  rw [hB]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [KtilMat, Matrix.of_apply, Ktil]
  rw [QbilExtL, LinearMap.mk₂_apply]
  ring

/-- **Prop. `prop:alias`, matrix form**: `K̃_C(ρ(g) L, ρ(h) R) = P_g K̃_C(L, R) P_gᵀ`. -/
theorem KtilMat_rho_mul (μ C : ℝ) (g h : S3) (L R : Matrix (Fin 2) (Fin 2) ℝ) :
    KtilMat μ C (rho g * L) (rho h * R)
      = twistMat g h * KtilMat μ C L R * (twistMat g h).transpose := by
  ext i j
  rw [twistMat_symm]
  simp only [KtilMat, Matrix.of_apply, Ktil_rho_mul, Matrix.mul_apply]
  rw [Ktil_expand]
  simp only [twistMat, Matrix.of_apply, KtilMat, sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  have := twistMat_symm g h
  have hs : ∀ a i, twist g h (EuclideanSpace.single i 1) a = twist g h (EuclideanSpace.single a 1) i :=
    fun a i ↦ by
      have := congrFun (congrFun this i) a
      simpa [twistMat] using this
  rw [hs a i]
  ring

/-! ## 7. `S₃`: the `3`-cycles rotate the frame by `2π/3` -/

lemma finRotate_three_vals :
    (finRotate 3) 0 = 1 ∧ (finRotate 3) 1 = 2 ∧ (finRotate 3) 2 = 0 := by decide

lemma sgnS3_finRotate : sgnS3 (finRotate 3) = 1 := by
  rw [sgnS3_eq]
  have : sgnZ (finRotate 3) = 1 := by decide
  rw [this]; norm_num

lemma cos_two_pi_div_three : cos (2 * π / 3) = -1 / 2 := by
  rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]; norm_num

lemma sin_two_pi_div_three : sin (2 * π / 3) = √3 / 2 := by
  rw [show 2 * π / 3 = π - π / 3 by ring, sin_pi_sub, sin_pi_div_three]

/-- (Toward Prop. `prop:alias`, *Aliasing*.) The `3`-cycle `r = (0 1 2)` acts on the std representation as the rotation by `2π/3`. -/
theorem rho_finRotate : rho (finRotate 3) = rotM (2 * π / 3) := by
  have h6 : √6 = √2 * √3 := by rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have s2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have s3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have p2 : 0 < √2 := by positivity
  have p3 : 0 < √3 := by positivity
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rho_apply, Fin.sum_univ_three, ebas, rotM, cos_two_pi_div_three,
      sin_two_pi_div_three, h6] <;> field_simp <;> nlinarith [s2, s3]

/-- (Toward Prop. `prop:alias`, *Aliasing*.) **Aliasing, left**: relabelling by `r = (0 1 2)` on the left is the frame rotation by `2π/3`. -/
theorem relabel_finRotate_left (θ : ExtE) : relabel (finRotate 3) 1 θ = frameMap (2 * π / 3) 0 θ := by
  rw [relabel_eq_frameGen_twist, twist_of_sgn sgnS3_finRotate sgnS3_one, rho_finRotate, rho_one,
    frameMap_eq_frameGen, rotM_zero]

/-- (Toward Prop. `prop:alias`, *Aliasing*.) **Aliasing, right**: relabelling by `r = (0 1 2)` on the right is the frame rotation by
`2π/3` in `β`. -/
theorem relabel_finRotate_right (θ : ExtE) :
    relabel 1 (finRotate 3) θ = frameMap 0 (2 * π / 3) θ := by
  rw [relabel_eq_frameGen_twist, twist_of_sgn sgnS3_one sgnS3_finRotate, rho_finRotate, rho_one,
    frameMap_eq_frameGen, rotM_zero]

lemma frameMap_add_left (α β : ℝ) (v : ExtE) :
    frameMap (α + 2 * π / 3) β v = relabel (finRotate 3) 1 (frameMap α β v) := by
  rw [relabel_finRotate_left, frameMap_frameMap, add_comm α, zero_add]

lemma frameMap_add_right (α β : ℝ) (v : ExtE) :
    frameMap α (β + 2 * π / 3) v = relabel 1 (finRotate 3) (frameMap α β v) := by
  rw [relabel_finRotate_right, frameMap_frameMap, add_comm β, zero_add]

/-- (Toward Prop. `prop:alias`, *Aliasing*.) The transported second-variation matrix `Q(α, β)` is `2π/3`-periodic in `α`. -/
theorem Qmat_add_left (C α β : ℝ) : Qmat C (α + 2 * π / 3) β = Qmat C α β := by
  ext i j
  simp only [Qmat, Matrix.of_apply, frameMap_add_left, QbilExt_relabel]

/-- (Toward Prop. `prop:alias`, *Aliasing*.) The transported second-variation matrix `Q(α, β)` is `2π/3`-periodic in `β`. -/
theorem Qmat_add_right (C α β : ℝ) : Qmat C α (β + 2 * π / 3) = Qmat C α β := by
  ext i j
  simp only [Qmat, Matrix.of_apply, frameMap_add_right, QbilExt_relabel]

/-- **Prop. `prop:alias` (Aliasing), `S₃`: periodicity of the certified family.**
`𝕂(α + 2π/3, β) = 𝕂(α, β)`. -/
theorem Kfam_add_left (α β : ℝ) : Kfam (α + 2 * π / 3) β = Kfam α β := by
  simp only [Kfam, Qmat_add_left]

/-- **Prop. `prop:alias` (Aliasing), `S₃`: periodicity of the certified family.**
`𝕂(α, β + 2π/3) = 𝕂(α, β)`. -/
theorem Kfam_add_right (α β : ℝ) : Kfam α (β + 2 * π / 3) = Kfam α β := by
  simp only [Kfam, Qmat_add_right]

/-- **The transported Gram matrix** `Γ̃(α, β) = L(α,β)ᵀ J_extᵀ J_ext L(α,β)` in the coordinate
basis (`J_ext` the centred active Jacobian of the extended margins at `L(α,β) x₀`). The certified
family is `Kfam = H̃(α,β) + 2 Γ̃(α,β) + augmentation` (`Kfam_eq_gram`). -/
def GamMat (α β : ℝ) : Matrix ExtIdx ExtIdx ℝ :=
  Matrix.of fun i j ↦ gramExt (frameMap α β x₀E) (frameMap α β (EuclideanSpace.single i 1))
    (frameMap α β (EuclideanSpace.single j 1))

/-- (Toward Prop. `prop:alias`, *Aliasing*.) `Kfam = (2 I − Hessian part)(α, β) + 2 Γ̃(α, β) + augmentation` (penalty `2μ₀/C = 2`). -/
theorem Kfam_eq_gram (α β : ℝ) (i j : ExtIdx) :
    Kfam α β i j = 2 * (if i = j then 1 else 0)
      - 2 * μ₀ * ∑ x ∈ Afam, marginD2Bil (frameMap α β x₀E)
          (frameMap α β (EuclideanSpace.single i 1)) (frameMap α β (EuclideanSpace.single j 1))
          x.1 x.2
      + 2 * GamMat α β i j + augE i j := by
  have hμ : 2 * μ₀ / μ₀ = 2 := by rw [mul_div_assoc, div_self (ne_of_gt μ₀_pos), mul_one]
  simp only [Kfam, Qmat, GamMat, gramExt, Matrix.add_apply, Matrix.of_apply, QbilExt,
    LinearIsometryEquiv.inner_map_map, hμ]
  congr 2
  simp [EuclideanSpace.inner_single_left]

/-- (Toward Prop. `prop:alias`, *Aliasing*.) `Γ̃(α + 2π/3, β) = Γ̃(α, β)`. -/
theorem GamMat_add_left (α β : ℝ) : GamMat (α + 2 * π / 3) β = GamMat α β := by
  ext i j
  simp only [GamMat, Matrix.of_apply, frameMap_add_left, gramExt_relabel]

/-- (Toward Prop. `prop:alias`, *Aliasing*.) `Γ̃(α, β + 2π/3) = Γ̃(α, β)`. -/
theorem GamMat_add_right (α β : ℝ) : GamMat α (β + 2 * π / 3) = GamMat α β := by
  ext i j
  simp only [GamMat, Matrix.of_apply, frameMap_add_right, gramExt_relabel]

/-- (Toward Prop. `prop:alias`, *Aliasing*.) Every entry of `Γ̃` is a trigonometric polynomial of degree `≤ 6` in each angle. -/
theorem GamMat_trigPoly (i j : ExtIdx) : TrigPoly2R 6 (fun α β ↦ GamMat α β i j) :=
  (TrigPoly2R.sum Afam fun x _ ↦ (cD1Ext_trigPoly x₀E (EuclideanSpace.single i 1) Afam x).mul
    (cD1Ext_trigPoly x₀E (EuclideanSpace.single j 1) Afam x)).congr fun α β ↦ by
      simp only [GamMat, gramExt, Matrix.of_apply]

/-! ## 8. Periodicity kills Fourier coefficients -/

lemma trigBasis_shift_fst (k l : ℤ) (α β φ : ℝ) :
    trigBasis k l (α + φ) β = Complex.exp (Complex.I * (k * φ)) * trigBasis k l α β := by
  simp only [trigBasis, ← Complex.exp_add]
  congr 1; push_cast; ring

lemma trigBasis_shift_snd (k l : ℤ) (α β φ : ℝ) :
    trigBasis k l α (β + φ) = Complex.exp (Complex.I * (l * φ)) * trigBasis k l α β := by
  simp only [trigBasis, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- (Toward Props. `prop:alias` and `prop:Dn`.) If a trigonometric polynomial is `φ`-periodic in `α`, its exact Fourier coefficients satisfy
`ĉ_{k,l} (e^{ikφ} − 1) = 0`. -/
theorem TrigPoly2.dft2_mul_exp_sub_one_fst {N M : ℕ} (hM : 2 * N < M) {f : ℝ → ℝ → ℂ}
    (hf : TrigPoly2 N f) {φ : ℝ} (hper : ∀ α β, f (α + φ) β = f α β) {k l : ℤ} (hk : |k| ≤ N)
    (hl : |l| ≤ N) : dft2 M f k l * (Complex.exp (Complex.I * (k * φ)) - 1) = 0 := by
  obtain ⟨c, hc⟩ := hf
  have hc' : ∀ α β, f α β = ∑ k ∈ trigIdx N, ∑ l ∈ trigIdx N,
      (c k l * Complex.exp (Complex.I * (k * φ))) * trigBasis k l α β := by
    intro α β
    rw [← hper α β, hc]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by rw [trigBasis_shift_fst]; ring
  have e1 := dft2_eq_coeff hM hc hk hl
  have e2 := dft2_eq_coeff hM hc' hk hl
  linear_combination Complex.exp (Complex.I * (k * φ)) * e1 - e2

/-- (Toward Props. `prop:alias` and `prop:Dn`.) The same in the second variable. -/
theorem TrigPoly2.dft2_mul_exp_sub_one_snd {N M : ℕ} (hM : 2 * N < M) {f : ℝ → ℝ → ℂ}
    (hf : TrigPoly2 N f) {φ : ℝ} (hper : ∀ α β, f α (β + φ) = f α β) {k l : ℤ} (hk : |k| ≤ N)
    (hl : |l| ≤ N) : dft2 M f k l * (Complex.exp (Complex.I * (l * φ)) - 1) = 0 := by
  obtain ⟨c, hc⟩ := hf
  have hc' : ∀ α β, f α β = ∑ k ∈ trigIdx N, ∑ l ∈ trigIdx N,
      (c k l * Complex.exp (Complex.I * (l * φ))) * trigBasis k l α β := by
    intro α β
    rw [← hper α β, hc]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by rw [trigBasis_shift_snd]; ring
  have e1 := dft2_eq_coeff hM hc hk hl
  have e2 := dft2_eq_coeff hM hc' hk hl
  linear_combination Complex.exp (Complex.I * (l * φ)) * e1 - e2

/-- `e^{2πik/m} ≠ 1` unless `m ∣ k`. -/
lemma exp_two_pi_div_ne_one {m : ℕ} (hm : 0 < m) {k : ℤ} (hk : ¬ (m : ℤ) ∣ k) :
    Complex.exp (Complex.I * (k * ((2 * π / m : ℝ) : ℂ))) ≠ 1 := by
  intro h
  rw [Complex.exp_eq_one_iff] at h
  obtain ⟨n, hn⟩ := h
  apply hk
  refine ⟨n, ?_⟩
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have : (k : ℂ) = (m : ℂ) * n := by
    push_cast at hn
    field_simp at hn
    exact hn
  exact_mod_cast this

/-- (Toward Props. `prop:alias` and `prop:Dn`.) **Fourier support of a periodic matrix family.** If every entry of `K` is a trigonometric
polynomial of degree `≤ 6` in each variable and `K` is `2π/m`-periodic in `α` and in `β`, then its
exact Fourier coefficients `cfMat K k l` (`|k|, |l| ≤ 6`) vanish unless `m ∣ k` and `m ∣ l`. -/
theorem cfMat_eq_zero_of_periodic {ι : Type} [Fintype ι] [DecidableEq ι]
    {K : ℝ → ℝ → Matrix ι ι ℝ} (hK : ∀ i j, TrigPoly2R 6 (fun a b ↦ K a b i j)) {m : ℕ}
    (hm : 0 < m) (hα : ∀ a b, K (a + 2 * π / m) b = K a b)
    (hβ : ∀ a b, K a (b + 2 * π / m) = K a b) {k l : ℤ} (hk : |k| ≤ 6) (hl : |l| ≤ 6)
    (hkl : ¬ ((m : ℤ) ∣ k ∧ (m : ℤ) ∣ l)) : cfMat K k l = 0 := by
  ext i j
  simp only [cfMat, dft2Mat, Matrix.of_apply, Matrix.map_apply, Matrix.zero_apply]
  have hK' : TrigPoly2 6 (fun a b ↦ ((K a b i j : ℝ) : ℂ)) := hK i j
  by_cases hdk : (m : ℤ) ∣ k
  · have hdl : ¬ (m : ℤ) ∣ l := fun h ↦ hkl ⟨hdk, h⟩
    have := TrigPoly2.dft2_mul_exp_sub_one_snd (M := 13) (by norm_num) hK'
      (φ := 2 * π / m) (fun a b ↦ by simp only [hβ]) (k := k) hk hl
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 (exp_two_pi_div_ne_one hm hdl))
  · have := TrigPoly2.dft2_mul_exp_sub_one_fst (M := 13) (by norm_num) hK'
      (φ := 2 * π / m) (fun a b ↦ by simp only [hα]) (l := l) hk hl
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 (exp_two_pi_div_ne_one hm hdk))

/-- (Toward Props. `prop:alias` and `prop:Dn`.) **Periodicity with a long period forces constancy.** A trigonometric polynomial of degree
`≤ N` in each variable that is `2π/n`-periodic in both variables with `N < n` is constant. -/
theorem TrigPoly2R.eq_const_of_periodic {N n : ℕ} (hNn : N < n) {f : ℝ → ℝ → ℝ}
    (hf : TrigPoly2R N f) (hα : ∀ a b, f (a + 2 * π / n) b = f a b)
    (hβ : ∀ a b, f a (b + 2 * π / n) = f a b) (α β : ℝ) : f α β = f 0 0 := by
  have hn : 0 < n := by omega
  have hM : 2 * N < 2 * N + 1 := by omega
  have hz : ∀ k ∈ trigIdx N, ∀ l ∈ trigIdx N, (k, l) ≠ (0, 0) →
      dft2 (2 * N + 1) (fun a b ↦ (f a b : ℂ)) k l = 0 := by
    intro k hk l hl hkl
    have hk' := mem_trigIdx.1 hk
    have hl' := mem_trigIdx.1 hl
    by_cases hk0 : k = 0
    · have hl0 : l ≠ 0 := fun h ↦ hkl (by rw [hk0, h])
      have hdl : ¬ (n : ℤ) ∣ l := fun h ↦ hl0 (Int.eq_zero_of_abs_lt_dvd h (by omega))
      have := TrigPoly2.dft2_mul_exp_sub_one_snd hM hf (φ := 2 * π / n)
        (fun a b ↦ by simp only [hβ]) (k := k) hk' hl'
      exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 (exp_two_pi_div_ne_one hn hdl))
    · have hdk : ¬ (n : ℤ) ∣ k := fun h ↦ hk0 (Int.eq_zero_of_abs_lt_dvd h (by omega))
      have := TrigPoly2.dft2_mul_exp_sub_one_fst hM hf (φ := 2 * π / n)
        (fun a b ↦ by simp only [hα]) (l := l) hk' hl'
      exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 (exp_two_pi_div_ne_one hn hdk))
  have key : ∀ a b, (f a b : ℂ) = dft2 (2 * N + 1) (fun a b ↦ (f a b : ℂ)) 0 0 := by
    intro a b
    rw [TrigPoly2R.eq_sum_dft2 hf hM a b]
    rw [Finset.sum_eq_single (0 : ℤ), Finset.sum_eq_single (0 : ℤ)]
    · simp
    · intro l hl hl0; rw [hz 0 (by simp) l hl (by simp [hl0]), zero_mul]
    · intro h; exact absurd (by simp) h
    · intro k hk hk0
      refine Finset.sum_eq_zero fun l hl ↦ ?_
      rw [hz k hk l hl (by simp [hk0]), zero_mul]
    · intro h; exact absurd (by simp) h
  exact_mod_cast (key α β).trans (key 0 0).symm

/-! ## 9. Fourier support of the `S₃` matrices in `(3ℤ)²` -/

lemma two_pi_div_three : 2 * π / ((3 : ℕ) : ℝ) = 2 * π / 3 := by norm_num

/-- **Prop. `prop:alias` (Aliasing), `S₃`, Fourier support of `Γ̃`.** The exact Fourier
coefficients of the transported Gram matrix vanish outside `(3ℤ)²`. -/
theorem cfMat_GamMat_eq_zero {k l : ℤ} (hk : |k| ≤ 6) (hl : |l| ≤ 6)
    (hkl : ¬ ((3 : ℤ) ∣ k ∧ (3 : ℤ) ∣ l)) : cfMat GamMat k l = 0 :=
  cfMat_eq_zero_of_periodic GamMat_trigPoly (m := 3) (by norm_num)
    (fun a b ↦ by rw [two_pi_div_three, GamMat_add_left])
    (fun a b ↦ by rw [two_pi_div_three, GamMat_add_right]) hk hl (by exact_mod_cast hkl)

/-- **Prop. `prop:alias` (Aliasing), `S₃`, Fourier support of the certified family.** The exact
Fourier coefficients `𝕂̂_{(k,l)}` (`|k|, |l| ≤ 6`, the `13 × 13` DFT of the samples, which by
`prop:Fp` are all the Fourier coefficients) vanish unless `3 ∣ k` and `3 ∣ l`. -/
theorem cfMat_Kfam_eq_zero {k l : ℤ} (hk : |k| ≤ 6) (hl : |l| ≤ 6)
    (hkl : ¬ ((3 : ℤ) ∣ k ∧ (3 : ℤ) ∣ l)) : cfMat Kfam k l = 0 :=
  cfMat_eq_zero_of_periodic Kfam_trigPoly (m := 3) (by norm_num)
    (fun a b ↦ by rw [two_pi_div_three, Kfam_add_left])
    (fun a b ↦ by rw [two_pi_div_three, Kfam_add_right]) hk hl (by exact_mod_cast hkl)

/-- The frequencies `{0, ±3, ±6}`. -/
def freq36 : Finset ℤ := (trigIdx 6).filter fun k ↦ (3 : ℤ) ∣ k

lemma freq36_eq : freq36 = {-6, -3, 0, 3, 6} := by decide

/-- (Toward Props. `prop:alias` and `prop:Dn`.) Expansion of a matrix family with Fourier support in `(3ℤ)²`. -/
theorem map_eq_sum_freq36 {ι : Type} [Fintype ι] [DecidableEq ι] {K : ℝ → ℝ → Matrix ι ι ℝ}
    (hK : ∀ i j, TrigPoly2R 6 (fun a b ↦ K a b i j))
    (h0 : ∀ k l, |k| ≤ 6 → |l| ≤ 6 → ¬ ((3 : ℤ) ∣ k ∧ (3 : ℤ) ∣ l) → cfMat K k l = 0)
    (α β : ℝ) :
    (K α β).map ((↑) : ℝ → ℂ) = ∑ k ∈ freq36, ∑ l ∈ freq36, trigBasis k l α β • cfMat K k l := by
  rw [map_ofReal_eq_sum_dft2Mat hK (M := 13) (by norm_num) α β, freq36, Finset.sum_filter]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [Finset.sum_filter]
  split_ifs with hk3
  · refine sum_congr rfl fun l hl ↦ ?_
    split_ifs with hl3
    · rfl
    · rw [show dft2Mat 13 (fun a b ↦ (K a b).map ((↑) : ℝ → ℂ)) k l = cfMat K k l from rfl,
        h0 k l (mem_trigIdx.1 hk) (mem_trigIdx.1 hl) (fun h ↦ hl3 h.2), smul_zero]
  · refine sum_eq_zero fun l hl ↦ ?_
    rw [show dft2Mat 13 (fun a b ↦ (K a b).map ((↑) : ℝ → ℂ)) k l = cfMat K k l from rfl,
      h0 k l (mem_trigIdx.1 hk) (mem_trigIdx.1 hl) (fun h ↦ hk3 h.1), smul_zero]

/-- **Prop. `prop:alias` with the degree bound (`prop:Fp`)**: the certified family is
`𝕂(α, β) = Σ_{k, l ∈ {0, ±3, ±6}} e^{i(kα + lβ)} 𝕂̂_{(k,l)}`. -/
theorem Kfam_eq_sum_freq36 (α β : ℝ) :
    (Kfam α β).map ((↑) : ℝ → ℂ)
      = ∑ k ∈ freq36, ∑ l ∈ freq36, trigBasis k l α β • cfMat Kfam k l :=
  map_eq_sum_freq36 Kfam_trigPoly (fun _ _ hk hl hkl ↦ cfMat_Kfam_eq_zero hk hl hkl) α β

/-- **Prop. `prop:alias` with the degree bound**: the same for `Γ̃`. -/
theorem GamMat_eq_sum_freq36 (α β : ℝ) :
    (GamMat α β).map ((↑) : ℝ → ℂ)
      = ∑ k ∈ freq36, ∑ l ∈ freq36, trigBasis k l α β • cfMat GamMat k l :=
  map_eq_sum_freq36 GamMat_trigPoly (fun _ _ hk hl hkl ↦ cfMat_GamMat_eq_zero hk hl hkl) α β

end Alias

end O56

end MAIS05
