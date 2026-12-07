module

public import MAIS05Research.O56Refute.Bridge

/-!
# O56 refutation, part 12: the extended pair model and Prop. R (the reduction `𝕋⁷ → 𝕋²`)

`paper/o56.tex` §8.4–8.5 (Proposition 8.1, Two-angle reduction, called Prop. R in the Lean docstrings; the
frame angles of §8.5). This file reduces the certified statement `S3SOSCN C`
(positivity of the second variation on the normal spaces of the whole 7-parameter family) to the
statement `ExtPos C m₀` about a **fixed** extended model at the base point, depending only on the
two frame angles `(α, β)`; this is what the sum-of-squares certificate verifies (via `Certificate.lean`;
Theorem 8.7 of the paper, called Theorem U in the Lean docstrings).

## Conventions

* Neuron `i ∈ Fin 10` is the pair `(j, s) = (i / 2, i % 2)` (`pairIdx`); `nIdx j s = 2j + s`.
* `E = ExtE = EuclideanSpace ℝ ((Fin 10 × Fin 3 × S₃) ⊕ (Fin 5 × S₃))`: the 180 original
  coordinates and `ε_j(c)`. `extEmb : Θ₁₀ →ₗᵢ E` is the slice `ε = 0`.
* `W_j = [[w_{2j}, ε_j/√2], [ε_j/√2, w_{2j+1}]]`; `logitExt θ a b c = Σᵢ (uᵢ(a)+vᵢ(b))² wᵢ(c)
  + Σⱼ √2 z_{j0} z_{j1} εⱼ(c) = Σⱼ z_jᵀ W_j(c) z_j` (`logitExt_eq`).
* `R(t) = [[cos t, −sin t], [sin t, cos t]]` (`rotM`). The pair rotation `pairRot s` acts on
  pair `j` by `z ↦ R(s_j) z` (on `u` and `v`) and `W_j ↦ R(s_j) W_j R(s_j)ᵀ` (`Wcoef` is this
  action on `(w_{2j}, w_{2j+1}, ε_j)`).
* **Sign `σ t = −t`.** Since `q_{j,s}(t) = e(t_j + sπ/2) = R(t_j) e_s`, the pair
  `(u_{2j}, u_{2j+1})` of `Φ(α, β, t)` is `R(t_j)ᵀ = R(−t_j)` applied to that of `Φ(α, β, 0)`
  (`pairRot_famG`). Hence `ι(Φ p) = M̂(−t) L(α, β) x₀` (`extEmb_fam`).
* The frame map `frameMap α β` acts on each slot function `g : S₃ → ℝ` through its std matrix
  `A(g) = (1/3) Σ_x g(x) ρ(x)` (std part `a ↦ ⟨A(g), ρ(a)⟩_F`; trivial and sign parts fixed) by
  `A ↦ R_α A` (`u`), `A ↦ A R_βᵀ` (`v`), `A ↦ R_α A R_βᵀ` (`w` and every `ε_j`). These are exactly
  the conventions of `fam`: `p_j = R_α p_j(0)`, `r_j = R_β r_j(0)` (`frameMap_famG`).

## Main results

* `logitExt_add`, `marginExt_add`: the exact cubic expansion; `D2bil` (`D2bil_self`,
  `D2bil_comm`) is the symmetric bilinear form of the quadratic term.
* `QformExt` (mirrors `Qform`), its bilinear form `QbilExt` (`QformExt_eq_QbilExt`) and the
  coordinate expansion `QformExt_eq_sum`.
* `pairRot` (a linear isometry; `pairRot_pairRot`, `pairRot_zero`), `logitExt_pairRot`,
  `QformExt_pairRot`.
* `frameMap` (a linear isometry; `frameMap_frameMap`, `frameMap_zero`, `frameMap_pairRot`).
* The slice identities `logitExt_extEmb`, `D1ext_extEmb`, `D2ext_extEmb`, `QformExt_extEmb`.
* The convention check `extEmb_fam`, the tangent transport `extEmb_famD`, the explicit derivative
  `famD_eq_famDir`, the tangent vectors `Tvec` (`Tvec_eq`) and the normal space `NE`.
* `normal_transport` and **Prop. R**: `S3SOSCN_of_ExtPos`.
* `frameMap_fourier`, `frameMap_apply_fourier`: `L(α, β) = Σ_{m < 9} frameMono m α β • frameCoef m`
  with the nine monomials `1, cos α, sin α, cos β, sin β, cos α cos β, cos α sin β, sin α cos β,
  sin α sin β` and fixed linear maps `frameCoef m` (for the Fourier step, Prop. F′, i.e. Proposition 8.3 of
  the paper).
-/

@[expose] public noncomputable section

open Finset Real

set_option linter.unusedSectionVars false

namespace MAIS05

namespace O56

/-! ## 1. The extended space -/

/-- The index set of the extended space: the `180` original coordinates `(i, slot, g)` and the
`30` new coordinates `ε_j(c)`. -/
abbrev ExtIdx : Type := (Fin 10 × Fin 3 × S3) ⊕ (Fin 5 × S3)

/-- The extended parameter space `E = Θ₁₀ ⊕ ℝ³⁰`. -/
abbrev ExtE : Type := EuclideanSpace ℝ ExtIdx

/-- The isometric embedding `ι : Θ₁₀ → E` onto the slice `ε = 0`. -/
def extEmb : Param S3 10 →ₗᵢ[ℝ] ExtE where
  toFun θ := WithLp.toLp 2 (Sum.elim (fun x ↦ θ x) 0)
  map_add' θ h := by ext x; rcases x with x | x <;> simp
  map_smul' c θ := by ext x; rcases x with x | x <;> simp
  norm_map' θ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    simp [Fintype.sum_sum_type]

@[simp] lemma extEmb_inl (θ : Param S3 10) (x : Fin 10 × Fin 3 × S3) :
    extEmb θ (Sum.inl x) = θ x := rfl

@[simp] lemma extEmb_inr (θ : Param S3 10) (x : Fin 5 × S3) : extEmb θ (Sum.inr x) = 0 := rfl

lemma inner_extEmb (θ h : Param S3 10) : inner ℝ (extEmb θ) (extEmb h) = inner ℝ θ h :=
  extEmb.inner_map_map θ h

/-! ## 2. Pair coordinates -/

/-- The neuron `2j + s` of the pair `(j, s)`. -/
abbrev nIdx (j : Fin 5) (s : Fin 2) : Fin 10 := pairIdx.symm (j, s)

/-- `u_{2j+s}(a)`. -/
def uE (θ : ExtE) (j : Fin 5) (s : Fin 2) (a : S3) : ℝ := θ (Sum.inl (nIdx j s, 0, a))
/-- `v_{2j+s}(b)`. -/
def vE (θ : ExtE) (j : Fin 5) (s : Fin 2) (b : S3) : ℝ := θ (Sum.inl (nIdx j s, 1, b))
/-- `w_{2j+s}(c)`. -/
def wE (θ : ExtE) (j : Fin 5) (s : Fin 2) (c : S3) : ℝ := θ (Sum.inl (nIdx j s, 2, c))
/-- `ε_j(c)`. -/
def eE (θ : ExtE) (j : Fin 5) (c : S3) : ℝ := θ (Sum.inr (j, c))
/-- `z_{j,s}(a,b) = u_{2j+s}(a) + v_{2j+s}(b)`. -/
def zE (θ : ExtE) (j : Fin 5) (s : Fin 2) (a b : S3) : ℝ := uE θ j s a + vE θ j s b

@[simp] lemma uE_add (θ h : ExtE) j s a : uE (θ + h) j s a = uE θ j s a + uE h j s a := rfl
@[simp] lemma vE_add (θ h : ExtE) j s a : vE (θ + h) j s a = vE θ j s a + vE h j s a := rfl
@[simp] lemma wE_add (θ h : ExtE) j s a : wE (θ + h) j s a = wE θ j s a + wE h j s a := rfl
@[simp] lemma eE_add (θ h : ExtE) j a : eE (θ + h) j a = eE θ j a + eE h j a := rfl
@[simp] lemma uE_smul (r : ℝ) (h : ExtE) j s a : uE (r • h) j s a = r * uE h j s a := rfl
@[simp] lemma vE_smul (r : ℝ) (h : ExtE) j s a : vE (r • h) j s a = r * vE h j s a := rfl
@[simp] lemma wE_smul (r : ℝ) (h : ExtE) j s a : wE (r • h) j s a = r * wE h j s a := rfl
@[simp] lemma eE_smul (r : ℝ) (h : ExtE) j a : eE (r • h) j a = r * eE h j a := rfl

lemma zE_add (θ h : ExtE) j s a b : zE (θ + h) j s a b = zE θ j s a b + zE h j s a b := by
  simp only [zE, uE_add, vE_add]; ring
lemma zE_smul (r : ℝ) (h : ExtE) j s a b : zE (r • h) j s a b = r * zE h j s a b := by
  simp only [zE, uE_smul, vE_smul]; ring

/-! ## 3. The extended logit -/

/-- The symmetric pair trilinear form `zᵀ W y` with `W = [[w₀, e/√2], [e/√2, w₁]]`. -/
def ptri (z0 z1 w0 w1 e y0 y1 : ℝ) : ℝ :=
  z0 * w0 * y0 + z1 * w1 * y1 + √2 / 2 * e * (z0 * y1 + z1 * y0)

lemma ptri_comm (z0 z1 w0 w1 e y0 y1 : ℝ) :
    ptri z0 z1 w0 w1 e y0 y1 = ptri y0 y1 w0 w1 e z0 z1 := by
  unfold ptri; ring

/-- The pair-`j` trilinear term `z_j(θ)ᵀ W_j(h) z_j(k)` at `(a, b, c)`. -/
def pairTri (θ h k : ExtE) (j : Fin 5) (a b c : S3) : ℝ :=
  ptri (zE θ j 0 a b) (zE θ j 1 a b) (wE h j 0 c) (wE h j 1 c) (eE h j c) (zE k j 0 a b)
    (zE k j 1 a b)

lemma pairTri_comm (θ h k : ExtE) j a b c : pairTri θ h k j a b c = pairTri k h θ j a b c :=
  ptri_comm _ _ _ _ _ _ _

/-- **The extended logit**
`f_ext(θ)(a,b,c) = Σᵢ (uᵢ(a)+vᵢ(b))² wᵢ(c) + Σⱼ √2 z_{j0} z_{j1} εⱼ(c)`. -/
def logitExt (θ : ExtE) (a b c : S3) : ℝ :=
  ∑ i : Fin 10, (θ (Sum.inl (i, 0, a)) + θ (Sum.inl (i, 1, b))) ^ 2 * θ (Sum.inl (i, 2, c))
    + ∑ j : Fin 5, √2 * zE θ j 0 a b * zE θ j 1 a b * eE θ j c

lemma sum_fin10 (F : Fin 10 → ℝ) : ∑ i, F i = ∑ j : Fin 5, ∑ s : Fin 2, F (nIdx j s) := by
  rw [← Fintype.sum_prod_type', Equiv.sum_comp pairIdx.symm F]

/-- The pair form `f_ext = Σⱼ z_jᵀ W_j z_j`. -/
lemma logitExt_eq (θ : ExtE) (a b c : S3) : logitExt θ a b c = ∑ j, pairTri θ θ θ j a b c := by
  rw [logitExt, sum_fin10, ← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  simp only [pairTri, ptri, zE, uE, vE, wE, eE, Fin.sum_univ_two]
  ring

/-- The part of `f_ext(θ + h)` linear in `h`. -/
def D1ext (θ h : ExtE) (a b c : S3) : ℝ :=
  ∑ j, (2 * pairTri θ θ h j a b c + pairTri θ h θ j a b c)

/-- The part of `f_ext(θ + h)` quadratic in `h`. -/
def D2ext (θ h : ExtE) (a b c : S3) : ℝ :=
  ∑ j, (pairTri h θ h j a b c + 2 * pairTri θ h h j a b c)

/-- The symmetric bilinear form of `D2ext`: `D2ext θ h = D2bil θ h h`. -/
def D2bil (θ h k : ExtE) (a b c : S3) : ℝ :=
  ∑ j, (pairTri h θ k j a b c + pairTri θ h k j a b c + pairTri θ k h j a b c)

lemma pairTri_add_left (θ θ' h k : ExtE) j a b c :
    pairTri (θ + θ') h k j a b c = pairTri θ h k j a b c + pairTri θ' h k j a b c := by
  simp only [pairTri, ptri, zE_add]; ring
lemma pairTri_add_mid (θ h h' k : ExtE) j a b c :
    pairTri θ (h + h') k j a b c = pairTri θ h k j a b c + pairTri θ h' k j a b c := by
  simp only [pairTri, ptri, wE_add, eE_add]; ring
lemma pairTri_add_right (θ h k k' : ExtE) j a b c :
    pairTri θ h (k + k') j a b c = pairTri θ h k j a b c + pairTri θ h k' j a b c := by
  simp only [pairTri, ptri, zE_add]; ring
lemma pairTri_smul_left (r : ℝ) (θ h k : ExtE) j a b c :
    pairTri (r • θ) h k j a b c = r * pairTri θ h k j a b c := by
  simp only [pairTri, ptri, zE_smul]; ring
lemma pairTri_smul_mid (r : ℝ) (θ h k : ExtE) j a b c :
    pairTri θ (r • h) k j a b c = r * pairTri θ h k j a b c := by
  simp only [pairTri, ptri, wE_smul, eE_smul]; ring
lemma pairTri_smul_right (r : ℝ) (θ h k : ExtE) j a b c :
    pairTri θ h (r • k) j a b c = r * pairTri θ h k j a b c := by
  simp only [pairTri, ptri, zE_smul]; ring

/-- **Exact cubic expansion of the extended logit.** -/
theorem logitExt_add (θ h : ExtE) (a b c : S3) :
    logitExt (θ + h) a b c
      = logitExt θ a b c + D1ext θ h a b c + D2ext θ h a b c + logitExt h a b c := by
  simp only [logitExt_eq, D1ext, D2ext, ← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  simp only [pairTri_add_left, pairTri_add_mid, pairTri_add_right]
  rw [pairTri_comm θ θ h, pairTri_comm h θ θ, pairTri_comm h h θ, pairTri_comm θ h h]
  ring

lemma D2bil_self (θ h : ExtE) (a b c : S3) : D2bil θ h h a b c = D2ext θ h a b c := by
  simp only [D2bil, D2ext]
  refine sum_congr rfl fun j _ ↦ ?_
  ring

lemma D2bil_comm (θ h k : ExtE) (a b c : S3) : D2bil θ h k a b c = D2bil θ k h a b c := by
  simp only [D2bil]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [pairTri_comm h θ k]; ring

lemma D1ext_add (θ h k : ExtE) (a b c : S3) :
    D1ext θ (h + k) a b c = D1ext θ h a b c + D1ext θ k a b c := by
  simp only [D1ext, ← sum_add_distrib, pairTri_add_mid, pairTri_add_right]
  refine sum_congr rfl fun j _ ↦ ?_
  ring

lemma D1ext_smul (r : ℝ) (θ h : ExtE) (a b c : S3) :
    D1ext θ (r • h) a b c = r * D1ext θ h a b c := by
  simp only [D1ext, mul_sum, pairTri_smul_mid, pairTri_smul_right]
  refine sum_congr rfl fun j _ ↦ ?_
  ring

lemma D2bil_add (θ h h' k : ExtE) (a b c : S3) :
    D2bil θ (h + h') k a b c = D2bil θ h k a b c + D2bil θ h' k a b c := by
  simp only [D2bil, ← sum_add_distrib, pairTri_add_left, pairTri_add_mid, pairTri_add_right]
  refine sum_congr rfl fun j _ ↦ ?_
  ring

lemma D2bil_smul (r : ℝ) (θ h k : ExtE) (a b c : S3) :
    D2bil θ (r • h) k a b c = r * D2bil θ h k a b c := by
  simp only [D2bil, mul_sum, pairTri_smul_left, pairTri_smul_mid, pairTri_smul_right]
  refine sum_congr rfl fun j _ ↦ ?_
  ring

/-! ## 4. Extended margins and the second variation -/

/-- The extended margin `f_ext(a,b,ab) − f_ext(a,b,c)`. -/
def marginExt (θ : ExtE) (p : S3 × S3) (c : S3) : ℝ :=
  logitExt θ p.1 p.2 (p.1 * p.2) - logitExt θ p.1 p.2 c

/-- The part of the extended margin linear in `h`. -/
def marginD1Ext (θ h : ExtE) (p : S3 × S3) (c : S3) : ℝ :=
  D1ext θ h p.1 p.2 (p.1 * p.2) - D1ext θ h p.1 p.2 c

/-- The part of the extended margin quadratic in `h`. -/
def marginD2Ext (θ h : ExtE) (p : S3 × S3) (c : S3) : ℝ :=
  D2ext θ h p.1 p.2 (p.1 * p.2) - D2ext θ h p.1 p.2 c

/-- The symmetric bilinear form of `marginD2Ext`. -/
def marginD2Bil (θ h k : ExtE) (p : S3 × S3) (c : S3) : ℝ :=
  D2bil θ h k p.1 p.2 (p.1 * p.2) - D2bil θ h k p.1 p.2 c

/-- **Exact cubic expansion of the extended margin.** -/
theorem marginExt_add (θ h : ExtE) (p : S3 × S3) (c : S3) :
    marginExt (θ + h) p c = marginExt θ p c + marginD1Ext θ h p c + marginD2Ext θ h p c
      + marginExt h p c := by
  simp only [marginExt, marginD1Ext, marginD2Ext, logitExt_add]; ring

lemma marginD2Bil_self (θ h : ExtE) p c : marginD2Bil θ h h p c = marginD2Ext θ h p c := by
  simp only [marginD2Bil, marginD2Ext, D2bil_self]

lemma marginD2Bil_comm (θ h k : ExtE) p c : marginD2Bil θ h k p c = marginD2Bil θ k h p c := by
  simp only [marginD2Bil, D2bil_comm θ h k]

lemma marginD1Ext_add (θ h k : ExtE) p c :
    marginD1Ext θ (h + k) p c = marginD1Ext θ h p c + marginD1Ext θ k p c := by
  simp only [marginD1Ext, D1ext_add]; ring

lemma marginD1Ext_smul (r : ℝ) (θ h : ExtE) p c :
    marginD1Ext θ (r • h) p c = r * marginD1Ext θ h p c := by
  simp only [marginD1Ext, D1ext_smul]; ring

lemma marginD2Bil_add (θ h h' k : ExtE) p c :
    marginD2Bil θ (h + h') k p c = marginD2Bil θ h k p c + marginD2Bil θ h' k p c := by
  simp only [marginD2Bil, D2bil_add]; ring

lemma marginD2Bil_smul (r : ℝ) (θ h k : ExtE) p c :
    marginD2Bil θ (r • h) k p c = r * marginD2Bil θ h k p c := by
  simp only [marginD2Bil, D2bil_smul]; ring

/-- **The extended second variation**, mirroring `Qform`:
`2‖h‖² − 2 μ₀ Σ_A D₂ + (2 μ₀ / C) Σ_A (D₁ − D̄₁)²`. -/
def QformExt (μ₀ C : ℝ) (A : Finset ((S3 × S3) × S3)) (θ h : ExtE) : ℝ :=
  2 * ‖h‖ ^ 2 - 2 * μ₀ * ∑ x ∈ A, marginD2Ext θ h x.1 x.2
    + 2 * μ₀ / C * ∑ x ∈ A, (marginD1Ext θ h x.1 x.2
      - (∑ y ∈ A, marginD1Ext θ h y.1 y.2) / A.card) ^ 2

/-- The centred linear margin `D₁ − D̄₁`. -/
def cD1Ext (A : Finset ((S3 × S3) × S3)) (θ h : ExtE) (x : (S3 × S3) × S3) : ℝ :=
  marginD1Ext θ h x.1 x.2 - (∑ y ∈ A, marginD1Ext θ h y.1 y.2) / A.card

lemma cD1Ext_add (A : Finset ((S3 × S3) × S3)) (θ h k : ExtE) x :
    cD1Ext A θ (h + k) x = cD1Ext A θ h x + cD1Ext A θ k x := by
  simp only [cD1Ext, marginD1Ext_add, sum_add_distrib]; ring

lemma cD1Ext_smul (A : Finset ((S3 × S3) × S3)) (r : ℝ) (θ h : ExtE) x :
    cD1Ext A θ (r • h) x = r * cD1Ext A θ h x := by
  simp only [cD1Ext, marginD1Ext_smul, ← mul_sum]; ring

/-- **The symmetric bilinear form of the extended second variation.** -/
def QbilExt (μ₀ C : ℝ) (A : Finset ((S3 × S3) × S3)) (θ h k : ExtE) : ℝ :=
  2 * inner ℝ h k - 2 * μ₀ * ∑ x ∈ A, marginD2Bil θ h k x.1 x.2
    + 2 * μ₀ / C * ∑ x ∈ A, cD1Ext A θ h x * cD1Ext A θ k x

theorem QformExt_eq_QbilExt (μ₀ C : ℝ) (A : Finset ((S3 × S3) × S3)) (θ h : ExtE) :
    QformExt μ₀ C A θ h = QbilExt μ₀ C A θ h h := by
  simp only [QformExt, QbilExt, real_inner_self_eq_norm_sq, marginD2Bil_self, cD1Ext, sq]

lemma QbilExt_comm (μ₀ C : ℝ) (A : Finset ((S3 × S3) × S3)) (θ h k : ExtE) :
    QbilExt μ₀ C A θ h k = QbilExt μ₀ C A θ k h := by
  simp only [QbilExt, real_inner_comm h k, marginD2Bil_comm θ h k, mul_comm (cD1Ext A θ h _)]

lemma QbilExt_add (μ₀ C : ℝ) (A : Finset ((S3 × S3) × S3)) (θ h h' k : ExtE) :
    QbilExt μ₀ C A θ (h + h') k = QbilExt μ₀ C A θ h k + QbilExt μ₀ C A θ h' k := by
  simp only [QbilExt, inner_add_left, marginD2Bil_add, cD1Ext_add, add_mul, sum_add_distrib]
  ring

lemma QbilExt_smul (μ₀ C : ℝ) (A : Finset ((S3 × S3) × S3)) (r : ℝ) (θ h k : ExtE) :
    QbilExt μ₀ C A θ (r • h) k = r * QbilExt μ₀ C A θ h k := by
  simp only [QbilExt, real_inner_smul_left, marginD2Bil_smul, cD1Ext_smul, mul_assoc, ← mul_sum]
  ring

/-- `QbilExt` as a bilinear map. -/
def QbilExtL (μ₀ C : ℝ) (A : Finset ((S3 × S3) × S3)) (θ : ExtE) : ExtE →ₗ[ℝ] ExtE →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (QbilExt μ₀ C A θ) (QbilExt_add μ₀ C A θ)
    (fun r h k ↦ by rw [QbilExt_smul, smul_eq_mul])
    (fun h k k' ↦ by rw [QbilExt_comm, QbilExt_add, QbilExt_comm, QbilExt_comm _ _ _ _ k' h])
    (fun r h k ↦ by rw [QbilExt_comm, QbilExt_smul, QbilExt_comm, smul_eq_mul])

/-- **Coordinate expansion of the extended second variation** (its matrix):
`QformExt θ y = Σᵢ Σⱼ yᵢ yⱼ QbilExt θ eᵢ eⱼ`. -/
theorem QformExt_eq_sum (μ₀ C : ℝ) (A : Finset ((S3 × S3) × S3)) (θ y : ExtE) :
    QformExt μ₀ C A θ y = ∑ i, ∑ j, y i * y j *
      QbilExt μ₀ C A θ (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  have hy : y = ∑ i, y i • EuclideanSpace.single i (1 : ℝ) := by
    conv_lhs => rw [← (EuclideanSpace.basisFun ExtIdx ℝ).sum_repr y]
    simp
  rw [QformExt_eq_QbilExt]
  change QbilExtL μ₀ C A θ y y = _
  conv_lhs => rw [hy]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [QbilExtL, LinearMap.mk₂_apply]
  rw [QbilExt_comm, mul_assoc]


/-! ## 5. The pair rotation `M̂` -/

/-- The rotation matrix `R(t) = [[cos t, −sin t], [sin t, cos t]]`. -/
def rotM (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![cos t, -sin t; sin t, cos t]

/-- The action `W ↦ R(t) W R(t)ᵀ` on `(w₀, w₁, ε)`, where `W = [[w₀, ε/√2], [ε/√2, w₁]]`. -/
def Wcoef (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![cos t ^ 2, sin t ^ 2, -(√2 * cos t * sin t);
     sin t ^ 2, cos t ^ 2, √2 * cos t * sin t;
     √2 * cos t * sin t, -(√2 * cos t * sin t), cos t ^ 2 - sin t ^ 2]

lemma sqrt2_sq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

lemma rotM_mul (a b : ℝ) : rotM a * rotM b = rotM (a + b) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotM, Matrix.mul_apply, Fin.sum_univ_two, cos_add, sin_add] <;> ring

lemma rotM_zero : rotM 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rotM]

lemma rotM_transpose (a : ℝ) : (rotM a).transpose = rotM (-a) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rotM]

lemma Wcoef_mul (a b : ℝ) : Wcoef a * Wcoef b = Wcoef (a + b) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Wcoef, Matrix.mul_apply, Fin.sum_univ_three, cos_add, sin_add] <;> ring_nf <;>
    simp only [sqrt2_sq]; ring

lemma Wcoef_zero : Wcoef 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Wcoef]

lemma Wcoef_transpose (a : ℝ) : (Wcoef a).transpose = Wcoef (-a) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Wcoef]

/-- `Σ_τ M_{στ} Σ_υ N_{τυ} x_υ = Σ_υ (MN)_{συ} x_υ`. -/
lemma sum_mul_sum_mat {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (σ : Fin n) :
    ∑ τ, M σ τ * ∑ υ, N τ υ * x υ = ∑ υ, (M * N) σ υ * x υ := by
  simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

lemma sum_one_mat {n : ℕ} (x : Fin n → ℝ) (σ : Fin n) :
    ∑ υ, (1 : Matrix (Fin n) (Fin n) ℝ) σ υ * x υ = x σ := by
  simp [Matrix.one_apply]

/-- An orthogonal matrix preserves sums of squares. -/
lemma sum_sq_mat {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.transpose * M = 1)
    (x : Fin n → ℝ) : ∑ σ, (∑ τ, M σ τ * x τ) ^ 2 = ∑ τ, x τ ^ 2 := by
  have e1 : ∑ σ, (∑ τ, M σ τ * x τ) ^ 2 = dotProduct (M.mulVec x) (M.mulVec x) := by
    simp [dotProduct, Matrix.mulVec, sq]
  rw [e1, Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul, hM,
    Matrix.vecMul_one]
  simp [dotProduct, sq]

lemma rotM_orth (a : ℝ) : (rotM a).transpose * rotM a = 1 := by
  rw [rotM_transpose, rotM_mul, neg_add_cancel, rotM_zero]

lemma Wcoef_orth (a : ℝ) : (Wcoef a).transpose * Wcoef a = 1 := by
  rw [Wcoef_transpose, Wcoef_mul, neg_add_cancel, Wcoef_zero]

/-- The coordinates `(w_{2j}(g), w_{2j+1}(g), ε_j(g))`. -/
def wIdx (j : Fin 5) (g : S3) : Fin 3 → ExtIdx :=
  ![Sum.inl (nIdx j 0, 2, g), Sum.inl (nIdx j 1, 2, g), Sum.inr (j, g)]

/-- The pair rotation on coordinate functions. -/
def pairRotF (s : Fin 5 → ℝ) (f : ExtIdx → ℝ) : ExtIdx → ℝ
  | Sum.inl (i, k, g) =>
    if k = 2 then ∑ τ, Wcoef (s (pairIdx i).1) (pairIdx i).2.castSucc τ * f (wIdx (pairIdx i).1 g τ)
    else ∑ τ, rotM (s (pairIdx i).1) (pairIdx i).2 τ * f (Sum.inl (nIdx (pairIdx i).1 τ, k, g))
  | Sum.inr (j, g) => ∑ τ, Wcoef (s j) 2 τ * f (wIdx j g τ)

lemma pairRotF_uv (s : Fin 5 → ℝ) (f : ExtIdx → ℝ) (j : Fin 5) (σ : Fin 2) {k : Fin 3}
    (hk : k ≠ 2) (g : S3) :
    pairRotF s f (Sum.inl (nIdx j σ, k, g))
      = ∑ τ, rotM (s j) σ τ * f (Sum.inl (nIdx j τ, k, g)) := by
  simp [pairRotF, hk]

lemma pairRotF_w (s : Fin 5 → ℝ) (f : ExtIdx → ℝ) (j : Fin 5) (g : S3) (σ : Fin 3) :
    pairRotF s f (wIdx j g σ) = ∑ τ, Wcoef (s j) σ τ * f (wIdx j g τ) := by
  fin_cases σ <;> simp [pairRotF, wIdx]

lemma pairRotF_add (s : Fin 5 → ℝ) (f f' : ExtIdx → ℝ) :
    pairRotF s (f + f') = pairRotF s f + pairRotF s f' := by
  funext x
  rcases x with ⟨i, k, g⟩ | ⟨j, g⟩ <;>
    simp only [pairRotF, Pi.add_apply, mul_add, sum_add_distrib]; split_ifs <;> rfl

lemma pairRotF_smul (s : Fin 5 → ℝ) (r : ℝ) (f : ExtIdx → ℝ) :
    pairRotF s (r • f) = r • pairRotF s f := by
  funext x
  rcases x with ⟨i, k, g⟩ | ⟨j, g⟩ <;>
    simp only [pairRotF, Pi.smul_apply, smul_eq_mul] <;> (try split_ifs) <;> rw [mul_sum] <;>
    exact sum_congr rfl fun _ _ ↦ by ring

/-- Every coordinate is a `u`/`v` coordinate of a pair or one of a pair's `(w₀, w₁, ε)`. -/
lemma extIdx_cases (P : ExtIdx → Prop)
    (huv : ∀ j σ k g, k ≠ 2 → P (Sum.inl (nIdx j σ, k, g))) (hw : ∀ j g τ, P (wIdx j g τ)) :
    ∀ x, P x := by
  rintro (⟨i, k, g⟩ | ⟨j, g⟩)
  · have hi : i = nIdx (pairIdx i).1 (pairIdx i).2 := by
      show i = pairIdx.symm ((pairIdx i).1, (pairIdx i).2)
      rw [Prod.mk.eta, Equiv.symm_apply_apply]
    by_cases hk : k = 2
    · subst hk
      rw [hi]
      have := hw (pairIdx i).1 g (pairIdx i).2.castSucc
      generalize (pairIdx i).2 = σ at this
      fin_cases σ <;> exact this
    · rw [hi]; exact huv _ _ _ _ hk
  · exact hw j g 2

lemma pairRotF_pairRotF (s s' : Fin 5 → ℝ) (f : ExtIdx → ℝ) :
    pairRotF s (pairRotF s' f) = pairRotF (s + s') f := by
  funext x
  induction x using extIdx_cases with
  | huv j σ k g hk =>
    simp only [pairRotF_uv _ _ _ _ hk, sum_mul_sum_mat, rotM_mul, Pi.add_apply]
  | hw j g τ => simp only [pairRotF_w, sum_mul_sum_mat, Wcoef_mul, Pi.add_apply]

lemma pairRotF_zero (f : ExtIdx → ℝ) : pairRotF 0 f = f := by
  funext x
  induction x using extIdx_cases with
  | huv j σ k g hk => simp only [pairRotF_uv _ _ _ _ hk, Pi.zero_apply, rotM_zero, sum_one_mat]
  | hw j g τ => simp only [pairRotF_w, Pi.zero_apply, Wcoef_zero, sum_one_mat]

/-- Regrouping a sum over `E`'s coordinates by pairs. -/
lemma sum_extIdx (F : ExtIdx → ℝ) :
    ∑ x, F x = ∑ j : Fin 5, ∑ g : S3, (∑ s : Fin 2, F (Sum.inl (nIdx j s, 0, g))
      + ∑ s : Fin 2, F (Sum.inl (nIdx j s, 1, g)) + ∑ τ : Fin 3, F (wIdx j g τ)) := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, sum_fin10, Fintype.sum_prod_type,
    ← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, wIdx, sum_add_distrib,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  ring

lemma sum_sq_pairRotF (s : Fin 5 → ℝ) (f : ExtIdx → ℝ) :
    ∑ x, pairRotF s f x ^ 2 = ∑ x, f x ^ 2 := by
  rw [sum_extIdx, sum_extIdx]
  refine sum_congr rfl fun j _ ↦ sum_congr rfl fun g _ ↦ ?_
  simp only [pairRotF_uv s f j _ (show (0 : Fin 3) ≠ 2 by decide),
    pairRotF_uv s f j _ (show (1 : Fin 3) ≠ 2 by decide), pairRotF_w,
    sum_sq_mat _ (rotM_orth _), sum_sq_mat _ (Wcoef_orth _)]

/-- The pair rotation as a linear map. -/
def pairRotL (s : Fin 5 → ℝ) : ExtE →ₗ[ℝ] ExtE where
  toFun θ := WithLp.toLp 2 (pairRotF s θ.ofLp)
  map_add' θ h := by simp [pairRotF_add]
  map_smul' r θ := by simp [pairRotF_smul]

lemma pairRotL_pairRotL (s s' : Fin 5 → ℝ) (θ : ExtE) :
    pairRotL s (pairRotL s' θ) = pairRotL (s + s') θ := by
  simp [pairRotL, pairRotF_pairRotF]

lemma pairRotL_zero (θ : ExtE) : pairRotL 0 θ = θ := by
  simp [pairRotL, pairRotF_zero]

/-- **The pair rotation** `M̂(s)`: on pair `j`, with `R = R(s_j)`,
`(u_{2j}, u_{2j+1}) ↦ R (u_{2j}, u_{2j+1})` and `(v_{2j}, v_{2j+1}) ↦ R (v_{2j}, v_{2j+1})`
pointwise, and `W_j ↦ R W_j Rᵀ` pointwise (`W_j = [[w_{2j}, ε_j/√2], [ε_j/√2, w_{2j+1}]]`).
It is a linear isometry of `E`. -/
def pairRot (s : Fin 5 → ℝ) : ExtE ≃ₗᵢ[ℝ] ExtE where
  toLinearEquiv := LinearEquiv.ofLinearMap (pairRotL s) (pairRotL (-s))
    (by ext1 θ; simp [pairRotL_pairRotL, pairRotL_zero])
    (by ext1 θ; simp [pairRotL_pairRotL, pairRotL_zero])
  norm_map' θ := by
    show ‖pairRotL s θ‖ = ‖θ‖
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    exact congrArg _ (sum_sq_pairRotF s θ.ofLp)

lemma pairRot_apply (s : Fin 5 → ℝ) (θ : ExtE) (x : ExtIdx) :
    pairRot s θ x = pairRotF s θ.ofLp x := rfl

/-- `M̂` is a group homomorphism in its angles. -/
theorem pairRot_pairRot (s s' : Fin 5 → ℝ) (θ : ExtE) :
    pairRot s (pairRot s' θ) = pairRot (s + s') θ := pairRotL_pairRotL s s' θ

theorem pairRot_zero (θ : ExtE) : pairRot 0 θ = θ := pairRotL_zero θ

lemma uE_pairRot0 (s : Fin 5 → ℝ) (θ : ExtE) j a :
    uE (pairRot s θ) j 0 a = cos (s j) * uE θ j 0 a - sin (s j) * uE θ j 1 a := by
  simp only [uE, pairRot_apply, pairRotF_uv s _ j 0 (show (0 : Fin 3) ≠ 2 by decide)]
  simp [Fin.sum_univ_two, rotM]; ring
lemma uE_pairRot1 (s : Fin 5 → ℝ) (θ : ExtE) j a :
    uE (pairRot s θ) j 1 a = sin (s j) * uE θ j 0 a + cos (s j) * uE θ j 1 a := by
  simp only [uE, pairRot_apply, pairRotF_uv s _ j 1 (show (0 : Fin 3) ≠ 2 by decide)]
  simp [Fin.sum_univ_two, rotM]
lemma vE_pairRot0 (s : Fin 5 → ℝ) (θ : ExtE) j a :
    vE (pairRot s θ) j 0 a = cos (s j) * vE θ j 0 a - sin (s j) * vE θ j 1 a := by
  simp only [vE, pairRot_apply, pairRotF_uv s _ j 0 (show (1 : Fin 3) ≠ 2 by decide)]
  simp [Fin.sum_univ_two, rotM]; ring
lemma vE_pairRot1 (s : Fin 5 → ℝ) (θ : ExtE) j a :
    vE (pairRot s θ) j 1 a = sin (s j) * vE θ j 0 a + cos (s j) * vE θ j 1 a := by
  simp only [vE, pairRot_apply, pairRotF_uv s _ j 1 (show (1 : Fin 3) ≠ 2 by decide)]
  simp [Fin.sum_univ_two, rotM]
lemma zE_pairRot0 (s : Fin 5 → ℝ) (θ : ExtE) j a b :
    zE (pairRot s θ) j 0 a b = cos (s j) * zE θ j 0 a b - sin (s j) * zE θ j 1 a b := by
  simp only [zE, uE_pairRot0, vE_pairRot0]; ring
lemma zE_pairRot1 (s : Fin 5 → ℝ) (θ : ExtE) j a b :
    zE (pairRot s θ) j 1 a b = sin (s j) * zE θ j 0 a b + cos (s j) * zE θ j 1 a b := by
  simp only [zE, uE_pairRot1, vE_pairRot1]; ring
lemma wE_pairRot0 (s : Fin 5 → ℝ) (θ : ExtE) j c :
    wE (pairRot s θ) j 0 c = cos (s j) ^ 2 * wE θ j 0 c + sin (s j) ^ 2 * wE θ j 1 c
      - √2 * cos (s j) * sin (s j) * eE θ j c := by
  have := pairRotF_w s θ.ofLp j c 0
  rw [show wIdx j c 0 = Sum.inl (nIdx j 0, 2, c) from rfl] at this
  simp only [wE, pairRot_apply, this]
  simp [Fin.sum_univ_three, Wcoef, wIdx, eE]; ring
lemma wE_pairRot1 (s : Fin 5 → ℝ) (θ : ExtE) j c :
    wE (pairRot s θ) j 1 c = sin (s j) ^ 2 * wE θ j 0 c + cos (s j) ^ 2 * wE θ j 1 c
      + √2 * cos (s j) * sin (s j) * eE θ j c := by
  have := pairRotF_w s θ.ofLp j c 1
  rw [show wIdx j c 1 = Sum.inl (nIdx j 1, 2, c) from rfl] at this
  simp only [wE, pairRot_apply, this]
  simp [Fin.sum_univ_three, Wcoef, wIdx, eE]
lemma eE_pairRot (s : Fin 5 → ℝ) (θ : ExtE) j c :
    eE (pairRot s θ) j c = √2 * cos (s j) * sin (s j) * wE θ j 0 c
      - √2 * cos (s j) * sin (s j) * wE θ j 1 c + (cos (s j) ^ 2 - sin (s j) ^ 2) * eE θ j c := by
  have := pairRotF_w s θ.ofLp j c 2
  rw [show wIdx j c 2 = Sum.inr (j, c) from rfl] at this
  simp only [eE, pairRot_apply, this]
  simp [Fin.sum_univ_three, Wcoef, wIdx, wE]; ring

/-- The pair form is invariant: `(Rz)ᵀ (R W Rᵀ) (Ry) = zᵀ W y`. -/
lemma ptri_rot (c s z0 z1 w0 w1 e y0 y1 : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    ptri (c * z0 - s * z1) (s * z0 + c * z1) (c ^ 2 * w0 + s ^ 2 * w1 - √2 * c * s * e)
      (s ^ 2 * w0 + c ^ 2 * w1 + √2 * c * s * e)
      (√2 * c * s * w0 - √2 * c * s * w1 + (c ^ 2 - s ^ 2) * e) (c * y0 - s * y1)
      (s * y0 + c * y1) = ptri z0 z1 w0 w1 e y0 y1 := by
  unfold ptri
  linear_combination (c * s * (w0 - w1) / 2 * ((c * z0 - s * z1) * (s * y0 + c * y1)
    + (s * z0 + c * z1) * (c * y0 - s * y1))) * sqrt2_sq
    + ((c ^ 2 + s ^ 2 + 1) * (z0 * w0 * y0 + z1 * w1 * y1 + √2 / 2 * e * (z0 * y1 + z1 * y0))) * h

lemma pairTri_pairRot (s : Fin 5 → ℝ) (θ h k : ExtE) j a b c :
    pairTri (pairRot s θ) (pairRot s h) (pairRot s k) j a b c = pairTri θ h k j a b c := by
  simp only [pairTri, zE_pairRot0, zE_pairRot1, wE_pairRot0, wE_pairRot1, eE_pairRot]
  exact ptri_rot _ _ _ _ _ _ _ _ _ (cos_sq_add_sin_sq _)

/-! ### Invariance and equivariance under `M̂` -/

theorem logitExt_pairRot (s : Fin 5 → ℝ) (θ : ExtE) (a b c : S3) :
    logitExt (pairRot s θ) a b c = logitExt θ a b c := by
  simp only [logitExt_eq, pairTri_pairRot]

theorem D1ext_pairRot (s : Fin 5 → ℝ) (θ h : ExtE) (a b c : S3) :
    D1ext (pairRot s θ) (pairRot s h) a b c = D1ext θ h a b c := by
  simp only [D1ext, pairTri_pairRot]

theorem D2ext_pairRot (s : Fin 5 → ℝ) (θ h : ExtE) (a b c : S3) :
    D2ext (pairRot s θ) (pairRot s h) a b c = D2ext θ h a b c := by
  simp only [D2ext, pairTri_pairRot]

theorem D2bil_pairRot (s : Fin 5 → ℝ) (θ h k : ExtE) (a b c : S3) :
    D2bil (pairRot s θ) (pairRot s h) (pairRot s k) a b c = D2bil θ h k a b c := by
  simp only [D2bil, pairTri_pairRot]

theorem marginExt_pairRot (s : Fin 5 → ℝ) (θ : ExtE) p c :
    marginExt (pairRot s θ) p c = marginExt θ p c := by
  simp only [marginExt, logitExt_pairRot]

theorem marginD1Ext_pairRot (s : Fin 5 → ℝ) (θ h : ExtE) p c :
    marginD1Ext (pairRot s θ) (pairRot s h) p c = marginD1Ext θ h p c := by
  simp only [marginD1Ext, D1ext_pairRot]

theorem marginD2Ext_pairRot (s : Fin 5 → ℝ) (θ h : ExtE) p c :
    marginD2Ext (pairRot s θ) (pairRot s h) p c = marginD2Ext θ h p c := by
  simp only [marginD2Ext, D2ext_pairRot]

/-- **Equivariance of the second variation under `M̂`.** -/
theorem QformExt_pairRot (μ₀ C : ℝ) (A : Finset ((S3 × S3) × S3)) (s : Fin 5 → ℝ) (θ h : ExtE) :
    QformExt μ₀ C A (pairRot s θ) (pairRot s h) = QformExt μ₀ C A θ h := by
  simp only [QformExt, marginD1Ext_pairRot, marginD2Ext_pairRot, LinearIsometryEquiv.norm_map]

theorem QbilExt_pairRot (μ₀ C : ℝ) (A : Finset ((S3 × S3) × S3)) (s : Fin 5 → ℝ)
    (θ h k : ExtE) :
    QbilExt μ₀ C A (pairRot s θ) (pairRot s h) (pairRot s k) = QbilExt μ₀ C A θ h k := by
  simp only [QbilExt, cD1Ext, marginD2Bil, marginD1Ext_pairRot, D2bil_pairRot,
    LinearIsometryEquiv.inner_map_map]

/-! ## 6. The frame map `L(α, β)` -/

/-! ### The std-isotypic part of a function on `S₃` -/

/-- The std matrix `A(g) = (1/3) Σ_x g(x) ρ(x)`; the std part of `g` is `a ↦ ⟨A(g), ρ(a)⟩_F`. -/
def stdMat (g : S3 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun k l ↦ (1 / 3) * ∑ x, g x * rho x k l

lemma frob_add_left (X Y Z : Matrix (Fin 2) (Fin 2) ℝ) : frob (X + Y) Z = frob X Z + frob Y Z := by
  simp only [frob, Matrix.add_apply, add_mul, sum_add_distrib]

lemma frob_sub_left (X Y Z : Matrix (Fin 2) (Fin 2) ℝ) : frob (X - Y) Z = frob X Z - frob Y Z := by
  simp only [frob, Matrix.sub_apply, sub_mul, sum_sub_distrib]

lemma frob_smul_left (r : ℝ) (X Z : Matrix (Fin 2) (Fin 2) ℝ) : frob (r • X) Z = r * frob X Z := by
  simp only [frob, Matrix.smul_apply, smul_eq_mul, mul_sum, mul_assoc]

lemma frob_sum_left {n : ℕ} (X : Fin n → Matrix (Fin 2) (Fin 2) ℝ) (Z : Matrix (Fin 2) (Fin 2) ℝ) :
    frob (∑ τ, X τ) Z = ∑ τ, frob (X τ) Z := by
  simp only [frob, Matrix.sum_apply, sum_mul, Fin.sum_univ_two, sum_add_distrib]

lemma frob_comm (X Y : Matrix (Fin 2) (Fin 2) ℝ) : frob X Y = frob Y X := by
  simp only [frob, mul_comm]

lemma stdMat_sum {n : ℕ} (a : Fin n → ℝ) (F : Fin n → S3 → ℝ) :
    stdMat (fun x ↦ ∑ τ, a τ * F τ x) = ∑ τ, a τ • stdMat (F τ) := by
  ext k l
  simp only [stdMat, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, sum_mul,
    mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

lemma stdMat_add (g h : S3 → ℝ) : stdMat (fun x ↦ g x + h x) = stdMat g + stdMat h := by
  ext k l; simp only [stdMat, Matrix.of_apply, Matrix.add_apply, add_mul, sum_add_distrib]; ring

lemma stdMat_smul (r : ℝ) (g : S3 → ℝ) : stdMat (fun x ↦ r * g x) = r • stdMat g := by
  ext k l
  simp only [stdMat, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun _ _ ↦ by ring

/-- Schur orthogonality: `A(⟨N, ρ(·)⟩_F) = N`. -/
lemma stdMat_frob (N : Matrix (Fin 2) (Fin 2) ℝ) : stdMat (fun x ↦ frob N (rho x)) = N := by
  ext k l
  have hs := fun k' l' ↦ rho_schur k' l' k l
  simp only [stdMat, Matrix.of_apply, frob, Fin.sum_univ_two, add_mul, sum_add_distrib]
  simp only [mul_assoc, ← mul_sum, hs]
  fin_cases k <;> fin_cases l <;> simp <;> ring

/-- `Σ_x g(x) ⟨N, ρ(x)⟩_F = 3 ⟨N, A(g)⟩_F`. -/
lemma sum_mul_frob (g : S3 → ℝ) (N : Matrix (Fin 2) (Fin 2) ℝ) :
    ∑ x, g x * frob N (rho x) = 3 * frob N (stdMat g) := by
  simp only [frob, stdMat, Matrix.of_apply, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [sum_comm]
  exact sum_congr rfl fun l _ ↦ sum_congr rfl fun _ _ ↦ by ring

/-- The `L, R`-action on the std part of a function `g : S₃ → ℝ`: `A(g) ↦ L A(g) Rᵀ`, the trivial
and sign parts fixed. -/
def slotLR (L R : Matrix (Fin 2) (Fin 2) ℝ) (g : S3 → ℝ) : S3 → ℝ :=
  fun x ↦ g x + frob (L * stdMat g * R.transpose - stdMat g) (rho x)

lemma slotLR_sum (L R : Matrix (Fin 2) (Fin 2) ℝ) {n : ℕ} (a : Fin n → ℝ) (F : Fin n → S3 → ℝ)
    (y : S3) : slotLR L R (fun x ↦ ∑ τ, a τ * F τ x) y = ∑ τ, a τ * slotLR L R (F τ) y := by
  simp only [slotLR, stdMat_sum, Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_sub_distrib,
    frob_sum_left, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, frob_smul_left, mul_add,
    sum_add_distrib]

lemma slotLR_add (L R : Matrix (Fin 2) (Fin 2) ℝ) (g h : S3 → ℝ) (y : S3) :
    slotLR L R (fun x ↦ g x + h x) y = slotLR L R g y + slotLR L R h y := by
  simp only [slotLR, stdMat_add, Matrix.mul_add, Matrix.add_mul, frob_add_left, frob_sub_left]
  ring

lemma slotLR_smul (L R : Matrix (Fin 2) (Fin 2) ℝ) (r : ℝ) (g : S3 → ℝ) (y : S3) :
    slotLR L R (fun x ↦ r * g x) y = r * slotLR L R g y := by
  simp only [slotLR, stdMat_smul, Matrix.mul_smul, Matrix.smul_mul, frob_smul_left,
    frob_sub_left]
  ring

lemma stdMat_slotLR (L R : Matrix (Fin 2) (Fin 2) ℝ) (g : S3 → ℝ) :
    stdMat (slotLR L R g) = L * stdMat g * R.transpose := by
  unfold slotLR
  rw [stdMat_add, stdMat_frob]
  abel

lemma slotLR_frob (L R N : Matrix (Fin 2) (Fin 2) ℝ) :
    slotLR L R (fun x ↦ frob N (rho x)) = fun x ↦ frob (L * N * R.transpose) (rho x) := by
  funext x
  simp only [slotLR, stdMat_frob, frob_sub_left]
  ring

lemma slotLR_slotLR (L R L' R' : Matrix (Fin 2) (Fin 2) ℝ) (g : S3 → ℝ) :
    slotLR L R (slotLR L' R' g) = slotLR (L * L') (R * R') g := by
  funext x
  rw [slotLR, stdMat_slotLR]
  simp only [slotLR, frob_sub_left, Matrix.transpose_mul, Matrix.mul_assoc]
  ring

lemma slotLR_one (g : S3 → ℝ) : slotLR 1 1 g = g := by
  funext x; simp [slotLR, frob]

lemma slotLR_zero (L R : Matrix (Fin 2) (Fin 2) ℝ) : slotLR L R (fun _ ↦ 0) = fun _ ↦ 0 := by
  have : stdMat (fun _ : S3 ↦ (0 : ℝ)) = 0 := by ext; simp [stdMat]
  funext x; simp [slotLR, this, frob]

/-- `slotLR L R` is an isometry of `ℝ^{S₃}` when `A ↦ L A Rᵀ` is Frobenius-isometric. -/
lemma sum_sq_slotLR (L R : Matrix (Fin 2) (Fin 2) ℝ)
    (h : ∀ A, frob (L * A * R.transpose) (L * A * R.transpose) = frob A A) (g : S3 → ℝ) :
    ∑ x, slotLR L R g x ^ 2 = ∑ x, g x ^ 2 := by
  set D := L * stdMat g * R.transpose - stdMat g with hDdef
  have e1 : ∑ x, slotLR L R g x ^ 2
      = ∑ x, g x ^ 2 + 2 * ∑ x, g x * frob D (rho x) + ∑ x, frob D (rho x) * frob D (rho x) := by
    simp only [slotLR, ← hDdef, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ ↦ by ring
  have e2 := sum_mul_frob (fun x ↦ frob D (rho x)) D
  rw [stdMat_frob] at e2
  rw [e1, sum_mul_frob, e2]
  have hD := h (stdMat g)
  simp only [D, frob, Matrix.sub_apply] at hD ⊢
  simp only [Fin.sum_univ_two] at hD ⊢
  linear_combination 3 * hD

lemma frob_rotM (a b : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    frob (rotM a * A * (rotM b).transpose) (rotM a * A * (rotM b).transpose) = frob A A := by
  simp only [frob, Fin.sum_univ_two, rotM, Matrix.mul_apply, Matrix.transpose_apply]
  simp
  linear_combination (A 0 0 ^ 2 + A 0 1 ^ 2 + A 1 0 ^ 2 + A 1 1 ^ 2) * (cos b ^ 2 + sin b ^ 2)
    * cos_sq_add_sin_sq a + (A 0 0 ^ 2 + A 0 1 ^ 2 + A 1 0 ^ 2 + A 1 1 ^ 2) * cos_sq_add_sin_sq b

/-- `Σ_x ⟨D, ρ(x)⟩_F = 0`. -/
lemma sum_frob_rho (D : Matrix (Fin 2) (Fin 2) ℝ) : ∑ x, frob D (rho x) = 0 := by
  simp only [frob]
  rw [sum_comm]
  refine sum_eq_zero fun k _ ↦ ?_
  rw [sum_comm]
  refine sum_eq_zero fun l _ ↦ ?_
  rw [← mul_sum, rho_sum, mul_zero]

/-- The sign character of `S₃` as a real function. -/
def sgnS3 (x : S3) : ℝ := if x.IsSwap then -1 else 1

/-- `Σ_x sgn(x) ⟨D, ρ(x)⟩_F = 0`. -/
lemma sum_sgn_frob_rho (D : Matrix (Fin 2) (Fin 2) ℝ) : ∑ x, sgnS3 x * frob D (rho x) = 0 := by
  have hsplit : ∀ a : S3 → ℝ, ∑ x, sgnS3 x * a x
      = ∑ x, a x - 2 * ∑ x ∈ Finset.univ.filter (fun g : S3 ↦ g.IsSwap), a x := by
    intro a
    rw [Finset.sum_filter, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun x _ ↦ by unfold sgnS3; split_ifs <;> ring
  rw [hsplit, sum_frob_rho]
  have : ∑ x ∈ Finset.univ.filter (fun g : S3 ↦ g.IsSwap), frob D (rho x) = 0 := by
    simp only [frob]
    rw [sum_comm]
    refine sum_eq_zero fun k _ ↦ ?_
    rw [sum_comm]
    refine sum_eq_zero fun l _ ↦ ?_
    rw [← mul_sum, rho_sum_swap, mul_zero]
  rw [this]; ring

/-- `slotLR` fixes the trivial part of `g`. -/
lemma sum_slotLR (L R : Matrix (Fin 2) (Fin 2) ℝ) (g : S3 → ℝ) :
    ∑ x, slotLR L R g x = ∑ x, g x := by
  simp only [slotLR, sum_add_distrib, sum_frob_rho, add_zero]

/-- `slotLR` fixes the sign part of `g`. -/
lemma sum_sgn_slotLR (L R : Matrix (Fin 2) (Fin 2) ℝ) (g : S3 → ℝ) :
    ∑ x, sgnS3 x * slotLR L R g x = ∑ x, sgnS3 x * g x := by
  simp only [slotLR, mul_add, sum_add_distrib, sum_sgn_frob_rho, add_zero]

/-! ### The frame map -/

/-- The left angle on slot `k`: `α` on `u` and `w` (and `ε`), `0` on `v`. -/
def frameA (α : ℝ) (k : Fin 3) : ℝ := if k = 1 then 0 else α
/-- The right angle on slot `k`: `β` on `v` and `w` (and `ε`), `0` on `u`. -/
def frameB (β : ℝ) (k : Fin 3) : ℝ := if k = 0 then 0 else β

lemma frameA_add (α α' : ℝ) (k : Fin 3) : frameA α k + frameA α' k = frameA (α + α') k := by
  unfold frameA; split_ifs <;> ring
lemma frameB_add (β β' : ℝ) (k : Fin 3) : frameB β k + frameB β' k = frameB (β + β') k := by
  unfold frameB; split_ifs <;> ring
@[simp] lemma frameA_zero (k : Fin 3) : frameA 0 k = 0 := by unfold frameA; split_ifs <;> rfl
@[simp] lemma frameB_zero (k : Fin 3) : frameB 0 k = 0 := by unfold frameB; split_ifs <;> rfl

/-- The slot map of slot `k`: `A ↦ R_α A` (`u`), `A ↦ A R_βᵀ` (`v`), `A ↦ R_α A R_βᵀ` (`w`, `ε`). -/
def frameSlot (α β : ℝ) (k : Fin 3) : (S3 → ℝ) → S3 → ℝ :=
  slotLR (rotM (frameA α k)) (rotM (frameB β k))

/-- The std matrix of a slot transforms as `A ↦ R(frameA α k) A R(frameB β k)ᵀ`. -/
theorem stdMat_frameSlot (α β : ℝ) (k : Fin 3) (g : S3 → ℝ) :
    stdMat (frameSlot α β k g) = rotM (frameA α k) * stdMat g * (rotM (frameB β k)).transpose :=
  stdMat_slotLR _ _ g

/-- The trivial part of every slot is fixed. -/
theorem sum_frameSlot (α β : ℝ) (k : Fin 3) (g : S3 → ℝ) :
    ∑ x, frameSlot α β k g x = ∑ x, g x := sum_slotLR _ _ g

/-- The sign part of every slot is fixed. -/
theorem sum_sgn_frameSlot (α β : ℝ) (k : Fin 3) (g : S3 → ℝ) :
    ∑ x, sgnS3 x * frameSlot α β k g x = ∑ x, sgnS3 x * g x := sum_sgn_slotLR _ _ g

/-- The frame map on coordinate functions (the `ε_j` use the `w`-slot action). -/
def frameF (α β : ℝ) (f : ExtIdx → ℝ) : ExtIdx → ℝ
  | Sum.inl (i, k, g) => frameSlot α β k (fun g' ↦ f (Sum.inl (i, k, g'))) g
  | Sum.inr (j, g) => frameSlot α β 2 (fun g' ↦ f (Sum.inr (j, g'))) g

lemma frameF_w (α β : ℝ) (f : ExtIdx → ℝ) (j : Fin 5) (g : S3) (τ : Fin 3) :
    frameF α β f (wIdx j g τ) = frameSlot α β 2 (fun g' ↦ f (wIdx j g' τ)) g := by
  fin_cases τ <;> rfl

lemma frameF_add (α β : ℝ) (f f' : ExtIdx → ℝ) :
    frameF α β (f + f') = frameF α β f + frameF α β f' := by
  funext x
  rcases x with ⟨i, k, g⟩ | ⟨j, g⟩ <;> simp only [frameF, frameSlot, Pi.add_apply] <;>
    exact slotLR_add _ _ _ _ _

lemma frameF_smul (α β : ℝ) (r : ℝ) (f : ExtIdx → ℝ) :
    frameF α β (r • f) = r • frameF α β f := by
  funext x
  rcases x with ⟨i, k, g⟩ | ⟨j, g⟩ <;> simp only [frameF, frameSlot, Pi.smul_apply, smul_eq_mul] <;>
    exact slotLR_smul _ _ _ _ _

lemma frameF_frameF (α β α' β' : ℝ) (f : ExtIdx → ℝ) :
    frameF α β (frameF α' β' f) = frameF (α + α') (β + β') f := by
  funext x
  rcases x with ⟨i, k, g⟩ | ⟨j, g⟩ <;>
    simp only [frameF, frameSlot, slotLR_slotLR, rotM_mul, frameA_add, frameB_add]

lemma frameF_zero (f : ExtIdx → ℝ) : frameF 0 0 f = f := by
  funext x
  rcases x with ⟨i, k, g⟩ | ⟨j, g⟩ <;> simp only [frameF, frameSlot, frameA_zero, frameB_zero,
    rotM_zero, slotLR_one]

lemma sum_sq_frameF (α β : ℝ) (f : ExtIdx → ℝ) : ∑ x, frameF α β f x ^ 2 = ∑ x, f x ^ 2 := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  refine congrArg₂ (· + ·) ?_ ?_
  · simp only [Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun k _ ↦ ?_
    exact sum_sq_slotLR _ _ (frob_rotM _ _) _
  · simp only [Fintype.sum_prod_type]
    refine sum_congr rfl fun j _ ↦ ?_
    exact sum_sq_slotLR _ _ (frob_rotM _ _) _

/-- **The frame map commutes with the pair rotation.** -/
lemma frameF_pairRotF (α β : ℝ) (s : Fin 5 → ℝ) (f : ExtIdx → ℝ) :
    frameF α β (pairRotF s f) = pairRotF s (frameF α β f) := by
  funext x
  induction x using extIdx_cases with
  | huv j σ k g hk =>
    rw [pairRotF_uv _ _ _ _ hk]
    simp only [frameF, frameSlot, pairRotF_uv _ _ _ _ hk]
    exact slotLR_sum _ _ _ _ _
  | hw j g τ =>
    rw [pairRotF_w, frameF_w]
    simp only [pairRotF_w, frameF_w]
    exact slotLR_sum _ _ _ _ _

/-- The frame map as a linear map. -/
def frameMapL (α β : ℝ) : ExtE →ₗ[ℝ] ExtE where
  toFun θ := WithLp.toLp 2 (frameF α β θ.ofLp)
  map_add' θ h := by simp [frameF_add]
  map_smul' r θ := by simp [frameF_smul]

/-- **The frame map** `L(α, β)`: on each slot function `g : S₃ → ℝ` it acts through the std matrix
`A(g) = (1/3) Σ_x g(x) ρ(x)` (the trivial and sign parts are fixed), by `A ↦ R_α A` on the
`u`-slots, `A ↦ A R_βᵀ` on the `v`-slots and `A ↦ R_α A R_βᵀ` on the `w`-slots and every `ε_j`. -/
def frameMap (α β : ℝ) : ExtE ≃ₗᵢ[ℝ] ExtE where
  toLinearEquiv := LinearEquiv.ofLinearMap (frameMapL α β) (frameMapL (-α) (-β))
    (by ext1 θ; simp [frameMapL, frameF_frameF, frameF_zero])
    (by ext1 θ; simp [frameMapL, frameF_frameF, frameF_zero])
  norm_map' θ := by
    show ‖frameMapL α β θ‖ = ‖θ‖
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    exact congrArg _ (sum_sq_frameF α β θ.ofLp)

lemma frameMap_apply (α β : ℝ) (θ : ExtE) (x : ExtIdx) :
    frameMap α β θ x = frameF α β θ.ofLp x := rfl

/-- `L` is a group homomorphism in its angles. -/
theorem frameMap_frameMap (α β α' β' : ℝ) (θ : ExtE) :
    frameMap α β (frameMap α' β' θ) = frameMap (α + α') (β + β') θ := by
  simp [frameMap, frameMapL, frameF_frameF]

theorem frameMap_zero (θ : ExtE) : frameMap 0 0 θ = θ := by
  simp [frameMap, frameMapL, frameF_zero]

/-- **`L(α, β)` commutes with `M̂(s)`.** -/
theorem frameMap_pairRot (α β : ℝ) (s : Fin 5 → ℝ) (θ : ExtE) :
    frameMap α β (pairRot s θ) = pairRot s (frameMap α β θ) := by
  simp [frameMap, frameMapL, pairRot, pairRotL, frameF_pairRotF]

/-! ## 7. The slice `ε = 0` -/

theorem logitExt_extEmb (θ : Param S3 10) (a b c : S3) :
    logitExt (extEmb θ) a b c = logit .quad θ a b c := by
  rw [logitExt_eq, logit, sum_fin10]
  refine sum_congr rfl fun j _ ↦ ?_
  simp only [pairTri, ptri, zE, uE, vE, wE, eE, extEmb_inl, extEmb_inr, Fin.sum_univ_two,
    Activation.fn_quad, u, v, w]
  ring

theorem D1ext_extEmb (θ h : Param S3 10) (a b c : S3) :
    D1ext (extEmb θ) (extEmb h) a b c = logitD1 θ h a b c := by
  rw [D1ext, logitD1, sum_fin10]
  refine sum_congr rfl fun j _ ↦ ?_
  simp only [pairTri, ptri, zE, uE, vE, wE, eE, extEmb_inl, extEmb_inr, Fin.sum_univ_two, u, v, w]
  ring

theorem D2ext_extEmb (θ h : Param S3 10) (a b c : S3) :
    D2ext (extEmb θ) (extEmb h) a b c = logitD2 θ h a b c := by
  rw [D2ext, logitD2, sum_fin10]
  refine sum_congr rfl fun j _ ↦ ?_
  simp only [pairTri, ptri, zE, uE, vE, wE, eE, extEmb_inl, extEmb_inr, Fin.sum_univ_two, u, v, w]
  ring

theorem marginExt_extEmb (θ : Param S3 10) p c : marginExt (extEmb θ) p c = margin θ p c := by
  simp only [marginExt, margin, logitVec, logitExt_extEmb]

theorem marginD1Ext_extEmb (θ h : Param S3 10) p c :
    marginD1Ext (extEmb θ) (extEmb h) p c = marginD1 θ h p c := by
  simp only [marginD1Ext, marginD1, D1ext_extEmb]

theorem marginD2Ext_extEmb (θ h : Param S3 10) p c :
    marginD2Ext (extEmb θ) (extEmb h) p c = marginD2 θ h p c := by
  simp only [marginD2Ext, marginD2, D2ext_extEmb]

/-- **Slice identity**: on `ε = 0` the extended second variation is the true one. -/
theorem QformExt_extEmb (μ₀ C : ℝ) (A : Finset ((S3 × S3) × S3)) (θ h : Param S3 10) :
    QformExt μ₀ C A (extEmb θ) (extEmb h) = Qform μ₀ C A θ h := by
  simp only [QformExt, Qform, marginD1Ext_extEmb, marginD2Ext_extEmb, LinearIsometry.norm_map]

/-! ## 8. The family in the extended space -/

/-- The family with free angles: `famG α β t` has `p_j = e(α + jπ/5)`, `r_j = e(β + 3jπ/5)`,
`q_{j,s} = e(t_j + sπ/2)`; `fam p = famG (p 0) (p 1) (tvec p)`. -/
def famG (α β : ℝ) (t : Fin 5 → ℝ) : Param S3 10 :=
  WithLp.toLp 2 fun x ↦ (![κ * bil (pvec α (pairIdx x.1).1) (rho x.2.2)
      (qvec (t (pairIdx x.1).1) (pairIdx x.1).2),
    κ * bil (qvec (t (pairIdx x.1).1) (pairIdx x.1).2) (rho x.2.2) (rvec β (pairIdx x.1).1),
    κ * bil (pvec α (pairIdx x.1).1) (rho x.2.2) (rvec β (pairIdx x.1).1)] : Fin 3 → ℝ) x.2.1

/-- The pair angles `t_j = p_{j+2}`. -/
def tvec (p : EuclideanSpace ℝ (Fin 7)) : Fin 5 → ℝ := fun j ↦ p (tIdx j)

lemma fam_eq_famG (p : EuclideanSpace ℝ (Fin 7)) : fam p = famG (p 0) (p 1) (tvec p) := rfl

lemma frob_famG_aux (a b x y : ℝ) (X : Matrix (Fin 2) (Fin 2) ℝ) :
    frob (rotM a * (κ • Matrix.vecMulVec (ev x) (ev y)) * (rotM b).transpose) X
      = κ * bil (ev (a + x)) X (ev (b + y)) := by
  simp only [frob, bil, Fin.sum_univ_two, Matrix.mul_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, Matrix.transpose_apply, rotM, ev, cos_add, sin_add, smul_eq_mul]
  simp
  ring

lemma bil_eq_frob (P Q : Fin 2 → ℝ) (X : Matrix (Fin 2) (Fin 2) ℝ) :
    κ * bil P X Q = frob (κ • Matrix.vecMulVec P Q) X := by
  simp only [frob, bil, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

/-- **The frame action on the family.** -/
theorem frameMap_famG (α β α' β' : ℝ) (t : Fin 5 → ℝ) :
    frameMap α β (extEmb (famG α' β' t)) = extEmb (famG (α + α') (β + β') t) := by
  ext x
  rcases x with ⟨i, k, g⟩ | ⟨j, g⟩
  · rw [frameMap_apply]
    simp only [frameF, frameSlot]
    fin_cases k
    · have : (fun g' ↦ (extEmb (famG α' β' t)).ofLp (Sum.inl (i, 0, g'))) = fun g' ↦
          frob (κ • Matrix.vecMulVec (pvec α' (pairIdx i).1) (qvec (t (pairIdx i).1)
            (pairIdx i).2)) (rho g') := by
        funext g'; rw [← bil_eq_frob]; rfl
      simp only [Fin.zero_eta, this, slotLR_frob]
      rw [pvec, qvec, frob_famG_aux]
      simp [famG, frameA, frameB, pvec, qvec, add_assoc]
    · have : (fun g' ↦ (extEmb (famG α' β' t)).ofLp (Sum.inl (i, 1, g'))) = fun g' ↦
          frob (κ • Matrix.vecMulVec (qvec (t (pairIdx i).1) (pairIdx i).2)
            (rvec β' (pairIdx i).1)) (rho g') := by
        funext g'; rw [← bil_eq_frob]; rfl
      simp only [Fin.mk_one, this, slotLR_frob]
      rw [rvec, qvec, frob_famG_aux]
      simp [famG, frameA, frameB, rvec, qvec, add_assoc]
    · have : (fun g' ↦ (extEmb (famG α' β' t)).ofLp (Sum.inl (i, 2, g'))) = fun g' ↦
          frob (κ • Matrix.vecMulVec (pvec α' (pairIdx i).1) (rvec β' (pairIdx i).1)) (rho g') := by
        funext g'; rw [← bil_eq_frob]; rfl
      simp only [Fin.reduceFinMk, this, slotLR_frob]
      rw [rvec, pvec, frob_famG_aux]
      simp [famG, frameA, frameB, rvec, pvec, add_assoc]
  · rw [frameMap_apply]
    simp only [frameF, frameSlot]
    exact congrFun (slotLR_zero _ _) g

lemma Wcoef_sum_diag (t W : ℝ) (τ : Fin 3) :
    ∑ υ, Wcoef t τ υ * (![W, W, 0] : Fin 3 → ℝ) υ = (![W, W, 0] : Fin 3 → ℝ) τ := by
  fin_cases τ <;> simp [Fin.sum_univ_three, Wcoef]
  · linear_combination W * cos_sq_add_sin_sq t
  · linear_combination W * cos_sq_add_sin_sq t

/-- **The pair rotation on the family** (the sign convention `σ t = −t`). -/
theorem pairRot_famG (α β : ℝ) (t t' : Fin 5 → ℝ) :
    pairRot (fun j ↦ -t j) (extEmb (famG α β t')) = extEmb (famG α β (fun j ↦ t j + t' j)) := by
  ext x
  rw [pairRot_apply]
  induction x using extIdx_cases with
  | huv j σ k g hk =>
    rw [pairRotF_uv _ _ _ _ hk]
    fin_cases k
    · fin_cases σ <;> simp [famG, Fin.sum_univ_two, rotM, qvec, ev, bil, cos_add, sin_add] <;> ring
    · fin_cases σ <;> simp [famG, Fin.sum_univ_two, rotM, qvec, ev, bil, cos_add, sin_add] <;> ring
    · exact absurd rfl hk
  | hw j g τ =>
    rw [pairRotF_w]
    have hw : ∀ υ, (extEmb (famG α β t')).ofLp (wIdx j g υ) = (![κ * bil (pvec α j) (rho g)
        (rvec β j), κ * bil (pvec α j) (rho g) (rvec β j), 0] : Fin 3 → ℝ) υ := by
      intro υ; fin_cases υ <;> simp [wIdx, famG]
    have hw' : (extEmb (famG α β (fun j ↦ t j + t' j))).ofLp (wIdx j g τ) = (![κ * bil (pvec α j)
        (rho g) (rvec β j), κ * bil (pvec α j) (rho g) (rvec β j), 0] : Fin 3 → ℝ) τ := by
      fin_cases τ <;> simp [wIdx, famG]
    simp only [hw, hw', Wcoef_sum_diag]

/-- The base point `x₀ = ι(Φ(0))` of the extended model. -/
def x₀E : ExtE := extEmb (fam 0)

lemma x₀E_eq : x₀E = extEmb (famG 0 0 0) := by
  rw [x₀E, fam_eq_famG]
  rfl

/-- **The convention check**: `ι(Φ(p)) = M̂(−t) L(α, β) x₀`, `p = (α, β, t₀, …, t₄)`. -/
theorem extEmb_fam (p : EuclideanSpace ℝ (Fin 7)) :
    extEmb (fam p) = pairRot (fun j ↦ -tvec p j) (frameMap (p 0) (p 1) x₀E) := by
  rw [x₀E_eq, frameMap_famG, pairRot_famG, fam_eq_famG]
  simp

theorem extEmb_fam_add (p q : EuclideanSpace ℝ (Fin 7)) :
    extEmb (fam (p + q)) = pairRot (fun j ↦ -tvec p j) (frameMap (p 0) (p 1) (extEmb (fam q))) := by
  rw [fam_eq_famG q, frameMap_famG, pairRot_famG, fam_eq_famG]
  congr 2

/-! ## 9. Tangent vectors -/

/-- **Transport of the tangent space**: `ι(DΦ(p) v) = M̂(−t) L(α, β) ι(DΦ(0) v)`. -/
theorem extEmb_famD (p v : EuclideanSpace ℝ (Fin 7)) :
    extEmb (famD p v)
      = pairRot (fun j ↦ -tvec p j) (frameMap (p 0) (p 1) (extEmb (famD 0 v))) := by
  set Lp : ExtE ≃ₗᵢ[ℝ] ExtE := (frameMap (p 0) (p 1)).trans (pairRot (fun j ↦ -tvec p j))
  set ιC : Param S3 10 →L[ℝ] ExtE := extEmb.toContinuousLinearMap
  have h0 : HasFDerivAt fam (famD p) (p + 0) := by simpa using hasFDerivAt_famD p
  have h1 : HasFDerivAt (fun q ↦ extEmb (fam (p + q))) (ιC.comp ((famD p).comp
      (ContinuousLinearMap.id ℝ _))) 0 :=
    ιC.hasFDerivAt.comp (0 : EuclideanSpace ℝ (Fin 7))
      (h0.comp (0 : EuclideanSpace ℝ (Fin 7)) ((hasFDerivAt_id _).const_add p))
  have h2 : HasFDerivAt (fun q ↦ Lp (extEmb (fam q)))
      ((Lp.toContinuousLinearEquiv : ExtE →L[ℝ] ExtE).comp (ιC.comp (famD 0))) 0 :=
    (Lp.toContinuousLinearEquiv : ExtE →L[ℝ] ExtE).hasFDerivAt.comp _
      (ιC.hasFDerivAt.comp _ (hasFDerivAt_famD 0))
  have heq : (fun q ↦ extEmb (fam (p + q))) = fun q ↦ Lp (extEmb (fam q)) := by
    funext q; rw [extEmb_fam_add]; rfl
  rw [heq] at h1
  have := congrArg (fun T : EuclideanSpace ℝ (Fin 7) →L[ℝ] ExtE ↦ T v) (h1.unique h2)
  simpa [Lp, ιC] using this

lemma hasDerivAt_ev {f : ℝ → ℝ} {f' τ₀ : ℝ} (hf : HasDerivAt f f' τ₀) (l : Fin 2) :
    HasDerivAt (fun τ ↦ ev (f τ) l) (f' * ev (f τ₀ + π / 2) l) τ₀ := by
  fin_cases l
  · simp only [ev, Fin.zero_eta, Matrix.cons_val_zero, cos_add_pi_div_two]
    convert hf.cos using 1; ring
  · simp only [ev, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, sin_add_pi_div_two]
    convert hf.sin using 1; ring

lemma hasDerivAt_bil {P Q : ℝ → Fin 2 → ℝ} {P' Q' : Fin 2 → ℝ} {τ₀ : ℝ}
    (hP : ∀ k, HasDerivAt (fun τ ↦ P τ k) (P' k) τ₀)
    (hQ : ∀ l, HasDerivAt (fun τ ↦ Q τ l) (Q' l) τ₀) (X : Matrix (Fin 2) (Fin 2) ℝ) :
    HasDerivAt (fun τ ↦ bil (P τ) X (Q τ)) (bil P' X (Q τ₀) + bil (P τ₀) X Q') τ₀ := by
  have h := HasDerivAt.sum (u := Finset.univ) fun k _ ↦ HasDerivAt.sum (u := Finset.univ)
    fun l _ ↦ ((hP k).mul_const (X k l)).mul (hQ l)
  convert h using 1
  · funext τ; simp [bil, Finset.sum_apply]
  simp only [bil, ← sum_add_distrib]

lemma hasDerivAt_line (p v : EuclideanSpace ℝ (Fin 7)) (m : Fin 7) (c : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ (p + τ • v) m + c) (v m) 0 := by
  have : (fun τ : ℝ ↦ (p + τ • v) m + c) = fun τ ↦ (p m + c) + τ * v m := by
    funext τ; simp; ring
  rw [this]
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v m)).const_add (p m + c)

/-- The explicit derivative `DΦ(p) v` (`e(x)' = e(x + π/2)`). -/
def famDir (p v : EuclideanSpace ℝ (Fin 7)) : Param S3 10 :=
  WithLp.toLp 2 fun x ↦
    (![κ * (v 0 * bil (ev (p 0 + ((pairIdx x.1).1 : ℕ) * π / 5 + π / 2)) (rho x.2.2)
          (qvec (p (tIdx (pairIdx x.1).1)) (pairIdx x.1).2)
        + v (tIdx (pairIdx x.1).1) * bil (pvec (p 0) (pairIdx x.1).1) (rho x.2.2)
          (ev (p (tIdx (pairIdx x.1).1) + ((pairIdx x.1).2 : ℕ) * π / 2 + π / 2))),
      κ * (v (tIdx (pairIdx x.1).1) * bil (ev (p (tIdx (pairIdx x.1).1)
          + ((pairIdx x.1).2 : ℕ) * π / 2 + π / 2)) (rho x.2.2) (rvec (p 1) (pairIdx x.1).1)
        + v 1 * bil (qvec (p (tIdx (pairIdx x.1).1)) (pairIdx x.1).2) (rho x.2.2)
          (ev (p 1 + 3 * ((pairIdx x.1).1 : ℕ) * π / 5 + π / 2))),
      κ * (v 0 * bil (ev (p 0 + ((pairIdx x.1).1 : ℕ) * π / 5 + π / 2)) (rho x.2.2)
          (rvec (p 1) (pairIdx x.1).1)
        + v 1 * bil (pvec (p 0) (pairIdx x.1).1) (rho x.2.2)
          (ev (p 1 + 3 * ((pairIdx x.1).1 : ℕ) * π / 5 + π / 2)))] : Fin 3 → ℝ) x.2.1

lemma bil_smul_left (r : ℝ) (P Q : Fin 2 → ℝ) (X : Matrix (Fin 2) (Fin 2) ℝ) :
    bil (fun k ↦ r * P k) X Q = r * bil P X Q := by
  simp only [bil, mul_sum]; exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

lemma bil_smul_right (r : ℝ) (P Q : Fin 2 → ℝ) (X : Matrix (Fin 2) (Fin 2) ℝ) :
    bil P X (fun k ↦ r * Q k) = r * bil P X Q := by
  simp only [bil, mul_sum]; exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

/-- **The derivative of the family, explicitly**: `DΦ(p) v = famDir p v`. -/
theorem famD_eq_famDir (p v : EuclideanSpace ℝ (Fin 7)) : famD p v = famDir p v := by
  ext x
  obtain ⟨i, k, g⟩ := x
  have hl : HasDerivAt (fun τ : ℝ ↦ p + τ • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  have h0 : HasFDerivAt fam (famD p) (p + (0 : ℝ) • v) := by simpa using hasFDerivAt_famD p
  have hD := (EuclideanSpace.proj (i, k, g) : Param S3 10 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
    (0 : ℝ) (h0.comp_hasDerivAt (0 : ℝ) hl)
  simp only [Function.comp_def, EuclideanSpace.coe_proj] at hD
  refine hD.unique ?_
  have hα := hasDerivAt_ev (hasDerivAt_line p v 0 (((pairIdx i).1 : ℕ) * π / 5))
  have hβ := hasDerivAt_ev (hasDerivAt_line p v 1 (3 * ((pairIdx i).1 : ℕ) * π / 5))
  have ht := hasDerivAt_ev (hasDerivAt_line p v (tIdx (pairIdx i).1) (((pairIdx i).2 : ℕ) * π / 2))
  simp only [zero_smul, add_zero] at hα hβ ht
  fin_cases k
  · have := (hasDerivAt_bil hα ht (rho g)).const_mul κ
    refine HasDerivAt.congr_deriv this ?_
    simp only [famDir, PiLp.toLp_apply, Fin.zero_eta, Matrix.cons_val_zero,
      zero_smul, add_zero, bil_smul_left, bil_smul_right, pvec, qvec]
  · have := (hasDerivAt_bil ht hβ (rho g)).const_mul κ
    refine HasDerivAt.congr_deriv this ?_
    simp only [famDir, PiLp.toLp_apply, Fin.mk_one, Matrix.cons_val_one,
      Matrix.cons_val_zero, zero_smul, add_zero, bil_smul_left, bil_smul_right, rvec, qvec]
  · have := (hasDerivAt_bil hα hβ (rho g)).const_mul κ
    refine HasDerivAt.congr_deriv this ?_
    simp only [famDir, PiLp.toLp_apply, Fin.reduceFinMk, Matrix.cons_val,
      zero_smul, add_zero, bil_smul_left, bil_smul_right, rvec, pvec]

/-- **The seven tangent vectors** at `x₀`: `T_k = ι(DΦ(0) e_k)`, explicitly `ι(famDir 0 e_k)`
(`k = 0`: `α`, `k = 1`: `β`, `k = 2 + j`: `t_j`). -/
def Tvec (k : Fin 7) : ExtE := extEmb (famDir 0 (EuclideanSpace.single k 1))

theorem Tvec_eq (k : Fin 7) : Tvec k = extEmb (famD 0 (EuclideanSpace.single k 1)) := by
  rw [Tvec, famD_eq_famDir]

/-- The fixed normal space `N_ext = span(x₀, T₀)^⟂` of the extended model. -/
def NE : Set ExtE := {y | inner ℝ x₀E y = 0 ∧ ∀ k, inner ℝ (Tvec k) y = 0}

/-! ## 10. Transport of the normal space and Prop. R -/

/-- **Transport of the normal space.** If `h ⟂ Φ(p)` and `h ⟂ range DΦ(p)`, then
`y = L(α,β)⁻¹ M̂(−t)⁻¹ ι(h)` lies in the fixed normal space `N_ext` and `‖y‖ = ‖h‖`. -/
theorem normal_transport (p : EuclideanSpace ℝ (Fin 7)) (h : Param S3 10)
    (hθ : inner ℝ (fam p) h = 0) (hT : ∀ v, inner ℝ h (famD p v) = 0) :
    (frameMap (p 0) (p 1)).symm ((pairRot (fun j ↦ -tvec p j)).symm (extEmb h)) ∈ NE ∧
      ‖(frameMap (p 0) (p 1)).symm ((pairRot (fun j ↦ -tvec p j)).symm (extEmb h))‖ = ‖h‖ := by
  set M := pairRot (fun j ↦ -tvec p j)
  set F := frameMap (p 0) (p 1)
  set y := F.symm (M.symm (extEmb h))
  have hy : M (F y) = extEmb h := by simp [y]
  have key : ∀ z : ExtE, inner ℝ z y = inner ℝ (M (F z)) (extEmb h) := fun z ↦ by
    rw [← hy, LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.inner_map_map]
  have e1 : M (F x₀E) = extEmb (fam p) := (extEmb_fam p).symm
  have e2 : ∀ k, M (F (Tvec k)) = extEmb (famD p (EuclideanSpace.single k 1)) := fun k ↦ by
    rw [Tvec_eq]; exact (extEmb_famD p _).symm
  refine ⟨⟨?_, fun k ↦ ?_⟩, ?_⟩
  · rw [key, e1, inner_extEmb, hθ]
  · rw [key, e2, inner_extEmb, real_inner_comm, hT]
  · simp [y]

/-- **The certified extended-model statement** (what Theorem U's certificate verifies):
`QformExt(L x₀; L y) ≥ m₀ ‖y‖²` on the fixed normal space, for all frame angles. -/
def ExtPos (C m₀ : ℝ) : Prop :=
  ∀ α β : ℝ, ∀ y ∈ NE,
    m₀ * ‖y‖ ^ 2 ≤ QformExt (1 / (9 * κ)) C Afam (frameMap α β x₀E) (frameMap α β y)

/-- **Prop. R** (the reduction `𝕋⁷ → 𝕋²`), with the constant kept: the extended-model statement
with constant `m₀` implies the certified bound `S3SOSCNBound C m₀` on the true model. -/
theorem S3SOSCNBound_of_ExtPos {C m₀ : ℝ} (h : ExtPos C m₀) : S3SOSCNBound C m₀ := by
  intro p n hn hT
  obtain ⟨hyN, hny⟩ := normal_transport p n hn hT
  set M := pairRot (fun j ↦ -tvec p j)
  set F := frameMap (p 0) (p 1)
  set y := F.symm (M.symm (extEmb n))
  have hy : M (F y) = extEmb n := by simp [y]
  have e1 : M (F x₀E) = extEmb (fam p) := (extEmb_fam p).symm
  have := h (p 0) (p 1) y hyN
  rw [← QformExt_pairRot _ _ _ (fun j ↦ -tvec p j)] at this
  change m₀ * ‖y‖ ^ 2 ≤ QformExt _ C Afam (M (F x₀E)) (M (F y)) at this
  rwa [e1, hy, QformExt_extEmb, hny] at this

/-- **Prop. R** (the reduction `𝕋⁷ → 𝕋²`): the extended-model statement implies the certified
statement `S3SOSCN C` on the true model. -/
theorem S3SOSCN_of_ExtPos {C m₀ : ℝ} (hm : 0 < m₀) (h : ExtPos C m₀) : S3SOSCN C :=
  ⟨m₀, hm, S3SOSCNBound_of_ExtPos h⟩

/-! ## 11. The trigonometric structure of the frame map (for Prop. F′) -/

/-- `J = [[0, −1], [1, 0]]`, so that `R(a) = cos a · 1 + sin a · J`. -/
def Jmat : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]

/-- The nine monomials `1, cos α, sin α, cos β, sin β, cos α cos β, cos α sin β, sin α cos β,
sin α sin β`. -/
def frameMono (m : Fin 9) (α β : ℝ) : ℝ :=
  (![1, cos α, sin α, cos β, sin β, cos α * cos β, cos α * sin β, sin α * cos β, sin α * sin β] :
    Fin 9 → ℝ) m

/-- The generic slot operator `g ↦ c g + ⟨P A(g) Qᵀ, ρ(·)⟩_F` (independent of `α, β`). -/
def slotGen (c : ℝ) (P Q : Matrix (Fin 2) (Fin 2) ℝ) (g : S3 → ℝ) : S3 → ℝ :=
  fun x ↦ c * g x + frob (P * stdMat g * Q.transpose) (rho x)

/-- The scalar coefficient of the `m`-th slot operator. -/
def coefC (m : Fin 9) : ℝ := if m = 0 then 1 else 0

/-- The left matrix of the `m`-th slot operator on slot `k` (`ε` uses `k = 2`). -/
def coefP (m : Fin 9) (k : Fin 3) : Matrix (Fin 2) (Fin 2) ℝ :=
  (![-1, if k = 0 then 1 else 0, if k = 0 then Jmat else 0, if k = 1 then 1 else 0,
    if k = 1 then 1 else 0, if k = 2 then 1 else 0, if k = 2 then 1 else 0,
    if k = 2 then Jmat else 0, if k = 2 then Jmat else 0] : Fin 9 → Matrix (Fin 2) (Fin 2) ℝ) m

/-- The right matrix of the `m`-th slot operator. -/
def coefQ (m : Fin 9) : Matrix (Fin 2) (Fin 2) ℝ :=
  (![1, 1, 1, 1, Jmat, 1, Jmat, 1, Jmat] : Fin 9 → Matrix (Fin 2) (Fin 2) ℝ) m

lemma rotM_eq (a : ℝ) : rotM a = cos a • (1 : Matrix (Fin 2) (Fin 2) ℝ) + sin a • Jmat := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rotM, Jmat]

lemma frob_neg_left (X Z : Matrix (Fin 2) (Fin 2) ℝ) : frob (-X) Z = -frob X Z := by
  simp only [frob, Matrix.neg_apply, neg_mul, sum_neg_distrib]

lemma frob_zero_left (Z : Matrix (Fin 2) (Fin 2) ℝ) : frob 0 Z = 0 := by
  simp [frob]

lemma frameSlot_fourier (α β : ℝ) (k : Fin 3) (g : S3 → ℝ) (x : S3) :
    frameSlot α β k g x
      = ∑ m, frameMono m α β * slotGen (coefC m) (coefP m k) (coefQ m) g x := by
  fin_cases k <;>
    simp [Fin.sum_univ_succ, frameMono, slotGen, coefC, coefP, coefQ, frameSlot, slotLR, frameA,
      frameB, rotM_eq, Matrix.add_mul, Matrix.mul_add,
      Matrix.transpose_add, Matrix.transpose_smul, frob_add_left, frob_sub_left, frob_smul_left,
      frob_neg_left, frob_zero_left, Matrix.mul_assoc] <;> ring

lemma slotGen_add (c : ℝ) (P Q : Matrix (Fin 2) (Fin 2) ℝ) (g h : S3 → ℝ) (y : S3) :
    slotGen c P Q (fun x ↦ g x + h x) y = slotGen c P Q g y + slotGen c P Q h y := by
  simp only [slotGen, stdMat_add, Matrix.mul_add, Matrix.add_mul, frob_add_left]
  ring

lemma slotGen_smul (c : ℝ) (P Q : Matrix (Fin 2) (Fin 2) ℝ) (r : ℝ) (g : S3 → ℝ) (y : S3) :
    slotGen c P Q (fun x ↦ r * g x) y = r * slotGen c P Q g y := by
  simp only [slotGen, stdMat_smul, Matrix.mul_smul, Matrix.smul_mul, frob_smul_left]
  ring

/-- The `m`-th coefficient operator on coordinate functions. -/
def frameCoefF (m : Fin 9) (f : ExtIdx → ℝ) : ExtIdx → ℝ
  | Sum.inl (i, k, g) => slotGen (coefC m) (coefP m k) (coefQ m) (fun g' ↦ f (Sum.inl (i, k, g'))) g
  | Sum.inr (j, g) => slotGen (coefC m) (coefP m 2) (coefQ m) (fun g' ↦ f (Sum.inr (j, g'))) g

lemma frameCoefF_add (m : Fin 9) (f f' : ExtIdx → ℝ) :
    frameCoefF m (f + f') = frameCoefF m f + frameCoefF m f' := by
  funext x
  rcases x with ⟨i, k, g⟩ | ⟨j, g⟩ <;> simp only [frameCoefF, Pi.add_apply] <;>
    exact slotGen_add _ _ _ _ _ _

lemma frameCoefF_smul (m : Fin 9) (r : ℝ) (f : ExtIdx → ℝ) :
    frameCoefF m (r • f) = r • frameCoefF m f := by
  funext x
  rcases x with ⟨i, k, g⟩ | ⟨j, g⟩ <;> simp only [frameCoefF, Pi.smul_apply, smul_eq_mul] <;>
    exact slotGen_smul _ _ _ _ _ _

/-- The `m`-th coefficient operator: a fixed linear map of `E`, independent of `α, β`. -/
def frameCoef (m : Fin 9) : ExtE →ₗ[ℝ] ExtE where
  toFun θ := WithLp.toLp 2 (frameCoefF m θ.ofLp)
  map_add' θ h := by simp [frameCoefF_add]
  map_smul' r θ := by simp [frameCoefF_smul]

lemma frameCoef_apply (m : Fin 9) (θ : ExtE) (x : ExtIdx) :
    frameCoef m θ x = frameCoefF m θ.ofLp x := rfl

/-- **Trigonometric structure of the frame map**: every coordinate of `L(α, β) v` is a fixed
linear combination of the nine monomials `1, cos α, sin α, cos β, sin β, cos α cos β,
cos α sin β, sin α cos β, sin α sin β`:
`L(α, β) = Σ_m frameMono m α β • frameCoef m`, with `frameCoef m` independent of `α, β`. -/
theorem frameMap_fourier (α β : ℝ) (v : ExtE) :
    frameMap α β v = ∑ m, frameMono m α β • frameCoef m v := by
  ext x
  rw [frameMap_apply]
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rcases x with ⟨i, k, g⟩ | ⟨j, g⟩ <;> exact frameSlot_fourier _ _ _ _ _

theorem frameMap_apply_fourier (α β : ℝ) (v : ExtE) (x : ExtIdx) :
    frameMap α β v x = ∑ m, frameMono m α β * frameCoef m v x := by
  rw [frameMap_fourier]
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
end O56

end MAIS05
