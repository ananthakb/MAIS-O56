module

public import MAIS05Research.O56Refute.ExtModel
public import MAIS05Research.O56Refute.FourierSOS

/-!
# O56 refutation, part 13: the certified matrix family and the final finite hypothesis

`paper/o56.tex` §8.5–8.8 (Definition 8.2, the certified matrix family; Proposition 8.3, Fourier degree, called
Prop. F′ in the Lean docstrings; Lemma 8.4, Sum of squares; Definition 8.5, `SOSCert`, whose evaluation is
Certified computation 8.6; Theorem 8.7, the uniform second-order bound, called Theorem U). This file
formalizes the last
remaining step: the hypothesis of the refutation becomes a **finite arithmetic statement** about
explicitly defined matrices.

* `Kfam α β : Matrix ExtIdx ExtIdx ℝ` (`210 × 210`) is the matrix of the extended second variation
  `h, k ↦ QbilExt(L x₀; L h, L k)` (with `μ₀ = C = 1/(9κ)`, i.e. penalty `c = 2μ₀/C = 2`), plus the
  augmentation `Σ_k T_k T_kᵀ + 3 x₀ x₀ᵀ / ‖x₀‖²`, which vanishes on the normal space `NE`.
* **Prop. F′** (`Kfam_trigPoly`): every entry of `Kfam` is a trigonometric polynomial of degree
  `≤ 6` in each of `α, β`. The coordinates of `L(α, β) v` have degree `≤ 1` (`frameMap_apply_fourier`
  and the separable products `TrigPoly2R.mul_sep`), the margin terms are trilinear (degree `≤ 3`),
  and the penalty is a product of two of them (degree `≤ 6`).
* `Kfam_qform`: on `NE`, `vᵀ Kfam(α, β) v = QformExt(L x₀; L y)`.
* `extPos_of_sos`: the SOS residual bound and a bound on the off-affine Fourier mass give `ExtPos`.
* `SOSCert`: the finite hypothesis; `not_O56_of_SOSCert`: **¬ O56** from it.
* Explicit constants (Theorem 8.7 and Corollary 8.8): `S3SOSCNBound_of_SOSCert` gives
  `λ_min(K_{μ₀}|N_p) ≥ ε₀ − η − δ`; with the certified witnesses, `uniform_bound_of_SOSCert` gives
  `m₀ = 0.2304` and `bridge_bound_of_SOSCert` gives the full-space form with `B = (m₀ + 2)/R²`.

Everything in `SOSCert` is determined by the `169` sample matrices `Kfam(2πa/13, 2πb/13)`, the
factor `Y` and three real numbers: it is checked by interval arithmetic in
`certificates/theorem-U/certify_lean_hyp.py`, which rebuilds `Kfam` from these Lean definitions.
-/

@[expose] public noncomputable section

open Finset Matrix

set_option linter.unusedSectionVars false

namespace MAIS05

namespace O56

open SOS

/-! ## 1. Separable products of one-variable trigonometric polynomials -/

lemma trigBasis_sep (k l : ℤ) (a b : ℝ) :
    trigBasis k 0 a 0 * trigBasis 0 l 0 b = trigBasis k l a b := by
  simp only [trigBasis, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- A product `f(α) g(β)` of a degree-`≤ N` polynomial in `α` and one in `β` has degree `≤ N` in each
variable (not `2N`, as the general product rule `TrigPoly2.mul` would give). -/
lemma TrigPoly2.mul_sep {N : ℕ} {f g : ℝ → ℂ} (hf : TrigPoly2 N (fun a _ ↦ f a))
    (hg : TrigPoly2 N (fun _ b ↦ g b)) : TrigPoly2 N (fun a b ↦ f a * g b) := by
  obtain ⟨c, hc⟩ := hf
  obtain ⟨d, hd⟩ := hg
  refine ⟨fun k l ↦ (∑ l' ∈ trigIdx N, c k l') * (∑ k' ∈ trigIdx N, d k' l), fun a b ↦ ?_⟩
  have e1 : f a = ∑ k ∈ trigIdx N, (∑ l' ∈ trigIdx N, c k l') * trigBasis k 0 a 0 := by
    have ha := hc a 0
    simp only at ha
    rw [ha]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [sum_mul]
    refine sum_congr rfl fun l _ ↦ ?_
    simp [trigBasis]
  have e2 : g b = ∑ l ∈ trigIdx N, (∑ k' ∈ trigIdx N, d k' l) * trigBasis 0 l 0 b := by
    have hb := hd 0 b
    simp only at hb
    rw [hb, sum_comm]
    refine sum_congr rfl fun l _ ↦ ?_
    rw [sum_mul]
    refine sum_congr rfl fun k _ ↦ ?_
    simp [trigBasis]
  show f a * g b = _
  rw [e1, e2, sum_mul_sum]
  refine sum_congr rfl fun k _ ↦ sum_congr rfl fun l _ ↦ ?_
  rw [← trigBasis_sep k l a b]
  ring

lemma TrigPoly2R.mul_sep {N : ℕ} {f g : ℝ → ℝ} (hf : TrigPoly2R N (fun a _ ↦ f a))
    (hg : TrigPoly2R N (fun _ b ↦ g b)) : TrigPoly2R N (fun a b ↦ f a * g b) :=
  (TrigPoly2.mul_sep (f := fun a ↦ (f a : ℂ)) (g := fun b ↦ (g b : ℂ)) hf hg).congr
    fun a b ↦ by push_cast; rfl

/-! ## 2. The frame map has degree `≤ 1` -/

lemma frameMono_trigPoly (m : Fin 9) : TrigPoly2R 1 (fun α β ↦ frameMono m α β) := by
  fin_cases m
  · exact (TrigPoly2R.const 1).congr fun _ _ ↦ by simp [frameMono]
  · exact TrigPoly2R.cos_fst.congr fun _ _ ↦ by simp [frameMono]
  · exact TrigPoly2R.sin_fst.congr fun _ _ ↦ by simp [frameMono]
  · exact TrigPoly2R.cos_snd.congr fun _ _ ↦ by simp [frameMono]
  · exact TrigPoly2R.sin_snd.congr fun _ _ ↦ by simp [frameMono]
  · exact (TrigPoly2R.mul_sep TrigPoly2R.cos_fst TrigPoly2R.cos_snd).congr
      fun _ _ ↦ by simp [frameMono]
  · exact (TrigPoly2R.mul_sep TrigPoly2R.cos_fst TrigPoly2R.sin_snd).congr
      fun _ _ ↦ by simp [frameMono]
  · exact (TrigPoly2R.mul_sep TrigPoly2R.sin_fst TrigPoly2R.cos_snd).congr
      fun _ _ ↦ by simp [frameMono]
  · exact (TrigPoly2R.mul_sep TrigPoly2R.sin_fst TrigPoly2R.sin_snd).congr
      fun _ _ ↦ by simp [frameMono]

/-- Every coordinate of `L(α, β) v` is a trigonometric polynomial of degree `≤ 1`. -/
lemma coord_trigPoly (v : ExtE) (x : ExtIdx) : TrigPoly2R 1 (fun α β ↦ frameMap α β v x) :=
  (TrigPoly2R.sum univ fun m _ ↦ ((frameMono_trigPoly m).const_mul (frameCoef m v x))).congr
    fun α β ↦ by rw [frameMap_apply_fourier]; exact sum_congr rfl fun _ _ ↦ mul_comm _ _

/-! ## 3. Degrees of the margin terms -/

section Degrees

variable (θ h k : ExtE)

lemma zE_trigPoly (j : Fin 5) (s : Fin 2) (a b : S3) :
    TrigPoly2R 1 (fun α β ↦ zE (frameMap α β θ) j s a b) :=
  (coord_trigPoly θ _).add (coord_trigPoly θ _)

lemma pairTri_trigPoly (j : Fin 5) (a b c : S3) :
    TrigPoly2R 3 (fun α β ↦
      pairTri (frameMap α β θ) (frameMap α β h) (frameMap α β k) j a b c) := by
  have hz := fun s ↦ zE_trigPoly θ j s a b
  have hy := fun s ↦ zE_trigPoly k j s a b
  have hw := fun s ↦ coord_trigPoly h (Sum.inl (nIdx j s, 2, c))
  have he := coord_trigPoly h (Sum.inr (j, c))
  exact ((((hz 0).mul (hw 0)).mul (hy 0)).add (((hz 1).mul (hw 1)).mul (hy 1))).add
    ((he.const_mul (√2 / 2)).mul (((hz 0).mul (hy 1)).add ((hz 1).mul (hy 0)))) |>.congr
    fun α β ↦ by simp only [pairTri, ptri, wE, eE]

lemma marginD2Bil_trigPoly (x : (S3 × S3) × S3) :
    TrigPoly2R 3 (fun α β ↦
      marginD2Bil (frameMap α β θ) (frameMap α β h) (frameMap α β k) x.1 x.2) := by
  have hD : ∀ c, TrigPoly2R 3 (fun α β ↦
      D2bil (frameMap α β θ) (frameMap α β h) (frameMap α β k) x.1.1 x.1.2 c) := fun c ↦
    TrigPoly2R.sum univ fun j _ ↦ ((pairTri_trigPoly h θ k j _ _ c).add
      (pairTri_trigPoly θ h k j _ _ c)).add (pairTri_trigPoly θ k h j _ _ c)
  exact (hD _).sub (hD _)

lemma marginD1Ext_trigPoly (x : (S3 × S3) × S3) :
    TrigPoly2R 3 (fun α β ↦ marginD1Ext (frameMap α β θ) (frameMap α β h) x.1 x.2) := by
  have hD : ∀ c, TrigPoly2R 3 (fun α β ↦
      D1ext (frameMap α β θ) (frameMap α β h) x.1.1 x.1.2 c) := fun c ↦
    TrigPoly2R.sum univ fun j _ ↦ ((pairTri_trigPoly θ θ h j _ _ c).const_mul 2).add
      (pairTri_trigPoly θ h θ j _ _ c)
  exact (hD _).sub (hD _)

lemma cD1Ext_trigPoly (A : Finset ((S3 × S3) × S3)) (x : (S3 × S3) × S3) :
    TrigPoly2R 3 (fun α β ↦ cD1Ext A (frameMap α β θ) (frameMap α β h) x) :=
  ((marginD1Ext_trigPoly θ h x).sub
    ((TrigPoly2R.sum A fun y _ ↦ marginD1Ext_trigPoly θ h y).const_mul (1 / (A.card : ℝ)))).congr
    fun α β ↦ by simp only [cD1Ext]; ring

/-- The extended second variation in the rotated frame has degree `≤ 6`. -/
lemma QbilExt_trigPoly (μ₀ C : ℝ) (A : Finset ((S3 × S3) × S3)) :
    TrigPoly2R 6 (fun α β ↦
      QbilExt μ₀ C A (frameMap α β θ) (frameMap α β h) (frameMap α β k)) :=
  (((TrigPoly2R.const (2 * inner ℝ h k)).sub
      (((TrigPoly2R.sum A fun x _ ↦ marginD2Bil_trigPoly θ h k x).const_mul (2 * μ₀)).mono
        (by norm_num))).add
    ((TrigPoly2R.sum A fun x _ ↦ (cD1Ext_trigPoly θ h A x).mul (cD1Ext_trigPoly θ k A x)).const_mul
      (2 * μ₀ / C))).congr
    fun α β ↦ by simp only [QbilExt, LinearIsometryEquiv.inner_map_map]

end Degrees

/-! ## 4. The certified matrix family -/

/-- `μ₀ = 1/(9κ)`; the certified statement is used with `C = μ₀` (penalty `2μ₀/C = 2`). -/
abbrev μ₀ : ℝ := 1 / (9 * κ)

/-- The augmentation `Σ_k T_k T_kᵀ + 3 x₀ x₀ᵀ / ‖x₀‖²` (constant; zero on `NE`). -/
def augE : Matrix ExtIdx ExtIdx ℝ :=
  Matrix.of fun i j ↦ ∑ k, Tvec k i * Tvec k j + 3 * x₀E i * x₀E j / ‖x₀E‖ ^ 2

/-- The second-variation matrix `Q(α, β)_{ij} = QbilExt(L x₀; L eᵢ, L eⱼ)`. -/
def Qmat (C α β : ℝ) : Matrix ExtIdx ExtIdx ℝ :=
  Matrix.of fun i j ↦ QbilExt μ₀ C Afam (frameMap α β x₀E)
    (frameMap α β (EuclideanSpace.single i 1)) (frameMap α β (EuclideanSpace.single j 1))

/-- **The certified matrix family** `K(α, β) = Q(α, β) + augE`, with `C = μ₀`. -/
def Kfam (α β : ℝ) : Matrix ExtIdx ExtIdx ℝ := Qmat μ₀ α β + augE

/-- **Prop. F′**: every entry of `Kfam` is a trigonometric polynomial of degree `≤ 6` in each of
`α, β`. -/
theorem Kfam_trigPoly (i j : ExtIdx) : TrigPoly2R 6 (fun α β ↦ Kfam α β i j) :=
  ((QbilExt_trigPoly x₀E (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) μ₀ μ₀ Afam).add (TrigPoly2R.const (augE i j))).congr
    fun α β ↦ by simp [Kfam, Qmat]

/-! ## 5. The quadratic form of `Kfam` on the normal space -/

lemma inner_eq_sum (a b : ExtE) : inner ℝ a b = ∑ i, a i * b i := by
  simp [PiLp.inner_apply, mul_comm]

lemma norm_sq_eq_sum (y : ExtE) : ‖y‖ ^ 2 = ∑ i, y i ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp

lemma augE_mulVec {y : ExtE} (hy : y ∈ NE) : augE *ᵥ (fun i ↦ y i) = 0 := by
  have hT : ∀ k, ∑ j, Tvec k j * y j = 0 := fun k ↦ by rw [← inner_eq_sum]; exact hy.2 k
  have hx : ∑ j, x₀E j * y j = 0 := by rw [← inner_eq_sum]; exact hy.1
  funext i
  simp only [mulVec, dotProduct, augE, Matrix.of_apply, Pi.zero_apply]
  have e : ∀ j, (∑ k, Tvec k i * Tvec k j + 3 * x₀E i * x₀E j / ‖x₀E‖ ^ 2) * y j
      = ∑ k, Tvec k i * (Tvec k j * y j) + 3 * x₀E i / ‖x₀E‖ ^ 2 * (x₀E j * y j) := fun j ↦ by
    rw [add_mul, sum_mul]
    congr 1
    · exact sum_congr rfl fun _ _ ↦ by ring
    · ring
  simp only [e, sum_add_distrib]
  rw [sum_comm, ← mul_sum]
  simp only [← mul_sum, hT, hx, mul_zero, sum_const_zero, add_zero]

/-- The coordinate expansion of `QformExt` in a rotated frame. -/
lemma QformExt_frame (C α β : ℝ) (y : ExtE) :
    QformExt μ₀ C Afam (frameMap α β x₀E) (frameMap α β y)
      = ∑ i, ∑ j, y i * y j * Qmat C α β i j := by
  have hy : y = ∑ i, y i • EuclideanSpace.single i (1 : ℝ) := by
    conv_lhs => rw [← (EuclideanSpace.basisFun ExtIdx ℝ).sum_repr y]
    simp
  rw [QformExt_eq_QbilExt]
  change QbilExtL μ₀ C Afam (frameMap α β x₀E) (frameMap α β y) (frameMap α β y) = _
  conv_lhs => rw [hy]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [QbilExtL, LinearMap.mk₂_apply, Qmat, Matrix.of_apply]
  rw [QbilExt_comm]
  ring

/-- On the normal space, `vᵀ Kfam(α, β) v` is the extended second variation in the frame `L(α, β)`. -/
theorem Kfam_qform (α β : ℝ) {y : ExtE} (hy : y ∈ NE) :
    (fun i ↦ y i) ⬝ᵥ (Kfam α β *ᵥ fun i ↦ y i)
      = QformExt μ₀ μ₀ Afam (frameMap α β x₀E) (frameMap α β y) := by
  rw [Kfam, Matrix.add_mulVec, dotProduct_add, augE_mulVec hy, dotProduct_zero, add_zero,
    QformExt_frame]
  simp only [dotProduct, mulVec, mul_sum]
  exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring

/-! ## 6. From the finite certificate to `¬ O56` -/

/-- **From the SOS data to the extended-model statement.** -/
theorem extPos_of_sos {ρ : Type} [Fintype ρ] (Y : Fin 2 × Fin 2 → Matrix ρ ExtIdx ℂ)
    (ε₀ η δ : ℝ) (hη : ∑ e ∈ box, SOS.frob (resid (khatOf Kfam) Y ε₀ e) ≤ η)
    (hδ : epsE Kfam ≤ δ) : ExtPos μ₀ (ε₀ - η - δ) := by
  intro α β y hy
  have h := fourier_sos_bound Kfam Kfam_trigPoly Y ε₀ η hη α β (fun i ↦ y i)
  rw [Kfam_qform α β hy, ← norm_sq_eq_sum] at h
  have : (ε₀ - η - δ) * ‖y‖ ^ 2 ≤ (ε₀ - η - epsE Kfam) * ‖y‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  exact this.trans h

/-- **The finite hypothesis.** Data: a factor `Y` (`|ρ| × 210` complex matrices `Y_q`,
`q ∈ {0,1}²`) and reals `ε₀, η, δ` with
1. `Σ_{e ∈ {-1,0,1}²} ‖R_e‖_F ≤ η`, where `R_e = K̂_e − ε₀[e = 0] I − Σ_{q − p = e} Y_pᴴ Y_q` and
   `K̂_e` is the `(3e₁, 3e₂)` DFT coefficient of the `13 × 13` samples of `Kfam`;
2. `Σ_{(k,l) ∈ [-6,6]², (k,l) ∉ 3·{-1,0,1}²} ‖K̂_{(k,l)}‖_F ≤ δ` (the other DFT coefficients);
3. `0 < ε₀ − η − δ`.
Every quantity is a finite expression in the samples `Kfam(2πa/13, 2πb/13)`, `a, b < 13`. -/
def SOSCert {ρ : Type} [Fintype ρ] (Y : Fin 2 × Fin 2 → Matrix ρ ExtIdx ℂ) (ε₀ η δ : ℝ) : Prop :=
  (∑ e ∈ box, SOS.frob (resid (khatOf Kfam) Y ε₀ e) ≤ η) ∧ epsE Kfam ≤ δ ∧ 0 < ε₀ - η - δ

lemma two_ninths_le_κ : 2 / 9 ≤ κ := by
  by_contra h
  replace h := not_le.mp h
  have h0 := κ_pos
  have : κ ^ 3 < (2 / 9) ^ 3 := by gcongr
  rw [κ_cube] at this
  norm_num at this

lemma μ₀_pos : 0 < μ₀ := by have := κ_pos; positivity

lemma μ₀_le_half : μ₀ ≤ 1 / 2 := by
  have := two_ninths_le_κ
  rw [μ₀, div_le_div_iff₀ (by linarith) (by norm_num)]
  linarith

/-- The certified statement on the true model, from the finite hypothesis. -/
theorem S3SOSCN_of_SOSCert {ρ : Type} [Fintype ρ] {Y : Fin 2 × Fin 2 → Matrix ρ ExtIdx ℂ}
    {ε₀ η δ : ℝ} (h : SOSCert Y ε₀ η δ) : S3SOSCN μ₀ :=
  S3SOSCN_of_ExtPos h.2.2 (extPos_of_sos Y ε₀ η δ h.1 h.2.1)

/-- **Theorem 8.7 (Theorem U), with the explicit constant**: `SOSCert Y ε₀ η δ` gives
`λ_min(K_{μ₀}(p)|N_p) ≥ ε₀ − η − δ` for every `p`. -/
theorem S3SOSCNBound_of_SOSCert {ρ : Type} [Fintype ρ] {Y : Fin 2 × Fin 2 → Matrix ρ ExtIdx ℂ}
    {ε₀ η δ : ℝ} (h : SOSCert Y ε₀ η δ) : S3SOSCNBound μ₀ (ε₀ - η - δ) :=
  S3SOSCNBound_of_ExtPos (extPos_of_sos Y ε₀ η δ h.1 h.2.1)

/-- **Theorem 8.7 (Theorem U), numerically**: with the certified witnesses of
`certificates/theorem-U/certify_lean_hyp.py` (`ε₀ = 0.2305` as the binary float
`8304637712871195 / 2⁵⁵`, `η = 5.142 · 10⁻¹²`, `δ = 1.897 · 10⁻³⁰`), `SOSCert` gives
`λ_min(K_{μ₀}(p)|N_p) ≥ m₀ = 0.2304` for every `p`. -/
theorem uniform_bound_of_SOSCert {ρ : Type} [Fintype ρ] {Y : Fin 2 × Fin 2 → Matrix ρ ExtIdx ℂ}
    (h : SOSCert Y (8304637712871195 / 2 ^ 55) (5142 / 10 ^ 15) (1897 / 10 ^ 33)) :
    S3SOSCNBound μ₀ (2304 / 10000) :=
  S3SOSCNBound_mono (by norm_num) (S3SOSCNBound_of_SOSCert h)

/-- **Corollary 8.8 (Bridge), from `SOSCert`, with explicit constants**: `m₀ = ε₀ − η − δ` and
`B = (m₀ + 2)/R²`, `R = √90 κ`. -/
theorem S3SOSCBound_of_SOSCert {ρ : Type} [Fintype ρ] {Y : Fin 2 × Fin 2 → Matrix ρ ExtIdx ℂ}
    {ε₀ η δ : ℝ} (h : SOSCert Y ε₀ η δ) :
    S3SOSCBound μ₀ (ε₀ - η - δ) ((ε₀ - η - δ + 2) / (√90 * κ) ^ 2) :=
  S3SOSCBound_of_S3SOSCNBound h.2.2 (S3SOSCNBound_of_SOSCert h)

/-- **Corollary 8.8 (Bridge), numerically**: with the certified witnesses, `C = μ₀`, `m₀ = 0.2304`,
`R = √90 κ` and `B = (m₀ + 2)/R²`. -/
theorem bridge_bound_of_SOSCert {ρ : Type} [Fintype ρ] {Y : Fin 2 × Fin 2 → Matrix ρ ExtIdx ℂ}
    (h : SOSCert Y (8304637712871195 / 2 ^ 55) (5142 / 10 ^ 15) (1897 / 10 ^ 33)) :
    S3SOSCBound μ₀ (2304 / 10000) ((2304 / 10000 + 2) / (√90 * κ) ^ 2) :=
  S3SOSCBound_of_S3SOSCNBound (by norm_num) (uniform_bound_of_SOSCert h)

/-- **Conjecture 5.6 (O56) is false**, given the finite hypothesis `SOSCert`. -/
theorem not_O56_of_SOSCert {ρ : Type} [Fintype ρ] {Y : Fin 2 × Fin 2 → Matrix ρ ExtIdx ℂ}
    {ε₀ η δ : ℝ} (h : SOSCert Y ε₀ η δ) : ¬ O56 :=
  not_O56_of_S3SOSCN μ₀_pos μ₀_le_half (S3SOSCN_of_SOSCert h)

/-- The same, width by width: `¬ O56At m τ` for every `m ≥ 10` and every `τ`. (`O56At` itself
requires `100 ≤ m` and `0 < τ`, so the content is in the range `m ≥ 100`, `τ > 0`.) -/
theorem not_O56At_of_SOSCert {ρ : Type} [Fintype ρ] {Y : Fin 2 × Fin 2 → Matrix ρ ExtIdx ℂ}
    {ε₀ η δ : ℝ} (h : SOSCert Y ε₀ η δ) {m : ℕ} (hm : 10 ≤ m) (τ : ℝ) : ¬ O56At m τ :=
  not_O56At_of_S3SOSCN μ₀_pos μ₀_le_half (S3SOSCN_of_SOSCert h) hm τ

end O56

end MAIS05
