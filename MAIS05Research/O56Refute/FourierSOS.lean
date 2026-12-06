module

public import MAIS05Research.O56Refute.TrigPoly
public import MAIS05Research.O56Refute.SOSLemma

/-!
# O56 refutation: from samples to a uniform bound (Fourier + SOS)

Let `K : ℝ → ℝ → Matrix ι ι ℝ` be a matrix family whose entries are trigonometric polynomials of
degree `≤ 6` in each variable. Its exact Fourier coefficients are the `13 × 13` DFT coefficients
`cfMat K k l` of its samples (`map_ofReal_eq_sum_dft2Mat`). Split them into:
* the *affine* modes `(3e₁, 3e₂)` with `e ∈ {−1,0,1}²`, which form the bidegree-`(1,1)` matrix
  polynomial `Kz (khatOf K)` in `z = (e^{3iα}, e^{3iβ})`;
* the remaining modes, whose total Frobenius mass is `epsE K`.

`fourier_sos_bound`: if the SOS residual of the affine part is at most `η`, then
`(ε₀ − η − epsE K)‖v‖² ≤ vᵀ K(α,β) v` for **all** `α, β`. Every quantity in the hypothesis is
determined by the `169` sample matrices `K(2πa/13, 2πb/13)` and the factor `Y`: it is a finite statement.
-/

@[expose] public noncomputable section

open Finset Matrix

set_option linter.unusedSectionVars false

namespace MAIS05

namespace O56

open SOS

variable {ι ρ : Type} [Fintype ι] [DecidableEq ι] [Fintype ρ]

/-- The exact Fourier coefficient matrices (13 × 13 DFT of the samples) of a real matrix family. -/
def cfMat (K : ℝ → ℝ → Matrix ι ι ℝ) (k l : ℤ) : Matrix ι ι ℂ :=
  dft2Mat 13 (fun a b ↦ (K a b).map ((↑) : ℝ → ℂ)) k l

/-- The affine coefficients: `Khat e = cfMat K (3 e₁) (3 e₂)`. -/
def khatOf (K : ℝ → ℝ → Matrix ι ι ℝ) (e : ℤ × ℤ) : Matrix ι ι ℂ := cfMat K (3 * e.1) (3 * e.2)

/-- The frequencies `(3e₁, 3e₂)`, `e ∈ {−1,0,1}²`. -/
def affIdx : Finset (ℤ × ℤ) := box.image fun e ↦ (3 * e.1, 3 * e.2)

/-- All other frequencies with `|k|, |l| ≤ 6`. -/
def offIdx : Finset (ℤ × ℤ) := (trigIdx 6 ×ˢ trigIdx 6).filter fun kl ↦ kl ∉ affIdx

/-- The total Frobenius mass of the non-affine Fourier coefficients. -/
def epsE (K : ℝ → ℝ → Matrix ι ι ℝ) : ℝ := ∑ kl ∈ offIdx, frob (cfMat K kl.1 kl.2)

lemma qform_add (A B : Matrix ι ι ℂ) (v : ι → ℂ) : qform (A + B) v = qform A v + qform B v := by
  simp [qform, Matrix.add_mulVec, dotProduct_add]

lemma qform_sum {κ : Type} (s : Finset κ) (A : κ → Matrix ι ι ℂ) (v : ι → ℂ) :
    qform (∑ k ∈ s, A k) v = ∑ k ∈ s, qform (A k) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [qform]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, qform_add, ih]

lemma qform_smul (c : ℂ) (A : Matrix ι ι ℂ) (v : ι → ℂ) : qform (c • A) v = c * qform A v := by
  simp [qform, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

lemma trigBasis_three (e : ℤ × ℤ) (α β : ℝ) :
    trigBasis (3 * e.1) (3 * e.2) α β
      = zmon (Complex.exp (3 * α * Complex.I), Complex.exp (3 * β * Complex.I)) e := by
  simp only [trigBasis, zmon]
  rw [← Complex.exp_intCast_mul, ← Complex.exp_intCast_mul, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma norm_trigBasis (k l : ℤ) (α β : ℝ) : ‖trigBasis k l α β‖ = 1 := by
  simp only [trigBasis]
  rw [Complex.norm_exp]
  simp

lemma prod_eq_aff_union_off :
    trigIdx 6 ×ˢ trigIdx 6 = affIdx ∪ offIdx := by
  ext ⟨k, l⟩
  constructor
  · intro h
    by_cases ha : (k, l) ∈ affIdx
    · exact mem_union_left _ ha
    · exact mem_union_right _ (mem_filter.2 ⟨h, ha⟩)
  · intro h
    rcases mem_union.1 h with h | h
    · obtain ⟨e, he, hk⟩ := mem_image.1 h
      unfold SOS.box at he
      simp only [mem_product, mem_Icc] at he
      simp only [Prod.mk.injEq] at hk
      obtain ⟨rfl, rfl⟩ := hk
      simp only [mem_product, mem_trigIdx]
      constructor <;> rw [abs_le] <;> constructor <;> push_cast <;> omega
    · exact (mem_filter.1 h).1

lemma disjoint_aff_off : Disjoint affIdx offIdx :=
  disjoint_left.2 fun _ h h' ↦ (mem_filter.1 h').2 h

lemma inj_three : Set.InjOn (fun e : ℤ × ℤ ↦ (3 * e.1, 3 * e.2)) (box : Set (ℤ × ℤ)) := by
  rintro ⟨a, b⟩ - ⟨c, d⟩ - h
  simp only [Prod.mk.injEq] at h
  ext <;> simp <;> omega

/-- **The Fourier decomposition into the affine part and the remainder.** -/
theorem map_eq_Kz_add_rest (K : ℝ → ℝ → Matrix ι ι ℝ)
    (hK : ∀ i j, TrigPoly2R 6 (fun α β ↦ K α β i j)) (α β : ℝ) :
    (K α β).map ((↑) : ℝ → ℂ)
      = Kz (khatOf K) (Complex.exp (3 * α * Complex.I), Complex.exp (3 * β * Complex.I))
        + ∑ kl ∈ offIdx, trigBasis kl.1 kl.2 α β • cfMat K kl.1 kl.2 := by
  rw [map_ofReal_eq_sum_dft2Mat hK (by norm_num : 2 * 6 < 13) α β, ← sum_product',
    prod_eq_aff_union_off, sum_union disjoint_aff_off]
  congr 1
  rw [affIdx, sum_image inj_three, Kz]
  refine sum_congr rfl fun e _ ↦ ?_
  rw [trigBasis_three]
  rfl

/-- **Uniform bound from finitely many samples.** -/
theorem fourier_sos_bound (K : ℝ → ℝ → Matrix ι ι ℝ)
    (hK : ∀ i j, TrigPoly2R 6 (fun α β ↦ K α β i j))
    (Y : Fin 2 × Fin 2 → Matrix ρ ι ℂ) (ε₀ η : ℝ)
    (hη : ∑ e ∈ box, frob (resid (khatOf K) Y ε₀ e) ≤ η) (α β : ℝ) (v : ι → ℝ) :
    (ε₀ - η - epsE K) * ∑ i, v i ^ 2 ≤ v ⬝ᵥ (K α β *ᵥ v) := by
  set vc : ι → ℂ := fun i ↦ (v i : ℂ)
  set z := (Complex.exp (3 * α * Complex.I), Complex.exp (3 * β * Complex.I))
  have hsplit := map_eq_Kz_add_rest K hK α β
  have hreal : v ⬝ᵥ (K α β *ᵥ v) = (qform ((K α β).map ((↑) : ℝ → ℂ)) vc).re := by
    rw [← re_qform_map_ofReal]; rfl
  rw [hreal, hsplit, qform_add, Complex.add_re]
  have h1 : (ε₀ - η) * vnormSq vc ≤ (qform (Kz (khatOf K) z) vc).re :=
    sos_bound (khatOf K) Y ε₀ η hη (onTorus_exp α β) vc
  have h2 : -(epsE K * vnormSq vc) ≤
      (qform (∑ kl ∈ offIdx, trigBasis kl.1 kl.2 α β • cfMat K kl.1 kl.2) vc).re := by
    rw [qform_sum]
    have hb : ‖∑ kl ∈ offIdx, qform (trigBasis kl.1 kl.2 α β • cfMat K kl.1 kl.2) vc‖
        ≤ epsE K * vnormSq vc := by
      refine (norm_sum_le _ _).trans ?_
      rw [epsE, sum_mul]
      refine sum_le_sum fun kl _ ↦ ?_
      rw [qform_smul, norm_mul, norm_trigBasis, one_mul]
      exact norm_qform_le _ _
    have := Complex.abs_re_le_norm
      (∑ kl ∈ offIdx, qform (trigBasis kl.1 kl.2 α β • cfMat K kl.1 kl.2) vc)
    have := neg_abs_le
      (∑ kl ∈ offIdx, qform (trigBasis kl.1 kl.2 α β • cfMat K kl.1 kl.2) vc).re
    linarith
  have hv : vnormSq vc = ∑ i, v i ^ 2 := vnormSq_ofReal v
  rw [hv] at h1 h2
  nlinarith [h1, h2]

end O56

end MAIS05
