module

public import MAIS05Research.O56Refute.General.Weights
public import MAIS05Research.O56Refute.General.Faithful

/-!
# Beyond `S₃`, part 7: the `S₃` instance (`ex:S3config`)

Paper: `paper/o56.tex`, Appendix F, `ex:S3config` ("The S₃ instance"): for `G = S₃`, `ρ = std`,
`n = 6`, `d = 2`, `χ_max = 0` attained on the transpositions (`|S| = 3`, `|𝒜| = 108`), `c_χ = 1`,
pentagon frame `ℓ = 5`, `κ³ = 1/5`, `f = ½ χ_std(abc⁻¹)`, `‖θ‖² = 90κ²`, `μ₀ = 1/(9κ)`.

This file instantiates the general results at the existing `S₃` objects of `Family.lean`:

* `rhoS3 : OrthRep S3 2` is `O56.rho` (`mat rhoS3 = rho`, `chi rhoS3 = χstd`);
  `schur_rhoS3 : SchurOrthogonal rhoS3` is `O56.rho_schur`; `injective_rhoS3`: `std` is faithful.
* `chiMax_rhoS3 : χ_max = 0`, `activeSet_Smax_rhoS3 : 𝒜_S = Afam`, `cchi_rhoS3 : c_χ = 1`,
  `mu0_rhoS3 : μ₀ = 1/(9κ)`, `C0_rhoS3 : C₀ = 1/2`.
* `config_eq_fam`: the general configuration `θ(𝓕)` with the pentagon frame
  (`pentagonFrame`), the hidden bases `q = e(t_j + sπ/2)` and the enumeration `pairIdx` **is**
  the family `fam p` of `Family.lean`, definitionally.
* Consistency checks, re-deriving `Family.lean` results from the general theorems:
  `logit_fam_general` (= `logit_fam`), `norm_fam_general` (= `norm_fam`), `kkt_fam_general`
  (= `kkt_fam`), `margin_fam_general` (margins `1` on `Afam`, `3/2` off it), plus
  `isUniformKKT_fam` and `classWeight_fam_std` (`b_std = 1`).
-/

@[expose] public noncomputable section

open Finset Real

set_option linter.unusedSectionVars false

namespace MAIS05

namespace O56

namespace General

/-- The standard representation of `S₃` as an `OrthRep`. -/
def rhoS3 : OrthRep S3 2 where
  toFun g := ⟨rho g, (Matrix.mem_orthogonalGroup_iff (Fin 2) ℝ).2 (rho_mul_transpose g)⟩
  map_one' := Subtype.ext rho_one
  map_mul' g h := Subtype.ext (rho_mul g h)

@[simp] lemma mat_rhoS3 (g : S3) : mat rhoS3 g = rho g := rfl

lemma chi_rhoS3 (g : S3) : chi rhoS3 g = χstd g := rfl

lemma card_S3 : Fintype.card S3 = 6 := by
  rw [Fintype.card_perm, Fintype.card_fin]; rfl

/-- Schur orthogonality for `std` (`O56.rho_schur`). -/
theorem schur_rhoS3 : SchurOrthogonal rhoS3 := by
  refine ⟨fun i j k l ↦ ?_⟩
  simp only [mat_rhoS3, rho_schur, card_S3]
  norm_num

lemma nfix_eq_three : ∀ g : S3, nfix g = 3 → g = 1 := by decide

/-- `std` is faithful. -/
theorem injective_rhoS3 : Function.Injective rhoS3 := by
  intro g h hgh
  have h1 : rhoS3 (g * h⁻¹) = 1 := by rw [map_mul, hgh, map_inv, mul_inv_cancel]
  have h2 : mat rhoS3 (g * h⁻¹) = 1 := by simp only [mat, h1]; rfl
  have h3 : χstd (g * h⁻¹) = 2 := by
    rw [← chi_rhoS3, chi, h2]; simp
  rw [χstd_eq] at h3
  have : nfix (g * h⁻¹) = 3 := by exact_mod_cast (by linarith : (nfix (g * h⁻¹) : ℝ) = 3)
  exact mul_inv_eq_one.1 (nfix_eq_three _ this)

lemma nfix_le_one : ∀ g : S3, g ≠ 1 → nfix g ≤ 1 := by decide

lemma nfix_eq_one_iff : ∀ g : S3, (g ≠ 1 ∧ nfix g = 1) ↔ g.IsSwap := by decide

/-- `χ_max = 0` for `std`. -/
theorem chiMax_rhoS3 : chiMax rhoS3 = 0 := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun g hg ↦ ?_
    rw [chi_rhoS3, χstd_eq]
    have := nfix_le_one g (Finset.mem_erase.1 hg).1
    have : (nfix g : ℝ) ≤ 1 := by exact_mod_cast this
    linarith
  · have hs : (Equiv.swap (0 : Fin 3) 1 : S3) ≠ 1 := by decide
    have := chi_le_chiMax rhoS3 hs
    rw [chi_rhoS3, χstd_of_isSwap ⟨0, 1, by decide, rfl⟩] at this
    exact this

lemma mem_Smax_rhoS3 (g : S3) : g ∈ Smax rhoS3 ↔ g.IsSwap := by
  rw [mem_Smax, chiMax_rhoS3, chi_rhoS3, χstd_eq, ← nfix_eq_one_iff]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by exact_mod_cast (by linarith : (nfix g : ℝ) = 1)⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [h2]; norm_num⟩

/-- `𝒜_S = Afam` (the 108 constraints with `abc⁻¹` a transposition). -/
theorem activeSet_Smax_rhoS3 : activeSet (Smax rhoS3) = Afam := by
  ext x
  rw [mem_activeSet, mem_Smax_rhoS3, Afam, Finset.mem_filter]
  simp

lemma card_Smax_rhoS3 : (Smax rhoS3).card = 3 := by
  have : Smax rhoS3 = Finset.univ.filter fun g : S3 ↦ g.IsSwap := by
    ext g; rw [mem_Smax_rhoS3]; simp
  rw [this, card_isSwap]

/-- `c_χ = 1`. -/
theorem cchi_rhoS3 : cchi rhoS3 = 1 := by
  rw [cchi, card_Smax_rhoS3, chiMax_rhoS3, card_S3]; norm_num

/-- `μ₀ = 1/(9κ)`. -/
theorem mu0_rhoS3 (κ' : ℝ) : mu0 rhoS3 κ' = 1 / (9 * κ') := by
  rw [mu0, cchi_rhoS3, card_S3]; norm_num

lemma nfix_eq_zero_of_not : ∀ g : S3, g ≠ 1 → ¬ g.IsSwap → nfix g = 0 := by decide

/-- `C₀ = 1/2`. -/
theorem C0_rhoS3 : C0 rhoS3 = 1 / 2 := by
  have hT : (Tslack rhoS3).Nonempty := by
    refine ⟨Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2, ?_⟩
    simp only [Tslack, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, chi_rhoS3,
      chiMax_rhoS3, χstd_eq]
    refine ⟨⟨by decide, trivial⟩, ?_⟩
    rw [show nfix (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) = 0 by decide]; norm_num
  have hval : ∀ g ∈ Tslack rhoS3, ((2 : ℕ) - chi rhoS3 g) / ((2 : ℕ) - chiMax rhoS3) = 3 / 2 := by
    intro g hg
    simp only [Tslack, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, chiMax_rhoS3,
      chi_rhoS3, χstd_eq] at hg
    have hns : ¬ g.IsSwap := fun hs ↦ hg.2 (by rw [nfix_of_isSwap g hs]; norm_num)
    rw [chi_rhoS3, χstd_eq, nfix_eq_zero_of_not g hg.1.1 hns, chiMax_rhoS3]; norm_num
  unfold C0
  split_ifs
  have : (Tslack rhoS3).inf' hT (fun g ↦ ((2 : ℕ) - chi rhoS3 g) / ((2 : ℕ) - chiMax rhoS3))
      = 3 / 2 := by
    apply le_antisymm
    · obtain ⟨g, hg⟩ := hT
      exact (Finset.inf'_le _ hg).trans (hval g hg).le
    · exact Finset.le_inf' _ _ fun g hg ↦ (hval g hg).ge
  push_cast at this ⊢
  rw [this]; norm_num

/-! ## The configuration is the family `fam` -/

/-- Orthonormality of the hidden bases `q_s = e(t + sπ/2)`. -/
lemma qvec_orth (t : ℝ) (s s' : Fin 2) :
    ∑ k, qvec t s k * qvec t s' k = if s = s' then 1 else 0 := by
  fin_cases s <;> fin_cases s' <;>
    simp [qvec, ev, Fin.sum_univ_two, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two] <;>
    nlinarith [Real.cos_sq_add_sin_sq t]

/-- The hidden bases of `fam p`. -/
def qfam (p : EuclideanSpace ℝ (Fin 7)) (j : Fin 5) : Fin 2 → Fin 2 → ℝ := qvec (p (tIdx j))

lemma hq_fam (p : EuclideanSpace ℝ (Fin 7)) (j : Fin 5) (s s' : Fin 2) :
    ∑ k, qfam p j s k * qfam p j s' k = if s = s' then 1 else 0 := qvec_orth _ s s'

/-- **The general configuration `θ(𝓕)` is the `S₃` family `fam p`**: pentagon frame
`p_j = e(α + jπ/5)`, `r_j = e(β + 3jπ/5)`, hidden bases `e(t_j + sπ/2)`, `κ = 5^{-1/3}`,
enumeration `pairIdx`. -/
theorem config_eq_fam (p : EuclideanSpace ℝ (Fin 7)) :
    config rhoS3 κ (pvec (p 0)) (rvec (p 1)) (qfam p) pairIdx = fam p := rfl

lemma hκ_S3 : κ ^ 3 = ((2 : ℕ) : ℝ) ^ 2 / (2 * Fintype.card (Fin 5) * (((2 : ℕ) : ℝ) - chiMax rhoS3)) := by
  rw [κ_cube, chiMax_rhoS3, Fintype.card_fin]; norm_num

/-- Consistency with `logit_fam`: from `thm:config`(1), `f_{Φ(p)}(a,b)(c) = ½ χ_std(abc⁻¹)`. -/
theorem logit_fam_general (p : EuclideanSpace ℝ (Fin 7)) (a b c : S3) :
    logit .quad (fam p) a b c = (1 / 2) * χstd (a * b * c⁻¹) := by
  rw [← config_eq_fam, thm_config_1 injective_rhoS3 (by norm_num) (pentagonFrame _ _)
    (hq_fam p) hκ_S3, chi_rhoS3, chiMax_rhoS3]
  push_cast; ring

/-- `logit_fam_general` agrees with `Family.logit_fam` (`(5/2) κ³ = 1/2`). -/
example (p : EuclideanSpace ℝ (Fin 7)) (a b c : S3) :
    logit .quad (fam p) a b c = (5 / 2) * κ ^ 3 * χstd (a * b * c⁻¹) := by
  rw [logit_fam_general, κ_cube]; ring

/-- Consistency with `norm_fam`: from `thm:config`(3), `‖Φ(p)‖² = 3·6·5·κ² = 90κ²`. -/
theorem norm_fam_general (p : EuclideanSpace ℝ (Fin 7)) : ‖fam p‖ ^ 2 = 90 * κ ^ 2 := by
  rw [← config_eq_fam, (thm_config_3 schur_rhoS3 injective_rhoS3 (by norm_num)
    (pentagonFrame _ _) (hq_fam p) hκ_S3).1, card_S3, Fintype.card_fin]
  norm_num

/-- `thm:config`(5) at `S₃`: `fam p` is a KKT point with active set `Afam` and multiplier
`μ₀ = 1/(9κ)`. -/
theorem isUniformKKT_fam (p : EuclideanSpace ℝ (Fin 7)) :
    IsUniformKKT (fam p) Afam (1 / (9 * κ)) := by
  have := thm_config_5 (e := pairIdx) schur_rhoS3 injective_rhoS3 (by norm_num)
    (pentagonFrame (p 0) (p 1)) (hq_fam p) hκ_S3
  rwa [config_eq_fam, activeSet_Smax_rhoS3, mu0_rhoS3] at this

/-- Consistency with `kkt_fam` (Lemma K, i.e. Proposition 4.1(d) of the paper), re-derived from the general
theorem. -/
theorem kkt_fam_general (p : EuclideanSpace ℝ (Fin 7)) (h : Param S3 10) :
    (1 / (9 * κ)) * ∑ x ∈ Afam, marginD1 (fam p) h x.1 x.2 = 2 * inner ℝ (fam p) h :=
  (isUniformKKT_fam p).stationary h

/-- Consistency with `margin_fam'`: margins `1` on `Afam` and `1 + C₀ = 3/2` off it. -/
theorem margin_fam_general (p : EuclideanSpace ℝ (Fin 7)) (x : (S3 × S3) × S3)
    (hx : x ∈ marginSet S3) :
    (x ∈ Afam → margin (fam p) x.1 x.2 = 1) ∧ (x ∉ Afam → 3 / 2 ≤ margin (fam p) x.1 x.2) := by
  refine ⟨fun hA ↦ (isUniformKKT_fam p).active x hA, fun hA ↦ ?_⟩
  rw [← activeSet_Smax_rhoS3] at hA
  have := (thm_config_2_slack (e := pairIdx) injective_rhoS3 (by norm_num)
    (pentagonFrame (p 0) (p 1)) (hq_fam p) hκ_S3 hx hA).2
  rw [config_eq_fam, C0_rhoS3] at this
  linarith

/-- `thm:config`(4) at `S₃`: `b_std(Φ(p)) = 1`. -/
theorem classWeight_fam_std (p : EuclideanSpace ℝ (Fin 7)) :
    classWeight .quad (fam p) (conjClass (chiC rhoS3)) = 1 := by
  rw [← config_eq_fam]
  exact thm_config_4_rho schur_rhoS3 injective_rhoS3 le_rfl (pentagonFrame _ _)
    (hq_fam p) hκ_S3

end General

end O56

end MAIS05
