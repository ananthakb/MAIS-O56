module

public import MAIS05Research.O56Refute.Templates
public import MAIS05Research.O56Refute.ExtModel

/-!
# Worked examples of the paper for `S₃`

Paper `o56.tex`:

* `ex:onecon` (Example 2.3, "A sanity check with one constraint"): `onecon_euler`, `onecon_mu`,
  `onecon_critical`, `onecon_kkt_of_critical`, `onecon_gammaBar`.
* The `S₃` reading of `lem:templates` (§3.3, display after the lemma): `templateForm_sgn`,
  `templateForm_std`, `l2inner_logit_psi_sgn`, `l2inner_logit_psi_std`.
* `ex:signonly` (Example 3.4, "A sign-only network cannot classify"): `thetaSgn`, `signonly_logit`,
  `signonly_centeredLogit`, `signonly_orthogonal`, `signonly_norm_eq`, `signonly_classWeight_std`,
  `signonly_classWeight_sgn`, `signonly_keySet`, `signonly_margin_eq_zero`, `signonly_qmin_nonpos`,
  and the general form `margin_eq_zero_of_w_sign` / `qmin_nonpos_of_w_sign`.
* `ex:nuS3` (Example F.2, Appendix "Beyond `S₃`", "The splitting for `S₃`"): `nuS3_values`,
  `nuS3_eq_nuS`, `nuS3_eq_sgn_add_std`, `nuS3_coef`, `nuS3_splitting`.
* `ex:S3config` (Example F.6, Appendix "Beyond `S₃`", "The `S₃` instance"): `S3config_n_d`,
  `S3config_chiMax`, `S3config_card_coef`, `S3config_kappa`, `S3config_logit`, `S3config_margins`,
  `S3config_norm_gammaBar`, `S3config_kkt`.

The general objects of the appendix (frames, `θ(𝓕)`, `ν_S` and `c_χ` for a general group,
Theorem `thm:config`) are formalized in `General/` (see `General/S3Instance.lean`, where `config_eq_fam`
identifies the general configuration with `fam`); here the two examples are formalized through their concrete `S₃` content.

The standard character is also shown to be a nontrivial irreducible character
(`stdChar_mem_nontrivIrrChar`), so that `stdClass ∈ 𝓡(S₃)`.
-/

@[expose] public noncomputable section

open Finset
open scoped ComplexConjugate Matrix

set_option linter.unusedSectionVars false

namespace MAIS05

namespace O56

/-! ## The sign and standard characters of `S₃` -/

/-- The sign of a permutation of `S₃`, as a real number. -/
def sgnR (g : S3) : ℝ := ((Equiv.Perm.sign g : ℤ) : ℝ)

lemma sgnChar_eq (g : S3) : sgnChar g = (sgnR g : ℂ) := by
  simp [sgnChar, sgnR]

lemma sgnR_mul (g h : S3) : sgnR (g * h) = sgnR g * sgnR h := by
  simp [sgnR, Equiv.Perm.sign_mul]

lemma sgnR_inv (g : S3) : sgnR g⁻¹ = sgnR g := by
  simp [sgnR]

lemma sgnR_sq (g : S3) : sgnR g ^ 2 = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign g) with h | h <;> simp [sgnR, h]

lemma abs_sgnR (g : S3) : |sgnR g| = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign g) with h | h <;> simp [sgnR, h]

lemma card_S3 : Fintype.card S3 = 6 := by
  rw [Fintype.card_perm, Fintype.card_fin]; rfl

lemma sgnR_mul_inv (a b c : S3) : sgnR (a * b * c⁻¹) = sgnR a * sgnR b * sgnR c := by
  rw [sgnR_mul, sgnR_mul, sgnR_inv]

lemma sum_sgnInt : ∑ g : S3, (Equiv.Perm.sign g : ℤ) = 0 := by decide

lemma sum_sgnR : ∑ g : S3, sgnR g = 0 := by
  simp only [sgnR]
  exact_mod_cast sum_sgnInt

lemma sum_sgnChar : ∑ g : S3, sgnChar g = 0 := by
  simp only [sgnChar_eq]
  exact_mod_cast sum_sgnR

/-- The standard character of `S₃` as a complex function. -/
def stdChar : S3 → ℂ := fun g ↦ (χstd g : ℂ)

/-- The class `{χ_std} ∈ 𝓡(S₃)` (a singleton: `χ_std` is real). -/
def stdClass : Set (S3 → ℂ) := conjClass stdChar

lemma sum_stdChar : ∑ g : S3, stdChar g = 0 := by
  simp only [stdChar]
  exact_mod_cast sum_χstd

lemma conj_stdChar : (fun g ↦ conj (stdChar g)) = stdChar := by
  funext g; simp [stdChar]

lemma stdClass_eq : stdClass = {stdChar} := by
  rw [stdClass, conjClass, conj_stdChar, Set.pair_eq_singleton]

lemma sgnClass_eq : sgnClass = {sgnChar} := by
  rw [sgnClass, conjClass, conj_sgnChar, Set.pair_eq_singleton]

lemma χstd_inv (g : S3) : χstd g⁻¹ = χstd g := by
  rw [χstd, χstd, rho_inv, Matrix.trace_transpose]

/-- `ρ` as a monoid homomorphism. -/
def rhoHom : S3 →* Matrix (Fin 2) (Fin 2) ℝ where
  toFun := rho
  map_one' := rho_one
  map_mul' := rho_mul

/-- The standard representation of `S₃` on `ℂ²`. -/
def stdRep : Representation ℂ S3 (Fin 2 → ℂ) :=
  (MonoidHom.ofClass (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin 2))).comp
    ((Complex.ofRealHom.mapMatrix : Matrix (Fin 2) (Fin 2) ℝ →+* Matrix (Fin 2) (Fin 2) ℂ)
      |>.toMonoidHom.comp rhoHom)

lemma character_stdRep : (FDRep.of stdRep).character = stdChar := by
  funext g
  unfold FDRep.character
  rw [FDRep.of_ρ']
  change LinearMap.trace ℂ (Fin 2 → ℂ) ((rho g).map Complex.ofRealHom).mulVecLin = _
  rw [Matrix.trace_mulVecLin_eq]
  simp [stdChar, χstd, Matrix.trace, Fin.sum_univ_two]

lemma sum_nfix_sq : ∑ g : S3, (((nfix g : ℤ) - 1) * ((nfix g : ℤ) - 1)) = 6 := by decide

/-- **§3.2 (`sec:S3rep`), the character table of `S₃`:** `χ_std` is a nontrivial irreducible
character (norm-one criterion `FDRep.simple_iff_char_is_norm_one` applied to the representation
`ρ` of `Family.lean`, complexified). -/
theorem stdChar_mem_nontrivIrrChar : stdChar ∈ NontrivIrrChar S3 := by
  refine ⟨⟨FDRep.of stdRep, ?_, character_stdRep⟩, ?_⟩
  · rw [FDRep.simple_iff_char_is_norm_one, character_stdRep]
    have h : ∑ g : S3, stdChar g * stdChar g⁻¹
        = ((∑ g : S3, (((nfix g : ℤ) - 1) * ((nfix g : ℤ) - 1)) : ℤ) : ℂ) := by
      push_cast
      refine sum_congr rfl fun g _ ↦ ?_
      rw [stdChar, stdChar, χstd_inv, χstd_eq]
      push_cast; ring
    rw [h, sum_nfix_sq]
    simp [Nat.card_eq_fintype_card, Fintype.card_perm, Nat.factorial]
  · intro h
    have := congrFun h 1
    simp [stdChar, χstd_one] at this

/-- **§3.2 (`sec:S3rep`):** `{χ_std} ∈ 𝓡(S₃)` (`𝓡(S₃) = {sgn, std}` in the paper). -/
theorem stdClass_mem_RG : stdClass ∈ RG S3 := ⟨stdChar, stdChar_mem_nontrivIrrChar, rfl⟩

/-! ## Inner products of templates (any finite group) -/

section General

variable {G : Type} [Group G] [Fintype G]

lemma sum_mul_inv_eq_sum (F : G → ℂ) (a b : G) : ∑ c, F (a * b * c⁻¹) = ∑ g, F g :=
  Fintype.sum_equiv ((Equiv.inv G).trans (Equiv.mulLeft (a * b))) _ _ fun c ↦ by
    simp [mul_assoc]

/-- `⟨ψ_χ, ψ_χ'⟩ = |G|² Σ_g χ(g) conj(χ'(g))` (§3.4, before `def:selection`). -/
lemma l2inner_psi_psi (χ χ' : G → ℂ) :
    l2inner (psi χ) (psi χ') = (Fintype.card G : ℂ) ^ 2 * ∑ g, χ g * conj (χ' g) := by
  rw [l2inner_eq_sum3]
  simp only [psi]
  simp only [sum_mul_inv_eq_sum (fun g ↦ χ g * conj (χ' g)), sum_const, card_univ, nsmul_eq_mul]
  ring

lemma l2inner_const_mul (r : ℂ) (F H : G × G × G → ℂ) :
    l2inner (fun x ↦ r * F x) H = r * l2inner F H := by
  simp only [l2inner, mul_sum, mul_assoc]

end General

/-! ## `lem:templates` for `S₃` (the display after the lemma) -/

lemma sum3_mul_eq (f g h : S3 → ℝ) :
    ∑ a, ∑ b, ∑ c, f a * g b * h c = (∑ a, f a) * (∑ b, g b) * (∑ c, h c) := by
  rw [Finset.sum_mul_sum, Finset.sum_mul]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_mul]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [Finset.mul_sum]

/-- **§3.3, `lem:templates` ("Templates") read for `S₃`:**
`Λ_sgn(u,v,w) = (u·sgn)(v·sgn)(w·sgn)`. -/
theorem templateForm_sgn (u v w : S3 → ℝ) :
    templateForm sgnChar u v w
      = (((∑ g, u g * sgnR g) * (∑ g, v g * sgnR g) * (∑ g, w g * sgnR g) : ℝ) : ℂ) := by
  simp only [templateForm, sgnChar_eq, Complex.conj_ofReal, sgnR_mul_inv, ← Complex.ofReal_mul,
    ← Complex.ofReal_sum]
  congr 1
  rw [← sum3_mul_eq]
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ sum_congr rfl fun c _ ↦ ?_
  ring

/-- `û(ρ) = Σ_g u(g) ρ(g) = 3 A(u)` for the standard representation of `S₃`. -/
lemma sum_smul_rho (u : S3 → ℝ) : ∑ g, u g • rho g = (3 : ℝ) • stdMat u := by
  ext k l
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, stdMat, Matrix.of_apply]
  ring

lemma χstd_mul_inv (a b c : S3) :
    χstd (a * b * c⁻¹) = (rho a * rho b * (rho c)ᵀ).trace := by
  rw [χstd, rho_mul, rho_mul, rho_inv]

lemma trace_sum_mul3_real (A B C : S3 → Matrix (Fin 2) (Fin 2) ℝ) :
    ((∑ a, A a) * (∑ b, B b) * (∑ c, C c)ᵀ).trace
      = ∑ a, ∑ b, ∑ c, (A a * B b * (C c)ᵀ).trace := by
  rw [Matrix.transpose_sum]
  simp only [Finset.sum_mul, Matrix.trace_sum]
  refine sum_congr rfl fun a _ ↦ ?_
  simp only [Finset.mul_sum, Finset.sum_mul, Matrix.trace_sum]
  rw [Finset.sum_comm]

/-- **§3.3, `lem:templates`(c) ("Templates") read for `S₃`:** `Λ_std(u,v,w) = tr(û v̂ ŵᵀ)` with
`û = Σ_g u(g) ρ(g)` (`ρ` real orthogonal, so `ρ̄ = ρ` and `ŵ* = ŵᵀ`). -/
theorem templateForm_std_hat (u v w : S3 → ℝ) :
    templateForm stdChar u v w
      = (((∑ g, u g • rho g) * (∑ g, v g • rho g) * (∑ g, w g • rho g)ᵀ).trace : ℂ) := by
  rw [trace_sum_mul3_real]
  simp only [templateForm, stdChar, Complex.conj_ofReal, χstd_mul_inv, ← Complex.ofReal_mul,
    ← Complex.ofReal_sum]
  congr 1
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ sum_congr rfl fun c _ ↦ ?_
  simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
    smul_eq_mul]
  ring

/-- **§3.3, after `lem:templates` ("Templates"):**
`Λ_std(u,v,w) = tr(û v̂ ŵᵀ) = 27 tr(A(u) A(v) A(w)ᵀ)`. -/
theorem templateForm_std (u v w : S3 → ℝ) :
    templateForm stdChar u v w = ((27 * (stdMat u * stdMat v * (stdMat w)ᵀ).trace : ℝ) : ℂ) := by
  rw [templateForm_std_hat, sum_smul_rho, sum_smul_rho, sum_smul_rho]
  congr 1
  simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
    smul_eq_mul]
  ring

/-- **`lem:templates` for `S₃`, sign part** (§3.3, display after the lemma):
`⟨f_θ, ψ_sgn⟩ = 2 Σ_i (u_i·sgn)(v_i·sgn)(w_i·sgn)`. -/
theorem l2inner_logit_psi_sgn {m : ℕ} (θ : Param S3 m) :
    l2inner (fun x ↦ (logit .quad θ x.1 x.2.1 x.2.2 : ℂ)) (psi sgnChar)
      = ((2 * ∑ i, (∑ g, u θ i g * sgnR g) * (∑ g, v θ i g * sgnR g) * (∑ g, w θ i g * sgnR g)
          : ℝ) : ℂ) := by
  rw [templates_b sgnChar_mem_nontrivIrrChar]
  simp only [templateForm_sgn]
  push_cast
  rfl

/-- **`lem:templates` for `S₃`, standard part** (§3.3, display after the lemma):
`⟨f_θ, ψ_std⟩ = 54 Σ_i tr(A(u_i) A(v_i) A(w_i)ᵀ)`. -/
theorem l2inner_logit_psi_std {m : ℕ} (θ : Param S3 m) :
    l2inner (fun x ↦ (logit .quad θ x.1 x.2.1 x.2.2 : ℂ)) (psi stdChar)
      = ((54 * ∑ i, (stdMat (u θ i) * stdMat (v θ i) * (stdMat (w θ i))ᵀ).trace : ℝ) : ℂ) := by
  rw [templates_b stdChar_mem_nontrivIrrChar]
  simp only [templateForm_std]
  push_cast
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  ring

/-! ## `ex:signonly`: a sign-only network cannot classify -/

/-- The network of `ex:signonly`: one neuron with `u = v = w = sgn`. -/
def thetaSgn : Param S3 1 := WithLp.toLp 2 fun x ↦ sgnR x.2.2

@[simp] lemma u_thetaSgn (i : Fin 1) (a : S3) : u thetaSgn i a = sgnR a := rfl
@[simp] lemma v_thetaSgn (i : Fin 1) (a : S3) : v thetaSgn i a = sgnR a := rfl
@[simp] lemma w_thetaSgn (i : Fin 1) (a : S3) : w thetaSgn i a = sgnR a := rfl

lemma logit_thetaSgn (a b c : S3) :
    logit .quad thetaSgn a b c = (sgnR a + sgnR b) ^ 2 * sgnR c := by
  simp [logit]

lemma logit_thetaSgn' (a b c : S3) :
    logit .quad thetaSgn a b c = 2 * sgnR c + 2 * (sgnR a * sgnR b * sgnR c) := by
  rw [logit_thetaSgn]
  linear_combination sgnR c * sgnR_sq a + sgnR c * sgnR_sq b

/-- **`ex:signonly` ("A sign-only network cannot classify"), the logits.** For `u = v = w = sgn`,
`f(a,b)(c) = (sgn a + sgn b)² sgn c = 2 sgn c + 2 ψ_sgn(a,b,c)`. -/
theorem signonly_logit (a b c : S3) :
    logit .quad thetaSgn a b c = (sgnR a + sgnR b) ^ 2 * sgnR c ∧
      (logit .quad thetaSgn a b c : ℂ) = 2 * sgnChar c + 2 * psi sgnChar (a, b, c) := by
  refine ⟨logit_thetaSgn a b c, ?_⟩
  rw [logit_thetaSgn', psi, sgnChar_eq, sgnChar_eq, sgnR_mul_inv]
  push_cast; ring

/-- **`ex:signonly`, the mean over `c` vanishes, so `ℓ̃ = f`.** -/
theorem signonly_centeredLogit :
    (∀ a b, ∑ c, logit .quad thetaSgn a b c = 0) ∧
      ∀ x, centeredLogit .quad thetaSgn x = logit .quad thetaSgn x.1 x.2.1 x.2.2 := by
  have hmean : ∀ a b, ∑ c, logit .quad thetaSgn a b c = 0 := by
    intro a b
    simp only [logit_thetaSgn, ← mul_sum, sum_sgnR, mul_zero]
  exact ⟨hmean, fun x ↦ by simp [centeredLogit, hmean]⟩

lemma centeredLogit_thetaSgn_eq :
    (fun x ↦ (centeredLogit .quad thetaSgn x : ℂ))
      = fun x ↦ 2 * sgnChar x.2.2 + 2 * psi sgnChar x := by
  funext x
  rw [signonly_centeredLogit.2 x, (signonly_logit _ _ _).2]

/-- **`ex:signonly`, the first term `2 sgn c` is orthogonal to both templates and has the same norm
as the second term `2 ψ_sgn`.** -/
theorem signonly_orthogonal :
    l2inner (fun x : S3 × S3 × S3 ↦ 2 * sgnChar x.2.2) (psi sgnChar) = 0 ∧
      l2inner (fun x : S3 × S3 × S3 ↦ 2 * sgnChar x.2.2) (psi stdChar) = 0 ∧
      l2norm (fun x : S3 × S3 × S3 ↦ 2 * sgnChar x.2.2)
        = l2norm (fun x : S3 × S3 × S3 ↦ 2 * psi sgnChar x) := by
  have hdep : DependsOnTwo (fun x : S3 × S3 × S3 ↦ 2 * sgnChar x.2.2) :=
    Or.inr (Or.inr ⟨fun _ c ↦ 2 * sgnChar c, fun _ _ _ ↦ rfl⟩)
  refine ⟨templates_a sgnChar_mem_nontrivIrrChar hdep, templates_a stdChar_mem_nontrivIrrChar hdep,
    ?_⟩
  have hn : ∀ g : S3, ‖sgnChar g‖ = 1 := fun g ↦ by
    rw [sgnChar_eq, Complex.norm_real, Real.norm_eq_abs, abs_sgnR]
  simp only [l2norm, psi, norm_mul, hn]

/-- The correlation of the sign-only network with `ψ_χ`, for `Σ_g χ(g) = 0`:
`⟨ℓ̃, ψ_χ⟩ = 72 Σ_g sgn(g) conj(χ(g))`. -/
lemma l2inner_thetaSgn (χ : S3 → ℂ) (hχ : ∑ g, χ g = 0) :
    l2inner (fun x ↦ (centeredLogit .quad thetaSgn x : ℂ)) (psi χ)
      = 72 * ∑ g, sgnChar g * conj (χ g) := by
  rw [centeredLogit_thetaSgn_eq, l2inner_add, l2inner_const_mul, l2inner_const_mul,
    l2inner_psi_psi,
    templates_a_of_sum_eq_zero hχ (Or.inr (Or.inr ⟨fun _ c ↦ sgnChar c, fun _ _ _ ↦ rfl⟩)),
    card_S3]
  push_cast
  ring

lemma sum_sgnChar_conj_stdChar : ∑ g : S3, sgnChar g * conj (stdChar g) = 0 := by
  rw [← sum_χstd_sgn]
  refine sum_congr rfl fun g _ ↦ ?_
  rw [stdChar, sgnChar_eq, Complex.conj_ofReal, Complex.conj_ofReal, mul_comm]

lemma sum_sgnChar_conj_sgnChar : ∑ g : S3, sgnChar g * conj (sgnChar g) = 6 := by
  have : ∀ g : S3, sgnChar g * conj (sgnChar g) = 1 := fun g ↦ by
    rw [sgnChar_eq, Complex.conj_ofReal, ← Complex.ofReal_mul, ← sq, sgnR_sq, Complex.ofReal_one]
  simp [this, card_S3]

lemma centeredLogit_thetaSgn_ne : centeredLogit .quad thetaSgn ≠ 0 := by
  intro h
  have := congrFun h (1, 1, 1)
  rw [signonly_centeredLogit.2, logit_thetaSgn] at this
  simp [sgnR] at this

lemma beta_thetaSgn_of (χ : S3 → ℂ) (hχ : ∑ g, χ g = 0) (h0 : ∑ g, sgnChar g * conj (χ g) = 0) :
    beta .quad thetaSgn χ = 0 := by
  rw [beta, ite_eq_right centeredLogit_thetaSgn_ne, l2inner_thetaSgn χ hχ, h0, mul_zero, zero_div]

/-- **`ex:signonly`, `b_std = 0`.** -/
theorem signonly_classWeight_std : classWeight .quad thetaSgn stdClass = 0 := by
  rw [classWeight, stdClass_eq, finsum_mem_singleton,
    beta_thetaSgn_of stdChar sum_stdChar sum_sgnChar_conj_stdChar]
  simp

lemma l2norm_centeredLogit_thetaSgn :
    l2norm (fun x ↦ (centeredLogit .quad thetaSgn x : ℂ)) = √1728 := by
  rw [l2norm]
  congr 1
  have h : ∀ x : S3 × S3 × S3, ‖(centeredLogit .quad thetaSgn x : ℂ)‖ ^ 2
      = 8 + 8 * (sgnR x.1 * sgnR x.2.1) := by
    intro x
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, signonly_centeredLogit.2, logit_thetaSgn]
    have ha := sgnR_sq x.1
    have hb := sgnR_sq x.2.1
    have hc := sgnR_sq x.2.2
    linear_combination (sgnR x.1 + sgnR x.2.1) ^ 4 * hc
      + (2 + 4 * sgnR x.1 * sgnR x.2.1 + sgnR x.1 ^ 2 + 5 * sgnR x.2.1 ^ 2) * ha
      + (6 + 4 * sgnR x.1 * sgnR x.2.1 + sgnR x.1 ^ 2 + sgnR x.2.1 ^ 2) * hb
  simp only [h, Fintype.sum_prod_type, sum_add_distrib, ← mul_sum, ← sum_mul, sum_sgnR, sum_const,
    card_univ, nsmul_eq_mul, Fintype.card_prod, card_S3]
  norm_num

lemma l2norm_psi_sgnChar : l2norm (psi sgnChar) = √216 := by
  rw [l2norm]
  congr 1
  have hn : ∀ x : S3 × S3 × S3, ‖psi sgnChar x‖ ^ 2 = 1 := fun x ↦ by
    rw [psi, sgnChar_eq, Complex.norm_real, Real.norm_eq_abs, sq_abs, sgnR_sq]
  simp only [hn, sum_const, card_univ, Fintype.card_prod, card_S3, nsmul_eq_mul]
  norm_num

lemma beta_thetaSgn_sgn : beta .quad thetaSgn sgnChar = ((1 / √2 : ℝ) : ℂ) := by
  rw [beta, ite_eq_right centeredLogit_thetaSgn_ne, l2inner_thetaSgn sgnChar sum_sgnChar,
    sum_sgnChar_conj_sgnChar, l2norm_centeredLogit_thetaSgn, l2norm_psi_sgnChar]
  have h : √1728 * √216 = 432 * √2 := by
    rw [← Real.sqrt_mul (by norm_num), show (1728 : ℝ) * 216 = 432 ^ 2 * 2 by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [h]
  have h2 : (√2 : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  norm_num

/-- **`ex:signonly`, `b_sgn = 1/√2`.** -/
theorem signonly_classWeight_sgn : classWeight .quad thetaSgn sgnClass = 1 / √2 := by
  rw [classWeight, sgnClass_eq, finsum_mem_singleton, beta_thetaSgn_sgn, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, Real.sqrt_sq (by positivity)]

/-- Every class `T ∈ 𝓡(S₃)` other than `{sgn}` has weight `0` at the sign-only network. -/
lemma classWeight_thetaSgn_of_ne {T : Set (S3 → ℂ)} (hT : T ∈ RG S3) (hne : T ≠ sgnClass) :
    classWeight .quad thetaSgn T = 0 := by
  obtain ⟨χ, hχ, rfl⟩ := hT
  have hχs : χ ≠ sgnChar := fun h ↦ hne (by rw [h]; rfl)
  have hsum : ∑ g, χ g = 0 := sum_eq_zero_of_mem_nontrivIrrChar hχ
  -- orthogonality of `χ` and `sgn`
  have horth : ∑ g, χ g * sgnChar g = 0 := by
    have h := sum_irrChar_mul_inv hχ.1 sgnChar_mem_nontrivIrrChar.1
    rw [ite_eq_right hχs] at h
    rw [← h]
    refine sum_congr rfl fun g _ ↦ ?_
    simp [sgnChar]
  have h1 : ∑ g, sgnChar g * conj (χ g) = 0 := by
    have : ∑ g, sgnChar g * conj (χ g) = conj (∑ g, χ g * sgnChar g) := by
      rw [map_sum]
      refine sum_congr rfl fun g _ ↦ ?_
      rw [map_mul, sgnChar_eq, Complex.conj_ofReal, mul_comm]
    rw [this, horth, map_zero]
  have h2 : ∑ g, sgnChar g * conj (conj (χ g)) = 0 := by
    simp only [Complex.conj_conj]
    rw [← horth]
    exact sum_congr rfl fun g _ ↦ mul_comm _ _
  have hsum' : ∑ g, conj (χ g) = 0 := by rw [← map_sum, hsum, map_zero]
  have hβ : ∀ χ' ∈ conjClass χ, ‖beta .quad thetaSgn χ'‖ ^ 2 = 0 := by
    rintro χ' (rfl | rfl)
    · rw [beta_thetaSgn_of _ hsum h1]; simp
    · rw [beta_thetaSgn_of _ hsum' h2]; simp
  rw [classWeight, finsum_mem_eq_zero_of_forall_eq_zero hβ, Real.sqrt_zero]

/-- **`ex:signonly`, the key set is `{sgn}` for every `ε ≤ 1/√2`** (with `ε > 0`, as for every
threshold of `def:selection`, `ε ∈ (0,1)`). -/
theorem signonly_keySet {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / √2) :
    keySet .quad thetaSgn ε = {sgnClass} := by
  ext T
  simp only [keySet, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hT, hb⟩
    by_contra hne
    rw [classWeight_thetaSgn_of_ne hT hne] at hb
    linarith
  · rintro rfl
    exact ⟨sgnClass_mem_RG, by rw [signonly_classWeight_sgn]; exact hε'⟩

/-! ### Margins of networks whose outputs use only `sgn` -/

lemma sgnR_of_isThreeCycle {g : S3} (hg : g.IsThreeCycle) : sgnR g = 1 := by
  simp [sgnR, hg.sign]

/-- **`ex:signonly`, the margin argument, general form.** If every output weight `w_i` depends on
`c` only through `sgn c`, then `f_θ(a,b)(ab) = f_θ(a,b)(abg)` for every 3-cycle `g`: the correct
answer `ab` and the wrong answer `abg` receive the same logit, so the margin `q_{(a,b),abg}` is
`0`. -/
theorem margin_eq_zero_of_w_sign {m : ℕ} (θ : Param S3 m)
    (hw : ∀ i c c', sgnR c = sgnR c' → w θ i c = w θ i c') (a b : S3) {g : S3}
    (hg : g.IsThreeCycle) :
    logit .quad θ a b (a * b * g) = logit .quad θ a b (a * b) ∧
      margin θ (a, b) (a * b * g) = 0 := by
  have hl : logit .quad θ a b (a * b * g) = logit .quad θ a b (a * b) := by
    simp only [logit]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [hw i (a * b * g) (a * b) (by rw [sgnR_mul (a * b), sgnR_of_isThreeCycle hg, mul_one])]
  refine ⟨hl, ?_⟩
  simp only [margin, logitVec, hl, sub_self]

/-- The 3-cycle `0 → 1 → 2 → 0`. -/
lemma isThreeCycle_finRotate : (finRotate 3).IsThreeCycle :=
  card_support_eq_three_iff.1 (by decide)

/-- **`ex:signonly`, `q_min ≤ 0` (general form).** If every output weight depends on `c` only
through `sgn c`, then `q_min(θ) ≤ 0` and `γ̄(θ) ≤ 0`. -/
theorem qmin_nonpos_of_w_sign {m : ℕ} (θ : Param S3 m)
    (hw : ∀ i c c', sgnR c = sgnR c' → w θ i c = w θ i c') :
    qmin θ ≤ 0 ∧ gammaBar θ ≤ 0 := by
  have hq : qmin θ ≤ 0 := by
    have hmem : (1 : S3) * 1 * finRotate 3 ∈ rivals ((1 : S3), (1 : S3)) := by
      simp only [rivals, Finset.mem_erase, Finset.mem_univ, and_true]
      decide
    have := qmin_le θ hmem
    rwa [(margin_eq_zero_of_w_sign θ hw 1 1 isThreeCycle_finRotate).2] at this
  exact ⟨hq, div_nonpos_of_nonpos_of_nonneg hq (by positivity)⟩

/-- **`ex:signonly`, the margins of the sign-only network.** The correct answer `ab` and the wrong
answer `abg`, `g` a 3-cycle, receive the same logit; hence `q_min ≤ 0` (and `γ̄ ≤ 0`). -/
theorem signonly_margin :
    (∀ a b g : S3, g.IsThreeCycle →
      logit .quad thetaSgn a b (a * b * g) = logit .quad thetaSgn a b (a * b) ∧
        margin thetaSgn (a, b) (a * b * g) = 0) ∧
      qmin thetaSgn ≤ 0 ∧ gammaBar thetaSgn ≤ 0 := by
  have hw : ∀ (i : Fin 1) c c', sgnR c = sgnR c' → w thetaSgn i c = w thetaSgn i c' := by
    intro i c c' h; simpa using h
  exact ⟨fun a b g hg ↦ margin_eq_zero_of_w_sign thetaSgn hw a b hg, qmin_nonpos_of_w_sign _ hw⟩

/-! ## `ex:onecon`: a sanity check with one constraint

A single margin function `q`, cubic-homogeneous on a real inner product space `E`, with derivative
`L = Dq(θ)` at `θ`. The KKT equation `2θ = μ ∇q(θ)` of `def:kkt` is written, as in `kkt_fam`, by
testing against every direction: `2⟪θ, h⟫ = μ L h` for all `h`. -/

section OneConstraint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **`ex:onecon` ("A sanity check with one constraint"), Euler's identity `eq:euler`:**
`⟪θ, ∇q(θ)⟫ = 3 q(θ)` for a cubic-homogeneous `q`. -/
theorem onecon_euler {q : E → ℝ} (hq : ∀ (s : ℝ) (x : E), q (s • x) = s ^ 3 * q x) {θ : E}
    {L : E →L[ℝ] ℝ} (hL : HasFDerivAt q L θ) : L θ = 3 * q θ := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s • θ) θ 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const θ
  have h2 : HasDerivAt (fun s : ℝ ↦ q (s • θ)) (L θ) 1 := by
    have hL' : HasFDerivAt q L ((1 : ℝ) • θ) := by rwa [one_smul]
    exact hL'.comp_hasDerivAt (1 : ℝ) h1
  have h3 : HasDerivAt (fun s : ℝ ↦ q (s • θ)) (3 * q θ) 1 := by
    have : (fun s : ℝ ↦ q (s • θ)) = fun s ↦ s ^ 3 * q θ := funext fun s ↦ hq s θ
    rw [this]
    simpa using ((hasDerivAt_pow 3 (1 : ℝ)).mul_const (q θ))
  exact h2.unique h3

/-- **`ex:onecon` ("A sanity check with one constraint"), the multiplier.** At a KKT point
`2θ = μ ∇q(θ)` of the one-constraint problem with active constraint `q(θ) = 1`, pairing with `θ`
gives `μ = 2‖θ‖²/3`. -/
theorem onecon_mu {q : E → ℝ} (hq : ∀ (s : ℝ) (x : E), q (s • x) = s ^ 3 * q x) {θ : E}
    {L : E →L[ℝ] ℝ} (hL : HasFDerivAt q L θ) {μ : ℝ} (hkkt : ∀ h, 2 * inner ℝ θ h = μ * L h)
    (hact : q θ = 1) : μ = 2 * ‖θ‖ ^ 2 / 3 := by
  have := hkkt θ
  rw [onecon_euler hq hL, hact, real_inner_self_eq_norm_sq] at this
  linarith

lemma ne_zero_of_q_eq_one {q : E → ℝ} (hq : ∀ (s : ℝ) (x : E), q (s • x) = s ^ 3 * q x) {θ : E}
    (hact : q θ = 1) : θ ≠ 0 := by
  rintro rfl
  have := hq 0 0
  rw [zero_smul, hact] at this
  norm_num at this

/-- **`ex:onecon`, KKT points are critical points of `q` on the sphere.** If `2θ = μ ∇q(θ)` and
`q(θ) = 1`, then `Dq(θ) h = 0` for every `h` tangent to the sphere at `θ` (`⟪θ, h⟫ = 0`). -/
theorem onecon_critical {q : E → ℝ} (hq : ∀ (s : ℝ) (x : E), q (s • x) = s ^ 3 * q x) {θ : E}
    {L : E →L[ℝ] ℝ} (hL : HasFDerivAt q L θ) {μ : ℝ} (hkkt : ∀ h, 2 * inner ℝ θ h = μ * L h)
    (hact : q θ = 1) {h : E} (hh : inner ℝ θ h = 0) : L h = 0 := by
  have hμ : μ ≠ 0 := by
    rw [onecon_mu hq hL hkkt hact]
    have : ‖θ‖ ≠ 0 := norm_ne_zero_iff.2 (ne_zero_of_q_eq_one hq hact)
    positivity
  have := hkkt h
  rw [hh, mul_zero] at this
  exact (mul_eq_zero.1 this.symm).resolve_left hμ

/-- **`ex:onecon`, converse.** A critical point of `q` on the sphere with `q(θ) = 1` is a KKT point
with `μ = 2‖θ‖²/3`. -/
theorem onecon_kkt_of_critical {q : E → ℝ} (hq : ∀ (s : ℝ) (x : E), q (s • x) = s ^ 3 * q x)
    {θ : E} {L : E →L[ℝ] ℝ} (hL : HasFDerivAt q L θ) (hact : q θ = 1)
    (hcrit : ∀ h, inner ℝ θ h = 0 → L h = 0) (h : E) :
    2 * inner ℝ θ h = (2 * ‖θ‖ ^ 2 / 3) * L h := by
  have hθ : ‖θ‖ ≠ 0 := norm_ne_zero_iff.2 (ne_zero_of_q_eq_one hq hact)
  set c := inner ℝ θ h / ‖θ‖ ^ 2 with hc
  have hperp : inner ℝ θ (h - c • θ) = 0 := by
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hc]
    field_simp
    ring
  have hLh : L h = 3 * c := by
    have := hcrit _ hperp
    rw [map_sub, map_smul, onecon_euler hq hL, hact, smul_eq_mul, sub_eq_zero] at this
    linarith
  rw [hLh, hc]
  field_simp

/-- **`ex:onecon`, the normalized margin.** With a single margin function, `γ̄(φ) = q(φ)/‖φ‖³` is
constant along rays and equals `q(φ)` on the unit sphere, so maximizing it is maximizing the cubic
form `q` on the sphere. -/
theorem onecon_gammaBar {q : E → ℝ} (hq : ∀ (s : ℝ) (x : E), q (s • x) = s ^ 3 * q x) :
    (∀ φ : E, ‖φ‖ = 1 → q φ / ‖φ‖ ^ 3 = q φ) ∧
      ∀ (s : ℝ), 0 < s → ∀ φ : E, q (s • φ) / ‖s • φ‖ ^ 3 = q φ / ‖φ‖ ^ 3 := by
  refine ⟨fun φ hφ ↦ by rw [hφ]; simp, fun s hs φ ↦ ?_⟩
  rw [hq, norm_smul, Real.norm_of_nonneg hs.le, mul_pow]
  rcases eq_or_ne ‖φ‖ 0 with h | h
  · simp [h]
  · field_simp

end OneConstraint

/-! ## `ex:nuS3`: the splitting for `S₃`

Here `S` is the set of transpositions, `ν_S = |S| δ_e − 1_S` is `MAIS05.O56.nu` of `Family.lean`,
`𝒜_S = {(a,b,c) ∈ 𝒦 : abc⁻¹ ∈ S}` is `MAIS05.O56.Afam`, and
`c_χ = (1/n)(|S| χ(e) − Σ_{g∈S} conj χ(g))` is `splitCoefS3`. -/

/-- The set `S ⊆ S₃` of transpositions. -/
def swapsS3 : Finset S3 := univ.filter fun g ↦ g.IsSwap

lemma card_swapsS3 : swapsS3.card = 3 := card_isSwap

/-- `Afam` is `𝒜_S` for `S` the transpositions. -/
lemma Afam_eq : Afam = univ.filter fun x : (S3 × S3) × S3 ↦ x.1.1 * x.1.2 * x.2⁻¹ ∈ swapsS3 := by
  simp [Afam, swapsS3]

/-- **`ex:nuS3` ("The splitting for `S₃`"), `ν_S` for `S` the transpositions.** The function
`nu` of `Family.lean` is `ν_S = |S| δ_e − 1_S`. -/
theorem nuS3_eq_nuS (g : S3) :
    nu g = (swapsS3.card : ℝ) * (if g = 1 then 1 else 0) - (if g ∈ swapsS3 then 1 else 0) := by
  rw [card_swapsS3]
  simp only [nu, swapsS3, Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs <;> norm_num

/-- **`ex:nuS3`, the values of `ν_S`:** `3, −1, 0` on the identity, the transpositions and the
3-cycles. -/
theorem nuS3_values :
    nu 1 = 3 ∧ (∀ g : S3, g.IsSwap → nu g = -1) ∧ (∀ g : S3, g.IsThreeCycle → nu g = 0) := by
  refine ⟨?_, fun g hg ↦ ?_, fun g hg ↦ ?_⟩
  · have : ¬ (1 : S3).IsSwap := fun h ↦ isSwap_ne_one 1 h rfl
    simp [nu, this]
  · simp [nu, hg, isSwap_ne_one g hg]
  · have hs : ¬ g.IsSwap := fun h ↦ by
      have h1 := h.sign_eq
      rw [hg.sign] at h1
      exact absurd h1 (by decide)
    simp [nu, hs, hg.ne_one]

lemma nuS3_int : ∀ g : S3, ((if g = 1 then 3 else 0) - (if g.IsSwap then 1 else 0) : ℤ)
    = (Equiv.Perm.sign g : ℤ) + ((nfix g : ℤ) - 1) := by decide

/-- **`ex:nuS3`, comparing with the character table:** `ν_S = χ_sgn + χ_std`. -/
theorem nuS3_eq_sgn_add_std (g : S3) : nu g = sgnR g + χstd g := by
  have h := congrArg (Int.cast : ℤ → ℝ) (nuS3_int g)
  push_cast at h
  rw [χstd_eq, sgnR, ← h, nu]

/-- The coefficient `c_χ = (1/n)(|S| χ(e) − Σ_{g∈S} conj χ(g))` of `lem:split`, for `G = S₃` and `S`
the transpositions. -/
def splitCoefS3 (χ : S3 → ℂ) : ℂ :=
  (1 / (Fintype.card S3 : ℂ)) * ((swapsS3.card : ℂ) * χ 1 - ∑ g ∈ swapsS3, conj (χ g))

/-- **`ex:nuS3`, the coefficients:** `c_sgn = c_std = 1` (and `c_1 = 0`), and
`ν_S = c_sgn χ_sgn + c_std χ_std`. -/
theorem nuS3_coef :
    splitCoefS3 sgnChar = 1 ∧ splitCoefS3 stdChar = 1 ∧ splitCoefS3 1 = 0 ∧
      ∀ g : S3, (nu g : ℂ) = splitCoefS3 sgnChar * sgnChar g + splitCoefS3 stdChar * stdChar g := by
  have hsgn : ∑ g ∈ swapsS3, conj (sgnChar g) = -3 := by
    rw [sum_congr rfl fun g hg ↦ by
      rw [sgnChar, (Finset.mem_filter.1 hg).2.sign_eq]]
    simp [card_swapsS3]
  have hstd : ∑ g ∈ swapsS3, conj (stdChar g) = 0 :=
    sum_eq_zero fun g hg ↦ by
      rw [stdChar, χstd_of_isSwap (Finset.mem_filter.1 hg).2]; simp
  have h1 : splitCoefS3 sgnChar = 1 := by
    rw [splitCoefS3, hsgn, card_swapsS3, card_S3]
    simp [sgnChar]
    norm_num
  have h2 : splitCoefS3 stdChar = 1 := by
    rw [splitCoefS3, hstd, card_swapsS3, card_S3]
    simp [stdChar, χstd_one]
    norm_num
  refine ⟨h1, h2, ?_, fun g ↦ ?_⟩
  · rw [splitCoefS3, card_swapsS3, card_S3]
    simp [card_swapsS3]
  · rw [h1, h2, nuS3_eq_sgn_add_std, sgnChar_eq, stdChar]
    push_cast; ring

/-- **`ex:nuS3` ("The splitting for `S₃`"), the margin sum.** For every width `m` and every `θ`,
`Σ_{k ∈ 𝒜_S} q_k(θ) = 2 Σ_i (u_i·sgn)(v_i·sgn)(w_i·sgn) + 54 Σ_i tr(A(u_i) A(v_i) A(w_i)ᵀ)`,
with `S` the transpositions (`𝒜_S = Afam`, 108 constraints) and `A = stdMat`. -/
theorem nuS3_splitting {m : ℕ} (θ : Param S3 m) :
    ∑ x ∈ Afam, margin θ x.1 x.2
      = 2 * ∑ i, (∑ g, u θ i g * sgnR g) * (∑ g, v θ i g * sgnR g) * (∑ g, w θ i g * sgnR g)
        + 54 * ∑ i, (stdMat (u θ i) * stdMat (v θ i) * (stdMat (w θ i))ᵀ).trace := by
  have h1 : ∑ x ∈ Afam, margin θ x.1 x.2
      = ∑ a : S3, ∑ b : S3, ∑ c : S3, nu (a * b * c⁻¹) * logit .quad θ a b c :=
    sum_Afam (fun ab c ↦ logitVec θ (ab.1, ab.2, c))
  have h2 : ((∑ a : S3, ∑ b : S3, ∑ c : S3, nu (a * b * c⁻¹) * logit .quad θ a b c : ℝ) : ℂ)
      = l2inner (fun x ↦ (logit .quad θ x.1 x.2.1 x.2.2 : ℂ)) (psi sgnChar)
        + l2inner (fun x ↦ (logit .quad θ x.1 x.2.1 x.2.2 : ℂ)) (psi stdChar) := by
    rw [l2inner_eq_sum3, l2inner_eq_sum3]
    simp only [← sum_add_distrib]
    push_cast
    refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ sum_congr rfl fun c _ ↦ ?_
    simp only [psi, sgnChar_eq, stdChar, Complex.conj_ofReal, nuS3_eq_sgn_add_std]
    push_cast; ring
  apply Complex.ofReal_injective
  rw [h1, h2, l2inner_logit_psi_sgn, l2inner_logit_psi_std]
  push_cast; ring

/-! ## `ex:S3config`: the `S₃` instance of the single-irrep configuration

For `G = S₃`, `ρ = std`: `n = 6`, `d = 2`, `χ_max = 0` attained on the transpositions, `|S| = 3`,
`|𝒜| = 108`, `c_χ = 1`; with the pentagon frame `ℓ = 5`, `κ³ = 1/5`, and the configuration is the
pentagon family `fam p` of `Family.lean` (Section 4 of the paper). -/

/-- **`ex:S3config` ("The `S₃` instance"), `n = 6`, `d = 2`.** -/
theorem S3config_n_d : Fintype.card S3 = 6 ∧ χstd 1 = 2 := ⟨card_S3, χstd_one⟩

lemma χstd_of_ne_one_of_not_isSwap {g : S3} (h1 : g ≠ 1) (hs : ¬ g.IsSwap) : χstd g = -1 := by
  rw [χstd_eq, nfix_of_ne_one_of_not_isSwap g h1 hs]; norm_num

lemma swap01_ne_one : Equiv.swap (0 : Fin 3) 1 ∈ univ.erase (1 : S3) := by
  simp only [Finset.mem_erase, Finset.mem_univ, and_true]
  decide

/-- **`ex:S3config`, `χ_max = max_{g ≠ e} χ_std(g) = 0`, attained exactly on the transpositions**
(so `S = {g ≠ e : χ_std(g) = χ_max}` is the set of transpositions, `|S| = 3`). -/
theorem S3config_chiMax :
    (univ.erase (1 : S3)).sup' ⟨_, swap01_ne_one⟩ χstd = 0 ∧
      (∀ g : S3, (g ≠ 1 ∧ χstd g = 0) ↔ g.IsSwap) ∧ swapsS3.card = 3 := by
  have hle : ∀ g : S3, g ≠ 1 → χstd g ≤ 0 := by
    intro g hg
    by_cases hs : g.IsSwap
    · rw [χstd_of_isSwap hs]
    · rw [χstd_of_ne_one_of_not_isSwap hg hs]; norm_num
  refine ⟨le_antisymm ?_ ?_, fun g ↦ ⟨fun ⟨h1, h0⟩ ↦ ?_, fun hs ↦ ⟨isSwap_ne_one g hs,
    χstd_of_isSwap hs⟩⟩, card_swapsS3⟩
  · exact Finset.sup'_le _ _ fun g hg ↦ hle g (Finset.mem_erase.1 hg).1
  · have h := Finset.le_sup' χstd swap01_ne_one
    rwa [χstd_of_isSwap (by decide : (Equiv.swap (0 : Fin 3) 1).IsSwap)] at h
  · by_contra hs
    rw [χstd_of_ne_one_of_not_isSwap h1 hs] at h0
    norm_num at h0

/-- **`ex:S3config`, `|𝒜| = 36 · 3 = 108` and `c_χ = |S|(d − χ_max)/n = 1`** (which agrees with the
coefficient `c_std = 1` of `ex:nuS3`). -/
theorem S3config_card_coef :
    Afam.card = Fintype.card S3 ^ 2 * swapsS3.card ∧ Afam.card = 108 ∧
      (swapsS3.card : ℝ) * (χstd 1 - 0) / Fintype.card S3 = 1 ∧ splitCoefS3 stdChar = 1 := by
  refine ⟨by rw [Afam_card, card_S3, card_swapsS3]; norm_num, Afam_card, ?_, nuS3_coef.2.1⟩
  rw [card_swapsS3, χstd_one, card_S3]
  norm_num

/-- **`ex:S3config`, `κ³ = d²/(2ℓ(d − χ_max)) = 1/5`** for `d = 2`, `ℓ = 5`, `χ_max = 0`. -/
theorem S3config_kappa : κ ^ 3 = (χstd 1) ^ 2 / (2 * 5 * (χstd 1 - 0)) ∧ κ ^ 3 = 1 / 5 := by
  rw [χstd_one, κ_cube]
  norm_num

/-- **`ex:S3config`, the logits:** `f = χ_std(abc⁻¹)/(d − χ_max) = ½ χ_std(abc⁻¹)` at every point of
the pentagon family. -/
theorem S3config_logit (p : EuclideanSpace ℝ (Fin 7)) (a b c : S3) :
    logit .quad (fam p) a b c = χstd (a * b * c⁻¹) / (χstd 1 - 0) ∧
      logit .quad (fam p) a b c = (1 / 2) * χstd (a * b * c⁻¹) := by
  rw [logit_fam, κ_cube, χstd_one]
  constructor <;> ring

/-- **`ex:S3config`, the margins** are `1` on the transpositions (`𝒜`) and `3/2` on the 3-cycles,
and the slack is `C₀ = min_{g ∉ S ∪ {e}} (d − χ(g))/(d − χ_max) − 1 = 1/2` (the set
`G ∖ (S ∪ {e})` is nonempty and the quantity equals `1/2` on all of it). -/
theorem S3config_margins (p : EuclideanSpace ℝ (Fin 7)) :
    (∀ x ∈ marginSet S3, margin (fam p) x.1 x.2
        = (χstd 1 - χstd (x.1.1 * x.1.2 * x.2⁻¹)) / (χstd 1 - 0)) ∧
      (∀ x ∈ Afam, margin (fam p) x.1 x.2 = 1) ∧
      (∀ x ∈ marginSet S3, x ∉ Afam → margin (fam p) x.1 x.2 = 3 / 2) ∧
      (∃ g : S3, g ≠ 1 ∧ ¬ g.IsSwap) ∧
      (∀ g : S3, g ≠ 1 → ¬ g.IsSwap → (χstd 1 - χstd g) / (χstd 1 - 0) - 1 = 1 / 2) := by
  refine ⟨fun x _ ↦ ?_, fun x hx ↦ margin_fam_of_mem_Afam p hx,
    fun x hx hA ↦ margin_fam_of_not_mem_Afam p hx hA, ⟨finRotate 3, by decide, by decide⟩,
    fun g h1 hs ↦ ?_⟩
  · rw [margin_fam_eq, χstd_one]; ring
  · rw [χstd_of_ne_one_of_not_isSwap h1 hs, χstd_one]; norm_num

/-- `q_min = 1` on the pentagon family. -/
lemma qmin_fam (p : EuclideanSpace ℝ (Fin 7)) : qmin (fam p) = 1 := by
  refine le_antisymm ?_ (le_qmin fun q c hc ↦ ?_)
  · have hx : (((1 : S3), (1 : S3)), Equiv.swap (0 : Fin 3) 1) ∈ Afam := by
      simp only [Afam, Finset.mem_filter, Finset.mem_univ, true_and]
      decide
    have := qmin_le (fam p) (mem_marginSet.1 (Afam_subset hx))
    rwa [margin_fam_of_mem_Afam p hx] at this
  · have hx : (q, c) ∈ marginSet S3 := mem_marginSet.2 hc
    rw [margin_fam' p (q, c) hx]
    split_ifs <;> norm_num

/-- **`ex:S3config`, the norm and the normalized margin:** `‖θ‖² = 3nℓκ² = 90κ²` and
`γ̄ = 1/(54√10)` at every point of the pentagon family. -/
theorem S3config_norm_gammaBar (p : EuclideanSpace ℝ (Fin 7)) :
    ‖fam p‖ ^ 2 = 3 * Fintype.card S3 * 5 * κ ^ 2 ∧ ‖fam p‖ ^ 2 = 90 * κ ^ 2 ∧
      gammaBar (fam p) = 1 / (54 * √10) := by
  refine ⟨by rw [norm_fam, card_S3]; norm_num, norm_fam p, ?_⟩
  rw [gammaBar, qmin_fam, norm_fam_eq]
  have h90 : √90 = 3 * √10 := by
    rw [show (90 : ℝ) = 3 ^ 2 * 10 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have h10 : √10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have hc : (√90 * κ) ^ 3 = 54 * √10 := by
    rw [mul_pow, κ_cube, h90]
    linear_combination (27 / 5 * √10) * h10
  rw [hc]

/-- **`ex:S3config`, the multiplier:** `μ₀ = 1/(c_χ (n/d)² κ) = 1/(9κ)`, and the pentagon family
is a KKT point with this uniform multiplier on `𝒜` (`kkt_fam`). -/
theorem S3config_kkt (p : EuclideanSpace ℝ (Fin 7)) (h : Param S3 10) :
    1 / (1 * ((Fintype.card S3 : ℝ) / χstd 1) ^ 2 * κ) = 1 / (9 * κ) ∧
      (1 / (9 * κ)) * ∑ x ∈ Afam, marginD1 (fam p) h x.1 x.2 = 2 * inner ℝ (fam p) h := by
  refine ⟨?_, kkt_fam p h⟩
  rw [card_S3, χstd_one]
  norm_num

end O56

end MAIS05
