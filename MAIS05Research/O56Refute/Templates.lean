module

public import MAIS05.Exclusive

/-!
# Character templates (`lem:templates`) and `lem:elem`(c), for a general finite group

Paper `o56.tex`, §3.3 "Character templates". For a finite group `G`, an irreducible character
`χ`, the template `ψ_χ(a,b,c) = χ(abc⁻¹)` (`MAIS05.psi`), the inner product
`⟨F, H⟩ = Σ_x F(x) conj(H(x))` on `L²(G³)` (`MAIS05.l2inner`, conjugate-linear in the second slot,
as in the paper), and real weights `u, v, w : G → ℝ`, the paper puts
`Λ_χ(u,v,w) = Σ_{a,b,c} u(a) v(b) w(c) conj(χ(abc⁻¹))` (`templateForm`).

* `sum_eq_zero_of_mem_nontrivIrrChar`: `Σ_h χ(h) = 0` for a nontrivial irreducible character
  (fact (R1)), from Mathlib's character orthogonality `FDRep.char_orthonormal` through the
  project lemma `MAIS05.sum_irrChar_mul_inv`, paired with the trivial character
  (`one_mem_irrChar`).
* `templates_a` (Lemma 3.1(a)): `⟨g, ψ_χ⟩ = 0` for every `g : G³ → ℂ` depending on only two of the
  three variables.
* `templates_b` (Lemma 3.1(b)): `⟨f_θ, ψ_χ⟩ = 2 Σ_i Λ_χ(u_i, v_i, w_i)`.
* `templates_c` (Lemma 3.1(c)): `Λ_χ(u,v,w) = tr(û(ρ̄) v̂(ρ̄) ŵ(ρ̄)*)`, for an explicitly given
  unitary matrix representation `ρ` with character `χ` (`ρ` is an explicit argument here; the
  existence of such a `ρ` for every `χ ∈ IrrChar` is `templates_c_irr` in `General/UnitaryTrick.lean`).
* `templates_c_projection`, `templates_c_of_orthogonal` (Lemma 3.1(c), "in particular"): `Λ_χ`
  depends only on the components of `u, v, w` in `V_{[ρ]}`, the real span of the real and imaginary
  parts of the matrix coefficients of `ρ` (`isotypicSubspace`).
* `elem_c` (Lemma 3.3(c)): `⟨ℓ̃_θ, ψ_χ⟩ = ⟨f_θ, ψ_χ⟩`.

Parts (a), (b) and `elem_c` hold verbatim under the paper's hypothesis `χ ∈ NontrivIrrChar G`; the
variants with suffix `_of_sum_eq_zero` assume only `Σ_h χ(h) = 0`, which is all the proofs use.
-/

@[expose] public noncomputable section

open Finset
open scoped ComplexConjugate Matrix

set_option linter.unusedSectionVars false

namespace MAIS05

namespace O56

variable {G : Type} [Group G] [Fintype G]

/-! ## The trilinear form `Λ_χ` -/

/-- The trilinear form of the paper (§3.3, just before `lem:templates`):
`Λ_χ(u,v,w) = Σ_{a,b,c} u(a) v(b) w(c) conj(χ(abc⁻¹))`, for real weights `u, v, w ∈ ℝ^G`. -/
def templateForm (χ : G → ℂ) (u v w : G → ℝ) : ℂ :=
  ∑ a, ∑ b, ∑ c, ((u a * v b * w c : ℝ) : ℂ) * conj (χ (a * b * c⁻¹))

/-! ## (R1): the sum of a nontrivial irreducible character vanishes -/

/-- The character of the trivial one-dimensional representation is the constant `1`. -/
lemma character_trivial :
    (FDRep.of (Representation.trivial ℂ G ℂ)).character = 1 := by
  funext g
  unfold FDRep.character
  rw [FDRep.of_ρ']
  have : Representation.trivial ℂ G ℂ g = LinearMap.id := rfl
  rw [this, LinearMap.trace_id]
  simp

/-- The trivial character `1` is an irreducible character (norm-one criterion). -/
lemma one_mem_irrChar : (1 : G → ℂ) ∈ IrrChar G := by
  refine ⟨FDRep.of (Representation.trivial ℂ G ℂ), ?_, character_trivial⟩
  rw [FDRep.simple_iff_char_is_norm_one, character_trivial]
  simp [Nat.card_eq_fintype_card]

/-- **Fact (R1) of §3.1** ("Orthogonality of characters"), the case used in `lem:templates`(a):
`Σ_{h ∈ G} χ(h) = 0` for every nontrivial
irreducible character `χ`. Proof: orthogonality of `χ` and the trivial character
(`MAIS05.sum_irrChar_mul_inv`, from Mathlib's `FDRep.char_orthonormal`). -/
theorem sum_eq_zero_of_mem_nontrivIrrChar {χ : G → ℂ} (hχ : χ ∈ NontrivIrrChar G) :
    ∑ h, χ h = 0 := by
  have h := sum_irrChar_mul_inv hχ.1 one_mem_irrChar
  simpa [hχ.2] using h

/-! ## Reindexing the sums -/

lemma sum_conj_mul_inv_left {χ : G → ℂ} (hχ : ∑ h, χ h = 0) (a b : G) :
    ∑ c, conj (χ (a * b * c⁻¹)) = 0 := by
  have : ∑ c, χ (a * b * c⁻¹) = ∑ h, χ h :=
    Fintype.sum_equiv ((Equiv.inv G).trans (Equiv.mulLeft (a * b))) _ _ fun c ↦ by simp [mul_assoc]
  rw [← map_sum, this, hχ, map_zero]

lemma sum_conj_mul_inv_mid {χ : G → ℂ} (hχ : ∑ h, χ h = 0) (a c : G) :
    ∑ b, conj (χ (a * b * c⁻¹)) = 0 := by
  have : ∑ b, χ (a * b * c⁻¹) = ∑ h, χ h :=
    Fintype.sum_equiv ((Equiv.mulLeft a).trans (Equiv.mulRight c⁻¹)) _ _ fun b ↦ by simp
  rw [← map_sum, this, hχ, map_zero]

lemma sum_conj_mul_inv_right {χ : G → ℂ} (hχ : ∑ h, χ h = 0) (b c : G) :
    ∑ a, conj (χ (a * b * c⁻¹)) = 0 := by
  have : ∑ a, χ (a * b * c⁻¹) = ∑ h, χ h :=
    Fintype.sum_equiv (Equiv.mulRight (b * c⁻¹)) _ _ fun a ↦ by
      simp only [Equiv.coe_mulRight, mul_assoc]
  rw [← map_sum, this, hχ, map_zero]

lemma l2inner_eq_sum3 (F H : G × G × G → ℂ) :
    l2inner F H = ∑ a, ∑ b, ∑ c, F (a, b, c) * conj (H (a, b, c)) := by
  simp only [l2inner, Fintype.sum_prod_type]

/-! ## Part (a) -/

/-- `F : G³ → ℂ` depends on only two of the three variables `(a, b, c)`. -/
def DependsOnTwo (F : G × G × G → ℂ) : Prop :=
  (∃ h : G → G → ℂ, ∀ a b c, F (a, b, c) = h a b) ∨
    (∃ h : G → G → ℂ, ∀ a b c, F (a, b, c) = h a c) ∨
    (∃ h : G → G → ℂ, ∀ a b c, F (a, b, c) = h b c)

/-- **`lem:templates`(a) ("Templates", Lemma 3.1(a)), hypothesis-weakened form:** the conclusion
of `templates_a` under the hypothesis `Σ_h χ(h) = 0` only (implied by `χ ∈ NontrivIrrChar G`). -/
theorem templates_a_of_sum_eq_zero {χ : G → ℂ} (hχ : ∑ h, χ h = 0) {F : G × G × G → ℂ}
    (hF : DependsOnTwo F) : l2inner F (psi χ) = 0 := by
  rw [l2inner_eq_sum3]
  simp only [psi]
  rcases hF with ⟨h, hh⟩ | ⟨h, hh⟩ | ⟨h, hh⟩
  · refine sum_eq_zero fun a _ ↦ sum_eq_zero fun b _ ↦ ?_
    simp only [hh, ← mul_sum, sum_conj_mul_inv_left hχ, mul_zero]
  · refine sum_eq_zero fun a _ ↦ ?_
    rw [sum_comm]
    refine sum_eq_zero fun c _ ↦ ?_
    simp only [hh, ← mul_sum, sum_conj_mul_inv_mid hχ, mul_zero]
  · rw [sum_comm]
    refine sum_eq_zero fun b _ ↦ ?_
    rw [sum_comm]
    refine sum_eq_zero fun c _ ↦ ?_
    simp only [hh, ← mul_sum, sum_conj_mul_inv_right hχ, mul_zero]

/-- **`lem:templates`(a) ("Templates", Lemma 3.1(a)).** Let `χ` be a nontrivial irreducible
character of the finite group `G`. Then `⟨g, ψ_χ⟩ = 0` for every function `g` on `G³` that depends
on only two of the three variables. -/
theorem templates_a {χ : G → ℂ} (hχ : χ ∈ NontrivIrrChar G) {F : G × G × G → ℂ}
    (hF : DependsOnTwo F) : l2inner F (psi χ) = 0 :=
  templates_a_of_sum_eq_zero (sum_eq_zero_of_mem_nontrivIrrChar hχ) hF

/-! ## Part (b) -/

lemma l2inner_add (F F' H : G × G × G → ℂ) :
    l2inner (fun x ↦ F x + F' x) H = l2inner F H + l2inner F' H := by
  simp only [l2inner, add_mul, sum_add_distrib]

lemma l2inner_sum {ι : Type*} (s : Finset ι) (F : ι → G × G × G → ℂ) (H : G × G × G → ℂ) :
    l2inner (fun x ↦ ∑ i ∈ s, F i x) H = ∑ i ∈ s, l2inner (F i) H := by
  simp only [l2inner, sum_mul]
  exact sum_comm

lemma l2inner_cubic_eq_templateForm (χ : G → ℂ) (U V W : G → ℝ) :
    l2inner (fun x ↦ ((U x.1 * V x.2.1 * W x.2.2 : ℝ) : ℂ)) (psi χ) = templateForm χ U V W := by
  rw [l2inner_eq_sum3]
  rfl

/-- One neuron: `⟨(u(a)+v(b))² w(c), ψ_χ⟩ = 2 Λ_χ(u,v,w)`, if `Σ_h χ(h) = 0`. -/
lemma l2inner_neuron {χ : G → ℂ} (hχ : ∑ h, χ h = 0) (U V W : G → ℝ) :
    l2inner (fun x ↦ (((U x.1 + V x.2.1) ^ 2 * W x.2.2 : ℝ) : ℂ)) (psi χ)
      = 2 * templateForm χ U V W := by
  have hsplit : (fun x : G × G × G ↦ (((U x.1 + V x.2.1) ^ 2 * W x.2.2 : ℝ) : ℂ))
      = fun x ↦ (((U x.1 ^ 2 * W x.2.2 : ℝ) : ℂ) + ((V x.2.1 ^ 2 * W x.2.2 : ℝ) : ℂ))
        + 2 * ((U x.1 * V x.2.1 * W x.2.2 : ℝ) : ℂ) := by
    funext x; push_cast; ring
  have h1 : l2inner (fun x : G × G × G ↦ ((U x.1 ^ 2 * W x.2.2 : ℝ) : ℂ)) (psi χ) = 0 :=
    templates_a_of_sum_eq_zero hχ
      (Or.inr (Or.inl ⟨fun a c ↦ ((U a ^ 2 * W c : ℝ) : ℂ), fun _ _ _ ↦ rfl⟩))
  have h2 : l2inner (fun x : G × G × G ↦ ((V x.2.1 ^ 2 * W x.2.2 : ℝ) : ℂ)) (psi χ) = 0 :=
    templates_a_of_sum_eq_zero hχ
      (Or.inr (Or.inr ⟨fun b c ↦ ((V b ^ 2 * W c : ℝ) : ℂ), fun _ _ _ ↦ rfl⟩))
  have h3 : l2inner (fun x : G × G × G ↦ 2 * ((U x.1 * V x.2.1 * W x.2.2 : ℝ) : ℂ)) (psi χ)
      = 2 * templateForm χ U V W := by
    rw [← l2inner_cubic_eq_templateForm]
    simp only [l2inner, mul_sum, mul_assoc]
  rw [hsplit, l2inner_add, l2inner_add, h1, h2, h3, zero_add, zero_add]

/-- **`lem:templates`(b) ("Templates", Lemma 3.1(b)), hypothesis-weakened form:** the conclusion
of `templates_b` under the hypothesis `Σ_h χ(h) = 0` only. -/
theorem templates_b_of_sum_eq_zero {χ : G → ℂ} (hχ : ∑ h, χ h = 0) {m : ℕ} (θ : Param G m) :
    l2inner (fun x ↦ (logit .quad θ x.1 x.2.1 x.2.2 : ℂ)) (psi χ)
      = 2 * ∑ i, templateForm χ (u θ i) (v θ i) (w θ i) := by
  have : (fun x : G × G × G ↦ (logit .quad θ x.1 x.2.1 x.2.2 : ℂ))
      = fun x ↦ ∑ i, (((u θ i x.1 + v θ i x.2.1) ^ 2 * w θ i x.2.2 : ℝ) : ℂ) := by
    funext x
    simp [logit]
  rw [this, l2inner_sum, mul_sum]
  exact sum_congr rfl fun i _ ↦ l2inner_neuron hχ _ _ _

/-- **`lem:templates`(b) ("Templates", Lemma 3.1(b)).** Let `χ` be a nontrivial irreducible
character. For every parameter `θ = (u_i, v_i, w_i)_{i=1}^m` of the quadratic network,
`⟨f_θ, ψ_χ⟩ = 2 Σ_i Λ_χ(u_i, v_i, w_i)`. -/
theorem templates_b {χ : G → ℂ} (hχ : χ ∈ NontrivIrrChar G) {m : ℕ} (θ : Param G m) :
    l2inner (fun x ↦ (logit .quad θ x.1 x.2.1 x.2.2 : ℂ)) (psi χ)
      = 2 * ∑ i, templateForm χ (u θ i) (v θ i) (w θ i) :=
  templates_b_of_sum_eq_zero (sum_eq_zero_of_mem_nontrivIrrChar hχ) θ

/-! ## `lem:elem`(c) -/

/-- **`lem:elem`(c) ("Elementary properties", Lemma 3.3(c)), hypothesis-weakened form:** the
conclusion of `elem_c` under the hypothesis `Σ_h χ(h) = 0` only (any activation). -/
theorem elem_c_of_sum_eq_zero {χ : G → ℂ} (hχ : ∑ h, χ h = 0) (σ : Activation) {m : ℕ}
    (θ : Param G m) :
    l2inner (fun x ↦ (centeredLogit σ θ x : ℂ)) (psi χ)
      = l2inner (fun x ↦ (logit σ θ x.1 x.2.1 x.2.2 : ℂ)) (psi χ) := by
  have hsplit : (fun x ↦ (centeredLogit σ θ x : ℂ))
      = fun x ↦ (logit σ θ x.1 x.2.1 x.2.2 : ℂ)
        + (-(((1 / (Fintype.card G : ℝ)) * ∑ c', logit σ θ x.1 x.2.1 c' : ℝ) : ℂ)) := by
    funext x
    simp only [centeredLogit]
    push_cast; ring
  have h0 : l2inner (fun x : G × G × G ↦
      (-(((1 / (Fintype.card G : ℝ)) * ∑ c', logit σ θ x.1 x.2.1 c' : ℝ) : ℂ))) (psi χ) = 0 :=
    templates_a_of_sum_eq_zero hχ (Or.inl ⟨fun a b ↦
      (-(((1 / (Fintype.card G : ℝ)) * ∑ c', logit σ θ a b c' : ℝ) : ℂ)), fun _ _ _ ↦ rfl⟩)
  rw [hsplit, l2inner_add, h0, add_zero]

/-- **`lem:elem`(c) ("Elementary properties", Lemma 3.3(c)).** For every nontrivial irreducible
character `χ`, `⟨ℓ̃_θ, ψ_χ⟩ = ⟨f_θ, ψ_χ⟩`. (Stated for every activation `σ`; the paper's network
is `σ = x²`, i.e. `σ = .quad`.) -/
theorem elem_c {χ : G → ℂ} (hχ : χ ∈ NontrivIrrChar G) (σ : Activation) {m : ℕ}
    (θ : Param G m) :
    l2inner (fun x ↦ (centeredLogit σ θ x : ℂ)) (psi χ)
      = l2inner (fun x ↦ (logit σ θ x.1 x.2.1 x.2.2 : ℂ)) (psi χ) :=
  elem_c_of_sum_eq_zero (sum_eq_zero_of_mem_nontrivIrrChar hχ) σ θ

/-! ## Part (c): the Fourier form -/

section Fourier

variable {d : ℕ}

/-- The conjugate representation `ρ̄(g) = conj(ρ(g))` (entrywise complex conjugation). -/
def conjRep (ρ : G →* Matrix (Fin d) (Fin d) ℂ) : G →* Matrix (Fin d) (Fin d) ℂ :=
  (((starRingEnd ℂ).mapMatrix : Matrix (Fin d) (Fin d) ℂ →+* Matrix (Fin d) (Fin d) ℂ)
    |>.toMonoidHom).comp ρ

lemma conjRep_apply (ρ : G →* Matrix (Fin d) (Fin d) ℂ) (g : G) :
    conjRep ρ g = (ρ g).map (starRingEnd ℂ) := rfl

/-- The Fourier transform (R3) `û(ρ) = Σ_g u(g) ρ(g)` of `u ∈ ℝ^G` at a matrix representation. -/
def fourierHat (u : G → ℝ) (ρ : G →* Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  ∑ g, (u g : ℂ) • ρ g

lemma trace_sum_mul3 {ι : Type*} [Fintype ι] (A B C : ι → Matrix (Fin d) (Fin d) ℂ) :
    ((∑ a, A a) * (∑ b, B b) * (∑ c, C c)).trace = ∑ a, ∑ b, ∑ c, (A a * B b * C c).trace := by
  simp only [Finset.sum_mul, Matrix.trace_sum]
  refine sum_congr rfl fun a _ ↦ ?_
  simp only [Finset.mul_sum, Finset.sum_mul, Matrix.trace_sum]
  rw [Finset.sum_comm]

/-- For unitary `ρ`, `conj(tr ρ(abc⁻¹)) = tr(ρ̄(a) ρ̄(b) ρ̄(c)*)`. -/
lemma conj_trace_mul_inv (ρ : G →* Matrix (Fin d) (Fin d) ℂ)
    (hρ : ∀ g, ρ g ∈ Matrix.unitaryGroup (Fin d) ℂ) (a b c : G) :
    conj (ρ (a * b * c⁻¹)).trace
      = (conjRep ρ a * conjRep ρ b * (conjRep ρ c)ᴴ).trace := by
  have hinv : ρ c⁻¹ = star (ρ c) := by
    have h1 : ρ c⁻¹ * ρ c = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    have h2 : ρ c * star (ρ c) = 1 := Matrix.mem_unitaryGroup_iff.1 (hρ c)
    calc ρ c⁻¹ = ρ c⁻¹ * (ρ c * star (ρ c)) := by rw [h2, mul_one]
      _ = star (ρ c) := by rw [← mul_assoc, h1, one_mul]
  have hconjT : (conjRep ρ c)ᴴ = (star (ρ c)).map (starRingEnd ℂ) := by
    ext i j
    simp [conjRep_apply, Matrix.conjTranspose_apply, Matrix.star_apply]
  rw [hconjT, map_mul, map_mul, hinv, conjRep_apply, conjRep_apply]
  rw [Matrix.trace]
  simp only [Matrix.trace, Matrix.diag, map_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.mul_apply, Matrix.map_apply, map_sum, map_mul]

/-- **`lem:templates`(c) ("Templates", Lemma 3.1(c)), trace formula.** Let `ρ` be a unitary
matrix representation of `G` with character `χ = tr ∘ ρ`. Then for all `u, v, w ∈ ℝ^G`,
`Λ_χ(u,v,w) = tr(û(ρ̄) v̂(ρ̄) ŵ(ρ̄)*)`, where `û(ρ̄) = Σ_g u(g) ρ̄(g)`.

The paper takes `χ = χ_ρ` nontrivial irreducible and `ρ` unitary ("after a choice of invariant
inner product we may assume `ρ(g)` unitary", §3.1); the identity holds for every unitary `ρ`, so
neither irreducibility nor nontriviality is assumed here. -/
theorem templates_c (ρ : G →* Matrix (Fin d) (Fin d) ℂ)
    (hρ : ∀ g, ρ g ∈ Matrix.unitaryGroup (Fin d) ℂ) {χ : G → ℂ} (hχ : ∀ g, χ g = (ρ g).trace)
    (u v w : G → ℝ) :
    templateForm χ u v w
      = (fourierHat u (conjRep ρ) * fourierHat v (conjRep ρ)
          * (fourierHat w (conjRep ρ))ᴴ).trace := by
  rw [fourierHat, fourierHat, fourierHat, Matrix.conjTranspose_sum, trace_sum_mul3]
  simp only [templateForm, hχ, conj_trace_mul_inv ρ hρ]
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ sum_congr rfl fun c _ ↦ ?_
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  push_cast
  ring

/-- The isotypic subspace `V_{[ρ]} ⊆ ℝ^G` (§3.1): the real span of the real and imaginary parts of
the matrix coefficients `g ↦ ρ(g)_{ij}`. -/
def isotypicSubspace (ρ : G →* Matrix (Fin d) (Fin d) ℂ) : Submodule ℝ (EuclideanSpace ℝ G) :=
  Submodule.span ℝ
    (Set.range (fun ij : Fin d × Fin d ↦ WithLp.toLp 2 fun g ↦ (ρ g ij.1 ij.2).re) ∪
      Set.range (fun ij : Fin d × Fin d ↦ WithLp.toLp 2 fun g ↦ (ρ g ij.1 ij.2).im))

/-- If `u − u'` is orthogonal to `V_{[ρ]}`, then `û(ρ̄) = û'(ρ̄)`. -/
lemma fourierHat_conjRep_eq_of_orthogonal (ρ : G →* Matrix (Fin d) (Fin d) ℂ)
    {u u' : EuclideanSpace ℝ G} (hu : u - u' ∈ (isotypicSubspace ρ)ᗮ) :
    fourierHat u (conjRep ρ) = fourierHat u' (conjRep ρ) := by
  have key : ∀ f : G → ℝ, WithLp.toLp 2 f ∈ isotypicSubspace ρ → ∑ g, (u g - u' g) * f g = 0 := by
    intro f hf
    have := (Submodule.mem_orthogonal' _ _).1 hu _ hf
    simpa [PiLp.inner_apply, mul_comm] using this
  have hre : ∀ i j, ∑ g, (u g - u' g) * (ρ g i j).re = 0 := fun i j ↦
    key _ (Submodule.subset_span (Or.inl ⟨(i, j), rfl⟩))
  have him : ∀ i j, ∑ g, (u g - u' g) * (ρ g i j).im = 0 := fun i j ↦
    key _ (Submodule.subset_span (Or.inr ⟨(i, j), rfl⟩))
  rw [← sub_eq_zero]
  ext i j
  simp only [fourierHat, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    conjRep_apply, Matrix.map_apply, Matrix.zero_apply, ← sum_sub_distrib]
  have : ∀ g, (u g : ℂ) * (starRingEnd ℂ) (ρ g i j) - (u' g : ℂ) * (starRingEnd ℂ) (ρ g i j)
      = (((u g - u' g) * (ρ g i j).re : ℝ) : ℂ)
        - (((u g - u' g) * (ρ g i j).im : ℝ) : ℂ) * Complex.I := by
    intro g
    apply Complex.ext <;> simp <;> ring
  simp only [this, sum_sub_distrib, ← sum_mul, ← Complex.ofReal_sum, hre, him]
  simp

/-- **`lem:templates`(c) ("Templates", Lemma 3.1(c)), "in particular" clause, orthogonality
form.** For unitary `ρ` with character `χ`: if `u − u'`, `v − v'`, `w − w'` are orthogonal to
`V_{[ρ]}` (i.e. `u, u'` have the same component in `V_{[ρ]}`, etc.), then
`Λ_χ(u,v,w) = Λ_χ(u',v',w')`. -/
theorem templates_c_of_orthogonal (ρ : G →* Matrix (Fin d) (Fin d) ℂ)
    (hρ : ∀ g, ρ g ∈ Matrix.unitaryGroup (Fin d) ℂ) {χ : G → ℂ} (hχ : ∀ g, χ g = (ρ g).trace)
    {u v w u' v' w' : EuclideanSpace ℝ G} (hu : u - u' ∈ (isotypicSubspace ρ)ᗮ)
    (hv : v - v' ∈ (isotypicSubspace ρ)ᗮ) (hw : w - w' ∈ (isotypicSubspace ρ)ᗮ) :
    templateForm χ u v w = templateForm χ u' v' w' := by
  rw [templates_c ρ hρ hχ, templates_c ρ hρ hχ, fourierHat_conjRep_eq_of_orthogonal ρ hu,
    fourierHat_conjRep_eq_of_orthogonal ρ hv, fourierHat_conjRep_eq_of_orthogonal ρ hw]

/-- **`lem:templates`(c) ("Templates", Lemma 3.1(c)), "in particular" clause.** For unitary `ρ`
with character `χ`, `Λ_χ` depends only on the components of `u, v, w` in `V_{[ρ]}`:
`Λ_χ(u,v,w) = Λ_χ(Pu, Pv, Pw)` with `P` the orthogonal projection of `ℝ^G` onto `V_{[ρ]}`. -/
theorem templates_c_projection (ρ : G →* Matrix (Fin d) (Fin d) ℂ)
    (hρ : ∀ g, ρ g ∈ Matrix.unitaryGroup (Fin d) ℂ) {χ : G → ℂ} (hχ : ∀ g, χ g = (ρ g).trace)
    (u v w : EuclideanSpace ℝ G) :
    templateForm χ u v w
      = templateForm χ ((isotypicSubspace ρ).starProjection u)
          ((isotypicSubspace ρ).starProjection v) ((isotypicSubspace ρ).starProjection w) :=
  templates_c_of_orthogonal ρ hρ hχ (Submodule.sub_starProjection_mem_orthogonal u)
    (Submodule.sub_starProjection_mem_orthogonal v) (Submodule.sub_starProjection_mem_orthogonal w)

end Fourier

end O56

end MAIS05
