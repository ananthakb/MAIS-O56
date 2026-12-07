module

public import MAIS05Research.O56Refute.Structure.Aliasing

/-!
# Prop. `prop:Dn` (*No aliasing for `D_n`, `n ≥ 7`*)

Paper `paper/o56.tex`, Appendix F.4 `sec:structure`, subsection "Dihedral groups".

The certified Lean model is built over `S₃`. For `D_n` this file rebuilds the part of the extended
pair model the proposition is about, over an arbitrary finite group `G` with a representation
`ρ : G →* M₂(ℝ)`: the linear part of the extended margins (`D1extG`, copied from `D1ext`; for
`G = S₃` it is literally the certified one, `gramG_S3`), the centred active Jacobian over the active
set `A_S = {abc⁻¹ ∈ S}` and its Gram form `gramG = J_extᵀ J_ext`.

The `V_[ρ]`-coordinates are parametrized by matrices: `embV ρ X` has slot functions
`x ↦ ⟨X_slot, ρ(x)⟩_F`, which span the `ρ`-isotypic component. On them the frame map acts by
`frameV` (`X ↦ R_α X`, `Y ↦ Y R_βᵀ`, `Z ↦ R_α Z R_βᵀ`), as in the paper's definition of `L(α, β)`.
For `S₃`, `frameMap_embV` checks this against the certified `frameMap`, and `embV_penX_S3` checks
that the pentagon base point `penX κ` is `x₀`. The `V_[ρ]`-block of `Γ̃(α, β)` is `gramBlock`.

## Statements

* `gramBlock_const` (abstract form): for any `G`, `ρ`, union of conjugacy classes `S`, base point
  `x₀ ∈ V_[ρ]`, and any `g` with `ρ(g) = R_{2π/n}`, `n ≥ 7`, the block is independent of `(α, β)`.
  The proof is the paper's: relabelling by `g` shifts `α` (and `β`) by `2π/n` on `V_[ρ]`
  (`relG_left_embV`, `relG_right_embV`, `gramG_relG`), the entries have degree `≤ 6`
  (`gramBlock_trigPoly`), and `TrigPoly2R.eq_const_of_periodic`.
* `rhoD n k`: the representation `ρ_k` of `DihedralGroup n` (`r^i ↦ R(2πki/n)`,
  `s r^i ↦ diag(1,−1) R(2πki/n)`); `coprime_of_injective` (faithful ⇒ `gcd(k, n) = 1`),
  `exists_rot_of_coprime` (then `ρ_k(r^{k'}) = R_{2π/n}`).
* `noAliasing_Dn`: **Prop. `prop:Dn`**, for every faithful `ρ_k`, every union of conjugacy classes
  `S` and every base point in `V_[ρ]`; `noAliasing_Dn_pentagon`: the paper's configuration
  (`S = {r^{±k'}}`, `Spaper`, and the pentagon family `penX c`, any scale `c`).

Differences from the paper: the statement is proved for every base point in `V_[ρ]` and every
conjugation-invariant `S` (the paper's family and `S` are special cases); the paper's family on
`D_n` (Theorem `thm:config`) is not otherwise built (its exactness/KKT properties are not needed
for this proposition); only the Gram block is treated, which is what the proposition asserts.
-/

@[expose] public noncomputable section

open Finset Real

set_option linter.unusedSectionVars false

namespace MAIS05

namespace O56

open Alias

namespace GenExt

variable {G : Type} [Group G] [Fintype G] [DecidableEq G]

/-! ## 1. The extended pair model over an arbitrary finite group (linear part) -/

/-- The index set of the extended space over `G`: `(i, slot, g)` and `ε_j(g)`. -/
abbrev Idx (G : Type) : Type := (Fin 10 × Fin 3 × G) ⊕ (Fin 5 × G)

/-- `z_{j,s}(a, b) = u_{2j+s}(a) + v_{2j+s}(b)`. -/
def zG (θ : Idx G → ℝ) (j : Fin 5) (s : Fin 2) (a b : G) : ℝ :=
  θ (Sum.inl (nIdx j s, 0, a)) + θ (Sum.inl (nIdx j s, 1, b))

/-- The pair-`j` trilinear term `z_j(θ)ᵀ W_j(h) z_j(k)` at `(a, b, c)` (as `pairTri`). -/
def pairTriG (θ h k : Idx G → ℝ) (j : Fin 5) (a b c : G) : ℝ :=
  ptri (zG θ j 0 a b) (zG θ j 1 a b) (h (Sum.inl (nIdx j 0, 2, c))) (h (Sum.inl (nIdx j 1, 2, c)))
    (h (Sum.inr (j, c))) (zG k j 0 a b) (zG k j 1 a b)

/-- The part of the extended logit linear in `h` (as `D1ext`). -/
def D1extG (θ h : Idx G → ℝ) (a b c : G) : ℝ :=
  ∑ j, (2 * pairTriG θ θ h j a b c + pairTriG θ h θ j a b c)

/-- The part of the extended margin linear in `h` (as `marginD1Ext`). -/
def marginD1G (θ h : Idx G → ℝ) (p : G × G) (c : G) : ℝ :=
  D1extG θ h p.1 p.2 (p.1 * p.2) - D1extG θ h p.1 p.2 c

/-- The centred linear margin (as `cD1Ext`): the rows of the centred active Jacobian `J_ext`. -/
def cD1G (A : Finset ((G × G) × G)) (θ h : Idx G → ℝ) (x : (G × G) × G) : ℝ :=
  marginD1G θ h x.1 x.2 - (∑ y ∈ A, marginD1G θ h y.1 y.2) / A.card

/-- The Gram form `J_extᵀ J_ext` (as `gramExt`). -/
def gramG (A : Finset ((G × G) × G)) (θ h k : Idx G → ℝ) : ℝ :=
  ∑ x ∈ A, cD1G A θ h x * cD1G A θ k x

/-- (Toward Prop. `prop:Dn`, *No aliasing for `D_n`, `n ≥ 7`*.) For `G = S₃` these are the objects of the certified model. -/
theorem gramG_S3 (θ h k : ExtE) : gramG Afam θ.ofLp h.ofLp k.ofLp = gramExt θ h k := rfl

/-- The active set `A_S = {((a, b), c) : a b c⁻¹ ∈ S}`. -/
def actSet (S : Finset G) : Finset ((G × G) × G) := univ.filter fun x ↦ x.1.1 * x.1.2 * x.2⁻¹ ∈ S

/-! ## 2. Relabelling -/

/-- The relabelling `a ↦ g⁻¹ a`, `b ↦ b h`, `c ↦ g⁻¹ c h` of the data, on parameters. -/
def relG (g h : G) (θ : Idx G → ℝ) : Idx G → ℝ
  | Sum.inl (i, k, x) => θ (Sum.inl (i, k, (if k = 1 then 1 else g)⁻¹ * x * (if k = 0 then 1 else h)))
  | Sum.inr (j, x) => θ (Sum.inr (j, g⁻¹ * x * h))

variable (g h : G)

lemma zG_relG (θ : Idx G → ℝ) j s a b : zG (relG g h θ) j s a b = zG θ j s (g⁻¹ * a) (b * h) := by
  simp [zG, relG]

lemma pairTriG_relG (θ θ' θ'' : Idx G → ℝ) (j : Fin 5) (a b c : G) :
    pairTriG (relG g h θ) (relG g h θ') (relG g h θ'') j a b c
      = pairTriG θ θ' θ'' j (g⁻¹ * a) (b * h) (g⁻¹ * c * h) := by
  simp [pairTriG, zG_relG, relG]

lemma D1extG_relG (θ θ' : Idx G → ℝ) (a b c : G) :
    D1extG (relG g h θ) (relG g h θ') a b c = D1extG θ θ' (g⁻¹ * a) (b * h) (g⁻¹ * c * h) := by
  simp only [D1extG, pairTriG_relG]

/-- The induced map on constraints. -/
def relTG (x : (G × G) × G) : (G × G) × G := ((g⁻¹ * x.1.1, x.1.2 * h), g⁻¹ * x.2 * h)

lemma marginD1G_relG (θ θ' : Idx G → ℝ) (x : (G × G) × G) :
    marginD1G (relG g h θ) (relG g h θ') x.1 x.2 = marginD1G θ θ' (relTG g h x).1 (relTG g h x).2 := by
  simp only [marginD1G, D1extG_relG, relTG]
  rw [show g⁻¹ * (x.1.1 * x.1.2) * h = g⁻¹ * x.1.1 * (x.1.2 * h) by group]

variable {g h}

lemma relTG_mem {S : Finset G} (hS : ∀ g x, x ∈ S → g⁻¹ * x * g ∈ S) (x : (G × G) × G)
    (hx : x ∈ actSet S) : relTG g h x ∈ actSet S := by
  simp only [actSet, mem_filter, mem_univ, true_and, relTG] at hx ⊢
  have := hS g _ hx
  convert this using 1
  simp only [mul_inv_rev, inv_inv]
  group

lemma sum_actSet_relTG {S : Finset G} (hS : ∀ g x, x ∈ S → g⁻¹ * x * g ∈ S)
    (F : (G × G) × G → ℝ) : ∑ x ∈ actSet S, F (relTG g h x) = ∑ x ∈ actSet S, F x :=
  Finset.sum_nbij' (relTG g h) (relTG g⁻¹ h⁻¹) (fun x hx ↦ relTG_mem hS x hx)
    (fun x hx ↦ relTG_mem hS x hx) (fun x _ ↦ by simp [relTG, mul_assoc])
    (fun x _ ↦ by simp [relTG, mul_assoc]) (fun _ _ ↦ rfl)

/-- (Toward Prop. `prop:Dn`, *No aliasing for `D_n`, `n ≥ 7`*.) **The relabelling permutes the active set and leaves the Gram form invariant**, whenever `S` is
a union of conjugacy classes. -/
theorem gramG_relG {S : Finset G} (hS : ∀ g x, x ∈ S → g⁻¹ * x * g ∈ S) (θ θ' θ'' : Idx G → ℝ) :
    gramG (actSet S) (relG g h θ) (relG g h θ') (relG g h θ'') = gramG (actSet S) θ θ' θ'' := by
  have hc : ∀ (ψ : Idx G → ℝ) x, cD1G (actSet S) (relG g h θ) (relG g h ψ) x
      = cD1G (actSet S) θ ψ (relTG g h x) := fun ψ x ↦ by
    simp only [cD1G, marginD1G_relG]
    rw [sum_actSet_relTG hS (fun y ↦ marginD1G θ ψ y.1 y.2)]
  simp only [gramG, hc]
  exact sum_actSet_relTG hS (fun y ↦ cD1G (actSet S) θ θ' y * cD1G (actSet S) θ θ'' y)

/-! ## 3. The `V_[ρ]`-coordinates and the frame action on them -/

/-- The slots: `(i, k)` for the neuron slots and `j` for `ε_j`. -/
abbrev MatIdx : Type := (Fin 10 × Fin 3) ⊕ Fin 5

/-- **The `V_[ρ]`-coordinates.** A family of `2 × 2` matrices `X` gives the parameter whose every
slot function is pure `ρ`-isotypic: `x ↦ ⟨X_slot, ρ(x)⟩_F`. -/
def embV (ρ : G →* Matrix (Fin 2) (Fin 2) ℝ) (X : MatIdx → Matrix (Fin 2) (Fin 2) ℝ) :
    Idx G → ℝ
  | Sum.inl (i, k, x) => frob (X (Sum.inl (i, k))) (ρ x)
  | Sum.inr (j, x) => frob (X (Sum.inr j)) (ρ x)

/-- **The frame action `L(α, β)` on the `V_[ρ]`-coordinates**: `X ↦ R_α X` (`u`), `Y ↦ Y R_βᵀ` (`v`),
`Z ↦ R_α Z R_βᵀ` (`w` and `ε`). -/
def frameV (α β : ℝ) (X : MatIdx → Matrix (Fin 2) (Fin 2) ℝ) : MatIdx → Matrix (Fin 2) (Fin 2) ℝ
  | Sum.inl (i, k) => rotM (frameA α k) * X (Sum.inl (i, k)) * (rotM (frameB β k)).transpose
  | Sum.inr j => rotM α * X (Sum.inr j) * (rotM β).transpose

/-- The standard representation of `S₃` as a monoid homomorphism. -/
def rhoHom : S3 →* Matrix (Fin 2) (Fin 2) ℝ where
  toFun := rho
  map_one' := rho_one
  map_mul' := rho_mul

/-- (Toward Prop. `prop:Dn`, *No aliasing for `D_n`, `n ≥ 7`*.) For `G = S₃` the frame action of the certified model acts on `V_[ρ]` exactly by `frameV`. -/
theorem frameMap_embV (α β : ℝ) (X : MatIdx → Matrix (Fin 2) (Fin 2) ℝ) :
    frameMap α β (WithLp.toLp 2 (embV rhoHom X))
      = WithLp.toLp 2 (embV rhoHom (frameV α β X)) := by
  ext x
  rw [frameMap_apply]
  rcases x with ⟨i, k, x⟩ | ⟨j, x⟩
  · simp only [frameF, frameSlot]
    exact congrFun (slotLR_frob _ _ (X (Sum.inl (i, k)))) x
  · simp only [frameF, frameSlot]
    exact congrFun (slotLR_frob _ _ (X (Sum.inr j))) x

lemma frob_rot_left (A B : Matrix (Fin 2) (Fin 2) ℝ) (φ : ℝ) :
    frob A (rotM (-φ) * B) = frob (rotM φ * A) B := by
  simp only [frob, rotM, Matrix.mul_apply, Fin.sum_univ_two, cos_neg, sin_neg]
  simp; ring

lemma frob_rot_right (A B : Matrix (Fin 2) (Fin 2) ℝ) (φ : ℝ) :
    frob A (B * rotM φ) = frob (A * (rotM φ).transpose) B := by
  simp only [frob, rotM, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
  simp; ring

lemma map_inv_of_rot {ρ : G →* Matrix (Fin 2) (Fin 2) ℝ} {g : G} {φ : ℝ} (hg : ρ g = rotM φ) :
    ρ g⁻¹ = rotM (-φ) := by
  have h1 : ρ g⁻¹ * ρ g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  calc ρ g⁻¹ = ρ g⁻¹ * (rotM φ * rotM (-φ)) := by rw [rotM_mul, add_neg_cancel, rotM_zero, mul_one]
    _ = (ρ g⁻¹ * ρ g) * rotM (-φ) := by rw [hg, mul_assoc]
    _ = rotM (-φ) := by rw [h1, one_mul]

/-- (Toward Prop. `prop:Dn`, *No aliasing for `D_n`, `n ≥ 7`*.) **Aliasing on `V_[ρ]` (left).** If `ρ(g) = R_φ`, relabelling the data by `g` on the left
acts on the `V_[ρ]`-coordinates as the frame rotation `α ↦ α + φ`. -/
theorem relG_left_embV {ρ : G →* Matrix (Fin 2) (Fin 2) ℝ} {g : G} {φ : ℝ} (hg : ρ g = rotM φ)
    (α β : ℝ) (X : MatIdx → Matrix (Fin 2) (Fin 2) ℝ) :
    relG g 1 (embV ρ (frameV α β X)) = embV ρ (frameV (α + φ) β X) := by
  have hinv := map_inv_of_rot hg
  funext x
  rcases x with ⟨i, k, x⟩ | ⟨j, x⟩
  · fin_cases k
    · simp only [relG, embV, frameV, frameA, frameB]
      simp only [Fin.zero_eta, Fin.isValue, zero_ne_one, ↓reduceIte, mul_one, map_mul, hinv,
        frob_rot_left, ← Matrix.mul_assoc, rotM_mul, add_comm φ α]
    · simp [relG, embV, frameV, frameA, frameB]
    · simp only [relG, embV, frameV, frameA, frameB]
      simp only [Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, map_mul, hinv,
        frob_rot_left, ← Matrix.mul_assoc, rotM_mul, add_comm φ α]
  · simp only [relG, embV, frameV, mul_one, map_mul, hinv, frob_rot_left, ← Matrix.mul_assoc,
      rotM_mul, add_comm φ α]

/-- (Toward Prop. `prop:Dn`, *No aliasing for `D_n`, `n ≥ 7`*.) **Aliasing on `V_[ρ]` (right).** If `ρ(h) = R_ψ`, relabelling the data by `h` on the right
acts on the `V_[ρ]`-coordinates as the frame rotation `β ↦ β + ψ`. -/
theorem relG_right_embV {ρ : G →* Matrix (Fin 2) (Fin 2) ℝ} {h : G} {ψ : ℝ} (hh : ρ h = rotM ψ)
    (α β : ℝ) (X : MatIdx → Matrix (Fin 2) (Fin 2) ℝ) :
    relG 1 h (embV ρ (frameV α β X)) = embV ρ (frameV α (β + ψ) X) := by
  have e : ∀ A : Matrix (Fin 2) (Fin 2) ℝ, A * (rotM (β + ψ)).transpose
      = A * (rotM β).transpose * (rotM ψ).transpose := by
    intro A
    rw [Matrix.mul_assoc, ← Matrix.transpose_mul, rotM_mul, add_comm ψ β]
  funext x
  rcases x with ⟨i, k, x⟩ | ⟨j, x⟩
  · fin_cases k
    · simp [relG, embV, frameV, frameA, frameB]
    · simp only [relG, embV, frameV, frameA, frameB]
      simp only [Fin.mk_one, Fin.isValue, ↓reduceIte, inv_one, one_mul, one_ne_zero, map_mul, hh,
        frob_rot_right, e]
    · simp only [relG, embV, frameV, frameA, frameB]
      simp only [Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte, inv_one, one_mul,
        map_mul, hh, frob_rot_right, e]
  · simp only [relG, embV, frameV, inv_one, one_mul, map_mul, hh, frob_rot_right, e]

/-! ## 4. The Fourier degree on `V_[ρ]` -/

lemma frob_rotM_expand (a b : ℝ) (X M : Matrix (Fin 2) (Fin 2) ℝ) :
    frob (rotM a * X * (rotM b).transpose) M
      = cos a * cos b * frob X M + cos a * sin b * frob (X * Jmat.transpose) M
        + sin a * cos b * frob (Jmat * X) M + sin a * sin b * frob (Jmat * X * Jmat.transpose) M := by
  simp only [frob, rotM, Jmat, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
  simp; ring

lemma cos_frameA_trigPoly (k : Fin 3) : TrigPoly2R 1 (fun a (_ : ℝ) ↦ cos (frameA a k)) := by
  fin_cases k
  · exact TrigPoly2R.cos_fst.congr fun _ _ ↦ by simp [frameA]
  · exact (TrigPoly2R.const 1).congr fun _ _ ↦ by simp [frameA]
  · exact TrigPoly2R.cos_fst.congr fun _ _ ↦ by simp [frameA]

lemma sin_frameA_trigPoly (k : Fin 3) : TrigPoly2R 1 (fun a (_ : ℝ) ↦ sin (frameA a k)) := by
  fin_cases k
  · exact TrigPoly2R.sin_fst.congr fun _ _ ↦ by simp [frameA]
  · exact (TrigPoly2R.const 0).congr fun _ _ ↦ by simp [frameA]
  · exact TrigPoly2R.sin_fst.congr fun _ _ ↦ by simp [frameA]

lemma cos_frameB_trigPoly (k : Fin 3) : TrigPoly2R 1 (fun (_ : ℝ) b ↦ cos (frameB b k)) := by
  fin_cases k
  · exact (TrigPoly2R.const 1).congr fun _ _ ↦ by simp [frameB]
  · exact TrigPoly2R.cos_snd.congr fun _ _ ↦ by simp [frameB]
  · exact TrigPoly2R.cos_snd.congr fun _ _ ↦ by simp [frameB]

lemma sin_frameB_trigPoly (k : Fin 3) : TrigPoly2R 1 (fun (_ : ℝ) b ↦ sin (frameB b k)) := by
  fin_cases k
  · exact (TrigPoly2R.const 0).congr fun _ _ ↦ by simp [frameB]
  · exact TrigPoly2R.sin_snd.congr fun _ _ ↦ by simp [frameB]
  · exact TrigPoly2R.sin_snd.congr fun _ _ ↦ by simp [frameB]

lemma frob_frame_trigPoly {f g f' g' : ℝ → ℝ} (hf : TrigPoly2R 1 (fun a (_ : ℝ) ↦ f a))
    (hg : TrigPoly2R 1 (fun (_ : ℝ) b ↦ g b)) (hf' : TrigPoly2R 1 (fun a (_ : ℝ) ↦ f' a))
    (hg' : TrigPoly2R 1 (fun (_ : ℝ) b ↦ g' b)) (c₁ c₂ c₃ c₄ : ℝ) :
    TrigPoly2R 1 (fun a b ↦ f a * g b * c₁ + f a * g' b * c₂ + f' a * g b * c₃
      + f' a * g' b * c₄) :=
  (((((TrigPoly2R.mul_sep hf hg).const_mul c₁).add ((TrigPoly2R.mul_sep hf hg').const_mul c₂)).add
    ((TrigPoly2R.mul_sep hf' hg).const_mul c₃)).add
    ((TrigPoly2R.mul_sep hf' hg').const_mul c₄)).congr fun _ _ ↦ by ring

/-- Every coordinate of `L(α, β)` applied to a `V_[ρ]` vector has degree `≤ 1` in each angle. -/
lemma embV_frameV_trigPoly (ρ : G →* Matrix (Fin 2) (Fin 2) ℝ) (X : MatIdx → Matrix (Fin 2) (Fin 2) ℝ)
    (x : Idx G) : TrigPoly2R 1 (fun α β ↦ embV ρ (frameV α β X) x) := by
  rcases x with ⟨i, k, x⟩ | ⟨j, x⟩
  · refine (frob_frame_trigPoly (cos_frameA_trigPoly k) (cos_frameB_trigPoly k)
      (sin_frameA_trigPoly k) (sin_frameB_trigPoly k) (frob (X (Sum.inl (i, k))) (ρ x))
      (frob (X (Sum.inl (i, k)) * Jmat.transpose) (ρ x)) (frob (Jmat * X (Sum.inl (i, k))) (ρ x))
      (frob (Jmat * X (Sum.inl (i, k)) * Jmat.transpose) (ρ x))).congr fun α β ↦ ?_
    simp only [embV, frameV, frob_rotM_expand]
  · refine (frob_frame_trigPoly (cos_frameA_trigPoly 2) (cos_frameB_trigPoly 2)
      (sin_frameA_trigPoly 2) (sin_frameB_trigPoly 2) (frob (X (Sum.inr j)) (ρ x))
      (frob (X (Sum.inr j) * Jmat.transpose) (ρ x)) (frob (Jmat * X (Sum.inr j)) (ρ x))
      (frob (Jmat * X (Sum.inr j) * Jmat.transpose) (ρ x))).congr fun α β ↦ ?_
    simp only [embV, frameV, frob_rotM_expand, frameA, frameB]
    simp

section Degrees

variable {Θ H K : ℝ → ℝ → Idx G → ℝ} (hΘ : ∀ x, TrigPoly2R 1 (fun α β ↦ Θ α β x))
  (hH : ∀ x, TrigPoly2R 1 (fun α β ↦ H α β x)) (hK : ∀ x, TrigPoly2R 1 (fun α β ↦ K α β x))
include hΘ hH hK

lemma pairTriG_trigPoly (j : Fin 5) (a b c : G) :
    TrigPoly2R 3 (fun α β ↦ pairTriG (Θ α β) (H α β) (K α β) j a b c) := by
  have hz := fun s ↦ (hΘ (Sum.inl (nIdx j s, 0, a))).add (hΘ (Sum.inl (nIdx j s, 1, b)))
  have hy := fun s ↦ (hK (Sum.inl (nIdx j s, 0, a))).add (hK (Sum.inl (nIdx j s, 1, b)))
  have hw := fun s ↦ hH (Sum.inl (nIdx j s, 2, c))
  have he := hH (Sum.inr (j, c))
  exact ((((hz 0).mul (hw 0)).mul (hy 0)).add (((hz 1).mul (hw 1)).mul (hy 1))).add
    ((he.const_mul (√2 / 2)).mul (((hz 0).mul (hy 1)).add ((hz 1).mul (hy 0)))) |>.congr
    fun α β ↦ by simp only [pairTriG, ptri, zG]

end Degrees

lemma cD1G_trigPoly {Θ H : ℝ → ℝ → Idx G → ℝ} (hΘ : ∀ x, TrigPoly2R 1 (fun α β ↦ Θ α β x))
    (hH : ∀ x, TrigPoly2R 1 (fun α β ↦ H α β x)) (A : Finset ((G × G) × G))
    (x : (G × G) × G) : TrigPoly2R 3 (fun α β ↦ cD1G A (Θ α β) (H α β) x) := by
  have hD : ∀ (y : (G × G) × G) c, TrigPoly2R 3 (fun α β ↦ D1extG (Θ α β) (H α β) y.1.1 y.1.2 c) :=
    fun y c ↦ TrigPoly2R.sum univ fun j _ ↦
      ((pairTriG_trigPoly hΘ hΘ hH j _ _ c).const_mul 2).add (pairTriG_trigPoly hΘ hH hΘ j _ _ c)
  have hM : ∀ y : (G × G) × G, TrigPoly2R 3 (fun α β ↦ marginD1G (Θ α β) (H α β) y.1 y.2) :=
    fun y ↦ (hD y _).sub (hD y _)
  exact ((hM x).sub ((TrigPoly2R.sum A fun y _ ↦ hM y).const_mul (1 / (A.card : ℝ)))).congr
    fun α β ↦ by simp only [cD1G]; ring

/-! ## 5. The `V_[ρ]`-block of the transported Gram matrix -/

/-- **The `V_[ρ]`-block of the transported Gram matrix** `Γ̃(α, β)` of the extended pair model over
`(G, ρ)` with active set `A_S`, at the frame angles `(α, β)` of the family through
`x₀ = embV ρ X₀`: the form `(X, Y) ↦ Γ̃(α,β)(embV X, embV Y)` on the `V_[ρ]`-coordinates. -/
def gramBlock (ρ : G →* Matrix (Fin 2) (Fin 2) ℝ) (S : Finset G)
    (X₀ : MatIdx → Matrix (Fin 2) (Fin 2) ℝ) (α β : ℝ) (X Y : MatIdx → Matrix (Fin 2) (Fin 2) ℝ) :
    ℝ :=
  gramG (actSet S) (embV ρ (frameV α β X₀)) (embV ρ (frameV α β X)) (embV ρ (frameV α β Y))

lemma gramBlock_trigPoly (ρ : G →* Matrix (Fin 2) (Fin 2) ℝ) (S : Finset G)
    (X₀ X Y : MatIdx → Matrix (Fin 2) (Fin 2) ℝ) :
    TrigPoly2R 6 (fun α β ↦ gramBlock ρ S X₀ α β X Y) :=
  (TrigPoly2R.sum (actSet S) fun x _ ↦
    (cD1G_trigPoly (embV_frameV_trigPoly ρ X₀) (embV_frameV_trigPoly ρ X) (actSet S) x).mul
      (cD1G_trigPoly (embV_frameV_trigPoly ρ X₀) (embV_frameV_trigPoly ρ Y) (actSet S) x)).congr
    fun α β ↦ by simp only [gramBlock, gramG]

/-- (Toward Prop. `prop:Dn`, *No aliasing for `D_n`, `n ≥ 7`*.) Left periodicity of the block from a group element acting as a rotation. -/
theorem gramBlock_add_left {ρ : G →* Matrix (Fin 2) (Fin 2) ℝ} {S : Finset G}
    (hS : ∀ g x, x ∈ S → g⁻¹ * x * g ∈ S) {g : G} {φ : ℝ} (hg : ρ g = rotM φ)
    (X₀ X Y : MatIdx → Matrix (Fin 2) (Fin 2) ℝ) (α β : ℝ) :
    gramBlock ρ S X₀ (α + φ) β X Y = gramBlock ρ S X₀ α β X Y := by
  simp only [gramBlock, ← relG_left_embV hg]
  exact gramG_relG hS _ _ _

/-- (Toward Prop. `prop:Dn`, *No aliasing for `D_n`, `n ≥ 7`*.) Right periodicity of the block from a group element acting as a rotation. -/
theorem gramBlock_add_right {ρ : G →* Matrix (Fin 2) (Fin 2) ℝ} {S : Finset G}
    (hS : ∀ g x, x ∈ S → g⁻¹ * x * g ∈ S) {h : G} {ψ : ℝ} (hh : ρ h = rotM ψ)
    (X₀ X Y : MatIdx → Matrix (Fin 2) (Fin 2) ℝ) (α β : ℝ) :
    gramBlock ρ S X₀ α (β + ψ) X Y = gramBlock ρ S X₀ α β X Y := by
  simp only [gramBlock, ← relG_right_embV hh]
  exact gramG_relG hS _ _ _

/-- **No aliasing on `V_[ρ]` (abstract form of Prop. `prop:Dn`).** Let `ρ : G → GL₂(ℝ)` be a
representation of a finite group, `S` a union of conjugacy classes, and suppose some `g ∈ G` acts
as the rotation `ρ(g) = R_{2π/n}` with `n ≥ 7`. Then the `V_[ρ]`-block of the transported Gram
matrix of the extended pair model is independent of the frame angles `(α, β)`, for every base
point `x₀ = embV ρ X₀` in `V_[ρ]`. -/
theorem gramBlock_const {ρ : G →* Matrix (Fin 2) (Fin 2) ℝ} {S : Finset G}
    (hS : ∀ g x, x ∈ S → g⁻¹ * x * g ∈ S) {n : ℕ} (hn : 7 ≤ n) {g : G}
    (hg : ρ g = rotM (2 * π / n)) (X₀ X Y : MatIdx → Matrix (Fin 2) (Fin 2) ℝ) (α β : ℝ) :
    gramBlock ρ S X₀ α β X Y = gramBlock ρ S X₀ 0 0 X Y :=
  TrigPoly2R.eq_const_of_periodic (N := 6) (by omega) (gramBlock_trigPoly ρ S X₀ X Y)
    (fun a b ↦ gramBlock_add_left hS hg X₀ X Y a b)
    (fun a b ↦ gramBlock_add_right hS hg X₀ X Y a b) α β

/-! ## 6. The dihedral groups `D_n` and their representations `ρ_k` -/

namespace Dihedral

open DihedralGroup

variable {n : ℕ} [NeZero n]

/-- The reflection `diag(1, −1)`. -/
def reflM : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]

/-- The rotation angle `2π k i / n` of `r^i` under `ρ_k`. -/
def ang (n k : ℕ) (i : ZMod n) : ℝ := 2 * π * k * i.val / n

lemma rotM_sub_nat_mul_two_pi (x : ℝ) (m : ℕ) : rotM (x - m * (2 * π)) = rotM x := by
  simp [rotM, cos_sub_nat_mul_two_pi, sin_sub_nat_mul_two_pi]

lemma rotM_add_nat_mul_two_pi (x : ℝ) (m : ℕ) : rotM (x + m * (2 * π)) = rotM x := by
  rw [← rotM_sub_nat_mul_two_pi (x + m * (2 * π)) m, add_sub_cancel_right]

lemma rotM_ang_add (k : ℕ) (i j : ZMod n) :
    rotM (ang n k (i + j)) = rotM (ang n k i + ang n k j) := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have h := Nat.mod_add_div (i.val + j.val) n
  have h' : (((i.val + j.val) % n : ℕ) : ℝ) = i.val + j.val - n * ((i.val + j.val) / n : ℕ) := by
    have := congrArg (fun m : ℕ ↦ (m : ℝ)) h
    push_cast at this
    linarith
  have e : ang n k (i + j) = ang n k i + ang n k j - ((k * ((i.val + j.val) / n) : ℕ) : ℝ) * (2 * π) := by
    rw [ang, ang, ang, ZMod.val_add, h']
    field_simp
    push_cast
    ring
  rw [e, rotM_sub_nat_mul_two_pi]

lemma rotM_ang_sub (k : ℕ) (i j : ZMod n) :
    rotM (ang n k (j - i)) = rotM (ang n k j - ang n k i) := by
  have h := rotM_ang_add k (j - i) i
  rw [sub_add_cancel, ← rotM_mul] at h
  calc rotM (ang n k (j - i)) = rotM (ang n k (j - i)) * rotM (ang n k i) * rotM (-ang n k i) := by
        rw [Matrix.mul_assoc, rotM_mul, add_neg_cancel, rotM_zero, Matrix.mul_one]
    _ = rotM (ang n k j - ang n k i) := by rw [← h, rotM_mul, sub_eq_add_neg]

lemma rotM_mul_reflM (t : ℝ) : rotM t * reflM = reflM * rotM (-t) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rotM, reflM, Matrix.mul_apply]

lemma reflM_mul_reflM : reflM * reflM = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [reflM, Matrix.mul_apply]

/-- `ρ_k(r^i) = R(2πki/n)`, `ρ_k(s r^i) = diag(1,−1) R(2πki/n)`. -/
def rhoFun (n k : ℕ) : DihedralGroup n → Matrix (Fin 2) (Fin 2) ℝ
  | r i => rotM (ang n k i)
  | sr i => reflM * rotM (ang n k i)

/-- **The two-dimensional representations `ρ_k` of `D_n`** (irreducible for `1 ≤ k < n/2`). -/
def rhoD (n k : ℕ) [NeZero n] : DihedralGroup n →* Matrix (Fin 2) (Fin 2) ℝ where
  toFun := rhoFun n k
  map_one' := by
    rw [one_def]
    simp [rhoFun, ang, rotM_zero]
  map_mul' := by
    rintro (i | i) (j | j)
    · rw [r_mul_r]; simp only [rhoFun, rotM_ang_add, rotM_mul]
    · rw [r_mul_sr]
      simp only [rhoFun, rotM_ang_sub, ← Matrix.mul_assoc, rotM_mul_reflM]
      rw [Matrix.mul_assoc, rotM_mul]; ring_nf
    · rw [sr_mul_r]; simp only [rhoFun, rotM_ang_add, Matrix.mul_assoc, rotM_mul]
    · rw [sr_mul_sr]
      simp only [rhoFun, rotM_ang_sub]
      rw [show reflM * rotM (ang n k i) * (reflM * rotM (ang n k j))
          = (reflM * (rotM (ang n k i) * reflM)) * rotM (ang n k j) by
            simp only [Matrix.mul_assoc]]
      rw [rotM_mul_reflM, ← Matrix.mul_assoc, reflM_mul_reflM, Matrix.one_mul, rotM_mul]
      ring_nf

lemma rhoD_r (k : ℕ) (i : ZMod n) : rhoD n k (r i) = rotM (ang n k i) := rfl

lemma rotM_nat_mul_two_pi (m : ℕ) : rotM (m * (2 * π)) = 1 := by
  simpa [rotM_zero] using rotM_add_nat_mul_two_pi 0 m

/-- (Toward Prop. `prop:Dn`, *No aliasing for `D_n`, `n ≥ 7`*.) **A faithful `ρ_k` has `gcd(k, n) = 1`.** -/
theorem coprime_of_injective {k : ℕ} (hinj : Function.Injective (rhoD n k)) : Nat.Coprime k n := by
  by_contra hcop
  set d := Nat.gcd k n with hd
  have hn0 : n ≠ 0 := NeZero.ne n
  have hdpos : 0 < d := Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero hn0)
  have hd1 : 2 ≤ d := by
    rcases Nat.lt_or_ge d 2 with h | h
    · exact absurd (by omega : d = 1) hcop
    · exact h
  have hdn : d ∣ n := Nat.gcd_dvd_right k n
  have hdk : d ∣ k := Nat.gcd_dvd_left k n
  set m := n / d with hm
  have hmn : m * d = n := Nat.div_mul_cancel hdn
  have hm0 : 0 < m := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdn) hdpos
  have hmlt : m < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn0) (by omega)
  have hval : (m : ZMod n).val = m := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hmlt]
  have hρ : rhoD n k (r (m : ZMod n)) = rhoD n k 1 := by
    rw [map_one, rhoD_r, ang, hval]
    have hk : k = (k / d) * d := (Nat.div_mul_cancel hdk).symm
    have e : 2 * π * (k : ℝ) * (m : ℝ) / n = ((k / d : ℕ) : ℝ) * (2 * π) := by
      rw [← hmn]
      conv_lhs => rw [hk]
      have : (d : ℝ) ≠ 0 := by exact_mod_cast hdpos.ne'
      have : (m : ℝ) ≠ 0 := by exact_mod_cast hm0.ne'
      push_cast
      field_simp
    rw [e, rotM_nat_mul_two_pi]
  have := hinj hρ
  rw [one_def] at this
  have h0 : ((m : ℕ) : ZMod n) = 0 := r.inj this
  rw [ZMod.natCast_eq_zero_iff] at h0
  exact absurd (Nat.le_of_dvd hm0 h0) (by omega)

/-- (Toward Prop. `prop:Dn`, *No aliasing for `D_n`, `n ≥ 7`*.) **A faithful `ρ_k` contains the rotation by `2π/n`**: `ρ_k(r^{k'}) = R_{2π/n}` with
`k k' ≡ 1 (mod n)`. -/
theorem exists_rot_of_coprime {k : ℕ} (hn : 2 ≤ n) (hcop : Nat.Coprime k n) :
    ∃ g : DihedralGroup n, rhoD n k g = rotM (2 * π / n) := by
  set u := ZMod.unitOfCoprime k hcop
  set k' : ZMod n := ((u⁻¹ : (ZMod n)ˣ) : ZMod n)
  refine ⟨r k', ?_⟩
  have hkk : ((k * k'.val : ℕ) : ZMod n) = ((1 : ℕ) : ZMod n) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
    have : (k : ZMod n) = (u : ZMod n) := (ZMod.coe_unitOfCoprime k hcop).symm
    rw [this, Units.mul_inv]
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega : 1 < n)] at hkk
  have h := Nat.mod_add_div (k * k'.val) n
  rw [hkk] at h
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have e : ang n k k' = 2 * π / n + ((k * k'.val / n : ℕ) : ℝ) * (2 * π) := by
    rw [ang]
    have hr : (k : ℝ) * (k'.val : ℝ) = 1 + n * ((k * k'.val / n : ℕ) : ℝ) := by
      have := congrArg (fun m : ℕ ↦ (m : ℝ)) h
      push_cast at this
      linarith
    rw [mul_assoc (2 * π), hr]
    field_simp
  rw [rhoD_r, e, rotM_add_nat_mul_two_pi]

/-- The active set of the configuration for `n ≥ 5`: `S = {r^{k'}, r^{−k'}}`, `k k' ≡ 1 (mod n)`. -/
def Spaper (n k : ℕ) [NeZero n] (hcop : Nat.Coprime k n) : Finset (DihedralGroup n) :=
  {r (((ZMod.unitOfCoprime k hcop)⁻¹ : (ZMod n)ˣ) : ZMod n),
    r (-(((ZMod.unitOfCoprime k hcop)⁻¹ : (ZMod n)ˣ) : ZMod n))}

/-- `{r^{i}, r^{−i}}` is a union of conjugacy classes of `D_n`. -/
lemma conj_mem_pair (i : ZMod n) (g x : DihedralGroup n) (hx : x ∈ ({r i, r (-i)} : Finset _)) :
    g⁻¹ * x * g ∈ ({r i, r (-i)} : Finset (DihedralGroup n)) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
  rcases g with j | j <;> rcases hx with rfl | rfl <;>
    simp [inv_r, inv_sr, r_mul_r, sr_mul_r, sr_mul_sr]

lemma Spaper_conj {k : ℕ} (hcop : Nat.Coprime k n) (g x : DihedralGroup n)
    (hx : x ∈ Spaper n k hcop) : g⁻¹ * x * g ∈ Spaper n k hcop :=
  conj_mem_pair _ g x hx

end Dihedral

/-! ## 7. The pentagon base point and Prop. `prop:Dn` -/

/-- **The pentagon base point** `x₀ = Φ(0)` of the `𝕋⁷`-family in `V_[ρ]`-coordinates, with scale
`c`: neuron `i = (j, s)` has `X = c p_j q_sᵀ` (`u`), `Y = c q_s r_jᵀ` (`v`), `Z = c p_j r_jᵀ` (`w`),
`p_j = e(jπ/5)`, `r_j = e(3jπ/5)`, `q_s = e(sπ/2)`, and `ε = 0`. -/
def penX (c : ℝ) : MatIdx → Matrix (Fin 2) (Fin 2) ℝ
  | Sum.inl (i, k) => (![c • Matrix.vecMulVec (pvec 0 (pairIdx i).1) (qvec 0 (pairIdx i).2),
      c • Matrix.vecMulVec (qvec 0 (pairIdx i).2) (rvec 0 (pairIdx i).1),
      c • Matrix.vecMulVec (pvec 0 (pairIdx i).1) (rvec 0 (pairIdx i).1)] :
        Fin 3 → Matrix (Fin 2) (Fin 2) ℝ) k
  | Sum.inr _ => 0

/-- (Toward Prop. `prop:Dn`, *No aliasing for `D_n`, `n ≥ 7`*.) For `S₃` with scale `κ`, the pentagon base point is the base point `x₀` of the certified
family. -/
theorem embV_penX_S3 : WithLp.toLp 2 (embV rhoHom (penX κ)) = x₀E := by
  ext x
  rcases x with ⟨i, k, a⟩ | ⟨j, a⟩
  · fin_cases k <;>
    · simp only [embV, penX, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      rw [← bil_eq_frob]
      simp [x₀E, fam_apply, famUVW, rhoHom]
  · simp [embV, penX, x₀E, frob]

open Dihedral

/-- **Prop. `prop:Dn` (No aliasing for `D_n`, `n ≥ 7`).** Let `G = D_n` with `n ≥ 7`, `ρ = ρ_k`
faithful, and `S` a union of conjugacy classes (the active set `A_S`). In the extended pair model,
the block of the transported Gram matrix `Γ̃(α, β)` on the `V_[ρ]`-coordinates is independent of
`(α, β)`, for every base point `x₀ ∈ V_[ρ]` (in particular for the pentagon family,
`noAliasing_Dn_pentagon`). -/
theorem noAliasing_Dn {n k : ℕ} [NeZero n] (hn : 7 ≤ n) (hfaith : Function.Injective (rhoD n k))
    {S : Finset (DihedralGroup n)} (hS : ∀ g x, x ∈ S → g⁻¹ * x * g ∈ S)
    (X₀ X Y : MatIdx → Matrix (Fin 2) (Fin 2) ℝ) (α β : ℝ) :
    gramBlock (rhoD n k) S X₀ α β X Y = gramBlock (rhoD n k) S X₀ 0 0 X Y := by
  obtain ⟨g, hg⟩ := exists_rot_of_coprime (by omega) (coprime_of_injective hfaith)
  exact gramBlock_const hS hn hg X₀ X Y α β

/-- **Prop. `prop:Dn`, for the configuration of the paper**: active set `S = {r^{±k'}}`
(`k k' ≡ 1 mod n`) and the pentagon family (any scale `c`). -/
theorem noAliasing_Dn_pentagon {n k : ℕ} [NeZero n] (hn : 7 ≤ n)
    (hfaith : Function.Injective (rhoD n k)) (c : ℝ) (X Y : MatIdx → Matrix (Fin 2) (Fin 2) ℝ)
    (α β : ℝ) :
    gramBlock (rhoD n k) (Spaper n k (coprime_of_injective hfaith)) (penX c) α β X Y
      = gramBlock (rhoD n k) (Spaper n k (coprime_of_injective hfaith)) (penX c) 0 0 X Y :=
  noAliasing_Dn hn hfaith (Spaper_conj _) _ X Y α β

end GenExt

end O56

end MAIS05
