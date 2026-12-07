module

public import MAIS05Research.O56Refute.General.Orbit

/-!
# Prop. `prop:alias` (*Aliasing*) for a general group `G` and dimension `d`

Paper: `paper/o56.tex`, §9 `prop:alias`, proof in Appendix F.4:

> Let `ρ : G → O(d)` be faithful of real type, let the family be as in Theorem `thm:config`(6),
> and let `S` be a union of conjugacy classes. For `g ∈ G`, the relabelling of the data
> `a ↦ g⁻¹a`, `c ↦ g⁻¹c` permutes the active set `𝒜_S`, and its action on parameters agrees with
> `L(ρ(g), I)` on the `V_{[ρ]}`-coordinates. Consequently the transported operator
> `K̃_C(R₁,R₂) = Lᵀ K_C(Φ(R₁,R₂,·)) L` satisfies `K̃_C(ρ(g)R₁,R₂) = P_g K̃_C(R₁,R₂) P_gᵀ` for an
> orthogonal `P_g` acting only on the coordinates outside `V_{[ρ]}³` and fixing `span(x₀, T₀)`;
> similarly on the right. In particular, for `S₃` … (formalized in `Structure/Aliasing.lean`).

Here, in the basic model `Θ_m` (any width `m`, any finite `G`, any `d`):

* `relabelG g h`: the relabelling `a ↦ g⁻¹a`, `b ↦ bh`, `c ↦ g⁻¹ch` on parameters (left and right
  relabellings at once; `h = 1` is the paper's left relabelling, `g = 1` its right one);
  `relT g h` its action on margin indices, which permutes `𝒜_S` (`relT_mem_activeSet`).
* `margin_relabelG` (`q_k ∘ relabel = q_{relT k}`), and the invariance of the second-order forms:
  `Qform_relabelG` (`K_C`), `Gform_relabelG` (`Γ`), `Hform_relabelG` (`H`), `KCbil_relabelG`.
* `twistG g h` (the paper's `P_g`): `θ ↦` (relabel the `V_{[ρ]}^⟂`-parts, keep the
  `V_{[ρ]}`-parts). It is orthogonal (`inner_twistG`), changes no `V_{[ρ]}`-coordinate
  (`fcoef_twistG_u/v/w`), fixes every parameter in `V_{[ρ]}³` (`twistG_of_isRhoParam`; the family
  points and their tangent vectors are such parameters), and commutes with every `L`
  (`rotAct_twistG`).
* `relabelG_eq_rotAct_twistG`: `relabel_{g,h} = L(ρ(g), ρ(h), I) ∘ P_{g,h}`, i.e. on the
  `V_{[ρ]}`-coordinates the relabelling agrees with `L(ρ(g), ρ(h))`.
* `prop_alias`: with `Φ(R) = L(R) θ₀` for a base point `θ₀ ∈ V_{[ρ]}³` (e.g. `θ(𝓕)`) and the
  transported form `K̃(R)(v, w) = K_C(Φ(R))[L(R)v, L(R)w]`,
  `K̃(ρ(g)R₁, ρ(h)R₂, R₃)(P v, P w) = K̃(R₁, R₂, R₃)(v, w)`, which is
  `K̃_C(ρ(g)R₁, ρ(h)R₂) = P K̃_C(R₁,R₂) Pᵀ` (as `P` is orthogonal and bijective); likewise for the
  Gram form `Γ` (`prop_alias_gram`).

Differences from the paper: the hypotheses "faithful" and "family as in `thm:config`(6)" are
weakened to `SchurOrthogonal ρ` and "`θ₀` has all components in `V_{[ρ]}`"; the left and right
relabellings are treated simultaneously; the operator identity is stated for the bilinear forms
(which is equivalent).
-/

@[expose] public noncomputable section

open Finset

set_option linter.unusedSectionVars false

namespace MAIS05

namespace O56

namespace General

variable {G : Type} [Group G] [Fintype G] {d m : ℕ}

/-! ## Relabelling of functions on `G` -/

/-- `(shiftFun g h f)(x) = f(g⁻¹ x h)`. -/
def shiftFun (g h : G) (f : G → ℝ) : G → ℝ := fun x ↦ f (g⁻¹ * x * h)

/-- The bijection `x ↦ g⁻¹ x h` of `G`. -/
def shiftEquiv (g h : G) : G ≃ G where
  toFun x := g⁻¹ * x * h
  invFun y := g * y * h⁻¹
  left_inv x := by group
  right_inv y := by group

/-- Auxiliary lemma for `prop:alias` (Aliasing). -/
lemma sum_shiftFun (g h : G) (f : G → ℝ) : ∑ x, shiftFun g h f x = ∑ x, f x :=
  Equiv.sum_comp (shiftEquiv g h) f

/-- Auxiliary lemma for `prop:alias` (Aliasing). -/
lemma sum_shiftFun_mul (g h : G) (f f' : G → ℝ) :
    ∑ x, shiftFun g h f x * shiftFun g h f' x = ∑ x, f x * f' x :=
  Equiv.sum_comp (shiftEquiv g h) (fun x ↦ f x * f' x)

/-- Auxiliary lemma for `prop:alias` (Aliasing). -/
lemma shiftFun_add (g h : G) (f f' : G → ℝ) :
    shiftFun g h (f + f') = shiftFun g h f + shiftFun g h f' := rfl

/-- Auxiliary lemma for `prop:alias` (Aliasing). -/
lemma shiftFun_sub (g h : G) (f f' : G → ℝ) :
    shiftFun g h (f - f') = shiftFun g h f - shiftFun g h f' := rfl

variable (ρ : OrthRep G d)

/-- `u_X(g⁻¹ x h) = u_{ρ(g) X ρ(h)ᵀ}(x)`. (Used for `prop:alias` (Aliasing).) -/
lemma shiftFun_coef (g h : G) (X : Matrix (Fin d) (Fin d) ℝ) :
    shiftFun g h (coef ρ X) = coef ρ (mat ρ g * X * (mat ρ h).transpose) := by
  funext x
  simp only [shiftFun, coef, mat_mul, mat_inv]
  rw [frobG_eq_trace, frobG_eq_trace]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm (mat ρ h)]
  simp only [Matrix.mul_assoc]

/-- `X(f(g⁻¹ · h)) = ρ(g) X(f) ρ(h)ᵀ`. (Used for `prop:alias` (Aliasing).) -/
lemma fcoef_shiftFun (g h : G) (f : G → ℝ) :
    fcoef ρ (shiftFun g h f) = mat ρ g * fcoef ρ f * (mat ρ h).transpose := by
  simp only [fcoef, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
  congr 1
  rw [← Equiv.sum_comp (shiftEquiv g h).symm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp only [shiftFun, shiftEquiv, Equiv.coe_fn_symm_mk]
  congr 1
  · congr 1; group
  · rw [mat_mul, mat_mul, mat_inv]

/-- Auxiliary lemma for `prop:alias` (Aliasing). -/
lemma perpPart_shiftFun (g h : G) (f : G → ℝ) :
    perpPart ρ (shiftFun g h f) = shiftFun g h (perpPart ρ f) := by
  funext x
  have := congrFun (shiftFun_coef ρ g h (fcoef ρ f)) x
  simp only [perpPart, fcoef_shiftFun]
  rw [← this]
  rfl

/-! ## Relabelling of parameters and of margin indices -/

/-- The left factor of the relabelling on the slots `(u, v, w)`: `(g, 1, g)`. -/
def lftG (g : G) (k : Fin 3) : G := if k = 1 then 1 else g

/-- The right factor of the relabelling on the slots `(u, v, w)`: `(1, h, h)`. -/
def rgtG (h : G) (k : Fin 3) : G := if k = 0 then 1 else h

/-- **The relabelling of the data** `a ↦ g⁻¹a`, `b ↦ bh`, `c ↦ g⁻¹ch`, acting on parameters:
`u'(a) = u(g⁻¹a)`, `v'(b) = v(bh)`, `w'(c) = w(g⁻¹ch)`. -/
def relabelG (g h : G) (θ : Param G m) : Param G m :=
  WithLp.toLp 2 fun x ↦ θ (x.1, x.2.1, (lftG g x.2.1)⁻¹ * x.2.2 * rgtG h x.2.1)

/-- Auxiliary lemma for `prop:alias` (Aliasing). -/
lemma u_relabelG (g h : G) (θ : Param G m) (i : Fin m) :
    u (relabelG g h θ) i = shiftFun g 1 (u θ i) := by
  funext a; simp [relabelG, u, shiftFun, lftG, rgtG]

/-- Auxiliary lemma for `prop:alias` (Aliasing). -/
lemma v_relabelG (g h : G) (θ : Param G m) (i : Fin m) :
    v (relabelG g h θ) i = shiftFun 1 h (v θ i) := by
  funext a; simp [relabelG, v, shiftFun, lftG, rgtG]

/-- Auxiliary lemma for `prop:alias` (Aliasing). -/
lemma w_relabelG (g h : G) (θ : Param G m) (i : Fin m) :
    w (relabelG g h θ) i = shiftFun g h (w θ i) := by
  funext a; simp [relabelG, w, shiftFun, lftG, rgtG]

/-- Auxiliary lemma for `prop:alias` (Aliasing). -/
lemma relabelG_add (g h : G) (θ θ' : Param G m) :
    relabelG g h (θ + θ') = relabelG g h θ + relabelG g h θ' := rfl

/-- Auxiliary lemma for `prop:alias` (Aliasing). -/
lemma relabelG_smul (g h : G) (s : ℝ) (θ : Param G m) :
    relabelG g h (s • θ) = s • relabelG g h θ := rfl

/-- The relabelling is orthogonal. (Used for `prop:alias` (Aliasing).) -/
lemma inner_relabelG (g h : G) (θ θ' : Param G m) :
    inner ℝ (relabelG g h θ) (relabelG g h θ') = inner ℝ θ θ' := by
  rw [inner_param_eq, inner_param_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [u_relabelG, v_relabelG, w_relabelG, sum_shiftFun_mul]

/-- Auxiliary lemma for `prop:alias` (Aliasing). -/
lemma norm_relabelG (g h : G) (θ : Param G m) : ‖relabelG g h θ‖ = ‖θ‖ := by
  have := inner_relabelG g h θ θ
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at this
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this

/-- The action of the relabelling on margin indices `((a, b), c)`. -/
def relT (g h : G) (x : (G × G) × G) : (G × G) × G := ((g⁻¹ * x.1.1, x.1.2 * h), g⁻¹ * x.2 * h)

/-- Auxiliary lemma for `prop:alias` (Aliasing). -/
lemma relT_relT_inv (g h : G) (x : (G × G) × G) : relT g⁻¹ h⁻¹ (relT g h x) = x := by
  simp only [relT]; ext <;> simp [mul_assoc]

/-- Auxiliary lemma for `prop:alias` (Aliasing). -/
lemma relT_inv_relT (g h : G) (x : (G × G) × G) : relT g h (relT g⁻¹ h⁻¹ x) = x := by
  simp only [relT]; ext <;> simp [mul_assoc]

/-- **The relabelling permutes the active set `𝒜_S`** (for `S` closed under conjugation):
`(g⁻¹a)(bh)(g⁻¹ch)⁻¹ = g⁻¹(abc⁻¹)g`. (Used for `prop:alias` (Aliasing).) -/
lemma relT_mem_activeSet [DecidableEq G] {S : Finset G} (hSc : ∀ s ∈ S, ∀ k : G, k * s * k⁻¹ ∈ S)
    (g h : G) (x : (G × G) × G) : relT g h x ∈ activeSet S ↔ x ∈ activeSet S := by
  rw [mem_activeSet, mem_activeSet]
  have e : (relT g h x).1.1 * (relT g h x).1.2 * (relT g h x).2⁻¹
      = g⁻¹ * (x.1.1 * x.1.2 * x.2⁻¹) * g⁻¹⁻¹ := by simp [relT]; group
  rw [e]
  refine ⟨fun hx ↦ ?_, fun hx ↦ hSc _ hx _⟩
  have := hSc _ hx g
  simpa [mul_assoc] using this

/-- Sums over `𝒜_S` are invariant under the relabelling of the indices. (Used for `prop:alias`
(Aliasing).) -/
lemma sum_activeSet_relT [DecidableEq G] {S : Finset G}
    (hSc : ∀ s ∈ S, ∀ k : G, k * s * k⁻¹ ∈ S) (g h : G) (F : (G × G) × G → ℝ) :
    ∑ x ∈ activeSet S, F (relT g h x) = ∑ x ∈ activeSet S, F x :=
  Finset.sum_nbij' (relT g h) (relT g⁻¹ h⁻¹) (fun x hx ↦ (relT_mem_activeSet hSc g h x).2 hx)
    (fun x hx ↦ (relT_mem_activeSet hSc g⁻¹ h⁻¹ x).2 hx) (fun x _ ↦ relT_relT_inv g h x)
    (fun x _ ↦ relT_inv_relT g h x) (fun _ _ ↦ rfl)

/-- Auxiliary lemma for `prop:alias` (Aliasing). -/
lemma relT_label (g h a b : G) : g⁻¹ * (a * b) * h = (g⁻¹ * a) * (b * h) := by group

/-- The logits of the relabelled network: `f'(a,b)(c) = f(g⁻¹a, bh)(g⁻¹ch)`. (Used for `prop:alias`
(Aliasing).) -/
lemma logit_relabelG (g h : G) (θ : Param G m) (a b c : G) :
    logit .quad (relabelG g h θ) a b c = logit .quad θ (g⁻¹ * a) (b * h) (g⁻¹ * c * h) := by
  simp only [logit, u_relabelG, v_relabelG, w_relabelG, shiftFun, inv_one, one_mul, mul_one]

/-- Auxiliary lemma for `prop:alias` (Aliasing). -/
lemma logitD1_relabelG (g h : G) (θ k : Param G m) (a b c : G) :
    logitD1 (relabelG g h θ) (relabelG g h k) a b c
      = logitD1 θ k (g⁻¹ * a) (b * h) (g⁻¹ * c * h) := by
  simp only [logitD1, u_relabelG, v_relabelG, w_relabelG, shiftFun, inv_one, one_mul, mul_one]

/-- Auxiliary lemma for `prop:alias` (Aliasing). -/
lemma logitD2_relabelG (g h : G) (θ k : Param G m) (a b c : G) :
    logitD2 (relabelG g h θ) (relabelG g h k) a b c
      = logitD2 θ k (g⁻¹ * a) (b * h) (g⁻¹ * c * h) := by
  simp only [logitD2, u_relabelG, v_relabelG, w_relabelG, shiftFun, inv_one, one_mul, mul_one]

/-- `q_k(relabel θ) = q_{relT k}(θ)`. (Used for `prop:alias` (Aliasing).) -/
lemma margin_relabelG (g h : G) (θ : Param G m) (x : (G × G) × G) :
    margin (relabelG g h θ) x.1 x.2 = margin θ (relT g h x).1 (relT g h x).2 := by
  simp only [margin, logitVec, logit_relabelG, relT, relT_label]

/-- Auxiliary lemma for `prop:alias` (Aliasing). -/
lemma marginD1_relabelG (g h : G) (θ k : Param G m) (x : (G × G) × G) :
    marginD1 (relabelG g h θ) (relabelG g h k) x.1 x.2
      = marginD1 θ k (relT g h x).1 (relT g h x).2 := by
  simp only [marginD1, logitD1_relabelG, relT, relT_label]

/-- Auxiliary lemma for `prop:alias` (Aliasing). -/
lemma marginD2_relabelG (g h : G) (θ k : Param G m) (x : (G × G) × G) :
    marginD2 (relabelG g h θ) (relabelG g h k) x.1 x.2
      = marginD2 θ k (relT g h x).1 (relT g h x).2 := by
  simp only [marginD2, logitD2_relabelG, relT, relT_label]

section Invariance

variable [DecidableEq G] {S : Finset G} (hSc : ∀ s ∈ S, ∀ k : G, k * s * k⁻¹ ∈ S)
include hSc

/-- **The second variation `K_C` is invariant under the relabelling** (on `𝒜_S`). (Used for
`prop:alias` (Aliasing).) -/
theorem Qform_relabelG (μ₀ C : ℝ) (g h : G) (θ k : Param G m) :
    Qform μ₀ C (activeSet S) (relabelG g h θ) (relabelG g h k) = Qform μ₀ C (activeSet S) θ k := by
  unfold Qform
  simp only [norm_relabelG, marginD1_relabelG, marginD2_relabelG]
  rw [sum_activeSet_relT hSc g h (fun x ↦ marginD2 θ k x.1 x.2),
    sum_activeSet_relT hSc g h (fun x ↦ marginD1 θ k x.1 x.2),
    sum_activeSet_relT hSc g h (fun x ↦ (marginD1 θ k x.1 x.2
      - (∑ y ∈ activeSet S, marginD1 θ k y.1 y.2) / (activeSet S).card) ^ 2)]

/-- Auxiliary lemma for `prop:alias` (Aliasing). -/
theorem KCbil_relabelG (μ₀ C : ℝ) (g h : G) (θ k k' : Param G m) :
    KCbil μ₀ C (activeSet S) (relabelG g h θ) (relabelG g h k) (relabelG g h k')
      = KCbil μ₀ C (activeSet S) θ k k' := by
  simp only [KCbil, ← relabelG_add, Qform_relabelG hSc]

/-- The Gram form `Γ` is invariant under the relabelling. (Used for `prop:alias` (Aliasing).) -/
theorem Gform_relabelG (μ₀ : ℝ) (g h : G) (θ k : Param G m) :
    Gform μ₀ (activeSet S) (relabelG g h θ) (relabelG g h k) = Gform μ₀ (activeSet S) θ k := by
  unfold Gform Jrow
  simp only [marginD1_relabelG]
  rw [sum_activeSet_relT hSc g h (fun x ↦ marginD1 θ k x.1 x.2),
    sum_activeSet_relT hSc g h (fun x ↦ (marginD1 θ k x.1 x.2
      - (∑ y ∈ activeSet S, marginD1 θ k y.1 y.2) / (activeSet S).card) ^ 2)]

/-- The Hessian form `H` is invariant under the relabelling. (Used for `prop:alias` (Aliasing).) -/
theorem Hform_relabelG (μ₀ : ℝ) (g h : G) (θ k : Param G m) :
    Hform μ₀ (activeSet S) (relabelG g h θ) (relabelG g h k) = Hform μ₀ (activeSet S) θ k := by
  unfold Hform
  simp only [norm_relabelG, marginD2_relabelG]
  rw [sum_activeSet_relT hSc g h (fun x ↦ marginD2 θ k x.1 x.2)]

end Invariance

/-! ## The twist `P_{g,h}`: relabel the `V_{[ρ]}^⟂`-parts, keep the `V_{[ρ]}`-parts -/

/-- `P_{g,h}` on one slot function: `f ↦ (f_⟂)(g⁻¹ · h) + u_{X(f)}`. -/
def twistFun (g h : G) (f : G → ℝ) : G → ℝ :=
  shiftFun g h (perpPart ρ f) + coef ρ (fcoef ρ f)

/-- Auxiliary lemma for `prop:alias` (Aliasing). -/
lemma shiftFun_zero (g h : G) : shiftFun g h (0 : G → ℝ) = 0 := rfl

/-- Auxiliary lemma for `prop:alias` (Aliasing). -/
lemma shiftFun_shiftFun_inv (g h : G) (f : G → ℝ) : shiftFun g⁻¹ h⁻¹ (shiftFun g h f) = f := by
  funext x; simp only [shiftFun]; congr 1; group

variable {ρ} (hS : SchurOrthogonal ρ) (hd : 0 < d)
include hS hd

/-- Auxiliary lemma for `prop:alias` (Aliasing). -/
lemma fcoef_twistFun (g h : G) (f : G → ℝ) : fcoef ρ (twistFun ρ g h f) = fcoef ρ f := by
  rw [twistFun, fcoef_add, fcoef_shiftFun, fcoef_perpPart hS hd, fcoef_coef hS hd]
  simp

/-- Auxiliary lemma for `prop:alias` (Aliasing). -/
lemma perpPart_twistFun (g h : G) (f : G → ℝ) :
    perpPart ρ (twistFun ρ g h f) = shiftFun g h (perpPart ρ f) := by
  rw [twistFun, perpPart_add, perpPart_shiftFun, perpPart_perpPart hS hd, perpPart_coef hS hd,
    add_zero]

/-- On one slot, the relabelling is `rotFun (ρ(g), ρ(h))` after the twist. (Used for `prop:alias`
(Aliasing).) -/
lemma shiftFun_eq_rotFun_twistFun (g h : G) (f : G → ℝ) :
    shiftFun g h f = rotFun ρ (mat ρ g) (mat ρ h) (twistFun ρ g h f) := by
  funext x
  have hf : f = perpPart ρ f + coef ρ (fcoef ρ f) := funext fun y ↦ eq_perpPart_add ρ f y
  simp only [rotFun, perpPart_twistFun hS hd, fcoef_twistFun hS hd]
  conv_lhs => rw [hf]
  rw [shiftFun_add, shiftFun_coef]
  rfl

/-- Auxiliary lemma for `prop:alias` (Aliasing). -/
lemma twistFun_rotFun (g h : G) (A B : Matrix (Fin d) (Fin d) ℝ) (f : G → ℝ) :
    twistFun ρ g h (rotFun ρ A B f) = rotFun ρ A B (twistFun ρ g h f) := by
  funext x
  simp only [twistFun, rotFun, perpPart_rotFun hS hd, fcoef_rotFun hS hd, Pi.add_apply,
    perpPart_add, perpPart_shiftFun, perpPart_perpPart hS hd, perpPart_coef hS hd,
    fcoef_add, fcoef_shiftFun, fcoef_perpPart hS hd, fcoef_coef hS hd]
  simp

/-- Auxiliary lemma for `prop:alias` (Aliasing). -/
lemma twistFun_of_perpPart_eq_zero (g h : G) {f : G → ℝ} (hf : perpPart ρ f = 0) :
    twistFun ρ g h f = f := by
  funext x
  rw [twistFun, hf, shiftFun_zero, zero_add, eq_perpPart_add ρ f x, hf]
  simp

/-- Auxiliary lemma for `prop:alias` (Aliasing). -/
lemma twistFun_twistFun_inv (g h : G) (f : G → ℝ) :
    twistFun ρ g⁻¹ h⁻¹ (twistFun ρ g h f) = f := by
  funext x
  rw [twistFun, perpPart_twistFun hS hd, fcoef_twistFun hS hd, shiftFun_shiftFun_inv,
    eq_perpPart_add ρ f x]
  rfl

/-- Auxiliary lemma for `prop:alias` (Aliasing). -/
lemma sum_twistFun_mul (g h : G) (f f' : G → ℝ) :
    ∑ x, twistFun ρ g h f x * twistFun ρ g h f' x = ∑ x, f x * f' x := by
  have e : ∀ f : G → ℝ, ∀ x, twistFun ρ g h f x
      = perpPart ρ (shiftFun g h (perpPart ρ f)) x + coef ρ (fcoef ρ f) x := by
    intro f x
    rw [perpPart_shiftFun, perpPart_perpPart hS hd]; rfl
  simp only [e]
  rw [sum_perp_add_coef_mul hS hd]
  simp only [perpPart_shiftFun, perpPart_perpPart hS hd, sum_shiftFun_mul]
  rw [← sum_perp_add_coef_mul hS hd]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [← eq_perpPart_add, ← eq_perpPart_add]

omit hS hd

variable (ρ) in
/-- **The twist `P_{g,h}`** on `Θ_m`: on each slot, relabel the `V_{[ρ]}^⟂`-part (`u_⟂(g⁻¹·)`,
`v_⟂(·h)`, `w_⟂(g⁻¹·h)`) and keep the `V_{[ρ]}`-part. -/
def twistG (g h : G) (θ : Param G m) : Param G m :=
  WithLp.toLp 2 fun x ↦ twistFun ρ (lftG g x.2.1) (rgtG h x.2.1) (fun a ↦ θ (x.1, x.2.1, a)) x.2.2

/-- Auxiliary lemma for `prop:alias` (Aliasing). -/
lemma u_twistG (g h : G) (θ : Param G m) (i : Fin m) :
    u (twistG ρ g h θ) i = twistFun ρ g 1 (u θ i) := by
  funext a; simp [twistG, u, lftG, rgtG]; rfl

/-- Auxiliary lemma for `prop:alias` (Aliasing). -/
lemma v_twistG (g h : G) (θ : Param G m) (i : Fin m) :
    v (twistG ρ g h θ) i = twistFun ρ 1 h (v θ i) := by
  funext a; simp [twistG, v, lftG, rgtG]; rfl

/-- Auxiliary lemma for `prop:alias` (Aliasing). -/
lemma w_twistG (g h : G) (θ : Param G m) (i : Fin m) :
    w (twistG ρ g h θ) i = twistFun ρ g h (w θ i) := by
  funext a; simp [twistG, w, lftG, rgtG]; rfl

variable (ρ) in
/-- Parameters all of whose components `u_i, v_i, w_i` lie in `V_{[ρ]}` (the space `V_{[ρ]}³` per
neuron). The family `θ(𝓕)`, its orbit and the tangent vectors of the orbit are such parameters. -/
def IsRhoParam (θ : Param G m) : Prop :=
  ∀ i, perpPart ρ (u θ i) = 0 ∧ perpPart ρ (v θ i) = 0 ∧ perpPart ρ (w θ i) = 0

include hS hd

/-- **`relabel_{g,h} = L(ρ(g), ρ(h), I) ∘ P_{g,h}`**: on the `V_{[ρ]}`-coordinates the relabelling
agrees with `L(ρ(g), ρ(h))` (`L(ρ(g), I)` for the left relabelling `h = 1`). (Used for
`prop:alias` (Aliasing).) -/
theorem relabelG_eq_rotAct_twistG {ι : Type*} [Fintype ι] (blk : Fin m → ι) (g h : G)
    (θ : Param G m) :
    relabelG g h θ = rotAct ρ (mat ρ g) (mat ρ h) (fun _ ↦ 1) blk (twistG ρ g h θ) := by
  refine param_ext (fun i ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_)
  · rw [u_relabelG, u_rotAct, u_twistG, shiftFun_eq_rotFun_twistFun hS hd, mat_one]
  · rw [v_relabelG, v_rotAct, v_twistG, shiftFun_eq_rotFun_twistFun hS hd, mat_one]
  · rw [w_relabelG, w_rotAct, w_twistG, shiftFun_eq_rotFun_twistFun hS hd]

/-- `P_{g,h}` changes no `V_{[ρ]}`-coordinate ("acts only on the coordinates outside
`V_{[ρ]}³`"). (Used for `prop:alias` (Aliasing).) -/
theorem fcoef_twistG (g h : G) (θ : Param G m) (i : Fin m) :
    fcoef ρ (u (twistG ρ g h θ) i) = fcoef ρ (u θ i) ∧
      fcoef ρ (v (twistG ρ g h θ) i) = fcoef ρ (v θ i) ∧
      fcoef ρ (w (twistG ρ g h θ) i) = fcoef ρ (w θ i) := by
  rw [u_twistG, v_twistG, w_twistG]
  exact ⟨fcoef_twistFun hS hd _ _ _, fcoef_twistFun hS hd _ _ _, fcoef_twistFun hS hd _ _ _⟩

/-- `P_{g,h}` fixes `V_{[ρ]}³` (in particular `x₀` and `T₀`). (Used for `prop:alias` (Aliasing).) -/
theorem twistG_of_isRhoParam (g h : G) {θ : Param G m} (hθ : IsRhoParam ρ θ) :
    twistG ρ g h θ = θ := by
  refine param_ext (fun i ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_)
  · rw [u_twistG, twistFun_of_perpPart_eq_zero hS hd _ _ (hθ i).1]
  · rw [v_twistG, twistFun_of_perpPart_eq_zero hS hd _ _ (hθ i).2.1]
  · rw [w_twistG, twistFun_of_perpPart_eq_zero hS hd _ _ (hθ i).2.2]

/-- `P_{g,h}` is orthogonal. (Used for `prop:alias` (Aliasing).) -/
theorem inner_twistG (g h : G) (θ θ' : Param G m) :
    inner ℝ (twistG ρ g h θ) (twistG ρ g h θ') = inner ℝ θ θ' := by
  rw [inner_param_eq, inner_param_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [u_twistG, v_twistG, w_twistG, sum_twistFun_mul hS hd]

/-- `P_{g,h}` is bijective, with inverse `P_{g⁻¹,h⁻¹}`. (Used for `prop:alias` (Aliasing).) -/
theorem twistG_twistG_inv (g h : G) (θ : Param G m) :
    twistG ρ g⁻¹ h⁻¹ (twistG ρ g h θ) = θ := by
  refine param_ext (fun i ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_)
  · rw [u_twistG, u_twistG]
    simpa using twistFun_twistFun_inv hS hd g 1 (u θ i)
  · rw [v_twistG, v_twistG]
    simpa using twistFun_twistFun_inv hS hd 1 h (v θ i)
  · rw [w_twistG, w_twistG, twistFun_twistFun_inv hS hd]

/-- `P_{g,h}` commutes with every `L(R₁, R₂, R₃)`. (Used for `prop:alias` (Aliasing).) -/
theorem rotAct_twistG {ι : Type*} [Fintype ι] {R₁ R₂ : Matrix (Fin d) (Fin d) ℝ}
    {R₃ : ι → Matrix (Fin d) (Fin d) ℝ} (blk : Fin m → ι) (g h : G) (θ : Param G m) :
    rotAct ρ R₁ R₂ R₃ blk (twistG ρ g h θ) = twistG ρ g h (rotAct ρ R₁ R₂ R₃ blk θ) := by
  refine param_ext (fun i ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_)
  · rw [u_rotAct, u_twistG, u_twistG, u_rotAct, twistFun_rotFun hS hd]
  · rw [v_rotAct, v_twistG, v_twistG, v_rotAct, twistFun_rotFun hS hd]
  · rw [w_rotAct, w_twistG, w_twistG, w_rotAct, twistFun_rotFun hS hd]

/-- `L(R)` preserves `V_{[ρ]}³`. (Used for `prop:alias` (Aliasing).) -/
theorem isRhoParam_rotAct {ι : Type*} [Fintype ι] {R₁ R₂ : Matrix (Fin d) (Fin d) ℝ}
    {R₃ : ι → Matrix (Fin d) (Fin d) ℝ} (blk : Fin m → ι) {θ : Param G m} (hθ : IsRhoParam ρ θ) :
    IsRhoParam ρ (rotAct ρ R₁ R₂ R₃ blk θ) := fun i ↦ by
  rw [u_rotAct, v_rotAct, w_rotAct, perpPart_rotFun hS hd, perpPart_rotFun hS hd,
    perpPart_rotFun hS hd]
  exact hθ i

omit hd in
/-- `θ(𝓕) ∈ V_{[ρ]}³`. (Used for `prop:alias` (Aliasing).) -/
theorem isRhoParam_config (hd : 0 < d) {ι : Type*} [Fintype ι] (κ : ℝ) (p r : ι → Fin d → ℝ)
    (q : ι → Fin d → Fin d → ℝ) (e : Fin m ≃ ι × Fin d) : IsRhoParam ρ (config ρ κ p r q e) :=
  fun i ↦ by
    rw [u_config_coef, v_config_coef, w_config_coef, perpPart_coef hS hd, perpPart_coef hS hd,
      perpPart_coef hS hd]
    exact ⟨rfl, rfl, rfl⟩

omit hS hd

/-! ## The transported operator -/

variable (ρ) in
/-- **The transported second-order form** `K̃_C(R)(v, w) = ⟨L(R)v, K_C(Φ(R)) L(R)w⟩` with
`Φ(R) = L(R) θ₀`, `R = (R₁, R₂, (R_{3,j}))`. -/
def transportedK {ι : Type*} [Fintype ι] (μ₀ C : ℝ) (A : Finset ((G × G) × G)) (θ₀ : Param G m)
    (blk : Fin m → ι) (R₁ R₂ : Matrix (Fin d) (Fin d) ℝ) (R₃ : ι → Matrix (Fin d) (Fin d) ℝ)
    (v w : Param G m) : ℝ :=
  KCbil μ₀ C A (rotAct ρ R₁ R₂ R₃ blk θ₀) (rotAct ρ R₁ R₂ R₃ blk v) (rotAct ρ R₁ R₂ R₃ blk w)

variable (ρ) in
/-- The transported Gram form `Γ̃(R)(v) = ⟨L(R)v, Γ(Φ(R)) L(R)v⟩`. -/
def transportedGram {ι : Type*} [Fintype ι] (μ₀ : ℝ) (A : Finset ((G × G) × G)) (θ₀ : Param G m)
    (blk : Fin m → ι) (R₁ R₂ : Matrix (Fin d) (Fin d) ℝ) (R₃ : ι → Matrix (Fin d) (Fin d) ℝ)
    (v : Param G m) : ℝ :=
  Gform μ₀ A (rotAct ρ R₁ R₂ R₃ blk θ₀) (rotAct ρ R₁ R₂ R₃ blk v)

include hS hd

/-- Auxiliary lemma for `prop:alias` (Aliasing). -/
lemma rotAct_mat_mul {ι : Type*} [Fintype ι] (blk : Fin m → ι) (g h : G)
    (R₁ R₂ : Matrix (Fin d) (Fin d) ℝ)
    (R₃ : ι → Matrix (Fin d) (Fin d) ℝ) (x : Param G m) :
    rotAct ρ (mat ρ g * R₁) (mat ρ h * R₂) R₃ blk x
      = rotAct ρ (mat ρ g) (mat ρ h) (fun _ ↦ 1) blk (rotAct ρ R₁ R₂ R₃ blk x) := by
  rw [rotAct_rotAct hS hd]
  simp only [Matrix.one_mul]

/-- The relabelling realizes the left/right multiplication of the frame rotations:
`L(ρ(g)R₁, ρ(h)R₂, R₃) (P x) = relabel_{g,h} (L(R₁,R₂,R₃) x)`.
(Used for `prop:alias` (Aliasing).) -/
lemma rotAct_mat_mul_twistG {ι : Type*} [Fintype ι] (blk : Fin m → ι) (g h : G)
    (R₁ R₂ : Matrix (Fin d) (Fin d) ℝ) (R₃ : ι → Matrix (Fin d) (Fin d) ℝ) (x : Param G m) :
    rotAct ρ (mat ρ g * R₁) (mat ρ h * R₂) R₃ blk (twistG ρ g h x)
      = relabelG g h (rotAct ρ R₁ R₂ R₃ blk x) := by
  rw [rotAct_mat_mul hS hd, rotAct_twistG hS hd, relabelG_eq_rotAct_twistG hS hd blk]

/-- **Proposition `prop:alias`** (*Aliasing*), general `G` and `d`. Let `ρ` be of real type
(`SchurOrthogonal ρ`), `S` a union of conjugacy classes, and `θ₀ ∈ V_{[ρ]}³` a base point (e.g.
`θ(𝓕)`, `isRhoParam_config`), with family `Φ(R) = L(R) θ₀`. For `g, h ∈ G`, the relabelling
`a ↦ g⁻¹a, b ↦ bh, c ↦ g⁻¹ch` permutes `𝒜_S` (`relT_mem_activeSet`), agrees with
`L(ρ(g), ρ(h))` on the `V_{[ρ]}`-coordinates (`relabelG_eq_rotAct_twistG`), and the transported
operator satisfies `K̃_C(ρ(g)R₁, ρ(h)R₂, R₃)[P v, P w] = K̃_C(R₁, R₂, R₃)[v, w]`, i.e.
`K̃_C(ρ(g)R₁, ρ(h)R₂) = P K̃_C(R₁,R₂) Pᵀ`, where `P = P_{g,h}` is orthogonal (`inner_twistG`),
bijective (`twistG_twistG_inv`), changes no `V_{[ρ]}`-coordinate (`fcoef_twistG`) and fixes
`V_{[ρ]}³ ⊇ span(x₀, T₀)` (`twistG_of_isRhoParam`). -/
theorem prop_alias {ι : Type*} [Fintype ι] [DecidableEq G] {S : Finset G}
    (hSc : ∀ s ∈ S, ∀ k : G, k * s * k⁻¹ ∈ S) (μ₀ C : ℝ) {θ₀ : Param G m}
    (hθ₀ : IsRhoParam ρ θ₀) (blk : Fin m → ι) (g h : G) (R₁ R₂ : Matrix (Fin d) (Fin d) ℝ)
    (R₃ : ι → Matrix (Fin d) (Fin d) ℝ) (v w : Param G m) :
    transportedK ρ μ₀ C (activeSet S) θ₀ blk (mat ρ g * R₁) (mat ρ h * R₂) R₃
        (twistG ρ g h v) (twistG ρ g h w)
      = transportedK ρ μ₀ C (activeSet S) θ₀ blk R₁ R₂ R₃ v w := by
  unfold transportedK
  rw [← twistG_of_isRhoParam hS hd g h hθ₀, rotAct_mat_mul_twistG hS hd,
    rotAct_mat_mul_twistG hS hd, rotAct_mat_mul_twistG hS hd, KCbil_relabelG hSc,
    twistG_of_isRhoParam hS hd g h hθ₀]

/-- **Proposition `prop:alias`** for the transported Gram form:
`Γ̃(ρ(g)R₁, ρ(h)R₂, R₃)[P v] = Γ̃(R₁, R₂, R₃)[v]`. -/
theorem prop_alias_gram {ι : Type*} [Fintype ι] [DecidableEq G] {S : Finset G}
    (hSc : ∀ s ∈ S, ∀ k : G, k * s * k⁻¹ ∈ S) (μ₀ : ℝ) {θ₀ : Param G m}
    (hθ₀ : IsRhoParam ρ θ₀) (blk : Fin m → ι) (g h : G) (R₁ R₂ : Matrix (Fin d) (Fin d) ℝ)
    (R₃ : ι → Matrix (Fin d) (Fin d) ℝ) (v : Param G m) :
    transportedGram ρ μ₀ (activeSet S) θ₀ blk (mat ρ g * R₁) (mat ρ h * R₂) R₃ (twistG ρ g h v)
      = transportedGram ρ μ₀ (activeSet S) θ₀ blk R₁ R₂ R₃ v := by
  unfold transportedGram
  rw [← twistG_of_isRhoParam hS hd g h hθ₀, rotAct_mat_mul_twistG hS hd,
    rotAct_mat_mul_twistG hS hd, Gform_relabelG hSc, twistG_of_isRhoParam hS hd g h hθ₀]

end General

end O56

end MAIS05
