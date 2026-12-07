module

public import MAIS05Research.O56Refute.General.HgenNegative
public import MAIS05Research.O56Refute.General.Orbit

/-!
# `prop:Hgen` on the full neuron block, at every orbit point, and the `S₃` instance

Paper `o56.tex`, §9 `prop:Hgen` and the remark after its proof in Appendix F:

> At every point `θ` of the orbit of Theorem `thm:config`(6), `H(θ)` is block diagonal over the
> `ℓd` neurons and `H = 2I` on all coordinates outside `V_{[ρ]}³`. …
>
> For `d = 2` and `n = 6` the per-neuron spectrum is `{−2, 0^{×3}, 2^{×9}, 4^{×5}}` (six of the
> nine `2`'s come from the trivial and sign coordinates), and the danger space has dimension `40`.

`General/HessianBlock.lean` states the spectrum on the `V_{[ρ]}³`-part `E_i(M_d(ℝ)³)` (dimension
`3d²`) of each neuron, at every configuration `θ(𝓕)`. Here:

* `neuronBlock i`: all coordinates of neuron `i` (the full `3n`-dimensional block,
  `finrank_neuronBlock`); `blockRest i`: its part outside `V_{[ρ]}³` (dimension `3n − 3d²`,
  `finrank_blockRest`), on which `H = 2I` (`hessVec_of_mem_blockRest`).
* `prop_Hgen_fullBlock`: on the full block of each neuron, `H(θ(𝓕))` has eigenvalues `−2`, `0`,
  `4`, `2` with multiplicities `1`, `3(d−1)`, `3d−1`, `3(d−1)² + 3(n − d²)`, and no others.
* `prop_Hgen_orbit`: `prop:Hgen` at every point of the orbit of `thm:config`(6): every orbit
  point is a configuration `θ(𝓕')` (`exists_config_of_mem_orbit`), and there the full
  statement holds: the representing operator, the per-neuron spectrum on `V_{[ρ]}³` and on the full
  block, `dim D = ℓd(3d−2)`, `H ≥ 2` off `D`, and the negative directions on `θ^⊥`
  (`prop_Hgen_negative`).
* `S₃` (`prop_Hgen_S3`): at every point `fam p` of the `S₃` family (`μ₀ = 1/(9κ)`,
  `𝒜 = Afam`), on each of the ten `18`-dimensional neuron blocks the spectrum is
  `{−2, 0^{×3}, 2^{×9}, 4^{×5}}`, of which six `2`'s lie outside `V_std³`, and the danger space has
  dimension `40`.
-/

@[expose] public noncomputable section

open Finset

set_option linter.unusedSectionVars false

namespace MAIS05

namespace O56

namespace General

open Nuclear (Mat Vec)

variable {G : Type} [Group G] [Fintype G] {d m : ℕ}

/-! ## The full coordinate block of a neuron -/

/-- The embedding of `ℝ^{3 × G}` as the coordinates `(u_i, v_i, w_i)` of neuron `i`. -/
def fullEmb (i : Fin m) : (Fin 3 × G → ℝ) →ₗ[ℝ] Param G m where
  toFun f := WithLp.toLp 2 fun x ↦ if x.1 = i then f x.2 else 0
  map_add' f g := by
    ext x
    simp only [PiLp.add_apply, Pi.add_apply]
    split_ifs <;> simp
  map_smul' c f := by
    ext x
    simp only [PiLp.smul_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

/-- **The full block of neuron `i`**: the parameters supported on the coordinates of neuron `i`. -/
def neuronBlock (G : Type) [Group G] [Fintype G] (i : Fin m) : Submodule ℝ (Param G m) :=
  LinearMap.range (fullEmb (G := G) i)

/-- Membership in the block of neuron `i`. (Used for `prop:Hgen` ("Hessian spectrum").) -/
lemma mem_neuronBlock (i : Fin m) (h : Param G m) :
    h ∈ neuronBlock G i ↔ ∀ x : Fin m × Fin 3 × G, x.1 ≠ i → h x = 0 := by
  constructor
  · rintro ⟨f, rfl⟩ x hx
    simp [fullEmb, hx]
  · intro hh
    refine ⟨fun y ↦ h (i, y), ?_⟩
    ext x
    simp only [fullEmb, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply]
    split_ifs with hx
    · rw [← hx]
    · exact (hh x hx).symm

/-- Auxiliary lemma for `prop:Hgen` ("Hessian spectrum"). -/
lemma fullEmb_injective (i : Fin m) : Function.Injective (fullEmb (G := G) i) := by
  intro f g hfg
  funext y
  have := congrArg (fun z : Param G m ↦ z (i, y)) hfg
  simpa [fullEmb] using this

/-- The full block of a neuron has dimension `3n`. (Used for `prop:Hgen` ("Hessian
spectrum").) -/
theorem finrank_neuronBlock (i : Fin m) :
    Module.finrank ℝ (neuronBlock G i) = 3 * Fintype.card G := by
  rw [neuronBlock, LinearMap.finrank_range_of_inj (fullEmb_injective i),
    Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin]

variable {ρ : OrthRep G d} [DecidableEq G] [Nontrivial G]

/-- `E_i(M_d(ℝ)³) ⊆` the block of neuron `i`. (Used for `prop:Hgen` ("Hessian spectrum").) -/
lemma range_neuronEmb_le (i : Fin m) :
    LinearMap.range (neuronEmb ρ i) ≤ neuronBlock G i := by
  rintro _ ⟨g, rfl⟩
  rw [mem_neuronBlock]
  intro x hx
  simp [neuronEmb, hx]

/-- On the block of neuron `i`, `π_j = 0` for `j ≠ i`. (Used for `prop:Hgen` ("Hessian
spectrum").) -/
lemma blockProj_of_mem_neuronBlock {i j : Fin m} (hji : j ≠ i) {h : Param G m}
    (hh : h ∈ neuronBlock G i) : blockProj ρ j h = 0 := by
  rw [mem_neuronBlock] at hh
  have hu : u h j = fun _ ↦ 0 := funext fun a ↦ hh (j, 0, a) hji
  have hv : v h j = fun _ ↦ 0 := funext fun a ↦ hh (j, 1, a) hji
  have hw : w h j = fun _ ↦ 0 := funext fun a ↦ hh (j, 2, a) hji
  simp only [blockProj, LinearMap.coe_mk, AddHom.coe_mk, hu, hv, hw, vrhoMat_zero]
  rfl

/-- On the block of neuron `i`, `h = E_i π_i h + blockPerp h`. (Used for `prop:Hgen` ("Hessian
spectrum").) -/
lemma eq_neuronEmb_add_blockPerp {i : Fin m} {h : Param G m} (hh : h ∈ neuronBlock G i) :
    h = neuronEmb ρ i (blockProj ρ i h) + blockPerp ρ h := by
  conv_lhs => rw [eq_sum_add_perpPart ρ h]
  rw [Finset.sum_eq_single i]
  · intro j _ hji; rw [blockProj_of_mem_neuronBlock hji hh, map_zero]
  · simp

/-- `blockPerp` maps the block of neuron `i` into itself. (Used for `prop:Hgen` ("Hessian
spectrum").) -/
lemma blockPerp_mem_neuronBlock {i : Fin m} {h : Param G m} (hh : h ∈ neuronBlock G i) :
    blockPerp ρ h ∈ neuronBlock G i := by
  have e : blockPerp ρ h = h - neuronEmb ρ i (blockProj ρ i h) := by
    rw [eq_sub_iff_add_eq']
    exact (eq_neuronEmb_add_blockPerp hh).symm
  rw [e]
  exact Submodule.sub_mem _ hh (range_neuronEmb_le i ⟨_, rfl⟩)

variable (ρ) in
/-- **The part of the block of neuron `i` outside `V_{[ρ]}³`**: `{h ∈ block_i : π_i h = 0}`. -/
def blockRest (i : Fin m) : Submodule ℝ (Param G m) :=
  neuronBlock G i ⊓ LinearMap.ker (blockProj ρ i)

/-- **`H = 2I` outside `V_{[ρ]}³`** on the block of neuron `i`. (Used for `prop:Hgen` ("Hessian
spectrum").) -/
lemma hessVec_of_mem_blockRest (N : Fin m → Trip d)
    {i : Fin m} {h : Param G m} (hh : h ∈ blockRest ρ i) : hessVec ρ N h = (2 : ℝ) • h := by
  obtain ⟨hb, hk⟩ := hh
  have hk : blockProj ρ i h = 0 := hk
  have hall : ∀ j, blockProj ρ j h = 0 := fun j ↦ by
    by_cases hji : j = i
    · rw [hji, hk]
    · exact blockProj_of_mem_neuronBlock hji hb
  have hp : blockPerp ρ h = h := by
    rw [blockPerp_apply]; simp [hall]
  rw [hessVec_apply, hp]
  simp [hall]

/-- `E_i(M_d(ℝ)³) ∩ blockRest_i = 0`. (Used for `prop:Hgen` ("Hessian spectrum").) -/
lemma range_neuronEmb_inf_blockRest (hS : SchurOrthogonal ρ) (hd : 0 < d) (i : Fin m) :
    LinearMap.range (neuronEmb ρ i) ⊓ blockRest ρ i = ⊥ := by
  rw [eq_bot_iff]
  rintro _ ⟨⟨g, rfl⟩, -, hk⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, blockProj_neuronEmb hS hd] at hk
  simp only [↓reduceIte] at hk
  rw [hk, map_zero]
  exact Submodule.zero_mem _

/-- `dim blockRest_i = 3n − 3d²`. (Used for `prop:Hgen` ("Hessian spectrum").) -/
theorem finrank_blockRest (hS : SchurOrthogonal ρ) (hd : 0 < d) (i : Fin m) :
    Module.finrank ℝ (blockRest ρ i) = 3 * Fintype.card G - 3 * d ^ 2 := by
  let f : neuronBlock G i →ₗ[ℝ] Trip d := (blockProj ρ i).comp (neuronBlock G i).subtype
  have hsurj : LinearMap.range f = ⊤ := by
    refine LinearMap.range_eq_top.2 fun g ↦ ⟨⟨neuronEmb ρ i g, range_neuronEmb_le i ⟨g, rfl⟩⟩, ?_⟩
    simp [f, blockProj_neuronEmb hS hd]
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [hsurj, finrank_top, finrank_trip, finrank_neuronBlock] at hrn
  have hmap : (LinearMap.ker f).map (neuronBlock G i).subtype = blockRest ρ i := by
    ext h
    simp only [Submodule.mem_map, LinearMap.mem_ker, f, LinearMap.comp_apply,
      Submodule.coe_subtype, blockRest, Submodule.mem_inf]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨y.2, hy⟩
    · rintro ⟨hb, hk⟩; exact ⟨⟨h, hb⟩, hk, rfl⟩
  rw [← hmap, ← (Submodule.equivMapOfInjective _ (Submodule.injective_subtype _) _).finrank_eq]
  omega

/-- On the block of neuron `i`, the `μ`-eigenvectors of `hessVec` split into those in
`E_i(M_d(ℝ)³)` and those in `blockRest_i`. (Used for `prop:Hgen` ("Hessian spectrum").) -/
lemma eigenspace_inf_neuronBlock (hS : SchurOrthogonal ρ) (hd : 0 < d) (N : Fin m → Trip d)
    (i : Fin m) (μ : ℝ) :
    Module.End.eigenspace (hessVec ρ N) μ ⊓ neuronBlock G i
      = (Module.End.eigenspace (hessVec ρ N) μ ⊓ LinearMap.range (neuronEmb ρ i))
        ⊔ (Module.End.eigenspace (hessVec ρ N) μ ⊓ blockRest ρ i) := by
  apply le_antisymm
  · rintro h ⟨he, hb⟩
    rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff] at he
    set a := neuronEmb ρ i (blockProj ρ i h)
    set b := blockPerp ρ h
    have hab : h = a + b := eq_neuronEmb_add_blockPerp hb
    have ha : hessVec ρ N a = μ • a := by
      simp only [a]
      rw [hessVec_neuronEmb hS hd, ← blockProj_hessVec hS hd, he, map_smul, map_smul]
    have hbR : b ∈ blockRest ρ i :=
      ⟨blockPerp_mem_neuronBlock hb, LinearMap.mem_ker.2 (blockProj_perpPart hS hd i h)⟩
    have hbe : hessVec ρ N b = μ • b := by
      have : b = h - a := by rw [hab]; abel
      rw [this, map_sub, he, ha, smul_sub]
    rw [hab]
    exact Submodule.add_mem_sup ⟨Module.End.mem_eigenspace_iff.2 ha, ⟨_, rfl⟩⟩
      ⟨Module.End.mem_eigenspace_iff.2 hbe, hbR⟩
  · refine sup_le (inf_le_inf_left _ (range_neuronEmb_le i)) (inf_le_inf_left _ inf_le_left)

/-- `eigenspace μ ⊓ blockRest_i` is all of `blockRest_i` for `μ = 2` and `0` otherwise. (Used for
`prop:Hgen` ("Hessian spectrum").) -/
lemma eigenspace_inf_blockRest (N : Fin m → Trip d)
    (i : Fin m) (μ : ℝ) :
    Module.End.eigenspace (hessVec ρ N) μ ⊓ blockRest ρ i
      = if μ = 2 then blockRest ρ i else ⊥ := by
  split_ifs with hμ
  · subst hμ
    refine inf_eq_right.2 fun h hh ↦ ?_
    exact Module.End.mem_eigenspace_iff.2 (hessVec_of_mem_blockRest N hh)
  · rw [eq_bot_iff]
    rintro h ⟨he, hh⟩
    rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff, hessVec_of_mem_blockRest N hh] at he
    have : (2 - μ) • h = 0 := by rw [sub_smul, he, sub_self]
    exact (smul_eq_zero.1 this).resolve_left (sub_ne_zero.2 (Ne.symm hμ))

/-- `dim(eigenspace μ ⊓ block_i) = dim(eigenspace μ ⊓ E_i(M_d(ℝ)³)) + [μ = 2]·(3n − 3d²)`. (Used for
`prop:Hgen` ("Hessian spectrum").) -/
lemma finrank_eigenspace_inf_neuronBlock (hS : SchurOrthogonal ρ) (hd : 0 < d)
    (N : Fin m → Trip d) (i : Fin m) (μ : ℝ) :
    Module.finrank ℝ (Module.End.eigenspace (hessVec ρ N) μ ⊓ neuronBlock G i :
      Submodule ℝ (Param G m))
      = Module.finrank ℝ (Module.End.eigenspace (hessVec ρ N) μ ⊓ LinearMap.range (neuronEmb ρ i) :
          Submodule ℝ (Param G m))
        + if μ = 2 then 3 * Fintype.card G - 3 * d ^ 2 else 0 := by
  rw [eigenspace_inf_neuronBlock hS hd]
  have hinf : (Module.End.eigenspace (hessVec ρ N) μ ⊓ LinearMap.range (neuronEmb ρ i))
      ⊓ (Module.End.eigenspace (hessVec ρ N) μ ⊓ blockRest ρ i) = ⊥ := by
    rw [eq_bot_iff, ← range_neuronEmb_inf_blockRest hS hd i]
    exact inf_le_inf inf_le_right inf_le_right
  have h := Submodule.finrank_sup_add_finrank_inf_eq
    (Module.End.eigenspace (hessVec ρ N) μ ⊓ LinearMap.range (neuronEmb ρ i))
    (Module.End.eigenspace (hessVec ρ N) μ ⊓ blockRest ρ i)
  rw [hinf, finrank_bot, add_zero] at h
  rw [h, eigenspace_inf_blockRest]
  by_cases hμ : μ = 2
  · have hR : (if μ = 2 then blockRest ρ i else ⊥) = blockRest ρ i := by simp [hμ]
    rw [hR, finrank_blockRest hS hd]
    simp [hμ]
  · have hR : (if μ = 2 then blockRest ρ i else ⊥) = (⊥ : Submodule ℝ (Param G m)) := by
      simp [hμ]
    rw [hR, finrank_bot]
    simp [hμ]

variable {ι : Type*} [Fintype ι] {κ : ℝ} {p r : ι → Fin d → ℝ}
  {q : ι → Fin d → Fin d → ℝ} {e : Fin m ≃ ι × Fin d} [Nonempty ι]

/-- **`prop:Hgen`** ("Hessian spectrum") on the full block of each neuron. At `θ = θ(𝓕)`, on the
`3n`-dimensional block of all coordinates of neuron `i`, the operator `hessVec` representing
`H(θ)` (`lagHess_eq_inner_hessVec`) has eigenvalues `−2 (×1)`, `0 (×3(d−1))`, `4 (×(3d−1))` and
`2 (×(3(d−1)² + 3(n − d²)))` (the `3(n − d²)` from the coordinates outside `V_{[ρ]}³`, where
`H = 2I`), and no other eigenvalue. -/
theorem prop_Hgen_fullBlock (hS : SchurOrthogonal ρ) (hinj : Function.Injective ρ) (hd : 0 < d)
    (hF : BalancedRankOneFrame p r)
    (hq : ∀ j s s', ∑ k, q j s k * q j s' k = if s = s' then 1 else 0)
    (hκ : κ ^ 3 = (d : ℝ) ^ 2 / (2 * Fintype.card ι * ((d : ℝ) - chiMax ρ))) (i : Fin m) :
    Module.finrank ℝ (neuronBlock G i) = 3 * Fintype.card G ∧
    Module.finrank ℝ (blockRest ρ i) = 3 * Fintype.card G - 3 * d ^ 2 ∧
    Module.finrank ℝ (Module.End.eigenspace (hessVec ρ (configN p r q e)) (-2)
      ⊓ neuronBlock G i : Submodule ℝ (Param G m)) = 1 ∧
    Module.finrank ℝ (Module.End.eigenspace (hessVec ρ (configN p r q e)) 0
      ⊓ neuronBlock G i : Submodule ℝ (Param G m)) = 3 * (d - 1) ∧
    Module.finrank ℝ (Module.End.eigenspace (hessVec ρ (configN p r q e)) 4
      ⊓ neuronBlock G i : Submodule ℝ (Param G m)) = 3 * d - 1 ∧
    Module.finrank ℝ (Module.End.eigenspace (hessVec ρ (configN p r q e)) 2
      ⊓ neuronBlock G i : Submodule ℝ (Param G m))
        = 3 * (d - 1) ^ 2 + (3 * Fintype.card G - 3 * d ^ 2) ∧
    (∀ μ : ℝ, μ ≠ -2 → μ ≠ 0 → μ ≠ 4 → μ ≠ 2 →
      Module.End.eigenspace (hessVec ρ (configN p r q e)) μ ⊓ neuronBlock G i = ⊥) := by
  obtain ⟨-, -, -, f1, -, f2, f3, f4, f5⟩ := prop_Hgen_block (e := e) hS hinj hd hF hq hκ i
  refine ⟨finrank_neuronBlock i, finrank_blockRest hS hd i, ?_, ?_, ?_, ?_, fun μ m1 m2 m3 m4 ↦ ?_⟩
  · rw [finrank_eigenspace_inf_neuronBlock hS hd, f1]; norm_num
  · rw [finrank_eigenspace_inf_neuronBlock hS hd, f2]; norm_num
  · rw [finrank_eigenspace_inf_neuronBlock hS hd, f3]; norm_num
  · rw [finrank_eigenspace_inf_neuronBlock hS hd, f4]; norm_num
  · rw [eigenspace_inf_neuronBlock hS hd, f5 μ m1 m2 m3 m4, eigenspace_inf_blockRest,
      bot_sup_eq]
    simp [m4]

/-! ## `prop:Hgen` at every point of the orbit -/

variable (ρ) in
/-- **All the clauses of `prop:Hgen` at the configuration `θ(𝓕)`** (`𝓕 = (p, r)`, hidden bases `q`,
enumeration `e`), with `H = H(θ)` the Hessian of the Lagrangian (`lagHess`, multiplier
`μ₀ = mu0 ρ κ`, active set `𝒜_S`) and `N = configN p r q e`:
* `hess_eq`: `hessVec ρ N` represents `H` (`hᵀHk = ⟪hessVec h, k⟫`): `H` is block diagonal over the
  neurons and `2I` outside `V_{[ρ]}³`;
* `block i`: the spectrum on the `V_{[ρ]}³`-block of neuron `i` (`prop_Hgen_block`);
* `fullBlock i`: the spectrum on the full `3n`-dimensional block of neuron `i`
  (`prop_Hgen_fullBlock`);
* `danger_finrank`, `danger_ge_two`: `dim D = ℓd(3d−2)` and `H ≥ 2` off `D`;
* `negative`: on `θ^⊥` the negative directions are the `ℓd − 1` mass transfers
  (`prop_Hgen_negative`). -/
structure HgenAt (κ : ℝ) (p r : ι → Fin d → ℝ) (q : ι → Fin d → Fin d → ℝ)
    (e : Fin m ≃ ι × Fin d) : Prop where
  hess_eq : ∀ h k, lagHess (mu0 ρ κ) (activeSet (Smax ρ)) (config ρ κ p r q e) h k
    = inner ℝ (hessVec ρ (configN p r q e) h) k
  block : ∀ i : Fin m,
    Module.finrank ℝ (LinearMap.range (neuronEmb (m := m) ρ i)) = 3 * d ^ 2 ∧
    hessVec ρ (configN p r q e) (neuronPart (config ρ κ p r q e) i)
      = (-2 : ℝ) • neuronPart (config ρ κ p r q e) i ∧
    Module.finrank ℝ (Module.End.eigenspace (hessVec ρ (configN p r q e)) (-2)
      ⊓ LinearMap.range (neuronEmb ρ i) : Submodule ℝ (Param G m)) = 1 ∧
    Module.End.eigenspace (hessVec ρ (configN p r q e)) 0 ⊓ LinearMap.range (neuronEmb ρ i)
      = (gaugeSpace (p (e i).1) (q (e i).1 (e i).2) (r (e i).1)).map (neuronEmb ρ i) ∧
    Module.finrank ℝ (Module.End.eigenspace (hessVec ρ (configN p r q e)) 0
      ⊓ LinearMap.range (neuronEmb ρ i) : Submodule ℝ (Param G m)) = 3 * (d - 1) ∧
    Module.finrank ℝ (Module.End.eigenspace (hessVec ρ (configN p r q e)) 4
      ⊓ LinearMap.range (neuronEmb ρ i) : Submodule ℝ (Param G m)) = 3 * d - 1 ∧
    Module.finrank ℝ (Module.End.eigenspace (hessVec ρ (configN p r q e)) 2
      ⊓ LinearMap.range (neuronEmb ρ i) : Submodule ℝ (Param G m)) = 3 * (d - 1) ^ 2 ∧
    (∀ μ : ℝ, μ ≠ -2 → μ ≠ 0 → μ ≠ 4 → μ ≠ 2 →
      Module.End.eigenspace (hessVec ρ (configN p r q e)) μ ⊓ LinearMap.range (neuronEmb ρ i)
        = ⊥)
  fullBlock : ∀ i : Fin m,
    Module.finrank ℝ (neuronBlock G i) = 3 * Fintype.card G ∧
    Module.finrank ℝ (blockRest ρ i) = 3 * Fintype.card G - 3 * d ^ 2 ∧
    Module.finrank ℝ (Module.End.eigenspace (hessVec ρ (configN p r q e)) (-2)
      ⊓ neuronBlock G i : Submodule ℝ (Param G m)) = 1 ∧
    Module.finrank ℝ (Module.End.eigenspace (hessVec ρ (configN p r q e)) 0
      ⊓ neuronBlock G i : Submodule ℝ (Param G m)) = 3 * (d - 1) ∧
    Module.finrank ℝ (Module.End.eigenspace (hessVec ρ (configN p r q e)) 4
      ⊓ neuronBlock G i : Submodule ℝ (Param G m)) = 3 * d - 1 ∧
    Module.finrank ℝ (Module.End.eigenspace (hessVec ρ (configN p r q e)) 2
      ⊓ neuronBlock G i : Submodule ℝ (Param G m))
        = 3 * (d - 1) ^ 2 + (3 * Fintype.card G - 3 * d ^ 2) ∧
    (∀ μ : ℝ, μ ≠ -2 → μ ≠ 0 → μ ≠ 4 → μ ≠ 2 →
      Module.End.eigenspace (hessVec ρ (configN p r q e)) μ ⊓ neuronBlock G i = ⊥)
  danger_finrank : Module.finrank ℝ (dangerSpace ρ p r q e) = Fintype.card ι * d * (3 * d - 2)
  danger_ge_two : ∀ h : Param G m, (∀ x ∈ dangerSpace ρ p r q e, inner ℝ h x = 0) →
    2 * ‖h‖ ^ 2 ≤ lagHess (mu0 ρ κ) (activeSet (Smax ρ)) (config ρ κ p r q e) h h
  negative :
    (∀ x ∈ massSpace (config ρ κ p r q e), inner ℝ x (config ρ κ p r q e) = 0 ∧
      lagHess (mu0 ρ κ) (activeSet (Smax ρ)) (config ρ κ p r q e) x x = -2 * ‖x‖ ^ 2) ∧
    Module.finrank ℝ (massSpace (config ρ κ p r q e)) = Fintype.card ι * d - 1 ∧
    (∀ h : Param G m, inner ℝ h (config ρ κ p r q e) = 0 →
      ∃ x ∈ massSpace (config ρ κ p r q e), ∃ h' : Param G m, h = x + h' ∧
        (∀ i, inner ℝ h' (neuronPart (config ρ κ p r q e) i) = 0) ∧ inner ℝ x h' = 0 ∧
        lagHess (mu0 ρ κ) (activeSet (Smax ρ)) (config ρ κ p r q e) h h
          = -2 * ‖x‖ ^ 2 + lagHess (mu0 ρ κ) (activeSet (Smax ρ)) (config ρ κ p r q e) h' h' ∧
        0 ≤ lagHess (mu0 ρ κ) (activeSet (Smax ρ)) (config ρ κ p r q e) h' h') ∧
    (∀ h : Param G m, inner ℝ h (config ρ κ p r q e) = 0 →
      (∀ x ∈ massSpace (config ρ κ p r q e), inner ℝ h x = 0) →
      0 ≤ lagHess (mu0 ρ κ) (activeSet (Smax ρ)) (config ρ κ p r q e) h h) ∧
    (∀ W : Submodule ℝ (Param G m), (∀ h ∈ W, inner ℝ h (config ρ κ p r q e) = 0) →
      (∀ h ∈ W, h ≠ 0 → lagHess (mu0 ρ κ) (activeSet (Smax ρ)) (config ρ κ p r q e) h h < 0) →
      Module.finrank ℝ W ≤ Fintype.card ι * d - 1)

/-- **`prop:Hgen`** ("Hessian spectrum") at every configuration `θ(𝓕)`: all clauses
(`HgenAt`). -/
theorem hgenAt_config (hS : SchurOrthogonal ρ) (hinj : Function.Injective ρ) (hd : 0 < d)
    (hF : BalancedRankOneFrame p r)
    (hq : ∀ j s s', ∑ k, q j s k * q j s' k = if s = s' then 1 else 0)
    (hκ : κ ^ 3 = (d : ℝ) ^ 2 / (2 * Fintype.card ι * ((d : ℝ) - chiMax ρ))) :
    HgenAt ρ κ p r q e where
  hess_eq := lagHess_eq_inner_hessVec hS hinj hd hκ
  block i := (prop_Hgen_block hS hinj hd hF hq hκ i).2
  fullBlock i := prop_Hgen_fullBlock hS hinj hd hF hq hκ i
  danger_finrank := finrank_dangerSpace_config hS hd hF hq
  danger_ge_two _ hh := lagHess_ge_two_of_perp_danger hS hinj hd hF hq hκ hh
  negative := prop_Hgen_negative hS hinj hd hF hq hκ

/-- **`prop:Hgen`** ("Hessian spectrum") **at every point of the orbit** of `thm:config`(6), as one
statement: every point `θ` of the `O(d)² × O(d)^ℓ`-orbit of `θ(𝓕)` is a configuration
`θ(𝓕')` (balanced rank-one frame `𝓕' = (p', r')`, orthonormal hidden bases `q'`, same `κ`, `e`;
`exists_config_of_mem_orbit`), and at it every clause of `prop:Hgen` holds (`HgenAt`). -/
theorem prop_Hgen_orbit (hS : SchurOrthogonal ρ) (hinj : Function.Injective ρ) (hd : 0 < d)
    (hF : BalancedRankOneFrame p r)
    (hq : ∀ j s s', ∑ k, q j s k * q j s' k = if s = s' then 1 else 0)
    (hκ : κ ^ 3 = (d : ℝ) ^ 2 / (2 * Fintype.card ι * ((d : ℝ) - chiMax ρ)))
    {θ : Param G m} (hθ : θ ∈ orbit ρ κ p r q e) :
    ∃ (p' r' : ι → Fin d → ℝ) (q' : ι → Fin d → Fin d → ℝ), BalancedRankOneFrame p' r' ∧
      (∀ j s s', ∑ k, q' j s k * q' j s' k = if s = s' then 1 else 0) ∧
      θ = config ρ κ p' r' q' e ∧ HgenAt ρ κ p' r' q' e := by
  obtain ⟨p', r', q', hF', hq', rfl⟩ := exists_config_of_mem_orbit hF hq hθ
  exact ⟨p', r', q', hF', hq', rfl, hgenAt_config hS hinj hd hF' hq' hκ⟩

/-! ## The `S₃` instance -/

/-- **`prop:Hgen`, `S₃` instance** (the remark after the proof of `prop:Hgen`: "For `d = 2` and
`n = 6` the per-neuron spectrum is `{−2, 0^{×3}, 2^{×9}, 4^{×5}}` (six of the nine `2`'s come from
the trivial and sign coordinates), and the danger space has dimension `40`"). At every point
`fam p` of the `S₃` family (`μ₀ = 1/(9κ)`, `𝒜 = Afam`), with `T = hessVec` the operator
representing `H(fam p)`: for each of the ten neurons, the full block (dimension `3n = 18`) has
eigenvalues `−2 (×1)`, `0 (×3)`, `2 (×9)`, `4 (×5)` and no others, of which the `6`-dimensional
part outside `V_std³` (trivial and sign coordinates) is in the `2`-eigenspace; and the danger
space has dimension `40`. -/
theorem prop_Hgen_S3 (p : EuclideanSpace ℝ (Fin 7)) (i : Fin 10) :
    let T := hessVec rhoS3 (configN (pvec (p 0)) (rvec (p 1)) (qfam p) pairIdx)
    (∀ h k, lagHess (1 / (9 * O56.κ)) Afam (fam p) h k = inner ℝ (T h) k) ∧
    Module.finrank ℝ (neuronBlock S3 i) = 18 ∧
    Module.finrank ℝ (Module.End.eigenspace T (-2) ⊓ neuronBlock S3 i :
      Submodule ℝ (Param S3 10)) = 1 ∧
    Module.finrank ℝ (Module.End.eigenspace T 0 ⊓ neuronBlock S3 i :
      Submodule ℝ (Param S3 10)) = 3 ∧
    Module.finrank ℝ (Module.End.eigenspace T 2 ⊓ neuronBlock S3 i :
      Submodule ℝ (Param S3 10)) = 9 ∧
    Module.finrank ℝ (Module.End.eigenspace T 4 ⊓ neuronBlock S3 i :
      Submodule ℝ (Param S3 10)) = 5 ∧
    (∀ μ : ℝ, μ ≠ -2 → μ ≠ 0 → μ ≠ 2 → μ ≠ 4 →
      Module.End.eigenspace T μ ⊓ neuronBlock S3 i = ⊥) ∧
    Module.finrank ℝ (blockRest rhoS3 i) = 6 ∧
    blockRest rhoS3 i ≤ Module.End.eigenspace T 2 ∧
    Module.finrank ℝ (dangerSpace rhoS3 (pvec (p 0)) (rvec (p 1)) (qfam p) pairIdx) = 40 := by
  intro T
  have H := hgenAt_config (e := pairIdx) schur_rhoS3 injective_rhoS3 two_pos
    (pentagonFrame (p 0) (p 1)) (hq_fam p) hκ_S3
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := H.fullBlock i
  rw [card_S3] at b1 b2 b6
  refine ⟨fun h k ↦ ?_, b1.trans (by norm_num), b3, b4.trans (by norm_num), b6.trans (by norm_num),
    b5.trans (by norm_num), fun μ m1 m2 m3 m4 ↦ b7 μ m1 m2 m4 m3, b2.trans (by norm_num),
    fun h hh ↦ Module.End.mem_eigenspace_iff.2 (hessVec_of_mem_blockRest _ hh), ?_⟩
  · have := H.hess_eq h k
    rwa [config_eq_fam, mu0_rhoS3, activeSet_Smax_rhoS3] at this
  · rw [H.danger_finrank, Fintype.card_fin]

end General

end O56

end MAIS05
