import AffDich.EntryTrichotomy

/-!
# Ambient-model weight spaces (paper §2, l. 303–315)

For a module `W` of the ambient model `LoopEl N` in which the Cartan
subalgebra `ĥ = LoopEl.cartan N` acts semisimply, the weight space of weight
`μ : ↥(LoopEl.cartan N) →ₗ[ℂ] ℂ` is the simultaneous eigenspace
`{v | ∀ h ∈ ĥ, h • v = μ(h) • v}`.

This module delivers:

* `cartanEigen` — the simultaneous eigenspace as a submodule;
* `root_vector_eigen_shift` — the key computation: a basis root vector
  `LoopEl.el k l r` maps the `μ`-eigenspace into the `(μ + ρ)`-eigenspace, where
  `ρ` is the eigen-functional of `LoopEl.el k l r` on `ĥ` (paper: the root
  `ρ_kl(r)`; the computation is the paper's `[h, x_γ] = γ(h) x_γ` applied
  via the Leibniz identity, l. 312–315 and 338–345).

**Honest boundary**: the existence of the eigen-functional `ρ` (its values
on the Cartan generators follow from M12's `brk_hEl_el`/`brk_hEl_cEl`/
`brk_hEl_dEl` plus linear extension over the span `cartan`) and the
cover/separation of the family of eigenspaces (the `WeightDecomposition`
instance) are hypotheses/instantiation work outside this module.
-/

namespace AffDich

section Weight

variable {N : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
  [LieRingModule (LoopEl N) W] [LieModule ℂ (LoopEl N) W]

/-- The simultaneous eigenspace of the Cartan action with weight
`μ : ↥(LoopEl.cartan N) →ₗ[ℂ] ℂ` (paper's `V_μ`). -/
noncomputable def cartanEigen (N : ℕ) (W : Type*) [AddCommGroup W] [Module ℂ W]
    [LieRingModule (LoopEl N) W] [LieModule ℂ (LoopEl N) W]
    (μ : LoopEl.cartan N →ₗ[ℂ] ℂ) : Submodule ℂ W where
  carrier := {v : W | ∀ h : LoopEl.cartan N,
    LieModule.toEnd ℂ (LoopEl N) W h.val v = μ h • v}
  add_mem' := fun ha hb h => by
    rw [map_add, ha h, hb h, ← smul_add]
  zero_mem' := fun h => by rw [map_zero, smul_zero]
  smul_mem' := fun c v hv h => by
    rw [map_smul, hv h, smul_comm]

/-- Membership in the Cartan eigenspace. -/
theorem mem_cartanEigen {N : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
    [LieRingModule (LoopEl N) W] [LieModule ℂ (LoopEl N) W]
    {μ : LoopEl.cartan N →ₗ[ℂ] ℂ} {v : W} :
    v ∈ cartanEigen N W μ ↔ ∀ h : LoopEl.cartan N,
      LieModule.toEnd ℂ (LoopEl N) W h.val v = μ h • v := Iff.rfl

/-- **Root-vector eigenvalue shift** (paper §2, the `[h, x_γ] = γ(h) x_γ`
computation driving Lemma 2.1): if `v` is a weight vector of weight `μ` and
`x = LoopEl.el k l r` has Cartan eigen-functional `ρ` (i.e. `h • x = ρ(h) x` for all
Cartan `h`), then `x • v` lies in the `(μ + ρ)`-weight space. -/
theorem root_vector_eigen_shift
    (N : ℕ) (W : Type*) [AddCommGroup W] [Module ℂ W]
    [LieRingModule (LoopEl N) W] [LieModule ℂ (LoopEl N) W]
    (μ : LoopEl.cartan N →ₗ[ℂ] ℂ) (k l : Fin N) (r : ℤ)
    (ρ : LoopEl.cartan N →ₗ[ℂ] ℂ)
    (hρ : ∀ h : LoopEl.cartan N,
      ⁅h.val, LoopEl.el k l r⁆ = ρ h • LoopEl.el k l r)
    (v : W) (hvm : ∀ h : LoopEl.cartan N,
      LieModule.toEnd ℂ (LoopEl N) W h.val v = μ h • v) :
    LieModule.toEnd ℂ (LoopEl N) W (LoopEl.el k l r) v ∈ cartanEigen N W (μ + ρ) := by
  intro h
  have key : ∀ (g : LoopEl N) (w : W),
      LieModule.toEnd ℂ (LoopEl N) W h.val (LieModule.toEnd ℂ (LoopEl N) W g w)
        = LieModule.toEnd ℂ (LoopEl N) W ⁅h.val, g⁆ w
          + LieModule.toEnd ℂ (LoopEl N) W g
              (LieModule.toEnd ℂ (LoopEl N) W h.val w) := by
    intro g w
    have h1 : LieModule.toEnd ℂ (LoopEl N) W h.val
        (LieModule.toEnd ℂ (LoopEl N) W g w) = ⁅h.val, ⁅g, w⁆⁆ := by
      rw [LieModule.toEnd_apply_apply, LieModule.toEnd_apply_apply]
    have h2 : LieModule.toEnd ℂ (LoopEl N) W ⁅h.val, g⁆ w
        = ⁅⁅h.val, g⁆, w⁆ := by
      rw [LieModule.toEnd_apply_apply]
    have h3 : LieModule.toEnd ℂ (LoopEl N) W g
        (LieModule.toEnd ℂ (LoopEl N) W h.val w) = ⁅g, ⁅h.val, w⁆⁆ := by
      rw [LieModule.toEnd_apply_apply, LieModule.toEnd_apply_apply]
    rw [h1, h2, h3]
    exact LieRingModule.leibniz_lie h.val g w
  have hbr : ⁅h.val, LoopEl.el k l r⁆ = ρ h • LoopEl.el k l r := hρ h
  show LieModule.toEnd ℂ (LoopEl N) W h.val
      (LieModule.toEnd ℂ (LoopEl N) W (LoopEl.el k l r) v)
    = (μ + ρ) h • LieModule.toEnd ℂ (LoopEl N) W (LoopEl.el k l r) v
  rw [key, hbr, map_smul, LinearMap.smul_apply, hvm h, map_smul, LinearMap.add_apply,
    add_smul, add_comm (ρ h • _) (μ h • _)]

end Weight

end AffDich
