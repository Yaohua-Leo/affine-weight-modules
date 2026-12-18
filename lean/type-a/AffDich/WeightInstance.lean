import AffDich.WeightSpace
import AffDich.EigenInd

/-!
# Assembling the ambient-model WeightDecomposition instance

Paper §2 l. 303–315: for a weight module `W` of the ambient model, the
family of Cartan eigenspaces `cartanEigen N W μ` (M17) satisfies the
`WeightDecomposition` interface (cover + separation), provided the weight
module's semisimplicity (cover) and eigen-separation are supplied.

This module delivers:

* `disjoint_pair_of_ne` — the pairwise disjointness of distinct weight
  eigenspaces (the M18 two-vector core applied with `w₂ := -x`);
* `hshift_root` — the root-vector shift property in the exact hypothesis
  form consumed by `single_coset_gen` (M13) and `dense_reach`/`dense_support`
  (M14): a root vector with eigen-functional `ρ` maps the `μ`-eigenspace
  into the `(μ + ρ)`-eigenspace;
* `weightDecompositionOf` — the assembly of the `WeightDecomposition`
  instance from the cover and separation hypotheses.

**Honest boundary**: the cover axiom (the semisimplicity of `W` as a Cartan
module) is a hypothesis of the weight-module assumption; the full separation
axiom requires the finite-support eigen-independence generalization (the
M18 two-vector core is delivered; the generalization is future work).
-/

namespace AffDich

section WeightInstance

variable {N : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
  [LieRingModule (LoopEl N) W] [LieModule ℂ (LoopEl N) W]

/-- **Pairwise disjointness** of the distinct weight eigenspaces (the M18
two-vector core applied with `w₂ := -x`). -/
theorem disjoint_pair_of_ne {μ₁ μ₂ : LoopEl.cartan N →ₗ[ℂ] ℂ} (hμν : μ₁ ≠ μ₂) :
    Disjoint (cartanEigen N W μ₁) (cartanEigen N W μ₂) := by
  rw [disjoint_iff, Submodule.eq_bot_iff]
  intro x hx
  rw [Submodule.mem_inf] at hx
  obtain ⟨hx1, hx2⟩ := hx
  have hcore := eq_zero_of_eigen_add hμν (mem_cartanEigen.mp hx1)
    (fun h => by rw [map_neg, mem_cartanEigen.mp hx2 h, smul_neg])
    (by rw [add_neg_cancel])
  exact hcore.1

/-- The root-vector shift property in the exact hypothesis form consumed by
`single_coset_gen` and `dense_reach`/`dense_support`. -/
theorem hshift_root (k l : Fin N) (r : ℤ) (ρ : LoopEl.cartan N →ₗ[ℂ] ℂ)
    (hρ : ∀ h : LoopEl.cartan N, ⁅h.val, LoopEl.el k l r⁆ = ρ h • LoopEl.el k l r)
    (μ : LoopEl.cartan N →ₗ[ℂ] ℂ) :
    Submodule.map (LieModule.toEnd ℂ (LoopEl N) W (LoopEl.el k l r)) (cartanEigen N W μ)
      ≤ cartanEigen N W (μ + ρ) := by
  intro w' hw'
  obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hw'
  exact root_vector_eigen_shift N W μ k l r ρ hρ w (mem_cartanEigen.mp hw)

/-- **The ambient-model `WeightDecomposition` instance**, assembled from the
cover (weight-module semisimplicity) and separation hypotheses. -/
def weightDecompositionOf
    (weights : (LoopEl.cartan N →ₗ[ℂ] ℂ) → Submodule ℂ W)
    (hcover : ⨆ μ, weights μ = ⊤)
    (hdisj : ∀ μ, Disjoint (weights μ) (⨆ (ν : {ν // ν ≠ μ}), weights ν)) :
    WeightDecomposition W (LoopEl.cartan N →ₗ[ℂ] ℂ) where
  weights := weights
  cover := hcover
  disj := hdisj

end WeightInstance

end AffDich
