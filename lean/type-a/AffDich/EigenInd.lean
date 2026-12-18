import AffDich.WeightSpace

/-!
# Eigen-independence for distinct Cartan weights

Foundation for the separation axiom (`disj`) of the ambient-model
`WeightDecomposition` instance: weight vectors belonging to **distinct**
Cartan eigen-functionals are linearly independent.

This module delivers the two-vector core: if `w₁ + w₂ = 0` with `w₁` (resp.
`w₂`) an eigenvector for the distinct functionals `μ₁` (resp. `μ₂`), then
`w₁ = w₂ = 0`.  The proof picks a separating Cartan element `h` (exists
because `μ₁ ≠ μ₂` as functions on `cartan N`) and applies the two eigenvalue
relations, obtaining `(μ₁ h - μ₂ h) • w₂ = 0` with a nonzero coefficient.

**Honest boundary**: the full `Disjoint` axiom of the `WeightDecomposition`
instance requires the finite-support independence argument (extending this
core to finite sums) — future work.
-/

namespace AffDich

section EigenInd

variable {N : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
  [LieRingModule (LoopEl N) W] [LieModule ℂ (LoopEl N) W]

/-- There is a Cartan element separating two distinct weight functionals. -/
theorem exists_separating_cartan
    {μ₁ μ₂ : LoopEl.cartan N →ₗ[ℂ] ℂ} (hμ : μ₁ ≠ μ₂) :
    ∃ h : LoopEl.cartan N, μ₁ h ≠ μ₂ h := by
  by_contra hc
  push Not at hc
  exact hμ (LinearMap.ext fun h => hc h)

/-- **Two-vector eigen-independence**: if `w₁ + w₂ = 0` where `w₁` is a
`μ₁`-eigenvector and `w₂` a `μ₂`-eigenvector for distinct weights `μ₁ ≠ μ₂`,
then both vectors vanish. -/
theorem eq_zero_of_eigen_add
    {μ₁ μ₂ : LoopEl.cartan N →ₗ[ℂ] ℂ} (hμ : μ₁ ≠ μ₂)
    {w₁ w₂ : W}
    (hw₁ : ∀ h : LoopEl.cartan N,
      LieModule.toEnd ℂ (LoopEl N) W h.val w₁ = μ₁ h • w₁)
    (hw₂ : ∀ h : LoopEl.cartan N,
      LieModule.toEnd ℂ (LoopEl N) W h.val w₂ = μ₂ h • w₂)
    (hsum : w₁ + w₂ = 0) : w₁ = 0 ∧ w₂ = 0 := by
  obtain ⟨h, hne⟩ := exists_separating_cartan hμ
  obtain ⟨he1, he2⟩ := hw₁ h, hw₂ h
  -- the Cartan action on the sum vanishes:
  have hact : LieModule.toEnd ℂ (LoopEl N) W h.val w₁
      + LieModule.toEnd ℂ (LoopEl N) W h.val w₂ = 0 := by
    rw [← map_add, hsum, map_zero]
  -- rewrite the eigenvalue relations into hact:
  rw [he1, he2] at hact
  -- hact : μ₁ h • w₁ + μ₂ h • w₂ = 0
  have hii : (μ₁ h) • w₁ + (μ₁ h) • w₂ = 0 := by
    rw [← smul_add, hsum, smul_zero]
  have e3 : (μ₂ h) • w₂ = -(μ₁ h • w₁) := eq_neg_of_add_eq_zero_right hact
  have e4 : (μ₁ h) • w₂ = -(μ₁ h • w₁) := eq_neg_of_add_eq_zero_right hii
  have e5 : (μ₂ h) • w₂ = (μ₁ h) • w₂ := e3.trans e4.symm
  have e6 : (μ₁ h - μ₂ h) • w₂ = 0 := by
    rw [sub_smul, e5, sub_self]
  have hne0 : μ₁ h - μ₂ h ≠ 0 := sub_ne_zero.mpr hne
  have hw₂z : w₂ = 0 := (smul_eq_zero.mp e6).resolve_left hne0
  refine ⟨?_, hw₂z⟩
  rw [hw₂z, add_zero] at hsum
  exact hsum

end EigenInd

end AffDich
