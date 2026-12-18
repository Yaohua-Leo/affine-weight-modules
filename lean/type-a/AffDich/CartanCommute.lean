import AffDich.EigenInd

/-!
# The Cartan action is commutative (foundation for the weight decomposition)

The Cartan subalgebra `ĥ = LoopEl.cartan N` is abelian (M12: the generators
pairwise commute and the span inherits), and hence the induced endomorphism
action on any module commutes pointwise:

`toEnd h (toEnd h' w) = toEnd h' (toEnd h (w))` for `h, h' ∈ ĥ`.

This is the prerequisite for the joint-eigenspace independence (the full
`disj` axiom of the ambient-model `WeightDecomposition` instance).
-/

namespace AffDich

section CartanCommute

variable {N : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
  [LieRingModule (LoopEl N) W] [LieModule ℂ (LoopEl N) W]

/-- **The Cartan subalgebra is abelian**: the bracket of two Cartan elements
vanishes (M12: the generators pairwise commute, and the span inherits via
`brk_zero_of_gen_zero`). -/
theorem brk_cartan_cartan {h h' : LoopEl N} (hh : h ∈ LoopEl.cartan N)
    (hh' : h' ∈ LoopEl.cartan N) : LoopEl.brk h h' = 0 := by
  have hd : LoopEl.brk LoopEl.dEl h' = 0 := by
    induction hh' using Submodule.span_induction with
    | mem g hg =>
      rcases hg with ⟨⟨i, j⟩, rfl⟩ | rfl | rfl
      · exact LoopEl.brk_dEl_hEl i j
      · exact LoopEl.brk_dEl_cEl N
      · exact LoopEl.brk_dEl_dEl N
    | zero => exact LoopEl.brk_zero_right LoopEl.dEl
    | add g g' _ _ ih1 ih2 => rw [LoopEl.brk_add_right, ih1, ih2, zero_add]
    | smul c g _ ih => rw [LoopEl.brk_smul_right, ih, smul_zero]
  refine LoopEl.brk_zero_of_gen_zero (g := h') (fun i j => ?_)
    (LoopEl.brk_cEl_left h') hd hh
  rw [LoopEl.brk_eq_neg_brk_swap, neg_eq_zero]
  exact LoopEl.brk_x_hEl hh' i j

/-- The Cartan endomorphisms commute pointwise on any module (the Cartan
subalgebra is abelian, applied through the Leibniz identity). -/
theorem toEnd_cartan_commute {h h' : LoopEl N} (hh : h ∈ LoopEl.cartan N)
    (hh' : h' ∈ LoopEl.cartan N) (w : W) :
    LieModule.toEnd ℂ (LoopEl N) W h (LieModule.toEnd ℂ (LoopEl N) W h' w)
      = LieModule.toEnd ℂ (LoopEl N) W h' (LieModule.toEnd ℂ (LoopEl N) W h w) := by
  have hleib : LieModule.toEnd ℂ (LoopEl N) W h
      (LieModule.toEnd ℂ (LoopEl N) W h' w)
      = LieModule.toEnd ℂ (LoopEl N) W (⁅h, h'⁆) w
        + LieModule.toEnd ℂ (LoopEl N) W h'
            (LieModule.toEnd ℂ (LoopEl N) W h w) :=
    LieRingModule.leibniz_lie (x := h) (y := h') (m := w)
  rw [show (⁅h, h'⁆ : LoopEl N) = 0 from brk_cartan_cartan hh hh', map_zero,
    LinearMap.zero_apply, zero_add] at hleib
  exact hleib

end CartanCommute

end AffDich
