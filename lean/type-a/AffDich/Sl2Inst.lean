import AffDich.Sl2String

/-!
# The ambient-model `sl₂`-triple of a real root (paper §5.1, l. 975–983)

Concrete instantiation of the abstract `Sl2Rels` interface (M22) to the
ambient model: for a real root `γ = ρ_ij(m)` (i ≠ j) the standard
`sl₂`-triple is

* `e = sl2E i j m = x_ij(m) = E_ij t^m`  (raising),
* `f = sl2F i j m = x_ji(-m) = E_ji t^(-m)`  (lowering),
* `h = sl2H i j m = hEl i j + m • c = E_ii - E_jj + m c`  (the coroot
  `α^∨ + m c` of l. 982),

acting on a module `W` of the ambient model through `LieModule.toEnd`.
Delivered:

* `toEnd_brk_leibniz` — the Leibniz identity for the action, factored out for
  reuse (the `key` step of M17's `root_vector_eigen_shift`);
* `brk_sl2H_sl2E`, `brk_sl2H_sl2F`, `brk_sl2E_sl2F` — the element-level
  relations `[h, e] = 2e`, `[h, f] = -2f`, `[e, f] = h` of l. 975–983
  (via M12's `brk_hEl_el` and M3's `brkEl`);
* `sl2H_mem_cartan` — the coroot lies in `ĥ`;
* `sl2Rels_triple` — the operator-form `Sl2Rels` instance for the triple.

**Honest boundary**: still at the level of a single root triple acting on an
ambient-model module; the string theory of M22 applies verbatim to any
`h`-weight vector once the Cartan eigen-relations of `sl2H` are supplied
(M17's `cartanEigen` membership gives the weight relation pointwise).  The
reduction to `ĝ`-modules (paper's standing setting) remains open as before.
-/

namespace AffDich

section Sl2Inst

variable {N : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
  [LieRingModule (LoopEl N) W] [LieModule ℂ (LoopEl N) W]

/-- The Leibniz identity for the module action, factored out for reuse
(the `key` computation of M17's `root_vector_eigen_shift`). -/
theorem toEnd_brk_leibniz (x y : LoopEl N) (w : W) :
    LieModule.toEnd ℂ (LoopEl N) W x (LieModule.toEnd ℂ (LoopEl N) W y w)
      = LieModule.toEnd ℂ (LoopEl N) W (LoopEl.brk x y) w
        + LieModule.toEnd ℂ (LoopEl N) W y (LieModule.toEnd ℂ (LoopEl N) W x w) := by
  have h1 : LieModule.toEnd ℂ (LoopEl N) W x
      (LieModule.toEnd ℂ (LoopEl N) W y w) = ⁅x, ⁅y, w⁆⁆ := by
    rw [LieModule.toEnd_apply_apply, LieModule.toEnd_apply_apply]
  have h2 : LieModule.toEnd ℂ (LoopEl N) W (LoopEl.brk x y) w = ⁅⁅x, y⁆, w⁆ := rfl
  have h3 : LieModule.toEnd ℂ (LoopEl N) W y
      (LieModule.toEnd ℂ (LoopEl N) W x w) = ⁅y, ⁅x, w⁆⁆ := by
    rw [LieModule.toEnd_apply_apply, LieModule.toEnd_apply_apply]
  rw [h1, h2, h3]
  exact LieRingModule.leibniz_lie x y w

/-- The raising element of the `sl₂`-triple of `γ = ρ_ij(m)`. -/
noncomputable def sl2E (i j : Fin N) (m : ℤ) : LoopEl N := LoopEl.el i j m

/-- The lowering element of the `sl₂`-triple of `γ = ρ_ij(m)`. -/
noncomputable def sl2F (i j : Fin N) (m : ℤ) : LoopEl N := LoopEl.el j i (-m)

/-- The coroot element `h_γ = α^∨ + m c = (E_ii - E_jj) + m c`. -/
noncomputable def sl2H (i j : Fin N) (m : ℤ) : LoopEl N :=
  LoopEl.hEl i j + (m : ℂ) • LoopEl.cEl

/-- `[h, e] = 2e` at the element level (needs `i ≠ j`). -/
theorem brk_sl2H_sl2E (i j : Fin N) (m : ℤ) (hij : i ≠ j) :
    LoopEl.brk (sl2H i j m) (sl2E i j m) = (2 : ℂ) • sl2E i j m := by
  rw [sl2H, LoopEl.brk_add_left, LoopEl.brk_smul_left, LoopEl.brk_cEl_left,
    smul_zero, add_zero, sl2E, LoopEl.brk_hEl_el i j i j m]
  have h1 : (if i = i then (1 : ℂ) else 0) = 1 := ite_eq_left rfl
  have h2 : (if j = j then (1 : ℂ) else 0) = 1 := ite_eq_left rfl
  have h3 : (if i = j then (1 : ℂ) else 0) = 0 := ite_eq_right hij
  have h4 : (if j = i then (1 : ℂ) else 0) = 0 := ite_eq_right (fun hh => hij hh.symm)
  rw [h1, h3, h4, h2]
  norm_num

/-- `[h, f] = -2f` at the element level (needs `i ≠ j`). -/
theorem brk_sl2H_sl2F (i j : Fin N) (m : ℤ) (hij : i ≠ j) :
    LoopEl.brk (sl2H i j m) (sl2F i j m) = (-(2 : ℂ)) • sl2F i j m := by
  rw [sl2H, LoopEl.brk_add_left, LoopEl.brk_smul_left, LoopEl.brk_cEl_left,
    smul_zero, add_zero, sl2F, LoopEl.brk_hEl_el i j j i (-m)]
  have h1 : (if j = j then (1 : ℂ) else 0) = 1 := ite_eq_left rfl
  have h2 : (if i = i then (1 : ℂ) else 0) = 1 := ite_eq_left rfl
  have h3 : (if j = i then (1 : ℂ) else 0) = 0 := ite_eq_right (fun hh => hij hh.symm)
  have h4 : (if i = j then (1 : ℂ) else 0) = 0 := ite_eq_right hij
  rw [h3, h1, h2, h4]
  norm_num

/-- `[e, f] = h` at the element level: `[x_ij(m), x_ji(-m)] = E_ii - E_jj + m c`
(the `eq:matrix-unit-bracket` instance; the central coefficient is
`m δ_{0,0} δ_jj δ_ii c = m c`). -/
theorem brk_sl2E_sl2F (i j : Fin N) (m : ℤ) :
    LoopEl.brk (sl2E i j m) (sl2F i j m) = sl2H i j m := by
  rw [sl2E, sl2F, sl2H, LoopEl.brkEl i j j i m (-m)]
  have hz : m + (-m) = 0 := by ring
  refine LoopEl.ext ?_ ?_ ?_
  · show Finsupp.single (m + -m)
        ((if j = j then eMat i i else 0) - (if i = i then eMat j j else 0))
      = (LoopEl.hEl i j + (m : ℂ) • LoopEl.cEl).mat
    rw [hz, ite_eq_left rfl, ite_eq_left rfl, LoopEl.add_mat, LoopEl.smul_mat,
      LoopEl.hEl, LoopEl.cEl_mat, smul_zero, add_zero]
  · show ((if m + -m = 0 ∧ j = j ∧ i = i then (m : ℂ) else 0) : ℂ)
      = (LoopEl.hEl i j + (m : ℂ) • LoopEl.cEl).cval
    rw [hz, ite_eq_left ⟨rfl, rfl, rfl⟩]
    norm_num [LoopEl.add_cval, LoopEl.smul_cval, LoopEl.hEl, LoopEl.cEl_cval]
  · show (0 : ℂ) = (LoopEl.hEl i j + (m : ℂ) • LoopEl.cEl).dval
    norm_num [LoopEl.add_dval, LoopEl.smul_dval, LoopEl.hEl, LoopEl.cEl_dval]

/-- The coroot element lies in the Cartan subalgebra `ĥ`. -/
theorem sl2H_mem_cartan (i j : Fin N) (m : ℤ) : sl2H i j m ∈ LoopEl.cartan N := by
  rw [sl2H]
  exact Submodule.add_mem _ (LoopEl.hEl_mem_cartan i j)
    (Submodule.smul_mem _ _ (LoopEl.cEl_mem_cartan))

/-- The operator-form `Sl2Rels` of the standard `sl₂`-triple of the real root
`γ = ρ_ij(m)` acting on `W` (paper l. 975–983, through the module action). -/
theorem sl2Rels_triple (i j : Fin N) (m : ℤ) (hij : i ≠ j) :
    Sl2Rels (LieModule.toEnd ℂ (LoopEl N) W (sl2E i j m))
      (LieModule.toEnd ℂ (LoopEl N) W (sl2F i j m))
      (LieModule.toEnd ℂ (LoopEl N) W (sl2H i j m)) where
  hhe := fun w => by
    rw [toEnd_brk_leibniz, brk_sl2H_sl2E i j m hij, map_smul, LinearMap.smul_apply]
    module
  hhf := fun w => by
    rw [toEnd_brk_leibniz, brk_sl2H_sl2F i j m hij, map_smul, LinearMap.smul_apply]
    module
  hef := fun w => by
    rw [toEnd_brk_leibniz, brk_sl2E_sl2F i j m]
    module

end Sl2Inst

end AffDich
