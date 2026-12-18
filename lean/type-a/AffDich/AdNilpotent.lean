import AffDich.LoopBilinear

/-!
# Adjoint nilpotence of real root vectors (paper Lemma 3.1, main.tex l. 360–385)

The paper's Lemma 3.1 says: for `γ ∈ Δ^re` and `0 ≠ x_γ ∈ ĝ_γ`, one has
`(ad x_γ)³ = 0` on all of `ĝ`; in particular `ad x_γ` is locally nilpotent.  Its
proof writes `x_γ = e_α t^m` and uses only `e_α² = 0` (because `e_α` is a scalar
multiple of an off-diagonal matrix unit), the vanishing `D(c) = 0` of the central
element, the trace identity `tr(e_α [e_α, z]) = 0`, and `D(d) = -m x_γ`, `D²(d) = 0`.

This module formalizes exactly that argument in the ambient loop model, in the
generality the argument uses — for `x = A t^m` with `A * A = 0` — with the basis case
`x_ij(m) = E_ij t^m` (`i ≠ j`) as a corollary:

* matrix layer: `adM_sq` (`E² = 0 ⟹ (ad E)² B = -2 EBE`), `adM_cube`
  (`E² = 0 ⟹ (ad E)³ = 0`), `trace_adM_sq` (`tr (E · (ad E)² B) = 0`, the paper's
  trace identity), `adM_smul_self`, `trace_mul_smul_self`;
* loop layer: `elOf m A` (the single-term element `A t^m`), `decompose` (every loop
  element is its matrix part plus its `c`- and `d`-components), `brk_ofC` (the
  `c`-component is annihilated, i.e. `D(c) = 0`), `Z`, `Z_elOf`, `brk_ofD`
  (`[x, d] = -Z x`), `brk_zero`, `brk_elOf_single` (the bracket of two single-term
  elements);
* adjoint layer: `adEl` (the adjoint action as a plain function — no `LieAlgebra`
  structure on `LoopEl N` is available yet), `adEl_add`, `mk_split`, `mk_add_zero`;
* cube layer: `adEl_single_three`, `adEl_ofMat_three`, `adEl_ofC_three`,
  `adEl_ofD_three` (the paper's `D(d) = -m x_γ`, `D²(d) = 0`), the main theorem
  `adEl_cube_zero : (ad (A t^m))³ = 0` for `A * A = 0`, and the basis corollary
  `adEl_el_three`.

NOT formalized, and therefore the honest boundary of the statement above: a root-space
decomposition showing that *every* nonzero vector of a real root space is of the form
`A t^m` with `A² = 0` (one-dimensionality of the real root spaces), and the traceless
`sl_N` subalgebra `ĝ` itself.  The quantifier here is over `A t^m` with `A² = 0`
(which covers the paper's `e_α t^m`), not over arbitrary root-space vectors; see
`known_gaps` in `registry/lean/targets.json`.

STATUS NOTE (added after later milestones; this file itself is unchanged apart
from this note): the traceless subalgebra `ĝ` is delivered as a
`LieSubalgebra ℂ (LoopEl N)` in `AffDich/GhatSubalgebra.lean` (M10), and the
operator-power form `(LieAlgebra.ad x)³ = 0` of Lemma 3.1 in
`AffDich/LoopLieAlgebra.lean` (M8).  Still open: the root-space decomposition
(one-dimensionality), and the reduction of module-theoretic statements from the
ambient model to `ĝ`.
-/

namespace AffDich

namespace LoopEl

variable {N : ℕ}

/-- The single-term loop element `A t^m`, i.e. the real-root vector candidate
`e_α t^m` of the paper. -/
noncomputable def elOf (m : ℤ) (A : Matrix (Fin N) (Fin N) ℂ) : LoopEl N :=
  ⟨Finsupp.single m A, 0, 0⟩

@[simp] theorem elOf_mat (m : ℤ) (A : Matrix (Fin N) (Fin N) ℂ) :
    (elOf m A).mat = Finsupp.single m A := rfl
@[simp] theorem elOf_cval (m : ℤ) (A : Matrix (Fin N) (Fin N) ℂ) : (elOf m A).cval = 0 := rfl
@[simp] theorem elOf_dval (m : ℤ) (A : Matrix (Fin N) (Fin N) ℂ) : (elOf m A).dval = 0 := rfl

/-- The basis loop element is the single-term element with `A = E_ij`. -/
theorem el_eq_elOf (i j : Fin N) (m : ℤ) : el i j m = elOf m (eMat i j) := rfl

/-! ### Matrix computations -/

theorem eMat_mul_eMat_self (i j : Fin N) (hij : i ≠ j) :
    eMat i j * eMat i j = (0 : Matrix (Fin N) (Fin N) ℂ) := by
  rw [eMat_mul_eMat]
  exact ite_eq_right (fun h : j = i => hij h.symm)

/-- `E² = 0` forces `(ad E)² B = -2 EBE`. -/
theorem adM_sq (E B : Matrix (Fin N) (Fin N) ℂ) (h : E * E = 0) :
    E * (E * B - B * E) - (E * B - B * E) * E = (-2 : ℂ) • (E * B * E) := by
  rw [mul_sub, sub_mul]
  rw [← mul_assoc E E B, h, zero_mul, zero_sub]
  rw [mul_assoc B E E, h, mul_zero, sub_zero]
  rw [← mul_assoc, neg_smul, two_smul]
  abel

/-- `E² = 0` forces `(ad E)³ = 0`. -/
theorem adM_cube (E B : Matrix (Fin N) (Fin N) ℂ) (h : E * E = 0) :
    E * (E * (E * B - B * E) - (E * B - B * E) * E)
      - (E * (E * B - B * E) - (E * B - B * E) * E) * E = 0 := by
  rw [adM_sq E B h, Matrix.mul_smul, Matrix.smul_mul]
  have hEX : E * (E * B * E) = 0 := by
    rw [← mul_assoc, ← mul_assoc, h, zero_mul, zero_mul]
  have hXE : E * B * E * E = 0 := by rw [mul_assoc, h, mul_zero]
  rw [hEX, hXE, smul_zero, sub_zero]

/-- The trace factor of the second central term vanishes: `tr (E · (ad E)² B) = 0`
when `E² = 0` (the paper's `tr (e_α [e_α, z]) = 0`). -/
theorem trace_adM_sq (E B : Matrix (Fin N) (Fin N) ℂ) (h : E * E = 0) :
    (E * (E * (E * B - B * E) - (E * B - B * E) * E)).trace = 0 := by
  rw [adM_sq E B h, Matrix.mul_smul, Matrix.trace_smul]
  have hEX : E * (E * B * E) = 0 := by
    rw [← mul_assoc, ← mul_assoc, h, zero_mul, zero_mul]
  rw [hEX, Matrix.trace_zero, smul_zero]

/-- For `B = c • A` with `A² = 0`, the bracket part vanishes: `A B - B A = 0`. -/
theorem adM_smul_self (A : Matrix (Fin N) (Fin N) ℂ) (h : A * A = 0) (c : ℂ) :
    A * (c • A) - (c • A) * A = 0 := by
  rw [Matrix.mul_smul, Matrix.smul_mul, h, smul_zero, sub_zero]

/-- For `B = c • A` with `A² = 0`, the trace part vanishes: `tr (A B) = 0`. -/
theorem trace_mul_smul_self (A : Matrix (Fin N) (Fin N) ℂ) (h : A * A = 0) (c : ℂ) :
    (A * (c • A)).trace = 0 := by
  rw [Matrix.mul_smul, Matrix.trace_smul, h, Matrix.trace_zero, smul_zero]

/-! ### Splitting a loop element into its three components -/

/-- Every loop element is the sum of its matrix part and its `c`- and
`d`-components. -/
theorem decompose (y : LoopEl N) :
    y = ⟨y.mat, 0, 0⟩ + ⟨0, y.cval, 0⟩ + ⟨0, 0, y.dval⟩ := by
  refine LoopEl.ext ?_ ?_ ?_ <;> simp [add_mat, add_cval, add_dval]

/-- `brk` only sees the matrix part and the `d`-component of its second
argument, so the `c`-component is annihilated. -/
theorem brk_ofC (x : LoopEl N) (c : ℂ) : brk x ⟨0, c, 0⟩ = 0 := by
  refine LoopEl.ext ?_ ?_ ?_
  · show brkMat x ⟨0, c, 0⟩ = (0 : LoopEl N).mat
    simp [brkMat]
  · show brkC x ⟨0, c, 0⟩ = (0 : LoopEl N).cval
    simp [brkC]
  · rfl

/-- The element `Z x = ∑_r r (x_r t^r)` collecting the `d`-action. -/
noncomputable def Z (x : LoopEl N) : ℤ →₀ Matrix (Fin N) (Fin N) ℂ :=
  x.mat.sum (fun r A => Finsupp.single r ((r : ℂ) • A))

@[simp] theorem Z_elOf (m : ℤ) (A : Matrix (Fin N) (Fin N) ℂ) :
    Z (elOf m A) = Finsupp.single m ((m : ℂ) • A) := by
  simp [Z, elOf]

/-- The bracket with the `d`-component: `[x, d] = -Z x`. -/
theorem brk_ofD (x : LoopEl N) (d : ℂ) :
    brk x ⟨0, 0, d⟩ = ⟨-(d • Z x), 0, 0⟩ := by
  refine LoopEl.ext ?_ ?_ ?_
  · show brkMat x ⟨0, 0, d⟩ = -(d • Z x)
    simp [brkMat, Z]
  · show brkC x ⟨0, 0, d⟩ = (0 : LoopEl N).cval
    simp [brkC]
  · rfl

theorem brk_zero (x : LoopEl N) : brk x 0 = 0 := by
  refine LoopEl.ext ?_ ?_ ?_
  · show brkMat x 0 = (0 : LoopEl N).mat
    simp [brkMat]
  · show brkC x 0 = (0 : LoopEl N).cval
    simp [brkC]
  · rfl

/-- The bracket of two single-term elements `A t^m` and `B t^r`. -/
theorem brk_elOf_single (m r : ℤ) (A B : Matrix (Fin N) (Fin N) ℂ) :
    brk (elOf m A) ⟨Finsupp.single r B, 0, 0⟩ =
      ⟨Finsupp.single (m + r) (A * B - B * A),
        (m : ℂ) * (if r = -m then (A * B).trace else 0), 0⟩ := by
  refine LoopEl.ext ?_ ?_ ?_
  · show brkMat (elOf m A) ⟨Finsupp.single r B, 0, 0⟩
      = Finsupp.single (m + r) (A * B - B * A)
    simp [brkMat, elOf]
  · show brkC (elOf m A) ⟨Finsupp.single r B, 0, 0⟩
      = (m : ℂ) * (if r = -m then (A * B).trace else 0)
    rw [brkC, elOf, Finsupp.sum_single_index (by simp), Finsupp.single_apply]
    by_cases h : r = -m
    · rw [h]
      simp
    · simp [h]
  · rfl

/-! ### The adjoint action and paper Lemma 3.1 -/

/-- The adjoint action `y ↦ [x, y]` of a loop element, as a plain function (the
`LieAlgebra` structure on `LoopEl N` is not formalized yet). -/
noncomputable def adEl (x : LoopEl N) : LoopEl N → LoopEl N := fun y => brk x y

theorem adEl_add (x y z : LoopEl N) : adEl x (y + z) = adEl x y + adEl x z := by
  simp only [adEl, brk_add_right]

theorem mk_split (M : ℤ →₀ Matrix (Fin N) (Fin N) ℂ) (c : ℂ) :
    (⟨M, c, 0⟩ : LoopEl N) = ⟨M, 0, 0⟩ + ⟨0, c, 0⟩ := by
  refine LoopEl.ext ?_ ?_ ?_ <;> simp [add_mat, add_cval, add_dval]

theorem mk_add_zero (f g : ℤ →₀ Matrix (Fin N) (Fin N) ℂ) :
    (⟨f + g, 0, 0⟩ : LoopEl N) = ⟨f, 0, 0⟩ + ⟨g, 0, 0⟩ := by
  refine LoopEl.ext ?_ ?_ ?_ <;> simp [add_mat, add_cval, add_dval]

/-- Lemma 3.1 on a single-term element: `(ad (A t^m))³ (B t^r) = 0` when
`A² = 0`. -/
theorem adEl_single_three (m r : ℤ) (A : Matrix (Fin N) (Fin N) ℂ) (hA : A * A = 0)
    (B : Matrix (Fin N) (Fin N) ℂ) :
    adEl (elOf m A)
      (adEl (elOf m A)
        (adEl (elOf m A) ⟨Finsupp.single r B, 0, 0⟩)) = 0 := by
  simp only [adEl, brk_elOf_single]
  rw [mk_split]
  simp only [brk_add_right, brk_ofC, add_zero]
  rw [brk_elOf_single]
  rw [mk_split]
  simp only [brk_add_right, brk_ofC, add_zero]
  rw [brk_elOf_single]
  rw [adM_cube A B hA, trace_adM_sq A B hA, Finsupp.single_zero]
  refine LoopEl.ext ?_ ?_ ?_
  · rfl
  · show (m : ℂ) * (if m + (m + r) = -m then (0 : ℂ) else 0) = (0 : LoopEl N).cval
    rw [zero_cval]
    split_ifs <;> simp
  · rfl

/-- Lemma 3.1 on a pure loop element `M` (no `c`- or `d`-component). -/
theorem adEl_ofMat_three (m : ℤ) (A : Matrix (Fin N) (Fin N) ℂ) (hA : A * A = 0)
    (M : ℤ →₀ Matrix (Fin N) (Fin N) ℂ) :
    adEl (elOf m A)
      (adEl (elOf m A)
        (adEl (elOf m A) ⟨M, 0, 0⟩)) = 0 := by
  induction M using Finsupp.induction_linear with
  | zero =>
    rw [show (⟨(0 : ℤ →₀ Matrix (Fin N) (Fin N) ℂ), 0, 0⟩ : LoopEl N) = 0 from rfl]
    simp only [adEl, brk_zero]
  | add f g hf hg =>
    rw [mk_add_zero]
    simp only [adEl_add]
    rw [hf, hg, add_zero]
  | single a b => exact adEl_single_three m a A hA b

/-- Lemma 3.1 on the `c`-component: it is annihilated by `brk`. -/
theorem adEl_ofC_three (m : ℤ) (A : Matrix (Fin N) (Fin N) ℂ) (c : ℂ) :
    adEl (elOf m A)
      (adEl (elOf m A)
        (adEl (elOf m A) ⟨0, c, 0⟩)) = 0 := by
  simp only [adEl, brk_ofC, brk_zero]

/-- Lemma 3.1 on the `d`-component: `[x, d] = -Z x = -m (A t^m)` is again a
single-term element, and one further bracket already vanishes because `A² = 0`. -/
theorem adEl_ofD_three (m : ℤ) (A : Matrix (Fin N) (Fin N) ℂ) (hA : A * A = 0)
    (d : ℂ) :
    adEl (elOf m A)
      (adEl (elOf m A)
        (adEl (elOf m A) ⟨0, 0, d⟩)) = 0 := by
  have hZ : -(d • Z (elOf m A))
      = Finsupp.single m ((-(d * (m : ℂ))) • A) := by
    rw [Z_elOf, Finsupp.smul_single, ← Finsupp.single_neg]
    congr 1
    rw [smul_smul, ← neg_smul]
  simp only [adEl, brk_ofD, hZ]
  rw [brk_elOf_single]
  rw [adM_smul_self A hA (-(d * (m : ℂ))), trace_mul_smul_self A hA (-(d * (m : ℂ))),
    Finsupp.single_zero]
  exact brk_ofC _ (m * (if m + m = -m then (0 : ℂ) else 0))

/-- **Paper Lemma 3.1** (`lem:adjoint-nilpotence`, main.tex l. 360–367) in the
ambient loop model, in the generality in which the paper proves it: for a real
root vector `x = A t^m` with `A * A = 0` (the paper's `e_α`, a scalar multiple of
an off-diagonal matrix unit), the cube of the adjoint action vanishes,
`(ad x)³ = 0`, on the whole ambient model. -/
theorem adEl_cube_zero (m : ℤ) (A : Matrix (Fin N) (Fin N) ℂ) (hA : A * A = 0)
    (y : LoopEl N) :
    adEl (elOf m A)
      (adEl (elOf m A)
        (adEl (elOf m A) y)) = 0 := by
  rw [decompose y]
  simp only [adEl_add]
  rw [adEl_ofMat_three m A hA y.mat, adEl_ofC_three m A y.cval,
    adEl_ofD_three m A hA y.dval]
  simp

/-- Paper Lemma 3.1 for the basis real-root vector `x_ij(m) = E_ij t^m`,
`i ≠ j` (the case named in the paper's notation `x_γ = e_α t^m`). -/
theorem adEl_el_three (i j : Fin N) (m : ℤ) (hij : i ≠ j) (y : LoopEl N) :
    adEl (el i j m) (adEl (el i j m) (adEl (el i j m) y)) = 0 :=
  adEl_cube_zero m (eMat i j) (eMat_mul_eMat_self i j hij) y

end LoopEl

end AffDich
