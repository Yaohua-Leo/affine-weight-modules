import AffDich.LoopLieAlgebra

/-!
# The traceless subalgebra ĝ (paper §2, main.tex l. 208–216)

The paper's Lie algebra is `ĝ = ŝl_N = (sl_N ⊗ ℂ[t,t⁻¹]) ⊕ ℂc ⊕ ℂd`.

This module defines `ghat (N := N)` as the submodule of `LoopEl N` whose matrix
part is traceless at every degree (`∀ r, tr(A_r) = 0`), with unrestricted
`c`- and `d`-parts, and proves it is a `LieSubalgebra` of `LoopEl N`.

**Honest boundary**: the equivalence with the spanning description
(`sl_N ⊗ ℂ[t,t⁻¹] ⊕ ℂc ⊕ ℂd`) is NOT formalized here.
-/

namespace AffDich

namespace LoopEl

variable {N : ℕ}

/-! ### The traceless condition -/

/-- **The traceless subalgebra `ĝ`**. -/
def ghat : Submodule ℂ (LoopEl N) where
  carrier := {x | ∀ r, (x.mat r).trace = 0}
  add_mem' := by
    intro a b ha hb r
    simp only [Set.mem_ofPred_eq] at ha hb
    rw [add_mat, Finsupp.add_apply, Matrix.trace_add]
    simp [ha r, hb r]
  zero_mem' := by intro r; simp
  smul_mem' := by
    intro c a ha r
    simp only [Set.mem_ofPred_eq] at ha
    rw [smul_mat, Finsupp.smul_apply, Matrix.trace_smul]
    simp [ha r]

/-- Membership in `ĝ`. -/
theorem mem_ghat_iff (x : LoopEl N) :
    x ∈ ghat (N := N) ↔ ∀ r, (x.mat r).trace = 0 := Iff.rfl

/-- The central element `c` lies in `ĝ`. -/
theorem cEl_mem_ghat : cEl (N := N) ∈ ghat (N := N) := by
  intro r; simp

/-- The derivation element `d` lies in `ĝ`. -/
theorem dEl_mem_ghat : dEl (N := N) ∈ ghat (N := N) := by
  intro r; simp

/-- A single-term element `A t^m` lies in `ĝ` iff `A` is traceless. -/
theorem elOf_mem_ghat (m : ℤ) (A : Matrix (Fin N) (Fin N) ℂ) :
    elOf m A ∈ ghat (N := N) ↔ A.trace = 0 := by
  constructor
  · intro h; have := h m; simpa using this
  · intro h r
    by_cases hrm : r = m
    · rw [hrm]; simpa using h
    · simp [hrm]

/-! ### Pointwise tracelessness -/

/-- Trace of a commutator. -/
theorem trace_comm (A B : Matrix (Fin N) (Fin N) ℂ) :
    (A * B - B * A).trace = 0 := by
  rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]

/-- Trace of a single commutator placed at a degree. -/
theorem single_comm_trace (r s j : ℤ) (A B : Matrix (Fin N) (Fin N) ℂ) :
    ((Finsupp.single (r + s) (A * B - B * A)) j).trace = 0 := by
  rw [Finsupp.single_apply]
  by_cases h : r + s = j
  · rw [ite_eq_left h, trace_comm]
  · rw [ite_eq_right h]; simp

/-- The commutator double-sum part of brkMat is traceless-valued. -/
theorem comm_sum_trace (x y : LoopEl N) (k : ℤ) :
    ((x.mat.sum (fun r A =>
      y.mat.sum (fun s B => Finsupp.single (r + s) (A * B - B * A)))) k).trace = 0 := by
  rw [Finsupp.sum_apply, trace_finsupp_sum]
  refine Finset.sum_eq_zero (fun r _ => ?_)
  show ((y.mat.sum (fun s B =>
      Finsupp.single (r + s) (x.mat r * B - B * x.mat r))) k).trace = 0
  rw [Finsupp.sum_apply, trace_finsupp_sum]
  refine Finset.sum_eq_zero (fun s _ => ?_)
  exact single_comm_trace r s k _ _

/-- The d-action part of brkMat is traceless-valued (given traceless input). -/
theorem dpart_trace {x : LoopEl N} (hx : ∀ r, (x.mat r).trace = 0) (k : ℤ) (d : ℂ) :
    ((d • (x.mat.sum (fun s B => Finsupp.single s ((s : ℂ) • B)))) k).trace = 0 := by
  rw [Finsupp.smul_apply, Matrix.trace_smul]
  have : ((x.mat.sum (fun s B => Finsupp.single s ((s : ℂ) • B))) k).trace = 0 := by
    rw [Finsupp.sum_apply, trace_finsupp_sum]
    refine Finset.sum_eq_zero (fun s _ => ?_)
    show ((Finsupp.single s ((s : ℂ) • x.mat s)) k).trace = 0
    rw [Finsupp.single_apply]
    by_cases h : s = k
    · rw [ite_eq_left h, Matrix.trace_smul, hx s]; simp
    · rw [ite_eq_right h]; simp
  rw [this]; simp

/-- **The matrix part of the bracket of two ĝ-elements is traceless at every
degree** — the closure of `ĝ` under `brk`. -/
theorem brkMat_trace_zero {x y : LoopEl N}
    (hx : ∀ r, (x.mat r).trace = 0) (hy : ∀ r, (y.mat r).trace = 0)
    (k : ℤ) :
    (brkMat x y k).trace = 0 := by
  unfold brkMat
  -- Extract pointwise values from Finsupp arithmetic
  rw [Finsupp.sub_apply, Finsupp.add_apply]
  -- Now we have matrix-level arithmetic; take the trace
  rw [Matrix.trace_sub, Matrix.trace_add]
  -- Three parts: commutator sum (always 0), d-part from y (0 by hy), d-part from x (0 by hx)
  rw [comm_sum_trace x y k, dpart_trace hy k x.dval, dpart_trace hx k y.dval]
  ring

/-- `ĝ` is closed under the bracket. -/
theorem brk_mem_ghat {x y : LoopEl N} (hx : x ∈ ghat (N := N)) (hy : y ∈ ghat (N := N)) :
    brk x y ∈ ghat (N := N) := by
  rw [mem_ghat_iff] at hx hy ⊢
  intro k
  have := brkMat_trace_zero hx hy k
  simp only [brk_mat]
  exact this

/-- **`ĝ` as a Lie subalgebra of the ambient model** (paper §2): the
`LieSubalgebra ℂ (LoopEl N)` whose carrier is the traceless submodule, using
the M8 bracket `⁅x, y⁆ = brk x y`.  This is the formal `ĝ ≤ gl_N ⊗ ℂ[t,t⁻¹]
⊕ ℂc ⊕ ℂd`; the paper's `ĝ` is this subalgebra together with the identification
of its matrix part with `sl_N ⊗ ℂ[t,t⁻¹]`. -/
def ghatLieSubalgebra : LieSubalgebra ℂ (LoopEl N) where
  carrier := ghat (N := N)
  add_mem' := fun ha hb => (ghat (N := N)).add_mem ha hb
  zero_mem' := (ghat (N := N)).zero_mem
  smul_mem' := fun c _ ha => (ghat (N := N)).smul_mem c ha
  lie_mem' := fun hx hy => brk_mem_ghat hx hy

/-- The carrier of `ghatLieSubalgebra` is `ghat`. -/
@[simp] theorem ghatLieSubalgebra_carrier :
    (ghatLieSubalgebra (N := N) : Set (LoopEl N)) = ghat (N := N) := rfl

/-- Membership in the Lie subalgebra is membership in the traceless submodule. -/
@[simp] theorem mem_ghatLieSubalgebra {x : LoopEl N} :
    x ∈ ghatLieSubalgebra (N := N) ↔ x ∈ ghat (N := N) := Iff.rfl

end LoopEl

end AffDich
