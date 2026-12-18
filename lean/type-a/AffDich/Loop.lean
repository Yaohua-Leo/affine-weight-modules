import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The affine loop algebra bracket (paper §2, `eq:loop-bracket`, `eq:matrix-unit-bracket`)

The paper's Lie algebra is
`ĝ = sl_N ⊗ ℂ[t,t⁻¹] ⊕ ℂc ⊕ ℂd` with bracket (`eq:loop-bracket`)

* `[At^r, Bt^s] = [A,B] t^{r+s} + r δ_{r+s,0} tr(AB) c`,
* `[d, At^r] = r At^r`, and `c` is central,

whose matrix-unit form (`eq:matrix-unit-bracket`) reads
`[E_ij t^r, E_kl t^s] = δ_{jk} E_il t^{r+s} - δ_{li} E_kj t^{r+s}
+ r δ_{r+s,0} δ_{jk} δ_{il} c`.

This module builds the *ambient* model `LoopEl N` (finitely supported
matrix-valued Laurent series with `c`- and `d`-components — the `gl_N`-loop
model containing `ĝ`), defines the bracket `brk` of `eq:loop-bracket`
degree-wise, and proves:

* `eMat_apply`, `eMat_mul_apply`, `eMat_mul_eMat`, `trace_eMat`,
  `trace_eMat_mul_eMat`: the matrix-unit calculus;
* `brkEl`: the master computation `eq:matrix-unit-bracket`;
* `brk_el_cEl`: the central element `c` is killed by loop elements,
  `brk_dEl_el`: `[d, E_ij t^r] = r E_ij t^r`;
* **Lemma 3.4** (`lem:actual-affine-a2-bracket`): the `A₂` bracket identities
  of the proof of Lemma 3.4, with no central summand for pairwise distinct
  indices.

The traceless `sl_N`-subalgebra, bilinearity and the `LieAlgebra` instance
(Jacobi) are deferred to a later milestone; Lemma 3.4 does not need them.
-/

namespace AffDich

/-! ### Matrix units and their calculus -/

section MatrixUnits

variable {N : ℕ}

/-- The matrix unit `E_ij` (the paper's `E_{ij}`): the matrix with a single `1`
in row `i`, column `j`, and zeroes elsewhere. -/
def eMat (i j : Fin N) : Matrix (Fin N) (Fin N) ℂ := Matrix.single i j 1

/-- Entries of a matrix unit, in the `(row, column)` orientation used below:
`(E_ij)_{ab} = δ_{ai} δ_{bj}`. -/
theorem eMat_apply (i j a b : Fin N) :
    eMat i j a b = if a = i ∧ b = j then (1 : ℂ) else 0 := by
  rw [eMat, Matrix.single_apply]
  by_cases h : i = a ∧ j = b
  · rw [ite_eq_left h, ite_eq_left ⟨h.1.symm, h.2.symm⟩]
  · rw [ite_eq_right h,
      ite_eq_right (fun hc : a = i ∧ b = j => h ⟨hc.1.symm, hc.2.symm⟩)]

/-- Left multiplication by a matrix unit selects a row:
`(E_ij M)_{ab} = δ_{ai} M_{jb}`. -/
theorem eMat_mul_apply (i j : Fin N) (M : Matrix (Fin N) (Fin N) ℂ) (a b : Fin N) :
    (eMat i j * M) a b = if a = i then M j b else 0 := by
  by_cases hai : a = i
  · rw [hai, ite_eq_left rfl]
    simp [eMat]
  · rw [ite_eq_right hai]
    simp [eMat, hai]

/-- Matrix-unit multiplication: `E_ij E_kl = δ_{jk} E_il`. -/
theorem eMat_mul_eMat (i j k l : Fin N) :
    eMat i j * eMat k l = if j = k then eMat i l else 0 := by
  by_cases hjk : j = k
  · rw [hjk, ite_eq_left rfl]
    simp [eMat]
  · rw [ite_eq_right hjk]
    simp [eMat, hjk]

/-- The trace of a matrix unit: `tr E_ij = δ_{ij}`. -/
theorem trace_eMat (i j : Fin N) :
    (eMat i j).trace = if i = j then (1 : ℂ) else 0 := by
  by_cases hij : i = j
  · rw [hij, ite_eq_left rfl]
    simp [eMat]
  · rw [ite_eq_right hij]
    simp [eMat, hij]

/-- `tr (E_ij E_kl) = δ_{jk} δ_{il}` — the only products carrying a trace. -/
theorem trace_eMat_mul_eMat (i j k l : Fin N) :
    (eMat i j * eMat k l).trace = if j = k ∧ i = l then (1 : ℂ) else 0 := by
  rw [eMat, Matrix.trace_single_mul, one_smul]
  exact eMat_apply k l j i

end MatrixUnits

/-! ### The loop model and its bracket -/

/-- Elements of the ambient `gl_N`-loop model
`gl_N ⊗ ℂ[t,t⁻¹] ⊕ ℂc ⊕ ℂd` (paper §2): a finitely supported matrix-valued
Laurent polynomial, a coefficient of the central element `c`, and a
coefficient of the derivation `d`.

The paper's `ĝ` is the subspace spanned by the traceless matrix-unit loops,
the central `c` and `d`, which is closed under `brk`; working in the ambient
model is a strengthening. -/
structure LoopEl (N : ℕ) where
  /-- Finitely supported matrix-valued Laurent polynomial part. -/
  mat : ℤ →₀ Matrix (Fin N) (Fin N) ℂ
  /-- Coefficient of the central element `c`. -/
  cval : ℂ
  /-- Coefficient of the derivation `d`. -/
  dval : ℂ

namespace LoopEl

variable {N : ℕ}

instance : Zero (LoopEl N) := ⟨⟨0, 0, 0⟩⟩

@[simp] theorem zero_mat : (0 : LoopEl N).mat = 0 := rfl
@[simp] theorem zero_cval : (0 : LoopEl N).cval = 0 := rfl
@[simp] theorem zero_dval : (0 : LoopEl N).dval = 0 := rfl

/-- Extensionality for the ambient loop model. -/
theorem ext {x y : LoopEl N} (hmat : x.mat = y.mat) (hcval : x.cval = y.cval)
    (hdval : x.dval = y.dval) : x = y := by
  obtain ⟨xm, xc, xd⟩ := x
  obtain ⟨ym, yc, yd⟩ := y
  have h1 : xm = ym := hmat
  have h2 : xc = yc := hcval
  have h3 : xd = yd := hdval
  rw [h1, h2, h3]

/-- The loop element `x_{ij}(m) = E_ij t^m` spanning the real root space of
`ρ_ij(m) = ε_i - ε_j + mδ` (paper §2). -/
noncomputable def el (i j : Fin N) (r : ℤ) : LoopEl N where
  mat := Finsupp.single r (eMat i j)
  cval := 0
  dval := 0

/-- The central element `c`. -/
def cEl : LoopEl N where
  mat := 0
  cval := 1
  dval := 0

/-- The derivation element `d`. -/
def dEl : LoopEl N where
  mat := 0
  cval := 0
  dval := 1

@[simp] theorem el_mat (i j : Fin N) (r : ℤ) :
    (el i j r).mat = Finsupp.single r (eMat i j) := rfl
@[simp] theorem el_cval (i j : Fin N) (r : ℤ) : (el i j r).cval = 0 := rfl
@[simp] theorem el_dval (i j : Fin N) (r : ℤ) : (el i j r).dval = 0 := rfl
@[simp] theorem cEl_mat : (cEl (N := N)).mat = 0 := rfl
@[simp] theorem cEl_cval : (cEl (N := N)).cval = 1 := rfl
@[simp] theorem cEl_dval : (cEl (N := N)).dval = 0 := rfl
@[simp] theorem dEl_mat : (dEl (N := N)).mat = 0 := rfl
@[simp] theorem dEl_cval : (dEl (N := N)).cval = 0 := rfl
@[simp] theorem dEl_dval : (dEl (N := N)).dval = 1 := rfl

/-- The loop part of the bracket `eq:loop-bracket`, degree-wise: at degree `m`
it collects `[A,B]` over all decompositions `m = r + s`, together with the
`d`-action terms `[d, B t^s] = s B t^s` and `[d, A t^r] = r A t^r`. -/
noncomputable def brkMat (x y : LoopEl N) : ℤ →₀ Matrix (Fin N) (Fin N) ℂ :=
  x.mat.sum (fun r A => y.mat.sum (fun s B => Finsupp.single (r + s) (A * B - B * A)))
  + x.dval • (y.mat.sum (fun s B => Finsupp.single s ((s : ℂ) • B)))
  - y.dval • (x.mat.sum (fun r A => Finsupp.single r ((r : ℂ) • A)))

/-- The central coefficient of the bracket `eq:loop-bracket`:
`∑_r r tr(A_r B_{-r})`, i.e. the sum of `r δ_{r+s,0} tr(A_r B_s)`. -/
noncomputable def brkC (x y : LoopEl N) : ℂ :=
  x.mat.sum (fun r A => (r : ℂ) * (A * y.mat (-r)).trace)

/-- The bracket `eq:loop-bracket` on the ambient loop model. -/
noncomputable def brk (x y : LoopEl N) : LoopEl N where
  mat := brkMat x y
  cval := brkC x y
  dval := 0

@[simp] theorem brk_mat (x y : LoopEl N) : (brk x y).mat = brkMat x y := rfl
@[simp] theorem brk_cval (x y : LoopEl N) : (brk x y).cval = brkC x y := rfl
@[simp] theorem brk_dval (x y : LoopEl N) : (brk x y).dval = 0 := rfl

/-- The matrix part of the bracket of two pure loop elements. -/
theorem brkMat_el (i j k l : Fin N) (r s : ℤ) :
    brkMat (el i j r) (el k l s)
      = Finsupp.single (r + s) (eMat i j * eMat k l - eMat k l * eMat i j) := by
  simp [brkMat]

/-- The central coefficient of the bracket of two pure loop elements:
only the products `E_ij E_ji` contribute a trace, and only when `r + s = 0`. -/
theorem brkC_el (i j k l : Fin N) (r s : ℤ) :
    brkC (el i j r) (el k l s)
      = if r + s = 0 then (r : ℂ) * (if j = k ∧ i = l then (1 : ℂ) else 0) else 0 := by
  rw [brkC]
  simp only [el_mat]
  rw [Finsupp.sum_single_index (by simp), Finsupp.single_apply]
  by_cases hs : s = -r
  · rw [ite_eq_left hs, trace_eMat_mul_eMat]
    have hsum : r + s = 0 := by omega
    rw [ite_eq_left hsum]
  · rw [ite_eq_right hs]
    have hsum : ¬(r + s = 0) := by omega
    rw [ite_eq_right hsum]
    simp

/-- **Master computation** (`eq:matrix-unit-bracket`): the bracket of matrix
unit loop elements,
`[E_ij t^r, E_kl t^s] = (δ_{jk} E_il - δ_{li} E_kj) t^{r+s}
+ r δ_{r+s,0} δ_{jk} δ_{il} c`. -/
theorem brkEl (i j k l : Fin N) (r s : ℤ) :
    brk (el i j r) (el k l s) =
      { mat := Finsupp.single (r + s)
          ((if j = k then eMat i l else 0) - (if l = i then eMat k j else 0))
        cval := if r + s = 0 ∧ j = k ∧ i = l then (r : ℂ) else 0
        dval := 0 } := by
  have hmat : brkMat (el i j r) (el k l s)
      = Finsupp.single (r + s)
          ((if j = k then eMat i l else 0) - (if l = i then eMat k j else 0)) := by
    rw [brkMat_el, eMat_mul_eMat i j k l, eMat_mul_eMat k l i j]
  have hc : brkC (el i j r) (el k l s)
      = if r + s = 0 ∧ j = k ∧ i = l then (r : ℂ) else 0 := by
    rw [brkC_el]
    by_cases hsum : r + s = 0
    · rw [ite_eq_left hsum]
      have hR : (if r + s = 0 ∧ j = k ∧ i = l then (r : ℂ) else 0)
          = (if j = k ∧ i = l then (r : ℂ) else 0) := by
        rw [ite_and, ite_eq_left hsum]
      rw [hR]
      by_cases hq : j = k ∧ i = l
      · rw [ite_eq_left hq, ite_eq_left hq, mul_one]
      · rw [ite_eq_right hq, ite_eq_right hq, mul_zero]
    · rw [ite_eq_right hsum]
      have hR : (if r + s = 0 ∧ j = k ∧ i = l then (r : ℂ) else 0) = 0 := by
        rw [ite_and, ite_eq_right hsum]
      rw [hR]
  refine LoopEl.ext ?_ ?_ ?_
  · show brkMat (el i j r) (el k l s)
        = Finsupp.single (r + s)
            ((if j = k then eMat i l else 0) - (if l = i then eMat k j else 0))
    rw [hmat]
  · show brkC (el i j r) (el k l s)
        = if r + s = 0 ∧ j = k ∧ i = l then (r : ℂ) else 0
    rw [hc]
  · rfl

/-- The central element `c` is killed by every loop element (paper §2: `c` is
central; used in Lemma 3.4's "no central summand"). -/
theorem brk_el_cEl (i j : Fin N) (r : ℤ) : brk (el i j r) cEl = 0 := by
  have hmat : brkMat (el i j r) cEl = 0 := by simp [brkMat]
  have hc : brkC (el i j r) cEl = 0 := by simp [brkC]
  refine LoopEl.ext ?_ ?_ ?_
  · show brkMat (el i j r) cEl = (0 : LoopEl N).mat
    rw [hmat, zero_mat]
  · show brkC (el i j r) cEl = (0 : LoopEl N).cval
    rw [hc, zero_cval]
  · rfl

/-- `[d, E_ij t^r] = r E_ij t^r` (paper §2, `eq:loop-bracket`). -/
theorem brk_dEl_el (i j : Fin N) (r : ℤ) :
    brk dEl (el i j r)
      = { mat := Finsupp.single r ((r : ℂ) • eMat i j)
          cval := 0
          dval := 0 } := by
  have hmat : brkMat dEl (el i j r) = Finsupp.single r ((r : ℂ) • eMat i j) := by
    simp [brkMat]
  have hc : brkC dEl (el i j r) = 0 := by simp [brkC]
  refine LoopEl.ext ?_ ?_ ?_
  · show brkMat dEl (el i j r) = Finsupp.single r ((r : ℂ) • eMat i j)
    rw [hmat]
  · show brkC dEl (el i j r) = 0
    rw [hc]
  · rfl

/-! ### A concrete instantiation of the master formula -/

/-- Smoke test of `eq:matrix-unit-bracket` in `gl₂`: for `r = 1`, `s = -1`,
`N = 2`, `[E_01 t, E_10 t^{-1}] = (E_00 - E_11) + c`, i.e. the classical
`sl₂` relation `[E_01, E_10] = E_00 - E_11` together with the central
correction `r δ_{r+s,0} tr(E_01 E_10) c = c`. -/
theorem brkEl_gl2_check :
    brk (el (0 : Fin 2) 1 1) (el (1 : Fin 2) 0 (-1))
      = { mat := Finsupp.single 0 (eMat (0 : Fin 2) 0 - eMat 1 1)
          cval := 1
          dval := 0 } := by
  rw [brkEl]
  refine LoopEl.ext ?_ ?_ ?_ <;> simp

/-! ### Lemma 3.4: the `A₂` bracket identities -/

/-- Paper Lemma 3.4 (`lem:actual-affine-a2-bracket`), first identity: for
pairwise distinct `i, j, k`,
`[E_ij t^r, E_jk t^s] = E_ik t^{r+s}` — a pure loop element with no central
summand, for all `r, s` (including `r + s = 0`).

The three distinctness hypotheses are those of the paper's `A₂` configuration
and are kept verbatim in the statement; this particular computation only uses
`i ≠ k`. -/
theorem brk_el_el_of_pairwise_one (i j k : Fin N) (r s : ℤ)
    (_hij : i ≠ j) (_hjk : j ≠ k) (hik : i ≠ k) :
    brk (el i j r) (el j k s) = el i k (r + s) := by
  rw [brkEl]
  have hki : ¬(k = i) := fun h => hik h.symm
  rw [ite_eq_left rfl, ite_eq_right hki, sub_zero]
  rw [ite_eq_right (fun h : r + s = 0 ∧ j = j ∧ i = k => hik h.2.2)]
  rfl

/-- Paper Lemma 3.4, second identity: `[x, z] = 0`, i.e.
`[E_ij t^r, E_ik t^{r+s}] = 0` for pairwise distinct `i, j, k`.

As in the first identity, the paper's pairwise-distinctness hypotheses are kept
verbatim; this computation uses `j ≠ i` and `k ≠ i`. -/
theorem brk_el_el_of_pairwise_two (i j k : Fin N) (r s : ℤ)
    (hij : i ≠ j) (_hjk : j ≠ k) (hik : i ≠ k) :
    brk (el i j r) (el i k (r + s)) = 0 := by
  rw [brkEl]
  have hji : ¬(j = i) := fun h => hij h.symm
  have hki : ¬(k = i) := fun h => hik h.symm
  rw [ite_eq_right hji, ite_eq_right hki, sub_zero]
  rw [ite_eq_right (fun h : r + (r + s) = 0 ∧ j = i ∧ i = k => hji h.2.1)]
  rw [Finsupp.single_zero]
  rfl

/-- Paper Lemma 3.4, third identity: `[y, z] = 0`, i.e.
`[E_jk t^s, E_ik t^{r+s}] = 0` for pairwise distinct `i, j, k`.

As in the first identity, the paper's pairwise-distinctness hypotheses are kept
verbatim; this computation uses `k ≠ i` and `k ≠ j`. -/
theorem brk_el_el_of_pairwise_three (i j k : Fin N) (r s : ℤ)
    (_hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    brk (el j k s) (el i k (r + s)) = 0 := by
  rw [brkEl]
  have hki : ¬(k = i) := fun h => hik h.symm
  have hkj : ¬(k = j) := fun h => hjk h.symm
  rw [ite_eq_right hki, ite_eq_right hkj, sub_zero]
  rw [ite_eq_right (fun h : s + (r + s) = 0 ∧ k = i ∧ j = k => hki h.2.1)]
  rw [Finsupp.single_zero]
  rfl

end LoopEl

end AffDich
