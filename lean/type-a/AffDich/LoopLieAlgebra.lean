import AffDich.AdNilpotent
import AffDich.BracketLinear
import Mathlib.Algebra.Lie.Basic
import Mathlib.Algebra.Lie.OfAssociative

/-!
# The Lie algebra structure on the ambient loop model (paper §2, l. 206–232)

The paper fixes, once and for all,
`ĝ = ŝl_N = (sl_N ⊗ ℂ[t,t⁻¹]) ⊕ ℂc ⊕ ℂd` and calls it (main.tex l. 208–216)
"the untwisted affine Lie algebra of type `A_n^(1)`"; the bracket
`eq:loop-bracket` is the one with respect to which the whole paper is proved,
and the Jacobi identity is part of that ambient structure rather than a lemma
the paper states.

This module upgrades the bracket `brk` of `AffDich/Loop.lean` — with the
`AddCommMonoid`/`Module ℂ` structure of `AffDich/LoopLie.lean`, the
bilinearity of `AffDich/LoopBilinear.lean`/`AffDich/BracketLinear.lean` and
the single-term machinery of `AffDich/AdNilpotent.lean` — to a genuine
`LieAlgebra ℂ (LoopEl N)` instance on the ambient model:

* `instNeg`, `instSub`, `instSMulInt`: the missing componentwise data;
* `instAddCommGroup`: the additive group structure, transferred along the same
  injective projection `toProd` used for the `AddCommMonoid` in M4 — the
  additive data (`Add`, `Zero`, `SMul ℕ`, `SMul ℤ`) and hence the underlying
  `AddCommMonoid`/`Module ℂ` structure is the existing one, so no instance
  diamond is created;
* `brk_eq_neg_brk_swap`: the antisymmetry of M7 (`brk x y + brk y x = 0`)
  restated in the negation form `brk x y = -brk y x`, now that `Neg` exists;
* the Jacobi identity: `brk_leibniz` (mathlib's Leibniz form, the
  `LieRing.leibniz_lie` field) and its cyclic form `brk_jacobi`.  The proof
  reduces, by the trilinearity of the defect and the generation of `LoopEl N`
  by the single-term elements `elOf m A` and the `c`- and `d`-components
  (`induction_on`), to eight terminal computations:
  - `jac_elOf_elOf_elOf`: the matrix Jacobi identity
    `[A,[B,C]] + [B,[C,A]] + [C,[A,B]] = 0` (a polynomial identity in the
    associative matrix ring) together with the vanishing of the cyclic sum of
    the central coefficients, i.e. the 2-cocycle identity
    `r • tr (A [B,C]) = (r+s) • tr ([A,B] C) + s • tr (B [A,C])`, which is
    exactly what makes the central extension
    `gl_N ⊗ ℂ[t,t⁻¹] ⊕ ℂc ⊕ ℂd` a Lie algebra;
  - the three derivation cases (exactly one `d` among `x, y, z`): `ad d`
    acts on the bracket by the degree;
  - the four cancellation cases (at least two `d`s): the double degree
    weighting cancels because `ℂ` is commutative;
  - the `c`-cases: `c` is central.
* the `Bracket`, `LieRing` and `LieAlgebra ℂ` instances themselves, and two
  corollaries tying the existing M6 material to the instance:
  `adEl_eq_ad` (`adEl x` *is* `LieAlgebra.ad`) and `ad_cube_zero`
  (paper Lemma 3.1's `(ad x_γ)³ = 0` as an identity between iterates of the
  honest adjoint map).

NOT formalized here (see `known_gaps` in `registry/lean/targets.json`): the
traceless `sl_N` subalgebra `ĝ` itself (as a `LieSubalgebra` of the ambient
model), the passage from the ambient model to it, and the root-space
decomposition (one-dimensionality of the real root spaces).
-/

namespace AffDich

namespace LoopEl

variable {N : ℕ}

/-! ### The additive group structure, transferred along `toProd` -/

/-- Componentwise negation of loop elements. -/
noncomputable instance instNeg : Neg (LoopEl N) :=
  ⟨fun x => ⟨-x.mat, -x.cval, -x.dval⟩⟩

@[simp] theorem neg_mat (x : LoopEl N) : (-x).mat = -x.mat := rfl
@[simp] theorem neg_cval (x : LoopEl N) : (-x).cval = -x.cval := rfl
@[simp] theorem neg_dval (x : LoopEl N) : (-x).dval = -x.dval := rfl

/-- Componentwise subtraction of loop elements. -/
noncomputable instance instSub : Sub (LoopEl N) :=
  ⟨fun x y => ⟨x.mat - y.mat, x.cval - y.cval, x.dval - y.dval⟩⟩

@[simp] theorem sub_mat (x y : LoopEl N) : (x - y).mat = x.mat - y.mat := rfl
@[simp] theorem sub_cval (x y : LoopEl N) : (x - y).cval = x.cval - y.cval := rfl
@[simp] theorem sub_dval (x y : LoopEl N) : (x - y).dval = x.dval - y.dval := rfl

/-- Componentwise `ℤ`-scalar multiplication of loop elements. -/
noncomputable instance instSMulInt : SMul ℤ (LoopEl N) :=
  ⟨fun n x => ⟨n • x.mat, n • x.cval, n • x.dval⟩⟩

/-- The projection commutes with negation. -/
theorem toProd_neg (x : LoopEl N) : toProd N (-x) = -(toProd N x) := rfl

/-- **The additive group structure on the ambient loop model**, transferred
componentwise along the injective projection `toProd`, exactly as the
`AddCommMonoid` and `Module ℂ` structures of `AffDich/LoopLie.lean` were:
the `Add`/`Zero`/`SMul ℕ` data is the existing one, and the new `Neg`/`Sub`/
`SMul ℤ` data is componentwise, so the `AddCommMonoid` carried by this group
structure is a defeq twin of the M4 instance (the two typeclass paths share
the same additive data; `smul_add_of_module` below and the `rfl` proof of
`adEl_eq_ad` witness the compatibility) — no harmful instance diamond. -/
noncomputable instance instAddCommGroup : AddCommGroup (LoopEl N) :=
  Function.Injective.addCommGroup (toProd N) (toProd_injective N) rfl (fun _ _ => rfl)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

/-- Sanity check: the existing `Module ℂ` structure composes with the new
additive group structure (both live over the same `Add`/`Zero` data). This is
the no-instance-diamond check for this module. -/
theorem smul_add_of_module (c : ℂ) (x y : LoopEl N) : c • (x + y) = c • x + c • y :=
  smul_add c x y

/-- **Antisymmetry of the bracket, negation form**: `brk x y = -brk y x`.
This is the form of M7's `brk_add_swap : brk x y + brk y x = 0` that becomes
available once `Neg` exists (the additive form was forced by the absence of a
group structure at the time M7 was delivered). -/
theorem brk_eq_neg_brk_swap (x y : LoopEl N) : brk x y = -brk y x :=
  eq_neg_of_add_eq_zero_right (brk_add_swap y x)

/-! ### Single-term bracket computations -/

/-- The bracket of two single-term loop elements with vanishing `d`-part (in
particular of two `elOf`s, or of a bracket result with a single term):
`[A t^r, B t^s] = [A,B] t^{r+s} + r δ_{r+s,0} tr(AB) c`.  The `c`-parts of the
two inputs are irrelevant.  This generalizes M6's `brk_elOf_single` to an
arbitrary `c`-part in the first argument, which is what the Jacobi
computation below needs (inner brackets produce central terms). -/
theorem brk_single_single (r s : ℤ) (A B : Matrix (Fin N) (Fin N) ℂ) (ca cb : ℂ) :
    brk ⟨Finsupp.single r A, ca, 0⟩ ⟨Finsupp.single s B, cb, 0⟩ =
      ⟨Finsupp.single (r + s) (A * B - B * A),
        (r : ℂ) * (if s = -r then (A * B).trace else 0), 0⟩ := by
  refine LoopEl.ext ?_ ?_ ?_
  · show brkMat ⟨Finsupp.single r A, ca, 0⟩ ⟨Finsupp.single s B, cb, 0⟩
        = Finsupp.single (r + s) (A * B - B * A)
    simp [brkMat]
  · show brkC ⟨Finsupp.single r A, ca, 0⟩ ⟨Finsupp.single s B, cb, 0⟩
        = (r : ℂ) * (if s = -r then (A * B).trace else 0)
    rw [brkC, Finsupp.sum_single_index (by simp), Finsupp.single_apply]
    by_cases h : s = -r
    · rw [h]
      simp
    · simp [h]
  · rfl

/-- A pure `c`-component kills every loop element from the left (M6's
`brk_ofC` is the mirrored statement `brk x ⟨0, c, 0⟩ = 0`). -/
theorem brk_cpart_left (c : ℂ) (y : LoopEl N) : brk ⟨0, c, 0⟩ y = 0 := by
  refine LoopEl.ext ?_ ?_ ?_
  · show brkMat ⟨0, c, 0⟩ y = (0 : LoopEl N).mat
    simp [brkMat]
  · show brkC ⟨0, c, 0⟩ y = (0 : LoopEl N).cval
    simp [brkC]
  · rfl

/-- The degree-weighting `Z` of a single-term element: `Z (C t^k) = k C t^k`,
independently of the `c`- and `d`-parts. -/
theorem Z_single (k : ℤ) (M : Matrix (Fin N) (Fin N) ℂ) (cc dd : ℂ) :
    Z ⟨Finsupp.single k M, cc, dd⟩ = Finsupp.single k ((k : ℂ) • M) := by
  simp [Z]

/-- A pure `d`-component acts from the left by the degree weighting:
`[d, C t^k] = k d C t^k` (more generally `[⟨0,0,d⟩, y] = d • Z y`). -/
theorem brk_dpart_left (d : ℂ) (y : LoopEl N) :
    brk ⟨0, 0, d⟩ y = ⟨d • Z y, 0, 0⟩ := by
  refine LoopEl.ext ?_ ?_ ?_
  · show brkMat ⟨0, 0, d⟩ y = d • Z y
    simp [brkMat, Z]
  · show brkC ⟨0, 0, d⟩ y = (0 : LoopEl N).cval
    simp [brkC]
  · rfl

/-- A single-term element brackets with a pure `d`-component to minus the
degree weighting: `[C t^k, d] = -k d C t^k` (M6's `brk_ofD` evaluated on a
single term). -/
theorem brk_single_dpart (k : ℤ) (M : Matrix (Fin N) (Fin N) ℂ) (cc d : ℂ) :
    brk ⟨Finsupp.single k M, cc, 0⟩ ⟨0, 0, d⟩ =
      ⟨Finsupp.single k (-(d * (k : ℂ)) • M), 0, 0⟩ := by
  have h : -(d • Z ⟨Finsupp.single k M, cc, 0⟩)
      = Finsupp.single k (-(d * (k : ℂ)) • M) := by
    rw [Z_single, Finsupp.smul_single, ← Finsupp.single_neg, neg_smul]
    congr 1
    rw [smul_smul]
  rw [brk_ofD, h]

/-- Cyclic invariance of the trace of a triple product (the only trace
rotation needed below; it follows from `Matrix.trace_mul_comm`). -/
theorem trace_rot3 (X Y Z : Matrix (Fin N) (Fin N) ℂ) :
    (X * Y * Z).trace = (Y * Z * X).trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.trace_mul_comm,
    Matrix.mul_assoc]

/-- A pure `d`-component brackets with a single-term element (any `c`-part) to
the degree weighting: `[d, C t^k] = k d C t^k`. -/
theorem brk_dpart_single (d : ℂ) (k : ℤ) (M : Matrix (Fin N) (Fin N) ℂ) (cc : ℂ) :
    brk (⟨0, 0, d⟩ : LoopEl N) ⟨Finsupp.single k M, cc, 0⟩ =
      ⟨Finsupp.single k ((d * (k : ℂ)) • M), 0, 0⟩ := by
  rw [brk_dpart_left, Z_single, Finsupp.smul_single, smul_smul]

/-- Two pure `d`-components commute trivially. -/
theorem brk_dpart_dpart (d e : ℂ) :
    brk (⟨0, 0, d⟩ : LoopEl N) (⟨0, 0, e⟩ : LoopEl N) = 0 := by
  refine LoopEl.ext ?_ ?_ ?_
  · show brkMat (⟨0, 0, d⟩ : LoopEl N) (⟨0, 0, e⟩ : LoopEl N) = (0 : LoopEl N).mat
    simp [brkMat]
  · show brkC (⟨0, 0, d⟩ : LoopEl N) (⟨0, 0, e⟩ : LoopEl N) = (0 : LoopEl N).cval
    simp [brkC]
  · rfl

/-! ### The terminal Jacobi computations -/

/-- **Jacobi, terminal case (matrix, matrix, matrix)**: the Leibniz identity
for three single-term elements.  The matrix part is the Jacobi identity of the
associative matrix ring; the central part is the 2-cocycle identity
`r • tr (A [B,C]) = (r+s) • tr ([A,B] C) + s • tr (B [A,C])`, which holds
because a cyclic rotation of the trace identifies all three bracket-traces
with `tr (A B C) - tr (B A C)`. -/
theorem jac_elOf_elOf_elOf (r s t : ℤ) (A B C : Matrix (Fin N) (Fin N) ℂ) :
    brk (elOf r A) (brk (elOf s B) (elOf t C))
      = brk (brk (elOf r A) (elOf s B)) (elOf t C)
        + brk (elOf s B) (brk (elOf r A) (elOf t C)) := by
  simp only [elOf, brk_single_single]
  refine LoopEl.ext ?_ ?_ ?_
  · show Finsupp.single (r + (s + t)) (A * (B * C - C * B) - (B * C - C * B) * A)
        = Finsupp.single (r + s + t) ((A * B - B * A) * C - C * (A * B - B * A))
          + Finsupp.single (s + (r + t)) (B * (A * C - C * A) - (A * C - C * A) * B)
    rw [add_assoc r s t, add_left_comm s r t, ← Finsupp.single_add]
    exact congrArg (Finsupp.single (r + (s + t))) (by noncomm_ring)
  · show (r : ℂ) * (if s + t = -r then (A * (B * C - C * B)).trace else 0)
        = ((r + s : ℤ) : ℂ) * (if t = -(r + s) then ((A * B - B * A) * C).trace else 0)
          + (s : ℂ) * (if r + t = -s then (B * (A * C - C * A)).trace else 0)
    by_cases hsum : r + s + t = 0
    · rw [ite_eq_left (by omega : s + t = -r), ite_eq_left (by omega : t = -(r + s)),
        ite_eq_left (by omega : r + t = -s)]
      have h1 : (A * C * B).trace = (B * A * C).trace := by
        rw [trace_rot3 A C B, trace_rot3 C B A]
      have h2 : (B * C * A).trace = (A * B * C).trace := by
        rw [trace_rot3 B C A, trace_rot3 C A B]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub,
        ← Matrix.mul_assoc, h1, h2]
      push_cast
      ring
    · rw [ite_eq_right (by omega : ¬(s + t = -r)), ite_eq_right (by omega : ¬(t = -(r + s))),
        ite_eq_right (by omega : ¬(r + t = -s))]
      ring
  · simp

/-- **Jacobi, terminal case (matrix, matrix, `d`)**: the `d`-component acts as
a derivation of the single-term bracket, `[x,[y,d]] = [[x,y],d] + [y,[x,d]]`,
both on the matrix part (degree bookkeeping `r + s`) and on the central part
(where the coefficient vanishes because `s = -r` under the surviving delta). -/
theorem jac_elOf_elOf_dpart (r s : ℤ) (A B : Matrix (Fin N) (Fin N) ℂ) (d : ℂ) :
    brk (elOf r A) (brk (elOf s B) (⟨0, 0, d⟩ : LoopEl N))
      = brk (brk (elOf r A) (elOf s B)) (⟨0, 0, d⟩ : LoopEl N)
        + brk (elOf s B) (brk (elOf r A) (⟨0, 0, d⟩ : LoopEl N)) := by
  simp only [elOf, brk_single_single, brk_single_dpart]
  refine LoopEl.ext ?_ ?_ ?_
  · show Finsupp.single (r + s) (A * (-(d * (s : ℂ)) • B) - (-(d * (s : ℂ)) • B) * A)
        = Finsupp.single (r + s) (-(d * ((r + s : ℤ) : ℂ)) • (A * B - B * A))
          + Finsupp.single (s + r) (B * (-(d * (r : ℂ)) • A)
            - (-(d * (r : ℂ)) • A) * B)
    rw [add_comm s r, ← Finsupp.single_add]
    exact congrArg (Finsupp.single (r + s)) (by
      simp only [Matrix.mul_smul, Matrix.smul_mul]
      module)
  · show (r : ℂ) * (if s = -r then (A * (-(d * (s : ℂ)) • B)).trace else 0)
        = (0 : ℂ)
          + (s : ℂ) * (if r = -s then (B * (-(d * (r : ℂ)) • A)).trace else 0)
    by_cases h : s = -r
    · rw [ite_eq_left h, ite_eq_left (by omega : r = -s)]
      simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      rw [Matrix.trace_mul_comm B A]
      ring
    · rw [ite_eq_right h, ite_eq_right (by omega : ¬(r = -s))]
      ring
  · simp

/-- **Jacobi, terminal case (matrix, `d`, matrix)**: the mirrored derivation
identity. -/
theorem jac_elOf_dpart_elOf (r t : ℤ) (A C : Matrix (Fin N) (Fin N) ℂ) (d : ℂ) :
    brk (elOf r A) (brk (⟨0, 0, d⟩ : LoopEl N) (elOf t C))
      = brk (brk (elOf r A) (⟨0, 0, d⟩ : LoopEl N)) (elOf t C)
        + brk (⟨0, 0, d⟩ : LoopEl N) (brk (elOf r A) (elOf t C)) := by
  simp only [elOf, brk_single_single, brk_single_dpart, brk_dpart_single]
  refine LoopEl.ext ?_ ?_ ?_
  · show Finsupp.single (r + t) (A * ((d * (t : ℂ)) • C) - ((d * (t : ℂ)) • C) * A)
        = Finsupp.single (r + t) ((-(d * (r : ℂ)) • A) * C
            - C * (-(d * (r : ℂ)) • A))
          + Finsupp.single (r + t) ((d * ((r + t : ℤ) : ℂ)) • (A * C - C * A))
    rw [← Finsupp.single_add]
    exact congrArg (Finsupp.single (r + t)) (by
      simp only [Matrix.mul_smul, Matrix.smul_mul]
      module)
  · show (r : ℂ) * (if t = -r then (A * ((d * (t : ℂ)) • C)).trace else 0)
        = (r : ℂ) * (if t = -r then ((-(d * (r : ℂ)) • A) * C).trace else 0)
          + 0
    by_cases h : t = -r
    · rw [ite_eq_left h, ite_eq_left h]
      have h' : (t : ℂ) = -(r : ℂ) := by exact_mod_cast h
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
      rw [h']
      ring
    · rw [ite_eq_right h, ite_eq_right h]
      ring
  · simp

/-- **Jacobi, terminal case (`d`, matrix, matrix)**: `ad d` is a derivation of
the bracket, in its third avatar. -/
theorem jac_dpart_elOf_elOf (s t : ℤ) (B C : Matrix (Fin N) (Fin N) ℂ) (d : ℂ) :
    brk (⟨0, 0, d⟩ : LoopEl N) (brk (elOf s B) (elOf t C))
      = brk (brk (⟨0, 0, d⟩ : LoopEl N) (elOf s B)) (elOf t C)
        + brk (elOf s B) (brk (⟨0, 0, d⟩ : LoopEl N) (elOf t C)) := by
  simp only [elOf, brk_single_single, brk_dpart_single]
  refine LoopEl.ext ?_ ?_ ?_
  · show Finsupp.single (s + t) ((d * ((s + t : ℤ) : ℂ)) • (B * C - C * B))
        = Finsupp.single (s + t) (((d * (s : ℂ)) • B) * C
            - C * ((d * (s : ℂ)) • B))
          + Finsupp.single (s + t) (B * ((d * (t : ℂ)) • C)
            - ((d * (t : ℂ)) • C) * B)
    rw [← Finsupp.single_add]
    exact congrArg (Finsupp.single (s + t)) (by
      simp only [Matrix.mul_smul, Matrix.smul_mul]
      module)
  · show (0 : ℂ) = (s : ℂ) * (if t = -s then (((d * (s : ℂ)) • B) * C).trace else 0)
          + (s : ℂ) * (if t = -s then (B * ((d * (t : ℂ)) • C)).trace else 0)
    by_cases h : t = -s
    · rw [ite_eq_left h, ite_eq_left h]
      have h' : (t : ℂ) = -(s : ℂ) := by exact_mod_cast h
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
      rw [h']
      ring
    · rw [ite_eq_right h, ite_eq_right h]
      ring
  · simp

/-- **Jacobi, terminal case (matrix, `d`, `d`)**: both sides vanish after the
degree bookkeeping; the two surviving terms cancel because `ℂ` is commutative. -/
theorem jac_elOf_dpart_dpart (r : ℤ) (A : Matrix (Fin N) (Fin N) ℂ) (d₁ d₂ : ℂ) :
    brk (elOf r A) (brk (⟨0, 0, d₁⟩ : LoopEl N) (⟨0, 0, d₂⟩ : LoopEl N))
      = brk (brk (elOf r A) (⟨0, 0, d₁⟩ : LoopEl N)) (⟨0, 0, d₂⟩ : LoopEl N)
        + brk (⟨0, 0, d₁⟩ : LoopEl N) (brk (elOf r A) (⟨0, 0, d₂⟩ : LoopEl N)) := by
  simp only [elOf, brk_single_dpart, brk_dpart_single, brk_dpart_dpart, brk_zero]
  refine LoopEl.ext ?_ ?_ ?_
  · show (0 : ℤ →₀ Matrix (Fin N) (Fin N) ℂ) = Finsupp.single r
          (-(d₂ * (r : ℂ)) • (-(d₁ * (r : ℂ)) • A))
          + Finsupp.single r ((d₁ * (r : ℂ)) • (-(d₂ * (r : ℂ)) • A))
    rw [← Finsupp.single_add]
    have hM : (-(d₂ * (r : ℂ))) • (-(d₁ * (r : ℂ)) • A)
        + (d₁ * (r : ℂ)) • (-(d₂ * (r : ℂ)) • A) = 0 := by module
    rw [hM, Finsupp.single_zero]
  · simp
  · simp

/-- **Jacobi, terminal case (`d`, matrix, `d`)**. -/
theorem jac_dpart_elOf_dpart (s : ℤ) (B : Matrix (Fin N) (Fin N) ℂ) (d d₂ : ℂ) :
    brk (⟨0, 0, d⟩ : LoopEl N) (brk (elOf s B) (⟨0, 0, d₂⟩ : LoopEl N))
      = brk (brk (⟨0, 0, d⟩ : LoopEl N) (elOf s B)) (⟨0, 0, d₂⟩ : LoopEl N)
        + brk (elOf s B) (brk (⟨0, 0, d⟩ : LoopEl N) (⟨0, 0, d₂⟩ : LoopEl N)) := by
  simp only [elOf, brk_single_dpart, brk_dpart_single, brk_dpart_dpart, brk_zero]
  refine LoopEl.ext ?_ ?_ ?_
  · show Finsupp.single s ((d * (s : ℂ)) • (-(d₂ * (s : ℂ)) • B))
        = Finsupp.single s (-(d₂ * (s : ℂ)) • ((d * (s : ℂ)) • B))
          + (0 : ℤ →₀ Matrix (Fin N) (Fin N) ℂ)
    rw [add_zero]
    exact congrArg (Finsupp.single s) (by module)
  · simp
  · simp

/-- **Jacobi, terminal case (`d`, `d`, matrix)**. -/
theorem jac_dpart_dpart_elOf (t : ℤ) (C : Matrix (Fin N) (Fin N) ℂ) (d₁ d₂ : ℂ) :
    brk (⟨0, 0, d₁⟩ : LoopEl N) (brk (⟨0, 0, d₂⟩ : LoopEl N) (elOf t C))
      = brk (brk (⟨0, 0, d₁⟩ : LoopEl N) (⟨0, 0, d₂⟩ : LoopEl N)) (elOf t C)
        + brk (⟨0, 0, d₂⟩ : LoopEl N) (brk (⟨0, 0, d₁⟩ : LoopEl N) (elOf t C)) := by
  simp only [elOf, brk_dpart_single, brk_dpart_dpart, brk_zero_left]
  refine LoopEl.ext ?_ ?_ ?_
  · show Finsupp.single t ((d₁ * (t : ℂ)) • ((d₂ * (t : ℂ)) • C))
        = (0 : ℤ →₀ Matrix (Fin N) (Fin N) ℂ)
          + Finsupp.single t ((d₂ * (t : ℂ)) • ((d₁ * (t : ℂ)) • C))
    rw [zero_add]
    exact congrArg (Finsupp.single t) (by module)
  · simp
  · simp

/-- **Jacobi, terminal case (`d`, `d`, `d`)**: everything vanishes. -/
theorem jac_dpart_dpart_dpart (d₁ d₂ d₃ : ℂ) :
    brk (⟨0, 0, d₁⟩ : LoopEl N) (brk (⟨0, 0, d₂⟩ : LoopEl N) (⟨0, 0, d₃⟩ : LoopEl N))
      = brk (brk (⟨0, 0, d₁⟩ : LoopEl N) (⟨0, 0, d₂⟩ : LoopEl N)) (⟨0, 0, d₃⟩ : LoopEl N)
        + brk (⟨0, 0, d₂⟩ : LoopEl N)
            (brk (⟨0, 0, d₁⟩ : LoopEl N) (⟨0, 0, d₃⟩ : LoopEl N)) := by
  simp [brk_dpart_dpart, brk_zero, brk_zero_left]

/-! ### Assembly: from the terminal cases to the Jacobi identity -/

/-- Additivity step for the Leibniz identity in its first argument. -/
theorem leibniz_add_left {x₁ x₂ y z : LoopEl N}
    (h₁ : brk x₁ (brk y z) = brk (brk x₁ y) z + brk y (brk x₁ z))
    (h₂ : brk x₂ (brk y z) = brk (brk x₂ y) z + brk y (brk x₂ z)) :
    brk (x₁ + x₂) (brk y z) = brk (brk (x₁ + x₂) y) z + brk y (brk (x₁ + x₂) z) := by
  simp only [brk_add_left, brk_add_right] at h₁ h₂ ⊢
  rw [h₁, h₂]
  abel

/-- Additivity step for the Leibniz identity in its second argument. -/
theorem leibniz_add_mid {x y₁ y₂ z : LoopEl N}
    (h₁ : brk x (brk y₁ z) = brk (brk x y₁) z + brk y₁ (brk x z))
    (h₂ : brk x (brk y₂ z) = brk (brk x y₂) z + brk y₂ (brk x z)) :
    brk x (brk (y₁ + y₂) z) = brk (brk x (y₁ + y₂)) z + brk (y₁ + y₂) (brk x z) := by
  simp only [brk_add_left, brk_add_right] at h₁ h₂ ⊢
  rw [h₁, h₂]
  abel

/-- Additivity step for the Leibniz identity in its third argument. -/
theorem leibniz_add_right {x y z₁ z₂ : LoopEl N}
    (h₁ : brk x (brk y z₁) = brk (brk x y) z₁ + brk y (brk x z₁))
    (h₂ : brk x (brk y z₂) = brk (brk x y) z₂ + brk y (brk x z₂)) :
    brk x (brk y (z₁ + z₂)) = brk (brk x y) (z₁ + z₂) + brk y (brk x (z₁ + z₂)) := by
  simp only [brk_add_right] at h₁ h₂ ⊢
  rw [h₁, h₂]
  abel

/-- The Leibniz identity when the first argument is a `c`-component: `c` is
central, so every term vanishes. -/
theorem jac_cpart_left (c : ℂ) (y z : LoopEl N) :
    brk (⟨0, c, 0⟩ : LoopEl N) (brk y z)
      = brk (brk (⟨0, c, 0⟩ : LoopEl N) y) z
        + brk y (brk (⟨0, c, 0⟩ : LoopEl N) z) := by
  simp [brk_cpart_left, brk_zero, brk_zero_left]

/-- The Leibniz identity when the second argument is a `c`-component. -/
theorem jac_cpart_mid (x : LoopEl N) (c : ℂ) (z : LoopEl N) :
    brk x (brk (⟨0, c, 0⟩ : LoopEl N) z)
      = brk (brk x (⟨0, c, 0⟩ : LoopEl N)) z
        + brk (⟨0, c, 0⟩ : LoopEl N) (brk x z) := by
  simp [brk_ofC, brk_cpart_left, brk_zero, brk_zero_left]

/-- The Leibniz identity when the third argument is a `c`-component. -/
theorem jac_cpart_right (x y : LoopEl N) (c : ℂ) :
    brk x (brk y (⟨0, c, 0⟩ : LoopEl N))
      = brk (brk x y) (⟨0, c, 0⟩ : LoopEl N)
        + brk y (brk x (⟨0, c, 0⟩ : LoopEl N)) := by
  simp [brk_ofC, brk_zero]

/-- Every loop element is an iterated sum of the generators `A t^m`
(`elOf m A`), the `c`-components and the `d`-components: an induction
principle for properties stable under addition. -/
theorem induction_on {P : LoopEl N → Prop}
    (hadd : ∀ x y, P x → P y → P (x + y))
    (hc : ∀ c : ℂ, P ⟨0, c, 0⟩) (hd : ∀ d : ℂ, P ⟨0, 0, d⟩)
    (hs : ∀ (m : ℤ) (A : Matrix (Fin N) (Fin N) ℂ), P (elOf m A)) :
    ∀ x, P x := by
  have hmat : ∀ M : ℤ →₀ Matrix (Fin N) (Fin N) ℂ, P ⟨M, 0, 0⟩ := by
    intro M
    induction M using Finsupp.induction_linear with
    | zero => exact hc 0
    | add f g hf hg => rw [mk_add_zero]; exact hadd _ _ hf hg
    | single a b => exact hs a b
  intro x
  rw [decompose x]
  exact hadd _ _ (hadd _ _ (hmat x.mat) (hc x.cval)) (hd x.dval)

/-- The Leibniz identity for a fixed `d`-component first argument and
arbitrary second and third arguments (by double induction over the
generators, down to the terminal cases). -/
theorem jac_dpart_gen (d : ℂ) : ∀ (y z : LoopEl N),
    brk (⟨0, 0, d⟩ : LoopEl N) (brk y z)
      = brk (brk (⟨0, 0, d⟩ : LoopEl N) y) z
        + brk y (brk (⟨0, 0, d⟩ : LoopEl N) z) := by
  refine induction_on (P := fun y => ∀ z, brk (⟨0, 0, d⟩ : LoopEl N) (brk y z)
      = brk (brk (⟨0, 0, d⟩ : LoopEl N) y) z
        + brk y (brk (⟨0, 0, d⟩ : LoopEl N) z)) ?_ ?_ ?_ ?_
  · intro y₁ y₂ hy₁ hy₂ z
    exact leibniz_add_mid (hy₁ z) (hy₂ z)
  · intro c z
    exact jac_cpart_mid _ c z
  · intro d' z
    refine induction_on (P := fun z => brk (⟨0, 0, d⟩ : LoopEl N)
          (brk (⟨0, 0, d'⟩ : LoopEl N) z)
        = brk (brk (⟨0, 0, d⟩ : LoopEl N) (⟨0, 0, d'⟩ : LoopEl N)) z
          + brk (⟨0, 0, d'⟩ : LoopEl N)
              (brk (⟨0, 0, d⟩ : LoopEl N) z)) ?_ ?_ ?_ ?_ z
    · intro z₁ z₂ hz₁ hz₂
      exact leibniz_add_right hz₁ hz₂
    · intro c
      exact jac_cpart_right _ _ c
    · intro d''
      exact jac_dpart_dpart_dpart d d' d''
    · intro t C
      exact jac_dpart_dpart_elOf t C d d'
  · intro s B z
    refine induction_on (P := fun z => brk (⟨0, 0, d⟩ : LoopEl N) (brk (elOf s B) z)
        = brk (brk (⟨0, 0, d⟩ : LoopEl N) (elOf s B)) z
          + brk (elOf s B) (brk (⟨0, 0, d⟩ : LoopEl N) z)) ?_ ?_ ?_ ?_ z
    · intro z₁ z₂ hz₁ hz₂
      exact leibniz_add_right hz₁ hz₂
    · intro c
      exact jac_cpart_right _ _ c
    · intro d'
      exact jac_dpart_elOf_dpart s B d d'
    · intro t C
      exact jac_dpart_elOf_elOf s t B C d

/-- The Leibniz identity for a fixed single-term first argument and arbitrary
second and third arguments. -/
theorem jac_elOf_gen (m : ℤ) (A : Matrix (Fin N) (Fin N) ℂ) : ∀ (y z : LoopEl N),
    brk (elOf m A) (brk y z)
      = brk (brk (elOf m A) y) z + brk y (brk (elOf m A) z) := by
  refine induction_on (P := fun y => ∀ z, brk (elOf m A) (brk y z)
      = brk (brk (elOf m A) y) z + brk y (brk (elOf m A) z)) ?_ ?_ ?_ ?_
  · intro y₁ y₂ hy₁ hy₂ z
    exact leibniz_add_mid (hy₁ z) (hy₂ z)
  · intro c z
    exact jac_cpart_mid _ c z
  · intro d z
    refine induction_on (P := fun z => brk (elOf m A) (brk (⟨0, 0, d⟩ : LoopEl N) z)
        = brk (brk (elOf m A) (⟨0, 0, d⟩ : LoopEl N)) z
          + brk (⟨0, 0, d⟩ : LoopEl N) (brk (elOf m A) z)) ?_ ?_ ?_ ?_ z
    · intro z₁ z₂ hz₁ hz₂
      exact leibniz_add_right hz₁ hz₂
    · intro c
      exact jac_cpart_right _ _ c
    · intro d'
      exact jac_elOf_dpart_dpart m A d d'
    · intro t C
      exact jac_elOf_dpart_elOf m t A C d
  · intro s B z
    refine induction_on (P := fun z => brk (elOf m A) (brk (elOf s B) z)
        = brk (brk (elOf m A) (elOf s B)) z
          + brk (elOf s B) (brk (elOf m A) z)) ?_ ?_ ?_ ?_ z
    · intro z₁ z₂ hz₁ hz₂
      exact leibniz_add_right hz₁ hz₂
    · intro c
      exact jac_cpart_right _ _ c
    · intro d
      exact jac_elOf_elOf_dpart m s A B d
    · intro t C
      exact jac_elOf_elOf_elOf m s t A B C

/-- **The Jacobi identity in Leibniz form** (mathlib's `LieRing.leibniz_lie`
field): `[x,[y,z]] = [[x,y],z] + [y,[x,z]]` for all loop elements.  This is
the identity that makes the ambient loop model a Lie ring; its content is the
2-cocycle identity for the central coefficient, proved in
`jac_elOf_elOf_elOf`, plus the derivation property of `ad d`. -/
theorem brk_leibniz (x y z : LoopEl N) :
    brk x (brk y z) = brk (brk x y) z + brk y (brk x z) := by
  refine induction_on (P := fun w => ∀ v u, brk w (brk v u)
      = brk (brk w v) u + brk v (brk w u)) ?_ ?_ ?_ ?_ x y z
  · intro x₁ x₂ hx₁ hx₂ y z
    exact leibniz_add_left (hx₁ y z) (hx₂ y z)
  · intro c y z
    exact jac_cpart_left c y z
  · intro d y z
    exact jac_dpart_gen d y z
  · intro m A y z
    exact jac_elOf_gen m A y z

/-! ### The `LieRing` and `LieAlgebra` instances -/

/-- The bracket `brk` of `eq:loop-bracket`, packaged as a `Bracket`
instance. -/
noncomputable instance instBracket : Bracket (LoopEl N) (LoopEl N) := ⟨brk⟩

/-- The instance bracket is literally `brk`. -/
@[simp] theorem bracket_eq_brk (x y : LoopEl N) : ⁅x, y⁆ = brk x y := rfl

/-- **The ambient loop model is a Lie ring**: the bracket `brk` of
`eq:loop-bracket` is additive in both arguments (M5/M7), alternating (M7) and
satisfies the Jacobi identity in Leibniz form (`brk_leibniz`). -/
noncomputable instance instLieRing : LieRing (LoopEl N) where
  add_lie := brk_add_left
  lie_add := brk_add_right
  lie_self := brk_self
  leibniz_lie := brk_leibniz

/-- **The ambient loop model is a complex Lie algebra**: the `ℂ`-homogeneity
of `brk` in its second argument (M7) is mathlib's `LieAlgebra` compatibility;
homogeneity in the first argument is `brk_smul_left`. -/
noncomputable instance instLieAlgebra : LieAlgebra ℂ (LoopEl N) where
  lie_smul := fun t x y => brk_smul_right t x y

/-- The Jacobi identity in its cyclic form, for the bracket `brk` itself
(mathlib's `lie_jacobi` specialized to the ambient loop model). -/
theorem brk_jacobi (x y z : LoopEl N) :
    brk x (brk y z) + brk y (brk z x) + brk z (brk x y) = 0 :=
  lie_jacobi x y z

/-- The adjoint action of M6 is the honest adjoint map of the Lie algebra. -/
theorem adEl_eq_ad (x y : LoopEl N) :
    adEl x y = LieAlgebra.ad (R := ℂ) (L := LoopEl N) x y := rfl

/-- **Paper Lemma 3.1 inside the Lie algebra**: for `x = A t^m` with
`A * A = 0` (the generality of the paper's own proof), the third power of the
honest adjoint endomorphism `LieAlgebra.ad` vanishes. -/
theorem ad_cube_zero (m : ℤ) (A : Matrix (Fin N) (Fin N) ℂ) (hA : A * A = 0) :
    (LieAlgebra.ad (R := ℂ) (L := LoopEl N) (elOf m A)) ^ 3 = 0 := by
  have h3 : ∀ (g : Module.End ℂ (LoopEl N)) (y : LoopEl N),
      (g ^ 3) y = g (g (g y)) := by
    intro g y
    rw [show (3 : ℕ) = 1 + 1 + 1 by norm_num, pow_add, pow_add]
    simp only [pow_one, Module.End.mul_apply]
  ext y
  rw [h3]
  show brk (elOf m A) (brk (elOf m A) (brk (elOf m A) y)) = 0
  exact adEl_cube_zero m A hA y

end LoopEl

end AffDich
