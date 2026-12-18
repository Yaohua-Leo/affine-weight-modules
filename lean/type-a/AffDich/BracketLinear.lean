import AffDich.LoopBilinear

/-!
# Bilinearity and antisymmetry of the loop bracket (paper §2, `eq:loop-bracket`)

`AffDich/LoopBilinear.lean` proves the right additivity of the bracket `brk`
of `eq:loop-bracket` on the ambient loop model.  This module completes the
bilinearity and proves the alternating property:

* right homogeneity: `brkMat_smul`, `brk_smul_right : brk x (c • y) = c • brk x y`
  (assembling the two homogeneity helpers of M5);
* left additivity: `brkC_add_left`, `brkMat_add_left`, `brk_add_left`;
* left homogeneity: `brkC_smul_left`, `brkMat_smul_left`, `brk_smul_left`;
* `brk_zero_left`;
* antisymmetry, in the additive form `brkMat_add_swap`, `brkC_add_swap` and
  **`brk_add_swap : brk x y + brk y x = 0`**, with the corollary
  **`brk_self : brk x x = 0`** for *every* loop element (upgrading the
  basis-vector case `brk_el_el_self` of M4);
* an application to paper Lemma 3.4 (`lem:actual-affine-a2-bracket`):
  `exists_brk_smul_el_el_a2` extends the κ-form from the basis real-root
  vectors to arbitrary *nonzero scalar multiples* of them — the rescaling step
  of the paper's proof; what still separates this from the paper's full
  statement is only the one-dimensionality of the real root spaces (still not
  formalized, see `known_gaps`).

The antisymmetry is stated additively (`brk x y + brk y x = 0`) because
`LoopEl N` currently carries only an `AddCommMonoid` and a `Module ℂ`
structure (no `Neg`); introducing an `AddCommGroup` instance on top of the
existing `AddCommMonoid` risks an instance diamond and is deferred to the
`LieAlgebra` milestone, where the group structure will be built once.

NOT proved here (see `known_gaps` in `registry/lean/targets.json`): the
`LieAlgebra ℂ (LoopEl N)` instance (Jacobi, i.e. the 2-cocycle identity), the
traceless `sl_N` subalgebra `ĝ`, the passage from the ambient model to it,
and a root-space decomposition (one-dimensionality of the real root spaces).

STATUS NOTE (added after later milestones; this file itself is unchanged apart
from this note): the `LieAlgebra ℂ (LoopEl N)` instance is delivered in
`AffDich/LoopLieAlgebra.lean` (M8), and the traceless subalgebra `ĝ` — as a
`LieSubalgebra ℂ (LoopEl N)` — in `AffDich/GhatSubalgebra.lean` (M10).  Still
open: the passage from the ambient model to `ĝ` for module-theoretic
statements, and the root-space decomposition.
-/

namespace AffDich

namespace LoopEl

variable {N : ℕ}

/-! ### Small helpers for sums and traces -/

/-- The trace of a `Finsupp.sum` of matrices is the `Finsupp.sum` of the
traces. -/
theorem trace_finsupp_sum (f : ℤ →₀ Matrix (Fin N) (Fin N) ℂ)
    (h : ℤ → Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ) :
    (f.sum h).trace = f.sum fun a b => (h a b).trace := by
  simp only [Finsupp.sum, Matrix.trace_sum]

/-- Evaluation of a finsupp as an `ite`-sum: `A * g k = ∑_s (if s = k then
A * B else 0)`.  This is how the central coefficient `brkC` is turned into a
double sum below. -/
theorem mul_apply_eq_sum_ite (A : Matrix (Fin N) (Fin N) ℂ)
    (g : ℤ →₀ Matrix (Fin N) (Fin N) ℂ) (k : ℤ) :
    A * g k = g.sum fun s B => if s = k then A * B else 0 := by
  rw [← Finsupp.sum_ite_self_eq' g k, Finsupp.mul_sum]
  exact Finsupp.sum_congr fun s _ => by rw [mul_ite, mul_zero]

/-- The `s`-summand of the central coefficient: `∑_s (if s = k then
w • tr(A B) else 0) = w * tr(A * g k)`. -/
theorem brkC_inner (k : ℤ) (A : Matrix (Fin N) (Fin N) ℂ)
    (g : ℤ →₀ Matrix (Fin N) (Fin N) ℂ) (w : ℂ) :
    (g.sum fun s B => if s = k then w * (A * B).trace else 0) = w * (A * g k).trace := by
  have h0 : ∀ (s : ℤ) (B : Matrix (Fin N) (Fin N) ℂ),
      (if s = k then A * B else 0).trace = if s = k then (A * B).trace else 0 := by
    intro s B
    split_ifs <;> simp
  rw [mul_apply_eq_sum_ite A g k, trace_finsupp_sum, Finsupp.mul_sum]
  exact Finsupp.sum_congr fun s _ => by rw [h0 s, mul_ite, mul_zero]

/-! ### Right homogeneity (assembling the M5 helpers) -/

/-- Right homogeneity of the loop part of the bracket: the assembly of
`brkMat_inner_smul` and `brkMat_dpart_smul`. -/
theorem brkMat_smul (c : ℂ) (x y : LoopEl N) : brkMat x (c • y) = c • brkMat x y := by
  have h1 : x.mat.sum (fun r A =>
        (c • y.mat).sum (fun s B => Finsupp.single (r + s) (A * B - B * A)))
      = c • x.mat.sum (fun r A =>
        y.mat.sum (fun s B => Finsupp.single (r + s) (A * B - B * A))) := by
    calc x.mat.sum (fun r A =>
          (c • y.mat).sum (fun s B => Finsupp.single (r + s) (A * B - B * A)))
        = x.mat.sum (fun r A => c • y.mat.sum
            (fun s B => Finsupp.single (r + s) (A * B - B * A))) :=
          Finsupp.sum_congr fun r _ => brkMat_inner_smul r _ c y.mat
      _ = c • x.mat.sum (fun r A =>
          y.mat.sum (fun s B => Finsupp.single (r + s) (A * B - B * A))) :=
          (Finsupp.smul_sum).symm
  have h2 : (c • y.mat).sum (fun s B => Finsupp.single s ((s : ℂ) • B))
      = c • y.mat.sum (fun s B => Finsupp.single s ((s : ℂ) • B)) :=
    brkMat_dpart_smul c y.mat
  have hA : x.dval • (c • y.mat.sum (fun s B => Finsupp.single s ((s : ℂ) • B)))
      = c • (x.dval • y.mat.sum (fun s B => Finsupp.single s ((s : ℂ) • B))) :=
    smul_comm x.dval c _
  have hB : (c * y.dval) • x.mat.sum (fun r A => Finsupp.single r ((r : ℂ) • A))
      = c • (y.dval • x.mat.sum (fun r A => Finsupp.single r ((r : ℂ) • A))) :=
    (smul_smul c y.dval _).symm
  simp only [brkMat, smul_mat, smul_dval, h1, h2, hA, hB]
  rw [smul_sub, smul_add]

/-- **Right homogeneity of the bracket**: `brk x (c • y) = c • brk x y`. -/
theorem brk_smul_right (c : ℂ) (x y : LoopEl N) : brk x (c • y) = c • brk x y := by
  refine ext ?_ ?_ ?_
  · show brkMat x (c • y) = c • brkMat x y
    rw [brkMat_smul]
  · show brkC x (c • y) = c * brkC x y
    rw [brkC_smul]
  · show (brk x (c • y)).dval = (c • brk x y).dval
    simp only [brk_dval, smul_dval, brk_dval, mul_zero]

/-! ### Additivity in the first argument -/

/-- Left additivity of the central coefficient. -/
theorem brkC_add_left (x y z : LoopEl N) : brkC (x + y) z = brkC x z + brkC y z := by
  simp only [brkC, add_mat]
  rw [Finsupp.sum_add_index' (fun r => by simp) (fun r A₁ A₂ => by
    rw [add_mul, Matrix.trace_add, mul_add])]

/-- The `[A,B]` summand of `brkMat` is additive in the first matrix argument. -/
theorem brkMat_inner_add_left (y : LoopEl N) (r : ℤ)
    (A₁ A₂ : Matrix (Fin N) (Fin N) ℂ) :
    (y.mat.sum fun s B => Finsupp.single (r + s) ((A₁ + A₂) * B - B * (A₁ + A₂)))
      = (y.mat.sum fun s B => Finsupp.single (r + s) (A₁ * B - B * A₁))
        + (y.mat.sum fun s B => Finsupp.single (r + s) (A₂ * B - B * A₂)) := by
  have key : ∀ (s : ℤ) (B : Matrix (Fin N) (Fin N) ℂ),
      Finsupp.single (r + s) ((A₁ + A₂) * B - B * (A₁ + A₂))
        = Finsupp.single (r + s) (A₁ * B - B * A₁)
          + Finsupp.single (r + s) (A₂ * B - B * A₂) := by
    intro s B
    rw [add_mul, mul_add,
      show (A₁ * B + A₂ * B) - (B * A₁ + B * A₂)
          = (A₁ * B - B * A₁) + (A₂ * B - B * A₂) from by abel,
      Finsupp.single_add]
  calc (y.mat.sum fun s B => Finsupp.single (r + s) ((A₁ + A₂) * B - B * (A₁ + A₂)))
      = y.mat.sum (fun s B => Finsupp.single (r + s) (A₁ * B - B * A₁)
          + Finsupp.single (r + s) (A₂ * B - B * A₂)) :=
        Finsupp.sum_congr fun s _ => key s _
    _ = (y.mat.sum fun s B => Finsupp.single (r + s) (A₁ * B - B * A₁))
        + (y.mat.sum fun s B => Finsupp.single (r + s) (A₂ * B - B * A₂)) :=
        finsupp_sum_add y.mat _ _

/-- Left additivity of the loop part of the bracket. -/
theorem brkMat_add_left (x y z : LoopEl N) : brkMat (x + y) z = brkMat x z + brkMat y z := by
  have h1 : (x.mat + y.mat).sum
        (fun r A => z.mat.sum (fun s B => Finsupp.single (r + s) (A * B - B * A)))
      = (x.mat.sum (fun r A => z.mat.sum (fun s B => Finsupp.single (r + s) (A * B - B * A))))
        + (y.mat.sum (fun r A => z.mat.sum (fun s B => Finsupp.single (r + s) (A * B - B * A)))) := by
    rw [Finsupp.sum_add_index' (fun r => by simp)
      (fun r A₁ A₂ => brkMat_inner_add_left z r A₁ A₂)]
  have h2 : (x.mat + y.mat).sum (fun r A => Finsupp.single r ((r : ℂ) • A))
      = (x.mat.sum (fun r A => Finsupp.single r ((r : ℂ) • A)))
        + (y.mat.sum (fun r A => Finsupp.single r ((r : ℂ) • A))) :=
    brkMat_dpart_add x.mat y.mat
  simp only [brkMat, add_mat, add_dval, h1, h2]
  rw [add_smul, smul_add]
  abel

/-- **Left additivity of the bracket**: `brk (x + y) z = brk x z + brk y z`. -/
theorem brk_add_left (x y z : LoopEl N) : brk (x + y) z = brk x z + brk y z := by
  refine ext ?_ ?_ ?_
  · show brkMat (x + y) z = brkMat x z + brkMat y z
    rw [brkMat_add_left]
  · show brkC (x + y) z = brkC x z + brkC y z
    rw [brkC_add_left]
  · show (brk (x + y) z).dval = (brk x z + brk y z).dval
    simp only [brk_dval, add_dval, zero_add]

/-! ### Homogeneity in the first argument -/

/-- Left homogeneity of the central coefficient. -/
theorem brkC_smul_left (c : ℂ) (x y : LoopEl N) : brkC (c • x) y = c * brkC x y := by
  have key : ∀ (r : ℤ) (A : Matrix (Fin N) (Fin N) ℂ),
      (r : ℂ) * ((c • A) * y.mat (-r)).trace
        = c * ((r : ℂ) * (A * y.mat (-r)).trace) := by
    intro r A
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    ring
  calc brkC (c • x) y
      = x.mat.sum (fun r A => (r : ℂ) * ((c • A) * y.mat (-r)).trace) := by
        simp only [brkC, smul_mat]
        rw [Finsupp.sum_smul_index' (g := x.mat) (b := c)
          (h := fun r A => (r : ℂ) * (A * y.mat (-r)).trace) (fun r => by simp)]
    _ = x.mat.sum (fun r A => c * ((r : ℂ) * (A * y.mat (-r)).trace)) :=
        Finsupp.sum_congr fun r _ => key r _
    _ = c * x.mat.sum (fun r A => (r : ℂ) * (A * y.mat (-r)).trace) :=
        (Finsupp.mul_sum c x.mat).symm
    _ = c * brkC x y := by simp only [brkC]

/-- The `[A,B]` summand of `brkMat` is homogeneous in the first matrix
argument. -/
theorem brkMat_inner_smul_left (c : ℂ) (y : LoopEl N) (r : ℤ)
    (A : Matrix (Fin N) (Fin N) ℂ) :
    (y.mat.sum fun s B => Finsupp.single (r + s) ((c • A) * B - B * (c • A)))
      = c • y.mat.sum (fun s B => Finsupp.single (r + s) (A * B - B * A)) := by
  have key : ∀ (s : ℤ) (B : Matrix (Fin N) (Fin N) ℂ),
      Finsupp.single (r + s) ((c • A) * B - B * (c • A))
        = c • Finsupp.single (r + s) (A * B - B * A) := by
    intro s B
    rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, Finsupp.smul_single]
  calc (y.mat.sum fun s B => Finsupp.single (r + s) ((c • A) * B - B * (c • A)))
      = y.mat.sum (fun s B => c • Finsupp.single (r + s) (A * B - B * A)) :=
        Finsupp.sum_congr fun s _ => key s _
    _ = c • y.mat.sum (fun s B => Finsupp.single (r + s) (A * B - B * A)) :=
        (Finsupp.smul_sum).symm

/-- Left homogeneity of the loop part of the bracket. -/
theorem brkMat_smul_left (c : ℂ) (x y : LoopEl N) : brkMat (c • x) y = c • brkMat x y := by
  have h1 : (c • x.mat).sum (fun r A =>
        y.mat.sum (fun s B => Finsupp.single (r + s) (A * B - B * A)))
      = c • x.mat.sum (fun r A =>
        y.mat.sum (fun s B => Finsupp.single (r + s) (A * B - B * A))) := by
    calc (c • x.mat).sum (fun r A =>
          y.mat.sum (fun s B => Finsupp.single (r + s) (A * B - B * A)))
        = x.mat.sum (fun r A => y.mat.sum
            (fun s B => Finsupp.single (r + s) ((c • A) * B - B * (c • A)))) :=
          Finsupp.sum_smul_index' (g := x.mat) (b := c)
            (h := fun r A => y.mat.sum (fun s B => Finsupp.single (r + s) (A * B - B * A)))
            (fun r => by simp)
      _ = x.mat.sum (fun r A => c • y.mat.sum
            (fun s B => Finsupp.single (r + s) (A * B - B * A))) :=
          Finsupp.sum_congr fun r _ => brkMat_inner_smul_left c y r _
      _ = c • x.mat.sum (fun r A =>
          y.mat.sum (fun s B => Finsupp.single (r + s) (A * B - B * A))) :=
          (Finsupp.smul_sum).symm
  have h2 : (c • x.mat).sum (fun r A => Finsupp.single r ((r : ℂ) • A))
      = c • x.mat.sum (fun r A => Finsupp.single r ((r : ℂ) • A)) :=
    brkMat_dpart_smul c x.mat
  have hA : y.dval • (c • x.mat.sum (fun r A => Finsupp.single r ((r : ℂ) • A)))
      = c • (y.dval • x.mat.sum (fun r A => Finsupp.single r ((r : ℂ) • A))) :=
    smul_comm y.dval c _
  have hB : (c * x.dval) • y.mat.sum (fun s B => Finsupp.single s ((s : ℂ) • B))
      = c • (x.dval • y.mat.sum (fun s B => Finsupp.single s ((s : ℂ) • B))) :=
    (smul_smul c x.dval _).symm
  simp only [brkMat, smul_mat, smul_dval, h1, h2, hA, hB]
  rw [smul_sub, smul_add]

/-- **Left homogeneity of the bracket**: `brk (c • x) y = c • brk x y`. -/
theorem brk_smul_left (c : ℂ) (x y : LoopEl N) : brk (c • x) y = c • brk x y := by
  refine ext ?_ ?_ ?_
  · show brkMat (c • x) y = c • brkMat x y
    rw [brkMat_smul_left]
  · show brkC (c • x) y = c * brkC x y
    rw [brkC_smul_left]
  · show (brk (c • x) y).dval = (c • brk x y).dval
    simp only [brk_dval, smul_dval, brk_dval, mul_zero]

/-- The bracket kills the zero element in its first argument. -/
theorem brk_zero_left (x : LoopEl N) : brk 0 x = 0 := by
  refine ext ?_ ?_ ?_
  · show brkMat 0 x = (0 : LoopEl N).mat
    simp [brkMat]
  · show brkC 0 x = (0 : LoopEl N).cval
    simp [brkC]
  · rfl

/-! ### Antisymmetry of the bracket -/

/-- A single summand of the swapped double sum: `single (s + r) (B * A - A * B)
= -(single (r + s) (A * B - B * A))`. -/
theorem brkMat_single_neg_swap (r s : ℤ) (A B : Matrix (Fin N) (Fin N) ℂ) :
    Finsupp.single (s + r) (B * A - A * B)
      = -(Finsupp.single (r + s) (A * B - B * A)) := by
  rw [← Finsupp.single_neg, neg_sub, add_comm s r]

/-- The double sum of the loop part of `brkMat y x` is the negative of that of
`brkMat x y` (the two `Finsupp.sum`s are exchanged by `Finsupp.sum_comm` and
each summand flips sign). -/
theorem brkMat_swap (x y : LoopEl N) :
    (y.mat.sum fun s B => x.mat.sum fun r A => Finsupp.single (s + r) (B * A - A * B))
      = -(x.mat.sum fun r A => y.mat.sum fun s B =>
        Finsupp.single (r + s) (A * B - B * A)) := by
  rw [Finsupp.sum_comm y.mat x.mat fun s B r A => Finsupp.single (s + r) (B * A - A * B),
    ← Finsupp.sum_neg]
  refine Finsupp.sum_congr fun r _ => ?_
  rw [← Finsupp.sum_neg]
  exact Finsupp.sum_congr fun s _ => brkMat_single_neg_swap r s _ _

/-- **Antisymmetry of the loop part of the bracket** (additive form):
`brkMat x y + brkMat y x = 0`. -/
theorem brkMat_add_swap (x y : LoopEl N) : brkMat x y + brkMat y x = 0 := by
  simp only [brkMat]
  rw [brkMat_swap]
  abel

/-- The central coefficient as a double sum: `brkC x y =
∑_{r,A} ∑_{s,B} (if s = -r then r • tr(A B) else 0)`. -/
theorem brkC_pair (x y : LoopEl N) :
    (x.mat.sum fun r A => y.mat.sum fun s B =>
      if s = -r then (r : ℂ) * (A * B).trace else 0)
      = brkC x y := by
  simp only [brkC]
  exact Finsupp.sum_congr fun r _ => brkC_inner (-r) (x.mat r) y.mat r

/-- **Antisymmetry of the central coefficient** (additive form):
`brkC x y + brkC y x = 0`.  On each pair `(r, s)` with `r + s = 0` the two
contributions cancel by `r + s = 0` and `tr (A B) = tr (B A)`. -/
theorem brkC_add_swap (x y : LoopEl N) : brkC x y + brkC y x = 0 := by
  have key2 : ∀ (r s : ℤ) (A B : Matrix (Fin N) (Fin N) ℂ),
      (if s = -r then (r : ℂ) * (A * B).trace else 0)
        + (if r = -s then (s : ℂ) * (B * A).trace else 0) = 0 := by
    intro r s A B
    split_ifs with h1 h2
    · rw [Matrix.trace_mul_comm B A, ← add_mul]
      have hrs : r + s = 0 := by omega
      have hr : (r : ℂ) + (s : ℂ) = 0 := by exact_mod_cast hrs
      rw [hr, zero_mul]
    · omega
    · omega
    · ring
  have key : ∀ (r : ℤ) (A : Matrix (Fin N) (Fin N) ℂ),
      ((y.mat.sum fun s B => if s = -r then (r : ℂ) * (A * B).trace else 0)
        + (y.mat.sum fun s B => if r = -s then (s : ℂ) * (B * A).trace else 0)) = 0 := by
    intro r A
    calc (y.mat.sum fun s B => if s = -r then (r : ℂ) * (A * B).trace else 0)
        + (y.mat.sum fun s B => if r = -s then (s : ℂ) * (B * A).trace else 0)
        = y.mat.sum (fun s B =>
            (if s = -r then (r : ℂ) * (A * B).trace else 0)
            + (if r = -s then (s : ℂ) * (B * A).trace else 0)) :=
          (finsupp_sum_add y.mat _ _).symm
      _ = y.mat.sum (fun s B => (0 : ℂ)) :=
          Finsupp.sum_congr fun s _ => key2 r s A _
      _ = 0 := by simp
  rw [← brkC_pair x y, ← brkC_pair y x,
    Finsupp.sum_comm y.mat x.mat fun s B r A =>
      if r = -s then (s : ℂ) * (B * A).trace else 0]
  calc (x.mat.sum fun r A => y.mat.sum fun s B =>
          if s = -r then (r : ℂ) * (A * B).trace else 0)
      + (x.mat.sum fun r A => y.mat.sum fun s B =>
          if r = -s then (s : ℂ) * (B * A).trace else 0)
      = x.mat.sum (fun r A =>
          (y.mat.sum fun s B => if s = -r then (r : ℂ) * (A * B).trace else 0)
          + (y.mat.sum fun s B => if r = -s then (s : ℂ) * (B * A).trace else 0)) :=
        (finsupp_sum_add x.mat _ _).symm
    _ = x.mat.sum (fun r A => (0 : ℂ)) :=
        Finsupp.sum_congr fun r _ => key r _
    _ = 0 := by simp

/-- **Antisymmetry of the bracket** (additive form):
`brk x y + brk y x = 0`.

Stated additively because `LoopEl N` currently has no `Neg` (only
`AddCommMonoid` and `Module ℂ`); the `brk x y = -brk y x` form follows at once
once the deferred `AddCommGroup`/`LieAlgebra` structure is built. -/
theorem brk_add_swap (x y : LoopEl N) : brk x y + brk y x = 0 := by
  refine ext ?_ ?_ ?_
  · show (brk x y + brk y x).mat = (0 : LoopEl N).mat
    rw [add_mat, brk_mat, brk_mat, brkMat_add_swap, zero_mat]
  · show (brk x y + brk y x).cval = (0 : LoopEl N).cval
    rw [add_cval, brk_cval, brk_cval, brkC_add_swap, zero_cval]
  · show (brk x y + brk y x).dval = (0 : LoopEl N).dval
    rw [add_dval, brk_dval, brk_dval, zero_add, zero_dval]

/-- The bracket is alternating: `brk x x = 0` for **every** loop element `x`
(upgrading the basis-vector case `brk_el_el_self` of M4). -/
theorem brk_self (x : LoopEl N) : brk x x = 0 := by
  have h := brk_add_swap x x
  have h2 : (2 : ℂ) • brk x x = 0 := by
    rw [two_smul]
    exact h
  calc brk x x = ((2 : ℂ)⁻¹ * (2 : ℂ)) • brk x x := by
        rw [inv_mul_cancel₀ two_ne_zero, one_smul]
    _ = (2 : ℂ)⁻¹ • ((2 : ℂ) • brk x x) := by rw [smul_smul]
    _ = (2 : ℂ)⁻¹ • 0 := by rw [h2]
    _ = 0 := smul_zero _

/-! ### Lemma 3.4 for nonzero scalar multiples of the basis root vectors -/

/-- **Paper Lemma 3.4** (`lem:actual-affine-a2-bracket`) for nonzero scalar
multiples of the basis real-root vectors: for `i, j, k` pairwise distinct,
modes `r, s` and scalars `a, b, c ≠ 0` there is `κ ≠ 0` with
`[a x_ij(r), b x_jk(s)] = κ (c x_ik(r+s))` and both cross-brackets zero.

This is the rescaling step of the paper's proof (its "one-dimensionality of
the real-root spaces and nonzero rescaling"): by bilinearity the statement
reduces to the basis case `exists_brk_el_el_a2`, and `κ = a * b / c`.  The
remaining gap to the paper's exact quantifier (arbitrary nonzero vectors of
the real root spaces) is the one-dimensionality of those spaces, which is
still not formalized. -/
theorem exists_brk_smul_el_el_a2 (i j k : Fin N) (r s : ℤ) (a b c : ℂ)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    ∃ κ : ℂ, κ ≠ 0 ∧
      brk (a • el i j r) (b • el j k s) = κ • (c • el i k (r + s)) ∧
      brk (a • el i j r) (c • el i k (r + s)) = 0 ∧
      brk (b • el j k s) (c • el i k (r + s)) = 0 := by
  refine ⟨a * b / c, div_ne_zero (mul_ne_zero ha hb) hc, ?_, ?_, ?_⟩
  · rw [brk_smul_left, brk_smul_right,
      brk_el_el_of_pairwise_one i j k r s hij hjk hik, smul_smul, smul_smul]
    congr 1
    field_simp
  · rw [brk_smul_left, brk_smul_right,
      brk_el_el_of_pairwise_two i j k r s hij hjk hik]
    simp
  · rw [brk_smul_left, brk_smul_right,
      brk_el_el_of_pairwise_three i j k r s hij hjk hik]
    simp

end LoopEl

end AffDich
