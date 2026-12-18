import AffDich.LoopLie

/-!
# Additivity of the bracket on the ambient loop model (paper §2–§3)

`AffDich/LoopLie.lean` puts an abelian group and a `ℂ`-module structure on
`LoopEl N` but proves nothing about how the bracket `brk` of `eq:loop-bracket`
interacts with them.  This module proves the **right additivity** of `brk`,

* `brk_add_right : brk x (y + z) = brk x y + brk x z`,

together with the component lemmas it is built from (`brkC_add`, `brkMat_add`)
and the auxiliary results used on the way:

* `finsupp_sum_add`: the summand-splitting form of additivity of `Finsupp.sum`
  (this mathlib only provides the *argument* versions `Finsupp.sum_add_index`
  and `Finsupp.sum_add_index'`, so the splitting form used below is proved here);
* `brkMat_inner_add`, `brkMat_dpart_add`: additivity of the two elementary
  `Finsupp.sum` summands occurring in `brkMat`;
* right homogeneity helpers `brkC_smul`, `brkMat_inner_smul`, `brkMat_dpart_smul`.

NOT proved here (see `known_gaps` in `registry/lean/targets.json`): the assembly
`brkMat_smul` of the two homogeneity helpers, hence
`brk_smul_right : brk x (c • y) = c • brk x y`; linearity in the *first*
argument; antisymmetry `brk x y = - brk y x`; the `LieAlgebra` instance
(Jacobi); the traceless `sl_N` subalgebra `ĝ`; and paper Lemma 3.1
(`(ad x_γ)³ = 0`), for which `brk_add_right` is the first prerequisite.

Additivity is stated for the *ambient* `gl_N`-loop model; specialising to `ĝ`
is part of the deferred work above.
-/

namespace AffDich

namespace LoopEl

variable {N : ℕ}

/-- The summand-splitting form of additivity of `Finsupp.sum`.  This mathlib has
no such lemma: `Finsupp.sum_add_index` and `Finsupp.sum_add_index'` are both the
*argument* version `(f + g).sum h = f.sum h + g.sum h`. -/
theorem finsupp_sum_add {α M N : Type*} [Zero M] [AddCommMonoid N]
    (f : α →₀ M) (h₁ h₂ : α → M → N) :
    f.sum (fun a b => h₁ a b + h₂ a b) = f.sum h₁ + f.sum h₂ := by
  simp only [Finsupp.sum, Finset.sum_add_distrib]

/-- Right additivity of the central coefficient. -/
theorem brkC_add (x y z : LoopEl N) : brkC x (y + z) = brkC x y + brkC x z := by
  have key : ∀ (r : ℤ) (A : Matrix (Fin N) (Fin N) ℂ),
      (r : ℂ) * (A * (y + z).mat (-r)).trace
        = (r : ℂ) * (A * y.mat (-r)).trace + (r : ℂ) * (A * z.mat (-r)).trace := by
    intro r A
    rw [add_mat, Finsupp.add_apply, Matrix.mul_add, Matrix.trace_add, mul_add]
  simp only [brkC, key]
  exact finsupp_sum_add x.mat _ _

/-- Right homogeneity of the central coefficient. -/
theorem brkC_smul (c : ℂ) (x y : LoopEl N) : brkC x (c • y) = c * brkC x y := by
  have key : ∀ (r : ℤ) (A : Matrix (Fin N) (Fin N) ℂ),
      (r : ℂ) * (A * (c • y).mat (-r)).trace
        = c * ((r : ℂ) * (A * y.mat (-r)).trace) := by
    intro r A
    rw [smul_mat, Finsupp.smul_apply, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    ring
  simp only [brkC, key]
  have h := Finsupp.smul_sum (v := x.mat) (c := c)
    (h := fun r A => (r : ℂ) * (A * y.mat (-r)).trace)
  simpa only [smul_eq_mul] using h.symm

/-- The `[A,B]` summand of `brkMat` is additive in the second argument. -/
theorem brkMat_inner_add (r : ℤ) (A : Matrix (Fin N) (Fin N) ℂ)
    (u v : ℤ →₀ Matrix (Fin N) (Fin N) ℂ) :
    (u + v).sum (fun s B => Finsupp.single (r + s) (A * B - B * A))
      = u.sum (fun s B => Finsupp.single (r + s) (A * B - B * A))
        + v.sum (fun s B => Finsupp.single (r + s) (A * B - B * A)) :=
  Finsupp.sum_add_index' (fun s => by simp) (fun s b₁ b₂ => by
    rw [mul_add, add_mul]
    rw [show A * b₁ + A * b₂ - (b₁ * A + b₂ * A)
        = (A * b₁ - b₁ * A) + (A * b₂ - b₂ * A) from by abel]
    rw [Finsupp.single_add])

/-- The `s • B` summand of the `d`-part of `brkMat` is additive. -/
theorem brkMat_dpart_add (u v : ℤ →₀ Matrix (Fin N) (Fin N) ℂ) :
    (u + v).sum (fun s B => Finsupp.single s ((s : ℂ) • B))
      = u.sum (fun s B => Finsupp.single s ((s : ℂ) • B))
        + v.sum (fun s B => Finsupp.single s ((s : ℂ) • B)) :=
  Finsupp.sum_add_index' (fun s => by simp) (fun s b₁ b₂ => by
    rw [smul_add, Finsupp.single_add])

/-- Right additivity of the loop part of the bracket. -/
theorem brkMat_add (x y z : LoopEl N) : brkMat x (y + z) = brkMat x y + brkMat x z := by
  have inner : ∀ (r : ℤ) (A : Matrix (Fin N) (Fin N) ℂ),
      (y.mat + z.mat).sum (fun s B => Finsupp.single (r + s) (A * B - B * A))
        = y.mat.sum (fun s B => Finsupp.single (r + s) (A * B - B * A))
          + z.mat.sum (fun s B => Finsupp.single (r + s) (A * B - B * A)) :=
    fun r A => brkMat_inner_add r A y.mat z.mat
  have dpart : (y.mat + z.mat).sum (fun s B => Finsupp.single s ((s : ℂ) • B))
        = y.mat.sum (fun s B => Finsupp.single s ((s : ℂ) • B))
          + z.mat.sum (fun s B => Finsupp.single s ((s : ℂ) • B)) :=
    brkMat_dpart_add y.mat z.mat
  have split : x.mat.sum (fun r A =>
        (y.mat.sum fun s B => Finsupp.single (r + s) (A * B - B * A))
          + (z.mat.sum fun s B => Finsupp.single (r + s) (A * B - B * A)))
      = x.mat.sum (fun r A => y.mat.sum fun s B => Finsupp.single (r + s) (A * B - B * A))
        + x.mat.sum (fun r A => z.mat.sum fun s B => Finsupp.single (r + s) (A * B - B * A)) :=
    finsupp_sum_add x.mat _ _
  simp only [brkMat, add_mat, add_dval, inner, dpart, split]
  rw [smul_add, add_smul]
  abel

/-- The `[A,B]` summand of `brkMat` is homogeneous in the second argument. -/
theorem brkMat_inner_smul (r : ℤ) (A : Matrix (Fin N) (Fin N) ℂ) (c : ℂ)
    (u : ℤ →₀ Matrix (Fin N) (Fin N) ℂ) :
    (c • u).sum (fun s B => Finsupp.single (r + s) (A * B - B * A))
      = c • u.sum (fun s B => Finsupp.single (r + s) (A * B - B * A)) := by
  have h1 := Finsupp.sum_smul_index' (g := u) (b := c)
    (h := fun s B => Finsupp.single (r + s) (A * B - B * A)) (fun i => by simp)
  rw [h1]
  have h2 : u.sum (fun i b => Finsupp.single (r + i) (A * (c • b) - (c • b) * A))
      = u.sum (fun i b => c • Finsupp.single (r + i) (A * b - b * A)) := by
    refine Finsupp.sum_congr fun s _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, Finsupp.smul_single]
  rw [h2, ← Finsupp.smul_sum]

/-- The `s • B` summand of the `d`-part of `brkMat` is homogeneous. -/
theorem brkMat_dpart_smul (c : ℂ) (u : ℤ →₀ Matrix (Fin N) (Fin N) ℂ) :
    (c • u).sum (fun s B => Finsupp.single s ((s : ℂ) • B))
      = c • u.sum (fun s B => Finsupp.single s ((s : ℂ) • B)) := by
  have h1 := Finsupp.sum_smul_index' (g := u) (b := c)
    (h := fun s B => Finsupp.single s ((s : ℂ) • B)) (fun i => by simp)
  rw [h1]
  have h2 : u.sum (fun i b => Finsupp.single i ((i : ℂ) • (c • b)))
      = u.sum (fun i b => c • Finsupp.single i ((i : ℂ) • b)) := by
    refine Finsupp.sum_congr fun s _ => ?_
    rw [Finsupp.smul_single]
    congr 1
    rw [smul_comm]
  rw [h2, ← Finsupp.smul_sum]

-- Not yet proved: the assembly `brkMat_smul` from `brkMat_inner_smul` and
-- `brkMat_dpart_smul`; the remaining step is the module normalisation
-- `x.dval • (c • D) = c • (x.dval • D)`, `(c * y.dval) • C = c • (y.dval • C)`
-- together with `smul_add`/`smul_sub`, after which `abel` closes.

/-- Right additivity of the bracket. -/
theorem brk_add_right (x y z : LoopEl N) : brk x (y + z) = brk x y + brk x z := by
  refine ext ?_ ?_ ?_
  · show brkMat x (y + z) = brkMat x y + brkMat x z
    rw [brkMat_add]
  · show brkC x (y + z) = brkC x y + brkC x z
    rw [brkC_add]
  · show (brk x (y + z)).dval = (brk x y + brk x z).dval
    simp only [brk_dval, add_dval, zero_add]

-- Not yet proved: `brk_smul_right` (it follows from the missing `brkMat_smul`
-- above and the proved `brkC_smul`), and the linearity in the first argument.

end LoopEl

end AffDich
