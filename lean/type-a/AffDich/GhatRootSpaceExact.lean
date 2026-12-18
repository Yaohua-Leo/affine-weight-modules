import AffDich.GhatNormalization

/-!
# M44: the real root space of `ρ_ij(m)` is *exactly* the line `ℂ · E_ij t^m`

Paper l. 279-280 asserts two things about the real root `ρ_ij(m)` of `ĝ`:

> The real root space of `ρ_ij(m)` is **one-dimensional** and is spanned by
> `E_ij t^m`.

M43 (`AffDich/GhatNormalization.lean`) took the **spanning clause as a
definition**: `realRootSpaceGhat N i j hij r` *is* `Submodule.span ℂ {E_ij t^m}`,
and derived from that the nonvanishing of the root space together with the
operational form of one-dimensionality (a submodule of a line is `⊥` or the whole
line).  Its honest boundary records verbatim what was *not* formalized:

> What is *not* formalized is the converse derivation — that the `ĥ`-weight space
> `{x ∈ ĝ : [h, x] = ρ_ij(m)(h) · x ∀ h ∈ ĥ}` of the adjoint action is no larger
> than `ℂ · E_ij t^m`, i.e. that `ĝ` carries no second, independent vector of
> weight `ρ_ij(m)`.  That is a computation on the `Finsupp`-valued matrix part of
> `LoopEl N` (the `d`-component forces the loop degree to be `m`, and the
> `h_0`-components force the matrix part to be a multiple of `E_ij`); it is not
> attempted here.

**This module discharges that converse** — the first and most important item of the
M43 honest boundary.  After this round `realRootSpaceGhat` is not
merely *named* after the paper's root space: it *is* the paper's root space, and
the one-dimensionality of l. 279-280 is a **derived** statement about the
`ĥ`-weight space of the adjoint action rather than a consequence of a definition.

The module is organised in three Parts.

**Part 1 — the computation, in the ambient model.**  Everything happens on
`LoopEl N`, where the bracket is the `Finsupp`-valued `brk` of `eq:loop-bracket`.
Let `x` satisfy the weight condition `[h, x] = μ(h) · x` for all `h ∈ ĥ`.
Evaluating it at the three families of Cartan generators gives, for every loop
degree `m` and every matrix entry `(a, b)`:

* `weight_coeff_eq` at `h = hEl i j`:
  `(ρ_ab(m)(h_ij) - μ(h_ij)) · x.mat m a b = 0`;
* `weight_degree_eq` at `h = dEl`: `((m : ℂ) - μ(d)) · x.mat m a b = 0`;
* `weight_cval_eq` / `weight_dval_eq`: `μ(h_ij) · x.cval = 0` and
  `μ(h_ij) · x.dval = 0`, i.e. the `c`- and `d`-components are killed as soon as
  `μ(h_ij) ≠ 0` (and `ρ_ij(r)(h_ij) = 2 ≠ 0`, `rootFunctionalOnCartan_hEl_self`).

The reduction of the bracket to a pure matrix computation is
`brk_hEl_mat_apply`, whose core is `eMat_diag_comm_apply`: the degree-zero
diagonal generator `hEl i j = E_ii - E_jj` acts on the `(a, b)` entry by the
scalar `ρ_ab(m)(h_ij)` (`eMat_sub_eMat_eq_diagonal` turns `E_ii - E_jj` into a
diagonal matrix, after which `Matrix.diagonal_mul` / `Matrix.mul_diagonal`
reduce the commutator to `f_a B_ab - B_ab f_b`).  The `d`-direction is
`brk_dEl_mat_apply`, and the fact that a pure `c`/`d`-combination is annihilated
by `hEl i j` (`brk_hEl_pure_cd`) lets the `c`- and `d`-components be split off
before the `Finsupp.induction` over the matrix part.

Chaining those, `eq_smul_el_of_brk_eq_rootFunctionalOnCartan` is the ambient
converse: if `x : LoopEl N` satisfies the weight condition for the functional
`ρ_ij(r)`, then `x ∈ ℂ · el i j r`.  Its proof is the one the M43 boundary
sketches: `μ = ρ_ij(r)` gives `μ(h_ij) = 2`, hence `x.cval = x.dval = 0`
(otherwise `x = 0`); a nonzero entry `x.mat m a b` forces `m = r` (the
`d`-direction) and `(a, b) = (i, j)` (the `h_0`-direction, through
`rootFunctional_hEl_ne_two`); every other entry vanishes by the same argument,
so `x.mat` is supported in degree `r` alone and is a multiple of `E_ij` there.

**Part 2 — the derived ambient weight space.**  `weightSpace i j r` is the
`ĥ`-weight space of `ρ_ij(r)` in `LoopEl N`, *defined* as the set of `x` with
`[h, x] = ρ_ij(r)(h) · x` for all `h ∈ ĥ` — this is the space the M43 boundary
speaks of, not the line.  `weightSpace_eq_realRootSpace` proves that it **is** the
line `ℂ · E_ij t^r`, and `eq_bot_or_eq_of_le_weightSpace` records the operational
form of one-dimensionality at that derived space.  Note that no tracelessness
condition is imposed: the statement is a statement about the whole ambient model
`gl_N ⊗ ℂ[t,t⁻¹] ⊕ ℂc ⊕ ℂd`, which is a strengthening of the paper's `ĝ`-level
claim.

**Part 3 — the same over the paper's own algebra `ĝ`.**  `cartanEigenGhat N ↥ĝ μ`
is the repository's `ĝ`-model eigenspace (M42), read with the adjoint action of
`ĝ` on itself, i.e. exactly `{x ∈ ĝ : [h, x] = μ(h) · x ∀ h ∈ ĥ}`.
`cartanEigenGhat_self_eq_realRootSpaceGhat` proves

`cartanEigenGhat N ↥ĝ (ρ_ij(r)) = realRootSpaceGhat N i j hij r`,

so the `ĥ`-weight space of `ρ_ij(r)` inside `ĝ` is precisely M43's line, with
`cartanEigenGhat_self_ne_bot` (it is nonzero) and
`eq_bot_or_eq_of_le_cartanEigenGhat_self` (it has no proper nonzero submodule)
as its one-dimensionality consequences.

**Honest boundary.**

* **The hypothesis `i ≠ j` is the paper's real-root condition and is
  necessary.**  For `i = j` the functional is `ρ_ii(m) = m δ`, the paper's
  *imaginary* root, not a real root; at `m = 0` its weight space contains the whole
  centralizer of `ĥ` in `LoopEl N` (for instance `cEl`) — strictly larger than the
  line `ℂ · E_ii t^m`.  Nothing is claimed for `i = j`.
* **The statements are vacuous for `N ≤ 1`**, where no pair `i ≠ j` exists (the
  same convention as the M38-M43 chain).
* **`ĥ`-semisimplicity is still not assumed.**  This round derives the weight
  space of a *specific* functional; it does not assume, and does not need, that
  the modules under discussion are weight modules.  M42's F3 boundary stands, and
  turning `suppSetGhat` into the paper's `Supp V` (M44 start-list item 2) is not
  attempted here.
* **Only the adjoint action is treated.**  The computation is about `ĝ` acting on
  itself.  The analogous statement for an arbitrary `ĝ`-module `W` is not
  available, and the paper does not need it: l. 279-280 is a statement about the
  algebra.
* **The remaining M44 start-list items are untouched**: Lemma 5.1 on `ĝ` (item 3),
  `ĝ`-simplicity versus ambient simplicity (item 4), the finite-`S` docking
  (item 5), the Coxeter identification of `W_aff` (item 6), the §5.2-§9 assembly
  and Appendix A-B (item 7), the Weyl-strength gap (item 8), and the independent
  decision on the 91 pre-existing module warnings (item 9).
-/

namespace AffDich

namespace LoopEl

variable {N : ℕ}

/-! ## Part 1 — the computation in the ambient model -/

/-! ### The matrix commutator with a degree-zero diagonal generator -/

/-- `E_ii - E_jj` is a diagonal matrix, with its own diagonal entries.  This is
the form in which `Matrix.diagonal_mul` / `Matrix.mul_diagonal` can be applied,
turning the commutator with a diagonal matrix into the entrywise difference
`f_a B_ab - B_ab f_b`. -/
theorem eMat_sub_eMat_eq_diagonal (i j : Fin N) :
    eMat i i - eMat j j
      = Matrix.diagonal (fun t : Fin N => (eMat i i - eMat j j) t t) := by
  ext t u
  rw [Matrix.diagonal_apply]
  by_cases h : t = u
  · rw [ite_eq_left h, h]
  · rw [ite_eq_right h, Matrix.sub_apply, eMat_apply, eMat_apply,
      ite_eq_right (fun hc : t = i ∧ u = i => h (hc.1.trans hc.2.symm)),
      ite_eq_right (fun hc : t = j ∧ u = j => h (hc.1.trans hc.2.symm)), sub_zero]

/-- **The `(a, b)` entry of the commutator with `hEl i j`.**  This is the matrix
core of the whole round: the commutator `[E_ii - E_jj, B]` acts on the `(a, b)`
entry by the scalar `ρ_ab(m)(h_ij)`, where `ρ_ab(m) = rootFunctional a b m` is the
root functional *constructed* in M36.  No loop degree enters: `hEl i j` is
concentrated in degree `0`, so the entry depends only on the diagonal values
`(δ_ai - δ_aj) - (δ_bi - δ_bj)` (`rootFunctional_hEl`). -/
theorem eMat_diag_comm_apply (i j a b : Fin N) (B : Matrix (Fin N) (Fin N) ℂ) (r : ℤ) :
    ((eMat i i - eMat j j) * B - B * (eMat i i - eMat j j)) a b
      = rootFunctional a b r (hEl i j) * B a b := by
  have hD := eMat_sub_eMat_eq_diagonal (N := N) i j
  conv_lhs => rw [hD]
  rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  rw [Matrix.sub_apply, Matrix.sub_apply, eMat_diag_apply, eMat_diag_apply,
    eMat_diag_apply, eMat_diag_apply, rootFunctional_hEl]
  ring

/-! ### The `d`-weighting `Z` -/

/-- **The degree weighting, entrywise**: `Z x m = (m : ℂ) • x.mat m`.  This is the
form in which the `d`-direction of the weight condition is read: `Z` is a
`Finsupp.sum` (`AdNilpotent.Z`), and its value at a single degree is the scalar
`m` times the matrix there. -/
theorem Z_apply (x : LoopEl N) (m : ℤ) : Z x m = (m : ℂ) • x.mat m := by
  have key : ∀ M : ℤ →₀ Matrix (Fin N) (Fin N) ℂ,
      M.sum (fun s B => Finsupp.single s ((s : ℂ) • B)) m = (m : ℂ) • M m := by
    intro M
    refine Finsupp.induction M ?_ ?_
    · simp
    · intro s B M' hs hB ih
      have h1 : ∀ a ∈ (Finsupp.single s B).support ∪ M'.support,
          (fun (r : ℤ) (A : Matrix (Fin N) (Fin N) ℂ) =>
            Finsupp.single r ((r : ℂ) • A)) a 0 = 0 := by
        intro a _; simp
      have h2 : ∀ a ∈ (Finsupp.single s B).support ∪ M'.support,
          ∀ (b₁ b₂ : Matrix (Fin N) (Fin N) ℂ),
          (fun (r : ℤ) (A : Matrix (Fin N) (Fin N) ℂ) =>
            Finsupp.single r ((r : ℂ) • A)) a (b₁ + b₂)
            = (fun (r : ℤ) (A : Matrix (Fin N) (Fin N) ℂ) =>
                Finsupp.single r ((r : ℂ) • A)) a b₁
              + (fun (r : ℤ) (A : Matrix (Fin N) (Fin N) ℂ) =>
                Finsupp.single r ((r : ℂ) • A)) a b₂ := by
        intro a _ b₁ b₂
        show Finsupp.single a ((a : ℂ) • (b₁ + b₂))
            = Finsupp.single a ((a : ℂ) • b₁) + Finsupp.single a ((a : ℂ) • b₂)
        rw [smul_add, Finsupp.single_add]
      rw [Finsupp.sum_add_index h1 h2, Finsupp.add_apply, Finsupp.add_apply,
        Finsupp.sum_single_index (by simp), ih, Finsupp.single_apply]
      by_cases hms : s = m
      · rw [ite_eq_left hms, Finsupp.single_apply, ite_eq_left hms, smul_add, hms]
      · rw [ite_eq_right hms, Finsupp.single_apply, ite_eq_right hms, zero_add, zero_add]
  simpa [Z] using key x.mat

/-- The degree-zero diagonal generator has zero `d`-weighting, `Z (hEl i j) = 0`
— the reason a pure `c`/`d`-combination is annihilated by `hEl i j`. -/
theorem Z_hEl (i j : Fin N) : Z (hEl i j) = 0 := by
  have h := Z_single (N := N) 0 (eMat i i - eMat j j) 0 0
  simpa [hEl] using h

/-! ### The bracket of `hEl i j` with a single loop term -/

/-- `[hEl i j, B t^s]` is concentrated in degree `s`, with matrix part the
commutator `[E_ii - E_jj, B]`; this is M8's `brk_single_single` at degree `0`
and `s`. -/
theorem brk_hEl_elOf (i j : Fin N) (s : ℤ) (B : Matrix (Fin N) (Fin N) ℂ) :
    brk (hEl i j) (elOf s B)
      = ⟨Finsupp.single s ((eMat i i - eMat j j) * B - B * (eMat i i - eMat j j)),
          0, 0⟩ := by
  have h := brk_single_single (N := N) 0 s (eMat i i - eMat j j) B 0 0
  simpa [hEl, elOf] using h

/-- **The `(m, a, b)` entry of `[hEl i j, B t^s]`** — the eigenvalue statement
that drives `weight_coeff_eq`. -/
theorem brk_hEl_elOf_apply (i j : Fin N) (s m : ℤ)
    (B : Matrix (Fin N) (Fin N) ℂ) (a b : Fin N) :
    (brk (hEl i j) (elOf s B)).mat m a b
      = rootFunctional a b m (hEl i j) * ((elOf s B).mat m a b) := by
  rw [brk_hEl_elOf, elOf_mat]
  by_cases hms : m = s
  · rw [hms, Finsupp.single_eq_same, Finsupp.single_eq_same]
    exact eMat_diag_comm_apply i j a b B s
  · rw [Finsupp.single_eq_of_ne hms, Finsupp.single_eq_of_ne hms]
    simp

/-- A pure `c`/`d`-combination is killed by the degree-zero diagonal generator:
`[hEl i j, ⟨0, c, d⟩] = 0`.  Both summands of `brkMat` vanish — the `c`-part
because `brk` never sees the `c`-component of its second argument (`brk_ofC`),
the `d`-part because `Z (hEl i j) = 0`. -/
theorem brk_hEl_pure_cd (i j : Fin N) (c d : ℂ) :
    brk (hEl i j) (⟨0, c, d⟩ : LoopEl N) = 0 := by
  have hsplit : (⟨0, c, d⟩ : LoopEl N) = (⟨0, c, 0⟩ : LoopEl N) + ⟨0, 0, d⟩ := by
    refine LoopEl.ext ?_ ?_ ?_ <;> simp
  rw [hsplit, brk_add_right, brk_ofC, brk_ofD, Z_hEl, smul_zero, neg_zero, zero_add]
  rfl

/-- **The bracket with `hEl i j` depends only on the matrix part**: the `c`- and
`d`-components of the second argument are invisible to it.  This is what reduces
the weight condition at `h_0` to a statement about `Finsupp`-valued matrices. -/
theorem brk_hEl_eq_brk_hEl_mat (i j : Fin N) (x : LoopEl N) :
    brk (hEl i j) x = brk (hEl i j) (⟨x.mat, 0, 0⟩ : LoopEl N) := by
  have hdecomp : x = (⟨x.mat, 0, 0⟩ : LoopEl N) + ⟨0, x.cval, x.dval⟩ := by
    refine LoopEl.ext ?_ ?_ ?_ <;> simp
  conv_lhs => rw [hdecomp]
  rw [brk_add_right, brk_hEl_pure_cd, add_zero]

/-- **The `(m, a, b)` entry of `[hEl i j, x]`**, for arbitrary `x`: the degree-zero
diagonal generator acts diagonally on matrix entries, with eigenvalue
`ρ_ab(m)(h_ij)`.  This is the ambient form of the paper's `[h, x] = ρ(h) · x` at
`h = h_ij`, and the input of `weight_coeff_eq`. -/
theorem brk_hEl_mat_apply (i j : Fin N) (x : LoopEl N) (m : ℤ) (a b : Fin N) :
    (brk (hEl i j) x).mat m a b = rootFunctional a b m (hEl i j) * (x.mat m a b) := by
  rw [brk_hEl_eq_brk_hEl_mat]
  have key : ∀ M : ℤ →₀ Matrix (Fin N) (Fin N) ℂ,
      (brk (hEl i j) (⟨M, 0, 0⟩ : LoopEl N)).mat m a b
        = rootFunctional a b m (hEl i j) * (M m a b) := by
    intro M
    refine Finsupp.induction M ?_ ?_
    · have hb : brk (hEl i j) (⟨0, 0, 0⟩ : LoopEl N) = 0 := brk_hEl_pure_cd i j 0 0
      rw [hb]
      show (0 : ℤ →₀ Matrix (Fin N) (Fin N) ℂ) m a b
          = rootFunctional a b m (hEl i j) * (0 : ℤ →₀ Matrix (Fin N) (Fin N) ℂ) m a b
      simp
    · intro s B M' hs hB ih
      have hd : (⟨Finsupp.single s B + M', 0, 0⟩ : LoopEl N) = elOf s B + ⟨M', 0, 0⟩ := by
        refine LoopEl.ext ?_ ?_ ?_ <;> simp [elOf]
      rw [hd, brk_add_right, add_mat, Finsupp.add_apply, Matrix.add_apply,
        brk_hEl_elOf_apply, ih, Finsupp.add_apply, Matrix.add_apply, mul_add]
      rfl
  exact key x.mat

/-- The `c`-component of `[hEl i j, x]` vanishes: `hEl i j` is concentrated in
degree `0`, so the central summand `r δ_{r+s,0} tr(A_r B_s)` of
`eq:loop-bracket` can only fire at `r = 0`, where it is multiplied by `r = 0`. -/
theorem brk_hEl_cval (i j : Fin N) (x : LoopEl N) : (brk (hEl i j) x).cval = 0 := by
  rw [brk_cval, brkC]
  rw [show (hEl i j).mat = Finsupp.single 0 (eMat i i - eMat j j) from rfl]
  rw [Finsupp.sum_single_index
    (h := fun (r : ℤ) (A : Matrix (Fin N) (Fin N) ℂ) => (r : ℂ) * (A * x.mat (-r)).trace)
    (by simp)]
  simp

/-- The `d`-component of `[hEl i j, x]` vanishes by construction of `brk`. -/
theorem brk_hEl_dval (i j : Fin N) (x : LoopEl N) : (brk (hEl i j) x).dval = 0 := rfl

/-- **The `d`-direction of the weight condition**: `[dEl, x] = Z x` in
degree-weighted form (M8's `brk_dpart_left` at `d = 1`). -/
theorem brk_dEl_eq (x : LoopEl N) : brk dEl x = ⟨Z x, 0, 0⟩ := by
  have h := brk_dpart_left (N := N) (1 : ℂ) x
  simpa [dEl] using h

/-- The `(m, a, b)` entry of `[dEl, x]` is `m · x.mat m a b`: the derivation
`d` weights the loop degree.  This is the input of `weight_degree_eq`. -/
theorem brk_dEl_mat_apply (x : LoopEl N) (m : ℤ) (a b : Fin N) :
    (brk dEl x).mat m a b = (m : ℂ) * (x.mat m a b) := by
  rw [brk_dEl_eq, Z_apply, Matrix.smul_apply, smul_eq_mul]

/-- The central element kills everything from the left (M8's
`brk_cpart_left` at `c = 1`); consequently the `h = cEl` instance of the weight
condition is vacuous, since `ρ_ij(r)(c) = 0`. -/
theorem brk_cEl_eq (x : LoopEl N) : brk cEl x = 0 := by
  have h := brk_cpart_left (N := N) (1 : ℂ) x
  simpa [cEl] using h

/-! ### The root functional at the coroot direction -/

/-- **The normalization `ρ_ij(r)(h_ij) = 2`** — the value that forces the `c`- and
`d`-components of a weight vector to vanish.  This is M36's
`rootFunctionalOnCartan_sl2H` read at `h_ij` (where the loop degree is
irrelevant, because `ρ` kills `c`). -/
theorem rootFunctionalOnCartan_hEl_self (i j : Fin N) (hij : i ≠ j) (r : ℤ) :
    rootFunctionalOnCartan i j r ⟨hEl i j, hEl_mem_cartan i j⟩ = 2 := by
  rw [rootFunctionalOnCartan_apply, rootFunctional_hEl]
  rw [ite_eq_left rfl, ite_eq_right hij, ite_eq_right (fun h : j = i => hij h.symm),
    ite_eq_left rfl]
  norm_num

/-- **`ρ_ab(r)(h_ij) = 2` forces `(a, b) = (i, j)`.**  The value `2` is attained
by the root functional of the root vector itself and by no other matrix entry;
this is what pins the matrix part to the single unit `E_ij`.  For `i = j` the
value `2` is not attained at all, so the hypothesis `i ≠ j` is used. -/
theorem rootFunctional_hEl_ne_two (i j : Fin N) (hij : i ≠ j) (r : ℤ) {a b : Fin N}
    (h : ¬(a = i ∧ b = j)) : rootFunctional a b r (hEl i j) ≠ 2 := by
  rw [rootFunctional_hEl]
  by_cases hai : a = i <;> by_cases haj : a = j <;>
    by_cases hbi : b = i <;> by_cases hbj : b = j <;>
    simp_all <;> norm_num

/-! ### The three coefficient equations of the weight condition -/

/-- **The `h_0`-equation**: for a weight vector `x` of `μ`, every matrix entry is
annihilated by `ρ_ab(m)(h_ij) - μ(h_ij)`. -/
theorem weight_coeff_eq (i j : Fin N) {x : LoopEl N} {μ : LoopEl.cartan N →ₗ[ℂ] ℂ}
    (hx : ∀ h : LoopEl.cartan N, brk (h : LoopEl N) x = μ h • x)
    (m : ℤ) (a b : Fin N) :
    (rootFunctional a b m (hEl i j) - μ ⟨hEl i j, hEl_mem_cartan i j⟩) * (x.mat m a b) = 0 := by
  have h := congrArg (fun y : LoopEl N => y.mat m a b) (hx ⟨hEl i j, hEl_mem_cartan i j⟩)
  rw [brk_hEl_mat_apply] at h
  simp only [smul_mat, Finsupp.smul_apply, Matrix.smul_apply, smul_eq_mul] at h
  rw [sub_mul, sub_eq_zero]
  exact h

/-- **The `d`-equation**: the loop degree of every nonzero matrix entry equals
`μ(d)`. -/
theorem weight_degree_eq {x : LoopEl N} {μ : LoopEl.cartan N →ₗ[ℂ] ℂ}
    (hx : ∀ h : LoopEl.cartan N, brk (h : LoopEl N) x = μ h • x)
    (m : ℤ) (a b : Fin N) :
    ((m : ℂ) - μ ⟨dEl, dEl_mem_cartan⟩) * (x.mat m a b) = 0 := by
  have h := congrArg (fun y : LoopEl N => y.mat m a b) (hx ⟨dEl, dEl_mem_cartan⟩)
  rw [brk_dEl_mat_apply] at h
  simp only [smul_mat, Finsupp.smul_apply, Matrix.smul_apply, smul_eq_mul] at h
  rw [sub_mul, sub_eq_zero]
  exact h

/-- **The `c`-equation**: the `c`-component of a weight vector is killed by
`μ(h_ij)`. -/
theorem weight_cval_eq {x : LoopEl N} {μ : LoopEl.cartan N →ₗ[ℂ] ℂ}
    (hx : ∀ h : LoopEl.cartan N, brk (h : LoopEl N) x = μ h • x) (i j : Fin N) :
    μ ⟨hEl i j, hEl_mem_cartan i j⟩ * x.cval = 0 := by
  have h := congrArg (fun y : LoopEl N => y.cval) (hx ⟨hEl i j, hEl_mem_cartan i j⟩)
  rw [brk_hEl_cval] at h
  simpa [smul_cval] using h.symm

/-- **The `d`-equation**: the `d`-component of a weight vector is killed by
`μ(h_ij)`. -/
theorem weight_dval_eq {x : LoopEl N} {μ : LoopEl.cartan N →ₗ[ℂ] ℂ}
    (hx : ∀ h : LoopEl.cartan N, brk (h : LoopEl N) x = μ h • x) (i j : Fin N) :
    μ ⟨hEl i j, hEl_mem_cartan i j⟩ * x.dval = 0 := by
  have h := congrArg (fun y : LoopEl N => y.dval) (hx ⟨hEl i j, hEl_mem_cartan i j⟩)
  rw [brk_hEl_dval] at h
  simpa [smul_dval] using h.symm

/-! ### The ambient converse -/

/-- **The `ĥ`-weight space of `ρ_ij(r)` is no larger than `ℂ · E_ij t^r`** — the
converse half of paper l. 279-280, in the ambient model and with no tracelessness
hypothesis.

If `x : LoopEl N` satisfies `[h, x] = ρ_ij(r)(h) · x` for every `h ∈ ĥ`, then
`x` is a scalar multiple of `el i j r = E_ij t^r`.  The proof follows the M43
boundary verbatim: `ρ_ij(r)(h_ij) = 2` forces `x.cval = x.dval = 0`
(`weight_cval_eq`, `weight_dval_eq`); a nonzero entry `x.mat m a b` then forces
`m = r` (`weight_degree_eq`, through `rootFunctional_dEl`) and `(a, b) = (i, j)`
(`weight_coeff_eq` together with `rootFunctional_hEl_ne_two`); the same argument
kills every entry of every other degree, so `x.mat` is the single-degree multiple
of `E_ij` that `el i j r` is. -/
theorem eq_smul_el_of_brk_eq_rootFunctionalOnCartan
    (i j : Fin N) (hij : i ≠ j) (r : ℤ) {x : LoopEl N}
    (hx : ∀ h : LoopEl.cartan N, brk (h : LoopEl N) x = rootFunctionalOnCartan i j r h • x) :
    x ∈ Submodule.span ℂ ({el i j r} : Set (LoopEl N)) := by
  by_cases hx0 : x = 0
  · rw [hx0]; exact Submodule.zero_mem _
  have hμ2 : rootFunctionalOnCartan i j r ⟨hEl i j, hEl_mem_cartan i j⟩ = 2 :=
    rootFunctionalOnCartan_hEl_self i j hij r
  have hcval : x.cval = 0 := by
    have h := weight_cval_eq (i := i) (j := j) hx
    rw [hμ2, mul_eq_zero] at h
    exact h.resolve_left two_ne_zero
  have hdval : x.dval = 0 := by
    have h := weight_dval_eq (i := i) (j := j) hx
    rw [hμ2, mul_eq_zero] at h
    exact h.resolve_left two_ne_zero
  by_cases hmat0 : x.mat = 0
  · exact absurd (LoopEl.ext hmat0 hcval hdval) hx0
  obtain ⟨m, hm⟩ : ∃ m : ℤ, x.mat m ≠ 0 := by
    by_contra h
    push Not at h
    exact hmat0 (Finsupp.ext h)
  obtain ⟨a, ha⟩ : ∃ a : Fin N, x.mat m a ≠ 0 := by
    by_contra h
    push Not at h
    exact hm (funext h)
  obtain ⟨b, hb⟩ : ∃ b : Fin N, x.mat m a b ≠ 0 := by
    by_contra h
    push Not at h
    exact ha (funext h)
  have hmr : (m : ℂ) = (r : ℂ) := by
    have h := weight_degree_eq hx m a b
    rw [rootFunctionalOnCartan_apply, rootFunctional_dEl] at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hb)
  have hmr' : m = r := Int.cast_injective hmr
  have hab : a = i ∧ b = j := by
    have h := weight_coeff_eq (i := i) (j := j) hx m a b
    rw [hμ2] at h
    have h2 : rootFunctional a b m (hEl i j) = 2 :=
      sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hb)
    by_contra hc
    exact rootFunctional_hEl_ne_two i j hij m hc h2
  have hsingle : ∀ k l : Fin N, ¬(k = i ∧ l = j) → x.mat m k l = 0 := by
    intro k l hkl
    have h := weight_coeff_eq (i := i) (j := j) hx m k l
    rw [hμ2] at h
    exact (mul_eq_zero.mp h).resolve_left
      (sub_ne_zero.mpr (rootFunctional_hEl_ne_two i j hij m hkl))
  have hmat_eq : x.mat m = (x.mat m i j) • eMat i j := by
    refine Matrix.ext fun k l => ?_
    rw [Matrix.smul_apply, smul_eq_mul, eMat_apply]
    by_cases hkl : k = i ∧ l = j
    · rw [ite_eq_left hkl, mul_one, hkl.1, hkl.2]
    · rw [ite_eq_right hkl, mul_zero]
      exact hsingle k l hkl
  have hsupp : x.mat = Finsupp.single m (x.mat m) := by
    refine Finsupp.ext fun m' => ?_
    by_cases hm' : m' = m
    · rw [hm', Finsupp.single_eq_same]
    · rw [Finsupp.single_eq_of_ne hm']
      refine Matrix.ext fun a' b' => ?_
      have h := weight_degree_eq hx m' a' b'
      rw [rootFunctionalOnCartan_apply, rootFunctional_dEl] at h
      have hne : (m' : ℂ) - (r : ℂ) ≠ 0 := by
        intro hc
        exact hm' ((Int.cast_injective (sub_eq_zero.mp hc)).trans hmr'.symm)
      exact (mul_eq_zero.mp h).resolve_left hne
  have hxmat : x.mat = (x.mat m i j) • (el i j m).mat := by
    have hstep : Finsupp.single m (x.mat m) = (x.mat m i j) • Finsupp.single m (eMat i j) := by
      conv_lhs => rw [hmat_eq]
      rw [← Finsupp.smul_single]
    conv_lhs => rw [hsupp]
    rw [hstep]
    rfl
  have hxeq : x = (x.mat m i j) • el i j m := by
    refine LoopEl.ext ?_ ?_ ?_
    · rw [smul_mat]; exact hxmat
    · show x.cval = ((x.mat m i j) • el i j m).cval
      rw [smul_cval, el_cval, hcval, mul_zero]
    · show x.dval = ((x.mat m i j) • el i j m).dval
      rw [smul_dval, el_dval, hdval, mul_zero]
  rw [Submodule.mem_span_singleton]
  refine ⟨x.mat m i j, ?_⟩
  rw [← hmr']
  exact hxeq.symm

/-! ## Part 2 — the derived ambient weight space -/

/-- **The `ĥ`-weight space of `ρ_ij(r)` in the ambient model.**  This is the
space the M43 honest boundary speaks of, *defined* as the set of `x : LoopEl N`
with `[h, x] = ρ_ij(r)(h) · x` for every `h ∈ ĥ` — not as a line.  It is the
ambient analogue of M42's `cartanEigenGhat` and of M17's `cartanEigen`, with the
Cartan action read through the coercion `ĥ → LoopEl N`. -/
noncomputable def weightSpace (i j : Fin N) (r : ℤ) : Submodule ℂ (LoopEl N) where
  carrier := {x : LoopEl N | ∀ h : LoopEl.cartan N,
    brk (h : LoopEl N) x = rootFunctionalOnCartan i j r h • x}
  add_mem' := fun {x y} hx hy h => by rw [brk_add_right, hx h, hy h, smul_add]
  zero_mem' := fun h => by rw [brk_zero, smul_zero]
  smul_mem' := fun c x hx h => by rw [brk_smul_right, hx h, smul_comm]

/-- Membership in the ambient weight space is the weight condition itself. -/
theorem mem_weightSpace_iff {i j : Fin N} {r : ℤ} {x : LoopEl N} :
    x ∈ weightSpace i j r ↔ ∀ h : LoopEl.cartan N,
      brk (h : LoopEl N) x = rootFunctionalOnCartan i j r h • x := Iff.rfl

/-- **The `ĥ`-weight space of `ρ_ij(r)` *is* the line `ℂ · E_ij t^r`** — the two
halves of paper l. 279-280, now with the spanning clause no longer a definition.
The inclusion `⊇` is the characteristic relation `brk_el_eq_rootFunctional_smul`;
the inclusion `⊆` is `eq_smul_el_of_brk_eq_rootFunctionalOnCartan`, i.e. the
converse the M43 boundary records as unformalized. -/
theorem weightSpace_eq_realRootSpace (i j : Fin N) (hij : i ≠ j) (r : ℤ) :
    weightSpace i j r = realRootSpace (N := N) i j r := by
  refine le_antisymm ?_ ?_
  · intro x hx
    rw [mem_weightSpace_iff] at hx
    exact eq_smul_el_of_brk_eq_rootFunctionalOnCartan i j hij r hx
  · rw [realRootSpace]
    refine Submodule.span_le.mpr ?_
    rintro y (rfl : y = el i j r)
    change ∀ h : LoopEl.cartan N, brk (h : LoopEl N) (el i j r)
      = rootFunctionalOnCartan i j r h • el i j r
    intro h
    exact brk_el_eq_rootFunctional_smul i j r h.2

/-- **The derived ambient weight space is one-dimensional**: it has no proper
nonzero submodule.  Unlike M43's `eq_bot_or_eq_of_le_realRootSpaceGhat`, this is a
statement about the *weight space* `{x : [h, x] = ρ_ij(r)(h) · x ∀ h ∈ ĥ}`, so
`ĝ` carries no second, independent vector of weight `ρ_ij(r)`. -/
theorem eq_bot_or_eq_of_le_weightSpace (i j : Fin N) (hij : i ≠ j) (r : ℤ)
    {S : Submodule ℂ (LoopEl N)} (hS : S ≤ weightSpace i j r) :
    S = ⊥ ∨ S = weightSpace i j r := by
  rw [weightSpace_eq_realRootSpace i j hij r] at hS ⊢
  rw [realRootSpace] at hS ⊢
  exact eq_bot_or_eq_of_le_span_singleton hS

end LoopEl

/-! ## Part 3 — the same over the paper's own algebra `ĝ` -/

section GhatExact

variable {N : ℕ}

/-- **The converse over `ĝ`**: a `ĝ`-element whose `ĥ`-weight is `ρ_ij(r)` lies on
the line `ℂ · E_ij t^r`.  The `ĝ`-bracket of a Cartan element with a `ĝ`-element
is the ambient bracket of the underlying elements, so the ambient computation
`LoopEl.eq_smul_el_of_brk_eq_rootFunctionalOnCartan` applies verbatim to the
underlying `LoopEl N`-element. -/
theorem mem_realRootSpaceGhat_of_weight (i j : Fin N) (hij : i ≠ j) (r : ℤ)
    {x : ↥(LoopEl.ghatLieSubalgebra (N := N))}
    (hx : ∀ h : LoopEl.cartan N,
      ⁅LoopEl.cartanIncl N h, x⁆ = rootFunctionalOnCartan i j r h • x) :
    x ∈ realRootSpaceGhat (N := N) i j hij r := by
  have hx' : ∀ h : LoopEl.cartan N,
      LoopEl.brk (h : LoopEl N) (x : LoopEl N)
        = rootFunctionalOnCartan i j r h • (x : LoopEl N) := by
    intro h
    have h2 := congrArg
      (fun y : ↥(LoopEl.ghatLieSubalgebra (N := N)) => (y : LoopEl N)) (hx h)
    simpa using h2
  have hmem := LoopEl.eq_smul_el_of_brk_eq_rootFunctionalOnCartan i j hij r hx'
  rw [realRootSpaceGhat, Submodule.mem_span_singleton]
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  refine ⟨c, ?_⟩
  apply Subtype.ext
  simpa [sl2EGhat, sl2E] using hc

/-- **The `ĥ`-weight space of `ρ_ij(r)` inside `ĝ` is exactly the real root
space** — paper l. 279-280 with both clauses derived rather than assumed.  The
`⊆` direction is `mem_realRootSpaceGhat_of_weight`; the `⊇` direction is the
characteristic relation `brk_el_eq_rootFunctionalOnCartan_smul_ghat`, which says
the spanning vector is a weight vector and hence, by linearity, so is every
element of the line. -/
theorem cartanEigenGhat_self_eq_realRootSpaceGhat (i j : Fin N) (hij : i ≠ j) (r : ℤ) :
    cartanEigenGhat N ↥(LoopEl.ghatLieSubalgebra (N := N)) (rootFunctionalOnCartan i j r)
      = realRootSpaceGhat (N := N) i j hij r := by
  refine le_antisymm ?_ ?_
  · intro x hx
    refine mem_realRootSpaceGhat_of_weight i j hij r (fun h => ?_)
    have h2 := (mem_cartanEigenGhat.mp hx) h
    simpa only [LieModule.toEnd_apply_apply] using h2
  · rw [realRootSpaceGhat]
    refine Submodule.span_le.mpr ?_
    rintro y (rfl : y = sl2EGhat (N := N) i j hij r)
    change ∀ h : LoopEl.cartan N,
      LieModule.toEnd ℂ ↥(LoopEl.ghatLieSubalgebra (N := N)) ↥(LoopEl.ghatLieSubalgebra (N := N))
          (LoopEl.cartanIncl N h) (sl2EGhat (N := N) i j hij r)
        = rootFunctionalOnCartan i j r h • sl2EGhat (N := N) i j hij r
    intro h
    rw [LieModule.toEnd_apply_apply]
    simpa only [sl2EGhat, sl2E] using brk_el_eq_rootFunctionalOnCartan_smul_ghat i j hij r h

/-- Membership in the `ĝ`-weight space of `ρ_ij(r)` is membership in the real
root space: the two conditions coincide, by
`cartanEigenGhat_self_eq_realRootSpaceGhat`. -/
theorem mem_cartanEigenGhat_self_iff (i j : Fin N) (hij : i ≠ j) (r : ℤ)
    {x : ↥(LoopEl.ghatLieSubalgebra (N := N))} :
    x ∈ cartanEigenGhat N ↥(LoopEl.ghatLieSubalgebra (N := N)) (rootFunctionalOnCartan i j r)
      ↔ x ∈ realRootSpaceGhat (N := N) i j hij r := by
  rw [cartanEigenGhat_self_eq_realRootSpaceGhat i j hij r]

/-- **The `ĝ`-weight space of a real root is nonzero** — the non-vacuous half of
paper l. 279-280, at the derived space. -/
theorem cartanEigenGhat_self_ne_bot (i j : Fin N) (hij : i ≠ j) (r : ℤ) :
    cartanEigenGhat N ↥(LoopEl.ghatLieSubalgebra (N := N)) (rootFunctionalOnCartan i j r)
      ≠ ⊥ := by
  rw [cartanEigenGhat_self_eq_realRootSpaceGhat i j hij r]
  exact realRootSpaceGhat_ne_bot i j hij r

/-- **The `ĝ`-weight space of a real root is one-dimensional**, in the
operational form: it has no proper nonzero submodule.  This is M43's
`eq_bot_or_eq_of_le_realRootSpaceGhat` transported to the derived space, and it is
the exact statement the M43 honest boundary recorded as missing. -/
theorem eq_bot_or_eq_of_le_cartanEigenGhat_self (i j : Fin N) (hij : i ≠ j) (r : ℤ)
    {S : Submodule ℂ ↥(LoopEl.ghatLieSubalgebra (N := N))}
    (hS : S ≤ cartanEigenGhat N ↥(LoopEl.ghatLieSubalgebra (N := N))
      (rootFunctionalOnCartan i j r)) :
    S = ⊥ ∨ S = cartanEigenGhat N ↥(LoopEl.ghatLieSubalgebra (N := N))
      (rootFunctionalOnCartan i j r) := by
  rw [cartanEigenGhat_self_eq_realRootSpaceGhat i j hij r] at hS ⊢
  exact eq_bot_or_eq_of_le_realRootSpaceGhat i j hij r hS

/-- **The `ĝ`-weight space of a real root has `ℂ`-dimension one** — the literal
reading of "one-dimensional" in paper l. 279-280, now that the space is derived
rather than defined.  It follows from the equality with the line
`ℂ · E_ij t^r` and the nonvanishing of the spanning vector. -/
theorem finrank_cartanEigenGhat_self (i j : Fin N) (hij : i ≠ j) (r : ℤ) :
    Module.finrank ℂ (cartanEigenGhat N ↥(LoopEl.ghatLieSubalgebra (N := N))
      (rootFunctionalOnCartan i j r)) = 1 := by
  rw [cartanEigenGhat_self_eq_realRootSpaceGhat i j hij r, realRootSpaceGhat]
  exact finrank_span_singleton (sl2EGhat_ne_zero i j hij r)

end GhatExact

end AffDich
