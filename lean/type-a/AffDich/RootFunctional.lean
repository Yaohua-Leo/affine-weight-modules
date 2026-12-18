import AffDich.Sl2PaperInst
import AffDich.WeightInstance
import AffDich.Sl2Inst

/-!
# M36: the `ĥ`-dual of the basis root vectors, and the ambient-model landing

The section-5 machine (`AffDich.Sl2CR`, `Sl2CRcomp`, `Sl2CRdec`, `Sl2Lem52`)
and the M35 bridge `AffDich.Sl2PaperInst` take the Cartan eigen-functional of
a root vector *as a hypothesis*: `AffDich.root_vector_eigen_shift` (M17) and
`AffDich.hshift_root` (M20) both carry

`hρ : ∀ h : ĥ, ⁅h.val, el a b r⁆ = ρ h • el a b r`,

and `AffDich.WeightSpace`'s header recorded the construction of `ρ` — its
values on the Cartan generators follow from M12's `brk_hEl_el`,
`brk_hEl_cEl`, `brk_hEl_dEl` by linear extension over the span `ĥ` — as
instantiation work outside that module.  This module performs that
construction, and then lands the §5 eigenvalue theory at the ambient model.

**Deliverable 1 — the `ĥ`-dual (the characteristic relation, hypothesis-free).**

* `rootFunctional a b r` — the root functional of the basis root vector
  `x_{ab}(r) = el a b r`, i.e. the affine root `ε_a - ε_b + r δ` written as a
  linear functional on the *whole* ambient model (degree-zero diagonal
  coefficient in positions `a`, `b`, plus `r` times the `d`-coefficient);
* `rootFunctionalOnCartan a b r` — its restriction to `ĥ = LoopEl.cartan N`,
  the paper's `γ ∈ ĥ*`;
* `brk_el_eq_rootFunctional_smul` — **the characteristic relation**
  `[y, el a b r] = ρ_{ab}(r)(y) · el a b r` for every `y ∈ ĥ`, by span
  induction over the Cartan generators.  This discharges the `hρ` hypothesis
  of M17/M20 at the ambient model;
* `rootFunctionalOnCartan_sl2H` — the normalization `γ(h_γ) = 2`, which is
  what makes the constructed functional the one the §5 machine expects;
* `hshift_root_ambient` — M20's `hshift_root` with `hρ` discharged, i.e. the
  root-vector shift property in the per-generator shape consumed by
  `single_coset_gen` (M13) and `dense_reach`/`dense_support` (M14) — the
  "docking of the weight space's scalar function with the `ĥ`-dual" that
  STATUS round 50 recorded as the remaining environment-model item.  It is
  the *per-generator* shape, not yet the literal hypothesis of those two
  theorems: they take a `Q`-indexed family `shift : Q →+ (ĥ →ₗ ℂ)` over a set
  of generators that must span `L`, so exhibiting that homomorphism and the
  spanning hypothesis are two further steps, not done here.

**Deliverable 2 — the ambient-model landing of §5.1/Corollary 5.3.**

* `el_iterate_mem_cartanEigen` — the iterated shift
  `(x_γ)^q v ∈ V_{μ + qγ}`;
* `sl2_ambient_weight_integral` — **the paper's `m_γ ∈ ℤ`** at the ambient
  model: for `0 ≠ v ∈ V_μ` with `U(𝔰_γ)v` finite-dimensional, the eigenvalue
  `μ(h_γ)` of the coroot is an integer;
* `cartanEigen_reflected_ne_bot` — **the paper's `s_γ μ ∈ Supp V`**: the
  reflected weight `μ - m_γ γ` is again a support weight.  This is the
  reflected-weight clause of Lemma 5.2 (l. 1036-1037) *for a single
  reflection*, the clause open since M30;
* `sl2_ambient_finite_part_integral` and `sl2_ambient_level_integral` — the
  two integrality clauses of Corollary 5.3 (l. 1090-1100): the finite part
  `p_i - p_j ∈ ℤ` and the level `k = μ(c) ∈ ℤ`.

**Honest boundary.**

* The finite-dimensionality of `U(𝔰_γ)v` (paper Lemma 5.1, l. 999-1018) is
  **not** discharged here.  The paper obtains it from pointwise local
  nilpotence of real-root operators, which follows from `I(V) = ∅` via
  Lemma 3.1 / Theorem 3.2; that derivation is not formalized.  Every target
  below that uses it therefore carries it as an explicit hypothesis
  `hfd : FiniteDimensional ℂ (cyclicSpan ...)`, exactly as M34/M35 do.
* The affine Weyl group `W_aff` is **not** constructed as a group: only the
  individual reflections are handled (`cartanEigen_reflected_ne_bot`).  The
  paper's `W_aff Supp V = Supp V` follows from the single-reflection statement
  because `s_γ` is an involution and the real reflections generate `W_aff`;
  neither of those two steps is formalized here.
* The paper's Corollary 5.3 asserts the integrality clauses for every finite
  part of every support weight; the targets below state them for the pairs
  `(i, j)` with `i ≠ j` present in the model, with the finite-dimensionality
  hypotheses of the relevant cyclic spans.
-/

namespace AffDich

section RootFunctional

variable {N : ℕ}

/-! ### The `ĥ`-dual of the basis root vectors -/

/-- The `a`-th diagonal coefficient at loop-degree `0`: `x ↦ (x.mat 0) a a`.
For a degree-zero diagonal loop element this is the `a`-th entry of its
diagonal; it is the coordinate in which the finite part `ε_a` of a root is
read off. -/
noncomputable def diagCoeff (a : Fin N) : LoopEl N →ₗ[ℂ] ℂ where
  toFun x := (x.mat 0) a a
  map_add' x y := by
    rw [LoopEl.add_mat, Finsupp.add_apply]
    rfl
  map_smul' c x := by
    rw [LoopEl.smul_mat, Finsupp.smul_apply]
    rfl

/-- The `d`-coefficient functional `x ↦ x.dval`; it reads off the `δ`-part of
an affine root. -/
noncomputable def dCoeff (N : ℕ) : LoopEl N →ₗ[ℂ] ℂ where
  toFun x := x.dval
  map_add' x y := by rw [LoopEl.add_dval]
  map_smul' c x := by simp [LoopEl.smul_dval]

/-- **The root functional of the basis root vector `el a b r`.**  The affine
root `ε_a - ε_b + r δ` of the paper, written as a linear functional on the
whole ambient model: `ε_a - ε_b` is read off the degree-zero diagonal
coefficient (`diagCoeff`), `δ` is the `d`-coefficient (`dCoeff`), and the
`c`-coefficient is not seen (`δ(c) = 0`).

Restricted to `ĥ` this is the paper's `γ ∈ ĥ*`; see
`rootFunctionalOnCartan`. -/
noncomputable def rootFunctional (a b : Fin N) (r : ℤ) : LoopEl N →ₗ[ℂ] ℂ :=
  diagCoeff a - diagCoeff b + (r : ℂ) • dCoeff N

/-- The root functional of `el a b r` restricted to the Cartan subalgebra
`ĥ = LoopEl.cartan N` — the paper's `γ ∈ ĥ*`. -/
noncomputable def rootFunctionalOnCartan (a b : Fin N) (r : ℤ) :
    LoopEl.cartan N →ₗ[ℂ] ℂ :=
  (rootFunctional a b r).comp (LoopEl.cartan N).subtype

/-- The explicit formula for the root functional. -/
theorem rootFunctional_apply (a b : Fin N) (r : ℤ) (x : LoopEl N) :
    rootFunctional a b r x = (x.mat 0) a a - (x.mat 0) b b + (r : ℂ) * x.dval := rfl

/-- The root functional of the opposite root vector is the negative:
`ρ_{ba}(-r) = -ρ_{ab}(r)`.  In the paper's notation, the root of the lowering
operator `f_γ` is `-γ`. -/
theorem rootFunctional_swap (a b : Fin N) (r : ℤ) :
    rootFunctional (N := N) b a (-r) = -rootFunctional a b r := by
  ext x
  rw [LinearMap.neg_apply, rootFunctional_apply, rootFunctional_apply]
  push_cast
  ring

/-- `rootFunctionalOnCartan` is the restriction of `rootFunctional` to `ĥ`. -/
theorem rootFunctionalOnCartan_apply (a b : Fin N) (r : ℤ)
    (h : LoopEl.cartan N) :
    rootFunctionalOnCartan a b r h = rootFunctional a b r (h : LoopEl N) := rfl

/-- The reflected root functional: `ρ_{ba}(-r) = -ρ_{ab}(r)` on the Cartan. -/
theorem rootFunctionalOnCartan_swap (a b : Fin N) (r : ℤ) :
    rootFunctionalOnCartan (N := N) b a (-r) = -rootFunctionalOnCartan a b r := by
  ext h
  show rootFunctional b a (-r) (h : LoopEl N) = -(rootFunctional a b r (h : LoopEl N))
  rw [rootFunctional_swap, LinearMap.neg_apply]

/-! ### The values on the Cartan generators -/

/-- `eMat i i` read on the diagonal: `(E_ii)_{aa} = δ_{ai}`. -/
theorem eMat_diag_apply (i a : Fin N) : eMat i i a a = if a = i then (1 : ℂ) else 0 := by
  rw [eMat_apply]
  simp only [and_self]

/-- The root functional on the Cartan generator `hEl i j = E_ii - E_jj` is
`(δ_ai - δ_aj) - (δ_bi - δ_bj)`, i.e. the finite root `ε_a - ε_b` in
coordinates (the `d`-coefficient of `hEl i j` is zero). -/
theorem rootFunctional_hEl (a b i j : Fin N) (r : ℤ) :
    rootFunctional a b r (LoopEl.hEl i j)
      = (((if a = i then (1 : ℂ) else 0) - (if a = j then (1 : ℂ) else 0))
          - ((if b = i then (1 : ℂ) else 0) - (if b = j then (1 : ℂ) else 0))) := by
  rw [rootFunctional_apply]
  have hm : (LoopEl.hEl i j).mat = Finsupp.single 0 (eMat i i - eMat j j) := rfl
  have hd : (LoopEl.hEl i j).dval = 0 := rfl
  rw [hm, hd, mul_zero, add_zero, Finsupp.single_eq_same]
  rw [show (eMat i i - eMat j j) a a = eMat i i a a - eMat j j a a from rfl,
    show (eMat i i - eMat j j) b b = eMat i i b b - eMat j j b b from rfl,
    eMat_diag_apply, eMat_diag_apply, eMat_diag_apply, eMat_diag_apply]

/-- The root functional kills the central element `c` (as it must: `c` is
central, so `[c, x] = 0` for every `x`). -/
theorem rootFunctional_cEl (a b : Fin N) (r : ℤ) :
    rootFunctional a b r LoopEl.cEl = 0 := by
  rw [rootFunctional_apply]
  rw [show ((LoopEl.cEl : LoopEl N).mat) = 0 from rfl,
    show ((LoopEl.cEl : LoopEl N).dval) = 0 from rfl]
  simp

/-- The root functional on the derivation `d` is the loop degree: `δ(d) = 1`,
so `(ε_a - ε_b + rδ)(d) = r`. -/
theorem rootFunctional_dEl (a b : Fin N) (r : ℤ) :
    rootFunctional a b r LoopEl.dEl = (r : ℂ) := by
  rw [rootFunctional_apply]
  rw [show ((LoopEl.dEl : LoopEl N).mat) = 0 from rfl,
    show ((LoopEl.dEl : LoopEl N).dval) = 1 from rfl]
  simp

/-- `[d, E_ab t^r] = r E_ab t^r` in scalar-multiple form (from M3's
`brk_dEl_el`). -/
theorem brk_dEl_el_eq_smul (a b : Fin N) (r : ℤ) :
    LoopEl.brk LoopEl.dEl (LoopEl.el a b r) = (r : ℂ) • LoopEl.el a b r := by
  rw [LoopEl.brk_dEl_el]
  refine LoopEl.ext ?_ ?_ ?_
  · show Finsupp.single r ((r : ℂ) • eMat a b) = ((r : ℂ) • LoopEl.el a b r).mat
    rw [LoopEl.smul_mat, LoopEl.el_mat, Finsupp.smul_single]
  · show (0 : ℂ) = ((r : ℂ) • LoopEl.el a b r).cval
    rw [LoopEl.smul_cval, LoopEl.el_cval, mul_zero]
  · show (0 : ℂ) = ((r : ℂ) • LoopEl.el a b r).dval
    rw [LoopEl.smul_dval, LoopEl.el_dval, mul_zero]

/-! ### The characteristic relation (the `hρ` hypothesis, discharged) -/

/-- **The characteristic relation at the ambient model** (paper §2; the
relation is read off the root grading l. 283-291 together with l. 279-280, and
is *used* at l. 338-345).  For every element `y` of the Cartan subalgebra
`ĥ` and every basis root vector `x_γ = el a b r`,

`[y, x_γ] = ρ_γ(y) · x_γ`

with `ρ_γ = rootFunctional a b r` *constructed*, not assumed.  The proof is a
span induction over the three families of Cartan generators: `hEl i j` uses
M12's `brk_hEl_el` together with `rootFunctional_hEl`, `cEl` uses its
centrality, `dEl` uses M3's `brk_dEl_el` together with `rootFunctional_dEl`,
and the two inductive steps use additivity and `ℂ`-homogeneity of `brk` in
the left slot. -/
theorem brk_el_eq_rootFunctional_smul (a b : Fin N) (r : ℤ) {y : LoopEl N}
    (hy : y ∈ LoopEl.cartan N) :
    LoopEl.brk y (LoopEl.el a b r) = rootFunctional a b r y • LoopEl.el a b r := by
  induction hy using Submodule.span_induction with
  | mem u hu =>
    rcases hu with ⟨p, rfl⟩ | rfl | rfl
    · rw [LoopEl.brk_hEl_el, rootFunctional_hEl]
    · rw [LoopEl.brk_cEl_left, rootFunctional_cEl, zero_smul]
    · rw [brk_dEl_el_eq_smul, rootFunctional_dEl]
  | zero => rw [LoopEl.brk_zero_left, map_zero, zero_smul]
  | add y₁ y₂ _ _ ih1 ih2 =>
    rw [LoopEl.brk_add_left, ih1, ih2, ← add_smul, map_add]
  | smul c y₁ _ ih =>
    rw [LoopEl.brk_smul_left, ih, ← mul_smul, map_smul, smul_eq_mul]

/-- The characteristic relation in the form in which M17/M20 consume it: the
eigen-functional of `el a b r` on the Cartan, as an equation for
subtype-valued Cartan elements. -/
theorem brk_el_eq_rootFunctionalOnCartan_smul (a b : Fin N) (r : ℤ)
    (h : LoopEl.cartan N) :
    ⁅(h : LoopEl N), LoopEl.el a b r⁆ = rootFunctionalOnCartan a b r h • LoopEl.el a b r := by
  rw [LoopEl.bracket_eq_brk]
  exact brk_el_eq_rootFunctional_smul a b r h.2

/-- **The normalization `γ(h_γ) = 2`.**  The coroot `h_γ = α^∨ + r c` of the
standard `sl₂`-triple of `el i j r` pairs with the root functional of the
raising operator to `2` — the value that makes the constructed functional the
one the §5 machine (`Sl2Rels`, `sl2H`) expects.  Note it is independent of the
loop degree `r`, because the root functional kills `c`. -/
theorem rootFunctionalOnCartan_sl2H (i j : Fin N) (r : ℤ) (hij : i ≠ j) :
    rootFunctionalOnCartan i j r ⟨sl2H i j r, sl2H_mem_cartan i j r⟩ = 2 := by
  show rootFunctional i j r (sl2H i j r) = 2
  rw [sl2H, map_add, map_smul, rootFunctional_hEl,
    rootFunctional_cEl, smul_zero, add_zero]
  have h1 : (if i = i then (1 : ℂ) else 0) = 1 := ite_eq_left rfl
  have h2 : (if i = j then (1 : ℂ) else 0) = 0 := ite_eq_right hij
  have h3 : (if j = i then (1 : ℂ) else 0) = 0 := ite_eq_right (fun h => hij h.symm)
  have h4 : (if j = j then (1 : ℂ) else 0) = 1 := ite_eq_left rfl
  rw [h1, h2, h3, h4]
  norm_num

/-- The root functional of the lowering operator of the triple of
`el i j r`: `f_γ = sl2F i j r = el j i (-r)` has root `-γ`, so it pairs with
the coroot to `-2`. -/
theorem rootFunctionalOnCartan_sl2F (i j : Fin N) (r : ℤ) (hij : i ≠ j) :
    rootFunctionalOnCartan j i (-r) ⟨sl2H i j r, sl2H_mem_cartan i j r⟩ = -2 := by
  rw [rootFunctionalOnCartan_swap, LinearMap.neg_apply, rootFunctionalOnCartan_sl2H i j r hij]

end RootFunctional

/-! ### The ambient-model landing -/

section Ambient

variable {N : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
  [LieRingModule (LoopEl N) W] [LieModule ℂ (LoopEl N) W]

/-- **The root-vector shift property, hypothesis-free** (paper §2, the
computation driving Lemma 2.1).  This is M20's `AffDich.hshift_root` with the
eigen-functional hypothesis `hρ` discharged by
`AffDich.brk_el_eq_rootFunctionalOnCartan_smul`; the weight shift is now
explicit, namely by the constructed affine root `ρ_{ab}(r)`.

This is the per-generator shape consumed by `single_coset_gen` (M13) and
`dense_reach`/`dense_support` (M14) — the "docking of the weight space's
scalar function with the `ĥ`-dual".  It is not yet the literal hypothesis of
those theorems: they take a `Q`-indexed family `shift : Q →+ (ĥ →ₗ ℂ)` over a
set of generators that must span `L`, so the shift homomorphism and the
spanning hypothesis are still to be supplied. -/
theorem hshift_root_ambient (a b : Fin N) (r : ℤ)
    (μ : LoopEl.cartan N →ₗ[ℂ] ℂ) :
    Submodule.map (LieModule.toEnd ℂ (LoopEl N) W (LoopEl.el a b r)) (cartanEigen N W μ)
      ≤ cartanEigen N W (μ + rootFunctionalOnCartan a b r) :=
  hshift_root a b r (rootFunctionalOnCartan a b r)
    (fun h => brk_el_eq_rootFunctionalOnCartan_smul a b r h) μ

/-- The pointwise form of `hshift_root_ambient`: a weight vector of weight
`μ` is carried by `el a b r` to a weight vector of weight `μ + ρ_{ab}(r)`. -/
theorem root_vector_eigen_shift_ambient (a b : Fin N) (r : ℤ)
    (μ : LoopEl.cartan N →ₗ[ℂ] ℂ) {v : W} (hv : v ∈ cartanEigen N W μ) :
    LieModule.toEnd ℂ (LoopEl N) W (LoopEl.el a b r) v
      ∈ cartanEigen N W (μ + rootFunctionalOnCartan a b r) :=
  hshift_root_ambient a b r μ (Submodule.mem_map_of_mem hv)

/-- **The iterated shift**: `(x_γ)^q` carries the `μ`-eigenspace into the
`(μ + qγ)`-eigenspace.  This is the ambient-model form of the paper's
`f_γ^r : V_μ → V_{μ - rγ}` (l. 1027) and `e_γ^r : V_μ → V_{μ + rγ}`
(l. 1033). -/
theorem el_iterate_mem_cartanEigen (a b : Fin N) (r : ℤ)
    (μ : LoopEl.cartan N →ₗ[ℂ] ℂ) {v : W} (hv : v ∈ cartanEigen N W μ) (q : ℕ) :
    ((LieModule.toEnd ℂ (LoopEl N) W (LoopEl.el a b r))^[q]) v
      ∈ cartanEigen N W (μ + (q : ℂ) • rootFunctionalOnCartan a b r) := by
  induction q with
  | zero =>
    rw [Function.iterate_zero_apply, Nat.cast_zero, zero_smul, add_zero]
    exact hv
  | succ q ih =>
    rw [Function.iterate_succ_apply']
    have h1 := hshift_root_ambient a b r
      (μ + (q : ℂ) • rootFunctionalOnCartan a b r) (Submodule.mem_map_of_mem ih)
    convert h1 using 1
    push_cast
    rw [add_smul, one_smul]
    abel_nf

/-- **The paper's `m_γ ∈ ℤ` at the ambient model.**  Let `γ = ρ_ij(r)` be a
real root (`i ≠ j`), let `0 ≠ v ∈ V_μ` be a weight vector, and suppose the
cyclic `sl₂`-module `U(𝔰_γ)v` is finite-dimensional (paper Lemma 5.1).  Then
the eigenvalue of the coroot `h_γ = α^∨ + r c` on `V_μ` is an integer:

`m_γ = μ(h_γ) ∈ ℤ`.

This is M35's `AffDich.sl2_cyclicSpan_lemma52` applied to the concrete
standard triple `sl2E i j r`, `sl2F i j r`, `sl2H i j r` (M23's
`sl2Rels_triple`), with the weight equation supplied by the ambient
`cartanEigen` membership (`mem_cartanEigen`).  It is the docking of the
weight space's scalar function `χ = μ` with the `ĥ`-dual recorded as missing
in STATUS round 50.

The finite-dimensionality of `U(𝔰_γ)v` is **not** discharged here (see the
module header): it is the paper's own Lemma 5.1 hypothesis, passed through. -/
theorem sl2_ambient_weight_integral (i j : Fin N) (hij : i ≠ j) (r : ℤ)
    (μ : LoopEl.cartan N →ₗ[ℂ] ℂ) {v : W}
    (hv : v ∈ cartanEigen N W μ) (hvne : v ≠ 0)
    (hfd : FiniteDimensional ℂ (cyclicSpan
      (LieModule.toEnd ℂ (LoopEl N) W (sl2E i j r))
      (LieModule.toEnd ℂ (LoopEl N) W (sl2F i j r)) v)) :
    ∃ z : ℤ, μ ⟨sl2H i j r, sl2H_mem_cartan i j r⟩ = (z : ℂ) := by
  have hweight : LieModule.toEnd ℂ (LoopEl N) W (sl2H i j r) v
      = (μ ⟨sl2H i j r, sl2H_mem_cartan i j r⟩) • v :=
    mem_cartanEigen.mp hv ⟨sl2H i j r, sl2H_mem_cartan i j r⟩
  obtain ⟨z, hz, -⟩ := sl2_cyclicSpan_lemma52
    (LieModule.toEnd ℂ (LoopEl N) W (sl2E i j r))
    (LieModule.toEnd ℂ (LoopEl N) W (sl2F i j r))
    (LieModule.toEnd ℂ (LoopEl N) W (sl2H i j r))
    (sl2Rels_triple i j r hij) (w := v) hweight hfd (w_mem_cyclicSpan _ _ v) hvne hweight
  exact ⟨z, hz⟩

/-- **The reflected weight is a support weight** (paper Lemma 5.2, final
clause, l. 1036-1037).  With `γ = ρ_ij(r)` real, `0 ≠ v ∈ V_μ` and
`U(𝔰_γ)v` finite-dimensional, the reflected weight

`s_γ μ = μ - m_γ γ`,  `m_γ = μ(h_γ)`,

again carries a nonzero weight space: `cartanEigen N W (s_γ μ) ≠ ⊥`.

The proof is the paper's: `m_γ = z`, `0 ≤ z`, and the two non-vanishing
clauses are all obtained in ONE application of M35's `sl2_cyclicSpan_lemma52`
(which supplies a nonzero vector in the reflected eigenspace — `f_γ^z v`
when `0 ≤ z`, `e_γ^{-z} v` when `z ≤ 0` — and lands it there via the iterated
shift `el_iterate_mem_cartanEigen`, the root of the lowering operator being
`-γ`, i.e. `rootFunctionalOnCartan_swap`).  The integrality of `m_γ` is
packaged separately as `sl2_ambient_weight_integral`, which this target does
NOT depend on: the two share only the M35 lemma as common producer.

This closes, for a single real reflection, the reflected-weight clause of
Lemma 5.2 that has been open since M30.  The group-theoretic statement
`W_aff Supp V = Supp V` is not formalized: it needs `s_γ` to be an involution
and `W_aff` to be generated by the real reflections, neither of which is
built here. -/
theorem cartanEigen_reflected_ne_bot (i j : Fin N) (hij : i ≠ j) (r : ℤ)
    (μ : LoopEl.cartan N →ₗ[ℂ] ℂ) {v : W}
    (hv : v ∈ cartanEigen N W μ) (hvne : v ≠ 0)
    (hfd : FiniteDimensional ℂ (cyclicSpan
      (LieModule.toEnd ℂ (LoopEl N) W (sl2E i j r))
      (LieModule.toEnd ℂ (LoopEl N) W (sl2F i j r)) v)) :
    cartanEigen N W
      (μ - (μ ⟨sl2H i j r, sl2H_mem_cartan i j r⟩) • rootFunctionalOnCartan i j r)
      ≠ ⊥ := by
  have hweight : LieModule.toEnd ℂ (LoopEl N) W (sl2H i j r) v
      = (μ ⟨sl2H i j r, sl2H_mem_cartan i j r⟩) • v :=
    mem_cartanEigen.mp hv ⟨sl2H i j r, sl2H_mem_cartan i j r⟩
  obtain ⟨z, hz, hzlow, hzup⟩ := sl2_cyclicSpan_lemma52
    (LieModule.toEnd ℂ (LoopEl N) W (sl2E i j r))
    (LieModule.toEnd ℂ (LoopEl N) W (sl2F i j r))
    (LieModule.toEnd ℂ (LoopEl N) W (sl2H i j r))
    (sl2Rels_triple i j r hij) (w := v) hweight hfd (w_mem_cyclicSpan _ _ v) hvne hweight
  rcases le_total (0 : ℤ) z with hz0 | hz0
  · -- `0 ≤ z`: use the lowering operator, `f_γ^z v ≠ 0`
    have hzq : ((z.toNat : ℕ) : ℤ) = z := Int.toNat_of_nonneg hz0
    have hqc : ((z.toNat : ℕ) : ℂ) = (z : ℂ) := by exact_mod_cast hzq
    have hne := hzlow hz0 z.toNat (le_of_eq hzq)
    have hmem := el_iterate_mem_cartanEigen (a := j) (b := i) (r := -r) (μ := μ) hv z.toNat
    have h2 : μ + ((z.toNat : ℕ) : ℂ) • rootFunctionalOnCartan j i (-r)
        = μ - (μ ⟨sl2H i j r, sl2H_mem_cartan i j r⟩) • rootFunctionalOnCartan i j r := by
      rw [rootFunctionalOnCartan_swap, hqc, ← hz, smul_neg, sub_eq_add_neg]
    rw [h2] at hmem
    intro hbot
    rw [hbot] at hmem
    exact hne ((Submodule.mem_bot ℂ).mp hmem)
  · -- `z ≤ 0`: use the raising operator, `e_γ^{-z} v ≠ 0`
    have hzq : (((-z).toNat : ℕ) : ℤ) = -z := Int.toNat_of_nonneg (neg_nonneg.mpr hz0)
    have hqc : (((-z).toNat : ℕ) : ℂ) = -(z : ℂ) := by exact_mod_cast hzq
    have hne := hzup hz0 (-z).toNat (le_of_eq hzq)
    have hmem := el_iterate_mem_cartanEigen (a := i) (b := j) (r := r) (μ := μ) hv (-z).toNat
    have h2 : μ + (((-z).toNat : ℕ) : ℂ) • rootFunctionalOnCartan i j r
        = μ - (μ ⟨sl2H i j r, sl2H_mem_cartan i j r⟩) • rootFunctionalOnCartan i j r := by
      rw [hqc, ← hz, neg_smul, sub_eq_add_neg]
    rw [h2] at hmem
    intro hbot
    rw [hbot] at hmem
    exact hne ((Submodule.mem_bot ℂ).mp hmem)

/-- **The finite part is integral** (paper Corollary 5.3,
`eq:all-real-finite-integrality`, l. 1090-1093).  For the mode-zero real root
`γ = ε_i - ε_j` (`r = 0`), the weight of the coroot `h_γ = hEl i j = E_ii -
E_jj` is an integer:

`p_i - p_j = μ(hEl i j) ∈ ℤ`.

This is `sl2_ambient_weight_integral` with `r = 0`, together with
`sl2H i j 0 = hEl i j`. -/
theorem sl2_ambient_finite_part_integral (i j : Fin N) (hij : i ≠ j)
    (μ : LoopEl.cartan N →ₗ[ℂ] ℂ) {v : W}
    (hv : v ∈ cartanEigen N W μ) (hvne : v ≠ 0)
    (hfd : FiniteDimensional ℂ (cyclicSpan
      (LieModule.toEnd ℂ (LoopEl N) W (sl2E i j 0))
      (LieModule.toEnd ℂ (LoopEl N) W (sl2F i j 0)) v)) :
    ∃ z : ℤ, μ ⟨LoopEl.hEl i j, LoopEl.hEl_mem_cartan i j⟩ = (z : ℂ) := by
  have h : (⟨sl2H i j 0, sl2H_mem_cartan i j 0⟩ : LoopEl.cartan N)
      = ⟨LoopEl.hEl i j, LoopEl.hEl_mem_cartan i j⟩ := by
    apply Subtype.ext
    show sl2H i j 0 = LoopEl.hEl i j
    rw [sl2H]
    push_cast
    rw [zero_smul, add_zero]
  rw [← h]
  exact sl2_ambient_weight_integral i j hij 0 μ hv hvne hfd

/-- **The level is integral** (paper Corollary 5.3,
`eq:all-real-integral-level`, l. 1094-1100).  With `0 ≠ v ∈ V_μ` and both
cyclic spans `U(𝔰_{ε_i-ε_j})v` and `U(𝔰_{ε_i-ε_j+δ})v` finite-dimensional,
the central level

`k = μ(c) ∈ ℤ`

is an integer.  Indeed `h_{γ} - h_{γ'} = (α^∨ + c) - α^∨ = c` for
`γ = ε_i - ε_j + δ` and `γ' = ε_i - ε_j`, and both coroot eigenvalues are
integers by `sl2_ambient_weight_integral`.  The paper's independence of the
support weight is the statement that `μ(c)` is the same integer for every
`μ ∈ Supp V`; that uniformity is a statement about the whole support and is
not formalized here. -/
theorem sl2_ambient_level_integral (i j : Fin N) (hij : i ≠ j)
    (μ : LoopEl.cartan N →ₗ[ℂ] ℂ) {v : W}
    (hv : v ∈ cartanEigen N W μ) (hvne : v ≠ 0)
    (hfd₁ : FiniteDimensional ℂ (cyclicSpan
      (LieModule.toEnd ℂ (LoopEl N) W (sl2E i j 1))
      (LieModule.toEnd ℂ (LoopEl N) W (sl2F i j 1)) v))
    (hfd₀ : FiniteDimensional ℂ (cyclicSpan
      (LieModule.toEnd ℂ (LoopEl N) W (sl2E i j 0))
      (LieModule.toEnd ℂ (LoopEl N) W (sl2F i j 0)) v)) :
    ∃ z : ℤ, μ ⟨LoopEl.cEl, LoopEl.cEl_mem_cartan⟩ = (z : ℂ) := by
  obtain ⟨z₁, hz₁⟩ := sl2_ambient_weight_integral i j hij 1 μ hv hvne hfd₁
  obtain ⟨z₀, hz₀⟩ := sl2_ambient_weight_integral i j hij 0 μ hv hvne hfd₀
  refine ⟨z₁ - z₀, ?_⟩
  have hsub : (⟨sl2H i j 1, sl2H_mem_cartan i j 1⟩ : LoopEl.cartan N)
      - ⟨sl2H i j 0, sl2H_mem_cartan i j 0⟩ = ⟨LoopEl.cEl, LoopEl.cEl_mem_cartan⟩ := by
    apply Subtype.ext
    show sl2H i j 1 - sl2H i j 0 = LoopEl.cEl
    rw [sl2H, sl2H]
    push_cast
    rw [one_smul, zero_smul, add_zero]
    abel_nf
  rw [← hsub, map_sub, hz₁, hz₀]
  push_cast
  ring

end Ambient

end AffDich
