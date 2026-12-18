import AffDich.AdNilpotent
import AffDich.LoopLieAlgebra
import AffDich.Shadow
import AffDich.ColorLaw
import AffDich.Sl2CycEigen
import AffDich.WeylAffine

/-!
# M39: paper Lemma 5.1 from pointwise local nilpotence, and `W_aff Supp V =
Supp V` with the Lemma-5.1 hypothesis discharged

The paper's §5 (l. 956-971) fixes a nonzero simple weight module `V` with
`I(V) = ∅` and observes (l. 967-969)

> "By Lemma `lem:real-root-operator-dichotomy`, every nonzero real-root
> operator is then pointwise locally nilpotent on `V`, in both root
> directions."

The reference is the paper's own: `lem:real-root-operator-dichotomy` is the
operator dichotomy of l. 419-431 (Theorem 3.3 in this repository's numbering),
not Lemma 3.1 (`lem:adjoint-nilpotence`, l. 360-367), which enters below as
`LoopEl.ad_cube_zero`.

Lemma 5.1 (`lem:all-real-cyclic-sl2`, statement l. 985-997, proof l. 999-1018)
turns that pointwise local nilpotence into finite-dimensionality of the cyclic
module `U(𝔰_γ)v`:

> "Pointwise local nilpotence gives an integer `R > 0` such that
> `e_γ^R v = 0`.  For each of the finitely many vectors `e_γ^q v`, `0 ≤ q < R`,
> choose an integer `S_q > 0` for which `f_γ^{S_q} e_γ^q v = 0`.  The PBW theorem
> expresses the cyclic module as the span of vectors `f_γ^a h_γ^b e_γ^q v`.
> Here it suffices to take `q < R` and `a < S_q`.  Moreover, `e_γ^q v` is an
> `h_γ`-weight vector, so the factor `h_γ^b` acts on it by a scalar.  Only
> finitely many vectors are therefore needed to span `U(𝔰_γ)v`."

That finite-dimensionality has been carried as an explicit hypothesis by four
earlier rounds: M34 (`AffDich.Sl2CycEigen`) and M35 for the root-string clauses
of Lemma 5.2, M36 (`AffDich.RootFunctional`, `cartanEigen_reflected_ne_bot`) for
the single-reflection half of Corollary 5.3, and M38 (`AffDich.WeylAffine`,
`IsFiniteCyclic`) for the group statement `W_aff Supp V = Supp V`.  Each of those
modules records the same boundary: the derivation from pointwise local nilpotence
is not formalized.  **This module closes it**, and with it the Lemma-5.1
hypothesis of the group statement.  What it does *not* close is the
`LoopEl N`-versus-`ĝ` scope caveat recorded under Deliverable 3 below, so the
group statement of Deliverable 3 is unconditional only relative to the paper's
§5 standing hypothesis.

**Deliverable 1 — Lemma 5.1 with no nilpotence data (Part 1).**

M22's `AffDich.finiteDimensional_cyclicSpan` already proves the spanning
argument, but takes the termination data (`R`, and an `S_q` for each `q`) as
input.  Part 1 derives that data from pointwise local nilpotence:

* `isLocallyNilpotent_iterate` — `IsLocallyNilpotent` (`AffDich.Shadow`: "for every
  `v` there is `r = r(v)` with `x^r v = 0`") in the iterate form used by the `sl₂`
  development;
* `finiteDimensional_cyclicSpan_of_locallyNilpotent` — **the paper's Lemma 5.1**:
  if `e` and `f` are pointwise locally nilpotent then `cyclicSpan e f w` is
  finite-dimensional, for **every** `w`;
* `sl2_exists_finset_span_of_locallyNilpotent` — the paper's explicit finite
  spanning set of `h`-eigenvectors, hypothesis-free;
* `sl2_cyclicSpan_isEigenSpanned_of_locallyNilpotent` — hence M34's
  `IsEigenSpanned h (cyclicSpan e f w)` for an `h`-weight vector, discharging the
  hypothesis that `AffDich.Sl2CRdec`/`Sl2Lem52` carry;
* `sl2_isEigenSpanned_of_le_cyclicSpan_of_locallyNilpotent` — the same for every
  finite-dimensional `h`-stable submodule of the cyclic span.

**Deliverable 2 — Lemma 5.1 at the ambient model (Parts 2 and 3).**

* `IsRealRootLocNil N W` — the operator-level content of "every nonzero real-root
  operator is pointwise locally nilpotent, in both root directions": every
  `sl2E i j r` **and** every `sl2F i j r` (`i ≠ j`, `r ∈ ℤ`) acts pointwise locally
  nilpotently;
* `isFiniteCyclic_of_isRealRootLocNil` — hence M38's `IsFiniteCyclic N W μ` for
  **every** `μ ∈ suppSet N W`.  This is exactly the `hfd` hypothesis of
  `AffDich.sReflect_mem_suppSet`, `sReflectPerm_image_suppSet`,
  `weylAff_image_suppSet` and `weylAff_mem_suppSet`, so those four theorems are now
  available with `hfd` discharged;
* `sReflect_mem_suppSet_of_isRealRootLocNil`,
  `weylAff_image_suppSet_of_isRealRootLocNil`,
  `weylAff_mem_suppSet_of_isRealRootLocNil` — the discharged forms;
* `isRealRootLocNil_of_injRoots_eq_empty` — the paper's `I(V) = ∅` read through the
  model's own coloring (`AffDich.LoopEl.injRoots`, the complement of
  `AffDich.LoopEl.locNilRoots` in `realRoots N`) yields `IsRealRootLocNil`;
  `isFiniteCyclic_of_injRoots_eq_empty`
  and `weylAff_image_suppSet_of_injRoots_eq_empty` are the corresponding forms.

**Deliverable 3 — the paper's literal `I(V) = ∅` (Part 4).**

The paper defines (l. 443-453) `F(V)` as the real roots acting pointwise locally
nilpotently and `I(V)` as those acting injectively, and attributes the partition
`Δ^re = F(V) ⊔ I(V)` (displayed at l. 456-459) to
`lem:real-root-operator-dichotomy` (l. 419-431; l. 875-876 applies it inside the
proof of `thm:rank-uniform-entry-trichotomy`).  The repository has that dichotomy
abstractly as
`AffDich.dichotomy_exists` (`AffDich.Shadow`) and the paper's Lemma 3.1 as
`LoopEl.ad_cube_zero` (`AffDich.LoopLieAlgebra`: `(ad x_γ)³ = 0`).  Part 4
assembles them:

* `isSimpleLieModule_lieSubmodule` — the two presentations of simplicity;
* `isLocallyNilpotent_ad_elOf` — Lemma 3.1 gives the adjoint local nilpotence that
  the dichotomy consumes;
* `dichotomy_real_root` — for every real root `ρ_ij(r)`, the operator is injective
  or pointwise locally nilpotent (Theorem 3.3 at the real roots of the model);
* `isRealRootLocNil_of_no_injective` — if in addition no real-root operator is
  injective, then all of them are pointwise locally nilpotent (the paper's "If
  `I(V) = ∅`, the operator dichotomy makes every real-root operator pointwise
  locally nilpotent", l. 875-876);
* `weylAff_image_suppSet_of_no_injective` and
  `weylAff_mem_suppSet_of_no_injective` — **the paper's Corollary 5.3 with its §5
  hypothesis `I(V) = ∅` in place of the Lemma-5.1 hypothesis**.

**Honest boundary.**

* The hypothesis of `weylAff_image_suppSet_of_no_injective` is
  `hI : ∀ (i j : Fin N), i ≠ j → ∀ r : ℤ, ¬ Function.Injective (toEnd (sl2E i j r))`,
  i.e. `I(V) = ∅` read at the **basis** real-root vectors `x_ij(m) = sl2E i j m`,
  one representative per real root.  The paper's coloring is independent of the
  choice of nonzero root vector (l. 454-455) and it uses that; the corresponding
  statement (one-dimensionality of the real root spaces together with
  normalization-independence of the dichotomy) is **not** formalized — it is the
  recorded boundary of `AffDich.AdNilpotent`.
* `dichotomy_real_root` instantiates `AffDich.dichotomy_exists` with `g := LoopEl N`,
  the ambient loop algebra, on which `LoopEl.ad_cube_zero` supplies the paper's
  Lemma 3.1.  The paper's `ĝ` is the traceless subalgebra and its `V` is a simple
  `ĝ`-module; the reduction of module-theoretic statements from `LoopEl N` to `ĝ`,
  and the corresponding simplicity hypothesis, is a pre-existing recorded gap
  (`AffDich.AdNilpotent` boundary).  The simplicity input is taken here as
  `IsSimpleLieModule (LoopEl N) W`, the convention already used by the repository's
  abstract trichotomy (`AffDich.entry_trichotomy`).
* `finiteDimensional_cyclicSpan_of_locallyNilpotent` is stated for an **arbitrary**
  vector `w`, not only for an `h`-weight vector.  This is a genuine strengthening
  over the paper, whose proof uses the weight property at the step "`e_γ^q v` is an
  `h_γ`-weight vector, so the factor `h_γ^b` acts on it by a scalar": the
  repository's `AffDich.cyclicSpan` is *defined* as the span of the `f^a e^q w`
  (M22, `AffDich.Sl2String`), which absorbs the PBW reduction
  `f^a h^b e^q v ↦ f^a e^q v` that the paper performs with the weight property.
  For a weight vector the two objects coincide (`AffDich.cyclicSpan_stable_h`).
* "`U(𝔰_γ)v` is finite-dimensional" is formalized as
  `FiniteDimensional ℂ (cyclicSpan e f w)`; the identification of that abstract
  cyclic span with the enveloping-algebra cyclic module `U(𝔰_γ)v` is the same
  M22-level identification used by every earlier round.
* Every theorem of Parts 2-4 is VACUOUS for `N ≤ 1`: there is then no pair
  `i ≠ j` in `Fin N`, so `weylAffGens N = ∅`, `weylAff N = ⊥`, and
  `IsRealRootLocNil N W` holds vacuously (and `IsFiniteCyclic N W μ` degenerates
  to `cartanEigen N W μ ≠ ⊥`).  The paper's own setting is `N = n + 1 ≥ 3`
  (l. 818, and `n ≥ 2` at l. 465), so the Lean statements quantify over a
  strictly wider domain; the mathematical content lies at `N ≥ 2`.
* Nothing here identifies `W_aff` with the Coxeter group of type `A_n^{(1)}`, nor
  proves that it preserves the weight lattice `Q`: M38's boundary (c) stands.
-/

namespace AffDich

/-! ## Part 1 — the abstract statement: Lemma 5.1 without nilpotence data -/

section Abstract

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- Pointwise local nilpotence in the iterate form used by the `sl₂` development:
`IsLocallyNilpotent x` (`AffDich.Shadow`) says that for every `v` there is `n`
with `x^n v = 0`; this converts the monoid power `x^n` into the iterate `x^[n]`. -/
theorem isLocallyNilpotent_iterate {x : Module.End ℂ W} (h : IsLocallyNilpotent x) (v : W) :
    ∃ n : ℕ, (x^[n]) v = 0 := by
  obtain ⟨n, hn⟩ := h v
  exact ⟨n, by simpa only [Module.End.pow_apply] using hn⟩

/-- **Paper Lemma 5.1 (`lem:all-real-cyclic-sl2`), unconditional form.**  If `e`
and `f` are pointwise locally nilpotent then the cyclic span of `w` is
finite-dimensional — with **no** termination data and **no** weight hypothesis.

This is M22's `AffDich.finiteDimensional_cyclicSpan` with its input `R` (an
exponent with `e^[R] w = 0`) and `S_q` (exponents with `f^[S_q] (e^[q] w) = 0`)
derived from pointwise local nilpotence, which is exactly how the paper obtains
them at l. 1000-1005. -/
theorem finiteDimensional_cyclicSpan_of_locallyNilpotent (e f : Module.End ℂ W) (w : W)
    (he : IsLocallyNilpotent e) (hf : IsLocallyNilpotent f) :
    FiniteDimensional ℂ (cyclicSpan e f w) := by
  obtain ⟨R, hR⟩ := isLocallyNilpotent_iterate he w
  exact finiteDimensional_cyclicSpan e f R hR
    (fun q => isLocallyNilpotent_iterate hf ((e^[q]) w))

/-- **Paper Lemma 5.1's explicit spanning set, with no nilpotence data.**  The
finite set `{f^a e^q w : q < R, a < S_q}` of l. 1006-1013 consists of
`h`-eigenvectors lying in and spanning the cyclic span; here `R` and the `S_q` are
again derived from pointwise local nilpotence. -/
theorem sl2_exists_finset_span_of_locallyNilpotent (e f h : Module.End ℂ W)
    (r : Sl2Rels e f h) {w : W} {m : ℂ} (hw : h w = m • w) (he : IsLocallyNilpotent e)
    (hf : IsLocallyNilpotent f) :
    ∃ g : Finset W,
      (∀ x ∈ g, x ∈ cyclicSpan e f w ∧ ∃ ν : ℂ, h x = ν • x) ∧
        cyclicSpan e f w ≤ Submodule.span ℂ (g : Set W) := by
  obtain ⟨R, hR⟩ := isLocallyNilpotent_iterate he w
  choose T hT using fun q => isLocallyNilpotent_iterate hf ((e^[q]) w)
  exact sl2_cyclicSpan_exists_finset_span e f h r hw R T hR hT

/-- **The `h`-semisimplicity hypothesis, discharged for cyclic spans.**  If `w` is
an `h`-weight vector and `e`, `f` are pointwise locally nilpotent, then
`cyclicSpan e f w` is spanned by finitely many of its own `h`-eigenvectors — the
predicate `AffDich.IsEigenSpanned` that `AffDich.Sl2CRdec` and `AffDich.Sl2Lem52`
carry as a hypothesis, here derived with no appeal to complete reducibility. -/
theorem sl2_cyclicSpan_isEigenSpanned_of_locallyNilpotent (e f h : Module.End ℂ W)
    (r : Sl2Rels e f h) {w : W} {m : ℂ} (hw : h w = m • w) (he : IsLocallyNilpotent e)
    (hf : IsLocallyNilpotent f) :
    IsEigenSpanned h (cyclicSpan e f w) :=
  sl2_cyclicSpan_isEigenSpanned_of_finiteDimensional e f h r hw
    (finiteDimensional_cyclicSpan_of_locallyNilpotent e f w he hf)

/-- **Descent to finite-dimensional `h`-stable submodules, with no nilpotence
data.**  Every finite-dimensional `h`-stable submodule of such a cyclic span is
eigen-spanned; this is
`AffDich.sl2_isEigenSpanned_of_le_cyclicSpan` with its finite-dimensionality
hypothesis derived from pointwise local nilpotence. -/
theorem sl2_isEigenSpanned_of_le_cyclicSpan_of_locallyNilpotent (e f h : Module.End ℂ W)
    (r : Sl2Rels e f h) {w : W} {m : ℂ} (hw : h w = m • w) (he : IsLocallyNilpotent e)
    (hf : IsLocallyNilpotent f) {U : Submodule ℂ W} (hU : U ≤ cyclicSpan e f w)
    (hUh : ∀ x ∈ U, h x ∈ U) (hfdU : Module.Finite ℂ U) :
    IsEigenSpanned h U :=
  (sl2_cyclicSpan_isEigenSpanned_of_locallyNilpotent e f h r hw he hf).mono hU hUh hfdU

end Abstract

/-! ## Part 2 — the ambient model: Lemma 5.1 for every support weight -/

section Model

variable {N : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
  [LieRingModule (LoopEl N) W] [LieModule ℂ (LoopEl N) W]

/-- **The paper's §5 hypothesis on real-root operators.**  Every real root
`γ = ρ_ij(r)` (`i ≠ j`, `r ∈ ℤ`, paper l. 259-265) acts pointwise locally
nilpotently "in both root directions" (l. 967-969): the raising operator
`sl2E i j r = x_ij(r)` **and** the lowering operator `sl2F i j r = x_ji(-r)`, whose
root `-γ` is real as well.

This is the operator-level conclusion of the paper's Lemma 3.1 / Theorem 3.2; the
derivation from the paper's `I(V) = ∅` is Parts 3 and 4. -/
def IsRealRootLocNil (N : ℕ) (W : Type*) [AddCommGroup W] [Module ℂ W]
    [LieRingModule (LoopEl N) W] [LieModule ℂ (LoopEl N) W] : Prop :=
  ∀ (i j : Fin N), i ≠ j → ∀ r : ℤ,
    IsLocallyNilpotent (LieModule.toEnd ℂ (LoopEl N) W (sl2E i j r)) ∧
      IsLocallyNilpotent (LieModule.toEnd ℂ (LoopEl N) W (sl2F i j r))

/-- **Lemma 5.1 at every support weight, discharging `IsFiniteCyclic`.**  Under
`IsRealRootLocNil`, every weight with a nonzero weight space satisfies M38's
`IsFiniteCyclic`, i.e. carries a nonzero eigenvector whose `sl₂`-cyclic span is
finite-dimensional for every real root.

This is exactly the `hfd` hypothesis of `AffDich.sReflect_mem_suppSet`,
`AffDich.sReflectPerm_image_suppSet`, `AffDich.weylAff_image_suppSet` and
`AffDich.weylAff_mem_suppSet`.  Note that Lemma 5.1 needs **no** property of `v`
beyond `v ≠ 0`: the cyclic span's finite-dimensionality is a statement about the
two operators alone. -/
theorem isFiniteCyclic_of_isRealRootLocNil (hln : IsRealRootLocNil N W)
    {μ : LoopEl.cartan N →ₗ[ℂ] ℂ} (hμ : μ ∈ suppSet N W) : IsFiniteCyclic N W μ := by
  obtain ⟨v, hv, hvne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (mem_suppSet.mp hμ)
  exact ⟨v, hvne, hv, fun i j hij r =>
    finiteDimensional_cyclicSpan_of_locallyNilpotent _ _ v (hln i j hij r).1
      (hln i j hij r).2⟩

/-- The paper's `s_γ(Supp V) ⊆ Supp V` (Corollary 5.3, l. 1095-1096) with the
Lemma-5.1 hypothesis discharged. -/
theorem sReflect_mem_suppSet_of_isRealRootLocNil (hln : IsRealRootLocNil N W)
    (i j : Fin N) (hij : i ≠ j) (r : ℤ) {μ : LoopEl.cartan N →ₗ[ℂ] ℂ}
    (hμ : μ ∈ suppSet N W) : sReflect i j r μ ∈ suppSet N W :=
  sReflect_mem_suppSet i j hij r
    (fun _ hμ => isFiniteCyclic_of_isRealRootLocNil hln hμ) hμ

/-- **The paper's `W_aff Supp V = Supp V` with the Lemma-5.1 hypothesis
discharged.**  Every element of the affine Weyl group (M38's group generated by
the real reflections) maps the support set onto itself, from pointwise local
nilpotence of the real-root operators alone. -/
theorem weylAff_image_suppSet_of_isRealRootLocNil (hln : IsRealRootLocNil N W)
    (w : weylAff N) : (w : Equiv.Perm _) '' suppSet N W = suppSet N W :=
  weylAff_image_suppSet (fun _ hμ => isFiniteCyclic_of_isRealRootLocNil hln hμ) w

/-- The pointwise form of `weylAff_image_suppSet_of_isRealRootLocNil`. -/
theorem weylAff_mem_suppSet_of_isRealRootLocNil (hln : IsRealRootLocNil N W)
    (w : weylAff N) {μ : LoopEl.cartan N →ₗ[ℂ] ℂ} (hμ : μ ∈ suppSet N W) :
    (w : Equiv.Perm _) μ ∈ suppSet N W :=
  weylAff_mem_suppSet (fun _ hμ => isFiniteCyclic_of_isRealRootLocNil hln hμ) w hμ

end Model

/-! ## Part 3 — the paper's `I(V) = ∅` through the model's own coloring -/

section InjRoots

variable {N : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
  [LieRingModule (LoopEl N) W] [LieModule ℂ (LoopEl N) W]

/-- **`I(V) = ∅` implies `IsRealRootLocNil`.**  `AffDich.locNilRoots` (`ColorLaw`)
is the paper's `F(W)`: the real roots whose basis root vector acts pointwise
locally nilpotently.  `AffDich.injRoots` is its complement in `realRoots N`, so
`injRoots = ∅` says that every real root is locally nilpotently coloured — the
paper's `I(V) = ∅` read through the model's coloring.  Unfolding the two
definitions with the injectivity of the root index (`AffDich.realRoot_injective`)
yields both root directions. -/
theorem isRealRootLocNil_of_injRoots_eq_empty
    (hI : LoopEl.injRoots (N := N) (W := W) = ∅) : IsRealRootLocNil N W := by
  have hsub : realRoots N ⊆ LoopEl.locNilRoots (N := N) (W := W) := by
    rw [LoopEl.injRoots] at hI
    exact Set.sdiff_eq_empty.mp hI
  intro i j hij r
  constructor
  · have hmem : realRoot N i j r ∈ LoopEl.locNilRoots (N := N) (W := W) :=
      hsub (realRoot_mem_realRoots hij r)
    obtain ⟨i', j', m', hi'j', heq, hloc⟩ := hmem
    obtain ⟨e1, e2, e3⟩ := realRoot_injective hij hi'j' heq
    rw [← e1, ← e2, ← e3] at hloc
    exact hloc
  · have hmem : realRoot N j i (-r) ∈ LoopEl.locNilRoots (N := N) (W := W) :=
      hsub (realRoot_mem_realRoots hij.symm (-r))
    obtain ⟨i', j', m', hi'j', heq, hloc⟩ := hmem
    obtain ⟨e1, e2, e3⟩ := realRoot_injective hij.symm hi'j' heq
    rw [← e1, ← e2, ← e3] at hloc
    exact hloc

/-- Lemma 5.1 at every support weight, under `I(V) = ∅`. -/
theorem isFiniteCyclic_of_injRoots_eq_empty
    (hI : LoopEl.injRoots (N := N) (W := W) = ∅)
    {μ : LoopEl.cartan N →ₗ[ℂ] ℂ} (hμ : μ ∈ suppSet N W) : IsFiniteCyclic N W μ :=
  isFiniteCyclic_of_isRealRootLocNil (isRealRootLocNil_of_injRoots_eq_empty hI) hμ

/-- **`W_aff Supp V = Supp V` under `I(V) = ∅`** (the model's coloring). -/
theorem weylAff_image_suppSet_of_injRoots_eq_empty
    (hI : LoopEl.injRoots (N := N) (W := W) = ∅) (w : weylAff N) :
    (w : Equiv.Perm _) '' suppSet N W = suppSet N W :=
  weylAff_image_suppSet_of_isRealRootLocNil (isRealRootLocNil_of_injRoots_eq_empty hI) w

end InjRoots

/-! ## Part 4 — the paper's literal `I(V) = ∅`: the operator dichotomy at the
real roots -/

section Dichotomy

variable {N : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
  [LieRingModule (LoopEl N) W] [LieModule ℂ (LoopEl N) W]

/-- The two presentations of simplicity: `AffDich.IsSimpleLieModule` (`WeightModule`)
coerces the trivial Lie submodules to trivial `Submodule`s, while
`AffDich.dichotomy_exists` (`Shadow`) consumes the `LieSubmodule` form. -/
theorem isSimpleLieModule_lieSubmodule {L V : Type*} [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]
    (h : IsSimpleLieModule L V) : ∀ S : LieSubmodule ℂ L V, S = ⊥ ∨ S = ⊤ := by
  intro S
  rcases h S with h | h
  · exact Or.inl (LieSubmodule.toSubmodule_injective (by simpa using h))
  · exact Or.inr (LieSubmodule.toSubmodule_injective (by simpa using h))

/-- **Paper Lemma 3.1 as consumed by the dichotomy**: `(ad x)³ = 0` for
`x = A t^m` with `A * A = 0` (`LoopEl.ad_cube_zero`, `AffDich.LoopLieAlgebra`)
makes the adjoint endomorphism pointwise locally nilpotent. -/
theorem isLocallyNilpotent_ad_elOf {N : ℕ} (m : ℤ) (A : Matrix (Fin N) (Fin N) ℂ)
    (hA : A * A = 0) :
    IsLocallyNilpotent
      ((LieAlgebra.ad ℂ (LoopEl N) (LoopEl.elOf m A) : Module.End ℂ (LoopEl N))) := by
  intro y
  refine ⟨3, ?_⟩
  simp only [LoopEl.ad_cube_zero m A hA, LinearMap.zero_apply]

/-- **Paper Theorem 3.3 (`lem:real-root-operator-dichotomy`) at the real roots.**
For a simple module, every real-root operator `x_γ` is injective or pointwise
locally nilpotent.  The proof applies `AffDich.dichotomy_exists` with
`g := LoopEl N`, its adjoint-local-nilpotence input being Lemma 3.1
(`LoopEl.ad_cube_zero`, via `isLocallyNilpotent_ad_elOf`). -/
theorem dichotomy_real_root (hsimple : IsSimpleLieModule (LoopEl N) W) (i j : Fin N)
    (hij : i ≠ j) (r : ℤ) :
    Function.Injective (LieModule.toEnd ℂ (LoopEl N) W (sl2E i j r))
      ∨ IsLocallyNilpotent (LieModule.toEnd ℂ (LoopEl N) W (sl2E i j r)) := by
  have had : IsLocallyNilpotent
      ((LieAlgebra.ad ℂ (LoopEl N) (sl2E i j r) : Module.End ℂ (LoopEl N))) := by
    have h := isLocallyNilpotent_ad_elOf (N := N) r (eMat i j)
      (LoopEl.eMat_mul_eMat_self i j hij)
    simpa only [sl2E, LoopEl.el_eq_elOf] using h
  exact dichotomy_exists (g := LoopEl N) (V := W) (x := sl2E i j r) had
    (isSimpleLieModule_lieSubmodule hsimple)

/-- **The paper's "If `I(V) = ∅`, the operator dichotomy makes every real-root
operator pointwise locally nilpotent"** (l. 875-876).  The dichotomy conclusion is
taken in the per-operator form supplied by `dichotomy_real_root`; the step is the
propositional one: `Inj ∨ LocNil` together with `¬ Inj` gives `LocNil`.

The hypothesis `hdich` is indexed by `sl2E` alone because `sl2F i j r` **is**
`sl2E j i (-r)`, so one family of real roots covers both directions. -/
theorem isRealRootLocNil_of_dichotomy_no_injective
    (hdich : ∀ (i j : Fin N), i ≠ j → ∀ r : ℤ,
      Function.Injective (LieModule.toEnd ℂ (LoopEl N) W (sl2E i j r))
        ∨ IsLocallyNilpotent (LieModule.toEnd ℂ (LoopEl N) W (sl2E i j r)))
    (hI : ∀ (i j : Fin N), i ≠ j → ∀ r : ℤ,
      ¬ Function.Injective (LieModule.toEnd ℂ (LoopEl N) W (sl2E i j r))) :
    IsRealRootLocNil N W := by
  intro i j hij r
  exact ⟨(hdich i j hij r).resolve_left (hI i j hij r),
    (hdich j i hij.symm (-r)).resolve_left (hI j i hij.symm (-r))⟩

/-- `I(V) = ∅` at a simple module makes every real-root operator pointwise
locally nilpotent — the paper's l. 875-876 with Theorem 3.3 supplied by
`dichotomy_real_root`. -/
theorem isRealRootLocNil_of_no_injective (hsimple : IsSimpleLieModule (LoopEl N) W)
    (hI : ∀ (i j : Fin N), i ≠ j → ∀ r : ℤ,
      ¬ Function.Injective (LieModule.toEnd ℂ (LoopEl N) W (sl2E i j r))) :
    IsRealRootLocNil N W :=
  isRealRootLocNil_of_dichotomy_no_injective
    (fun i j hij r => dichotomy_real_root hsimple i j hij r) hI

/-- **The paper's Corollary 5.3 under its §5 standing hypothesis**: for a simple
module in which no real-root operator is injective, `W_aff Supp V = Supp V`.  The
Lemma-5.1 hypothesis of M38's `weylAff_image_suppSet` is discharged via Lemma 5.1
(`finiteDimensional_cyclicSpan_of_locallyNilpotent`) applied to the pointwise
local nilpotence produced by the operator dichotomy. -/
theorem weylAff_image_suppSet_of_no_injective (hsimple : IsSimpleLieModule (LoopEl N) W)
    (hI : ∀ (i j : Fin N), i ≠ j → ∀ r : ℤ,
      ¬ Function.Injective (LieModule.toEnd ℂ (LoopEl N) W (sl2E i j r)))
    (w : weylAff N) : (w : Equiv.Perm _) '' suppSet N W = suppSet N W :=
  weylAff_image_suppSet_of_isRealRootLocNil
    (isRealRootLocNil_of_no_injective hsimple hI) w

/-- The pointwise form of `weylAff_image_suppSet_of_no_injective`. -/
theorem weylAff_mem_suppSet_of_no_injective (hsimple : IsSimpleLieModule (LoopEl N) W)
    (hI : ∀ (i j : Fin N), i ≠ j → ∀ r : ℤ,
      ¬ Function.Injective (LieModule.toEnd ℂ (LoopEl N) W (sl2E i j r)))
    (w : weylAff N) {μ : LoopEl.cartan N →ₗ[ℂ] ℂ} (hμ : μ ∈ suppSet N W) :
    (w : Equiv.Perm _) μ ∈ suppSet N W :=
  weylAff_mem_suppSet_of_isRealRootLocNil
    (isRealRootLocNil_of_no_injective hsimple hI) w hμ

end Dichotomy

end AffDich
