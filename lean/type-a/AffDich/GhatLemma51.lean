import AffDich.GhatSupport

/-!
# M46: Lemma 5.1 with the paper's `∀ v ≠ 0` quantifier, at `ĝ`

Paper Lemma 5.1 (`lem:all-real-cyclic-sl2`, main.tex l. 986-997) states:

> For every real root `γ`, every weight `μ ∈ Supp V`, and every `0 ≠ v ∈ V_μ`, the
> cyclic module `U(𝔰_γ)v`, `𝔰_γ = ℂe_γ ⊕ ℂh_γ ⊕ ℂf_γ ≅ 𝔰𝔩₂`, is
> finite-dimensional.

M38 recorded this as the predicate `AffDich.IsFiniteCyclic` on the ambient model,
and M42 rebuilt the whole support machinery at the paper's own algebra `ĝ`,
recording the same statement as `AffDich.IsFiniteCyclicGhat` (`AffDich/GhatSupport`,
l. 235-251).  **Both are `∃`-weakenings**: they ask for *some* nonzero `μ`-eigenvector
whose `sl₂`-cyclic span is finite-dimensional, while the paper quantifies **every**
`0 ≠ v ∈ V_μ`.  M42's honest boundary records this verbatim ("`IsFiniteCyclicGhat`
[...] weakened to an `∃`"); M38's and M39's boundaries record it for the ambient
model.

**This module replaces that `∃`-weakening by the paper's `∀`-quantifier at `ĝ`**,
and discharges the result from the operator-level hypothesis
`IsRealRootLocNilGhat` (every real-root operator pointwise locally nilpotent in both
directions).  That hypothesis is the paper's §5 standing hypothesis `I(V) = ∅` read
through the operator dichotomy: M42's `isRealRootLocNilGhat_of_no_injective` derives
it from `IsSimpleLieModule ↥ĝ W` and `I(V) = ∅`.

**Deliverable 1 — the paper-faithful predicate.**
`IsFiniteCyclicGhatAll N W μ` carries the paper's own quantifiers, in the paper's own
order: `∀ v, v ≠ 0 → v ∈ V_μ → ∀ γ real, FiniteDimensional ℂ (cyclicSpan e_γ f_γ v)`.

**Deliverable 2 — the operator-level discharge.**  Under `IsRealRootLocNilGhat`,
`finiteDimensional_cyclicSpan_ghat_of_isRealRootLocNilGhat` proves
finite-dimensionality of the `sl₂`-cyclic span of **every** `v : W` — no
nonvanishing, no weight hypothesis, no membership in a weight space.

**Deliverable 3 — the paper's statement, literally.**  `lemma51Ghat` carries the
paper's own hypotheses, all of them explicit — the §5 standing hypothesis made an
argument as `hln : IsRealRootLocNilGhat`, then `μ ∈ Supp V`, then `0 ≠ v ∈ V_μ`, then
the real root `γ = ρ_ij(r)` (binder order is immaterial; the paper's text order is
`γ`, `μ`, `v`) — and `isFiniteCyclicGhatAll_of_isRealRootLocNilGhat` is its bundled
`∀ μ ∈ Supp V` form — the exact analogue of the hypothesis `hfd` that M38's and M42's
Corollary 5.3 theorems consume.

**Deliverable 4 — the `∃`-form is recovered, not discarded.**
`isFiniteCyclicGhat_of_isFiniteCyclicGhatAll` shows the paper-faithful form implies
M42's `IsFiniteCyclicGhat`, so the entire M42 chain (Corollary 5.3 and its
`I(V) = ∅` form) is *available at the paper's quantifier*; Part 6 and Part 7 re-derive
those theorems with the paper-faithful hypothesis in place of the stand-in.

**Deliverable 5 — the paper's proof content.**  The proof of Lemma 5.1 (l. 999-1013)
exhibits the cyclic module as spanned by the finitely many vectors `f^a e^q v`
(`q < R`, `a < S_q`), each an `h_γ`-eigenvector.  `sl2_exists_finset_span_ghat_of_isRealRootLocNilGhat`
is that spanning set at `ĝ`, via M39's `AffDich.sl2_exists_finset_span_of_locallyNilpotent`.

**Deliverable 6 — the ambient-model companion.**  Parts 8-9 carry the same
`∀`-quantifier to the ambient convention (`IsFiniteCyclicAll`, M38's `IsFiniteCyclic`
with the paper's quantifier), so that neither model's Lemma-5.1 interface is left
`∃`-weakened.  The paper's own algebra is `ĝ`; the paper-faithful targets are the
`...Ghat` ones.

**Key point.**  The whole discharge is M39's
`AffDich.finiteDimensional_cyclicSpan_of_locallyNilpotent`, which is stated for an
**arbitrary** vector.  The repository's `AffDich.cyclicSpan` is *defined* as the span
of the `f^a e^q w` (M22, `AffDich.Sl2String`), so the PBW reduction
`f^a h^b e^q v ↦ f^a e^q v` that the paper performs *using the weight property* is
absorbed into the definition.  Pointwise local nilpotence therefore gives
finite-dimensionality for **every** `v`, and the paper's `∀ 0 ≠ v ∈ V_μ` follows with
no additional argument.  For a weight vector the two objects coincide
(`AffDich.cyclicSpan_stable_h`), which is exactly the paper's situation.

**Honest boundary.**

* **The unrestricted operator-level statement is a Lean-side strengthening.**  For a
  *non*-weight vector, `cyclicSpan e f v` may be strictly smaller than `U(𝔰_γ)v`, so
  the paper-faithful reading is the restriction to `v ∈ V_μ` (`lemma51Ghat`).  This is
  M39's caveat, unchanged, and it is the reason the paper-literal target carries
  `v ∈ V_μ` while the infrastructure target does not.
* **`U(𝔰_γ)v` is formalized as `cyclicSpan e f v`.**  The identification is the
  M22-level identification used by every earlier round; it is exact for weight vectors
  and is not re-proved here.
* **The paper's uniformity remark (l. 1015-1018) is not formalized.**  "The argument
  supplies no exponent uniform in `γ`, `v`, `μ`, a weight space, or `V`" is a
  non-existence remark; no statement of non-uniformity is proved here, and the
  statement proved here is *pointwise* in `v`, exactly as the paper's.
* **The non-implication `IsFiniteCyclicGhat ⇒ IsFiniteCyclicGhatAll` is not
  formalized.**  The paper's `∀`-form implies M42's `∃`-form (Part 4), and the
  converse is false in general; the failure is a mathematical remark, and no
  counterexample is constructed in this repository.
* **Lemma 5.2 is untouched.**  The integrality/injectivity halves (l. 1020-1067) and
  the `S1` integrability clause of Corollary 5.3 (l. 1071) remain open; only the
  `s_γ(Supp V) ⊆ Supp V` half is formalized (M36/M42).
* **`W_aff` is still not identified with the Coxeter group of type `A_n^{(1)}`, and
  its `Q`-preservation is still not proved** (M38 boundary (c)).  The statements are
  vacuous for `N ≤ 1`.
* **No earlier module is modified.**  `AffDich/GhatSupport.lean` — which carries
  `IsFiniteCyclicGhat`, `IsRealRootLocNilGhat` and the whole M42 chain — is left
  byte-identical; the `∃`-form is neither renamed nor weakened, and this module only
  *adds* the paper-faithful form and shows the old one follows from it.
-/

namespace AffDich

/-! ## Part 1 — the paper-faithful predicate at `ĝ` -/

section GhatAll

variable {N : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
  [LieRingModule ↥(LoopEl.ghatLieSubalgebra (N := N)) W]
  [LieModule ℂ ↥(LoopEl.ghatLieSubalgebra (N := N)) W]

/-- **Paper Lemma 5.1 (`lem:all-real-cyclic-sl2`), l. 986-997, at `ĝ`, with the
paper's own quantifier.**  For every weight `μ`, **every** nonzero `μ`-eigenvector
`v` of the `ĝ`-module `W`, and every real root `γ = ρ_ij(r)` (`i ≠ j`, `r ∈ ℤ`), the
`sl₂`-cyclic span of `v` is finite-dimensional.

This is M42's `AffDich.IsFiniteCyclicGhat` with its `∃ v` replaced by the paper's
`∀ 0 ≠ v ∈ V_μ`.  It is therefore the **stronger** predicate: M42's
`isFiniteCyclicGhat_of_isFiniteCyclicGhatAll` shows it implies the `∃`-form, while the
converse is false in general — a remark that is **not formalized** here (no
counterexample is constructed in this repository; the same inherited wording appears
in M38's `AffDich.IsFiniteCyclic`).  The `μ ∈ Supp V` clause of the paper is not part
of the predicate — it is a hypothesis of the paper's sentence, and is supplied where
it is used (`isFiniteCyclicGhatAll_of_isRealRootLocNilGhat` quantifies over
`μ ∈ suppSetGhat N W`). -/
def IsFiniteCyclicGhatAll (N : ℕ) (W : Type*) [AddCommGroup W] [Module ℂ W]
    [LieRingModule ↥(LoopEl.ghatLieSubalgebra (N := N)) W]
    [LieModule ℂ ↥(LoopEl.ghatLieSubalgebra (N := N)) W]
    (μ : LoopEl.cartan N →ₗ[ℂ] ℂ) : Prop :=
  ∀ v : W, v ≠ 0 → v ∈ cartanEigenGhat N W μ →
    ∀ (i j : Fin N) (hij : i ≠ j) (r : ℤ),
      FiniteDimensional ℂ (cyclicSpan
        (LieModule.toEnd ℂ ↥(LoopEl.ghatLieSubalgebra (N := N)) W
          ⟨sl2E i j r, LoopEl.sl2E_mem_ghat i j hij r⟩)
        (LieModule.toEnd ℂ ↥(LoopEl.ghatLieSubalgebra (N := N)) W
          ⟨sl2F i j r, LoopEl.sl2F_mem_ghat i j hij r⟩) v)

end GhatAll

/-! ## Part 2 — the operator-level discharge -/

section GhatDischarge

variable {N : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
  [LieRingModule ↥(LoopEl.ghatLieSubalgebra (N := N)) W]
  [LieModule ℂ ↥(LoopEl.ghatLieSubalgebra (N := N)) W]

/-- **The operator-level content of Lemma 5.1, at `ĝ` and for an arbitrary vector.**
If every real-root operator of `ĝ` is pointwise locally nilpotent, then the
`sl₂`-cyclic span of **every** `v : W` — nonzero or not, a weight vector or not — is
finite-dimensional for every real root.

This is M39's `AffDich.finiteDimensional_cyclicSpan_of_locallyNilpotent` — a purely
operator-level statement, consuming only `IsLocallyNilpotent` of the two
endomorphisms — instantiated at the `ĝ`-operators of `sl2E i j r` / `sl2F i j r`
(M41's `LoopEl.sl2E_mem_ghat`, `LoopEl.sl2F_mem_ghat`).  No weight hypothesis, no
`ĥ`-semisimplicity, no simplicity, and no finite-dimensionality of `W` enters. -/
theorem finiteDimensional_cyclicSpan_ghat_of_isRealRootLocNilGhat
    (hln : IsRealRootLocNilGhat N W) (v : W) (i j : Fin N) (hij : i ≠ j) (r : ℤ) :
    FiniteDimensional ℂ (cyclicSpan
      (LieModule.toEnd ℂ ↥(LoopEl.ghatLieSubalgebra (N := N)) W
        ⟨sl2E i j r, LoopEl.sl2E_mem_ghat i j hij r⟩)
      (LieModule.toEnd ℂ ↥(LoopEl.ghatLieSubalgebra (N := N)) W
        ⟨sl2F i j r, LoopEl.sl2F_mem_ghat i j hij r⟩) v) :=
  finiteDimensional_cyclicSpan_of_locallyNilpotent _ _ v (hln i j hij r).1 (hln i j hij r).2

end GhatDischarge

/-! ## Part 3 — Lemma 5.1 at `ĝ`: the paper's sentence and its bundled form -/

section GhatStatement

variable {N : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
  [LieRingModule ↥(LoopEl.ghatLieSubalgebra (N := N)) W]
  [LieModule ℂ ↥(LoopEl.ghatLieSubalgebra (N := N)) W]

/-- **The paper's Lemma 5.1 in its bundled `∀ μ ∈ Supp V` form, over `ĝ`.**  Under
pointwise local nilpotence of the real-root operators, *every* support weight
satisfies the paper-faithful predicate `IsFiniteCyclicGhatAll`.

This is the exact analogue, at the paper's quantifier, of the hypothesis `hfd` that
M38's `AffDich.weylAff_image_suppSet` and M42's `AffDich.weylAff_image_suppSetGhat`
consume; the M42 version of this theorem (`isFiniteCyclicGhat_of_isRealRootLocNilGhat`)
supplied only the `∃`-form. -/
theorem isFiniteCyclicGhatAll_of_isRealRootLocNilGhat (hln : IsRealRootLocNilGhat N W) :
    ∀ μ ∈ suppSetGhat N W, IsFiniteCyclicGhatAll N W μ :=
  fun _ _ v _ _ i j hij r => finiteDimensional_cyclicSpan_ghat_of_isRealRootLocNilGhat
    hln v i j hij r

/-- **Paper Lemma 5.1 (`lem:all-real-cyclic-sl2`), l. 986-997, at `ĝ`, verbatim.**
For every real root `γ = ρ_ij(r)` (`i ≠ j`, `r ∈ ℤ`), every weight
`μ ∈ Supp V`, and every `0 ≠ v ∈ V_μ`, the cyclic module `U(𝔰_γ)v` is
finite-dimensional.

The Lean conclusion is `FiniteDimensional ℂ (cyclicSpan e_γ f_γ v)`, the repository's
M22-level rendering of `U(𝔰_γ)v` (see the honest boundary in the module docstring);
`e_γ`, `f_γ` are the `ĝ`-operators of `sl2E i j r`, `sl2F i j r`.  All of the paper's
hypotheses are explicit arguments — `hln` is the paper's §5 standing hypothesis
`I(V) = ∅` read through the operator dichotomy (Part 7) — so that an independent
reviewer can compare the statement against l. 986-997 clause by clause. -/
theorem lemma51Ghat (hln : IsRealRootLocNilGhat N W)
    {μ : LoopEl.cartan N →ₗ[ℂ] ℂ} (hμ : μ ∈ suppSetGhat N W) {v : W} (hvne : v ≠ 0)
    (hv : v ∈ cartanEigenGhat N W μ) (i j : Fin N) (hij : i ≠ j) (r : ℤ) :
    FiniteDimensional ℂ (cyclicSpan
      (LieModule.toEnd ℂ ↥(LoopEl.ghatLieSubalgebra (N := N)) W
        ⟨sl2E i j r, LoopEl.sl2E_mem_ghat i j hij r⟩)
      (LieModule.toEnd ℂ ↥(LoopEl.ghatLieSubalgebra (N := N)) W
        ⟨sl2F i j r, LoopEl.sl2F_mem_ghat i j hij r⟩) v) :=
  isFiniteCyclicGhatAll_of_isRealRootLocNilGhat hln μ hμ v hvne hv i j hij r

end GhatStatement

/-! ## Part 4 — the `∃`-form is a consequence, not a substitute -/

section GhatRecover

variable {N : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
  [LieRingModule ↥(LoopEl.ghatLieSubalgebra (N := N)) W]
  [LieModule ℂ ↥(LoopEl.ghatLieSubalgebra (N := N)) W]

/-- **The paper-faithful form implies M42's `∃`-form.**  From
`IsFiniteCyclicGhatAll N W μ` and `μ ∈ Supp V` (which supplies the nonzero
`μ`-eigenvector the `∃` needs), M42's `AffDich.IsFiniteCyclicGhat N W μ` follows.

The converse is **false** in general: the `∃`-form constrains one eigenvector, the
paper's form constrains all of them.  That non-implication is a mathematical remark
and is **not formalized** here (no counterexample is constructed in this repository).
This theorem is the direction that matters for the repository, because it shows M42's
Corollary 5.3 chain is *available* at the paper's quantifier — see Part 6. -/
theorem isFiniteCyclicGhat_of_isFiniteCyclicGhatAll {μ : LoopEl.cartan N →ₗ[ℂ] ℂ}
    (h : IsFiniteCyclicGhatAll N W μ) (hμ : μ ∈ suppSetGhat N W) :
    IsFiniteCyclicGhat N W μ := by
  obtain ⟨v, hv, hvne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (mem_suppSetGhat.mp hμ)
  exact ⟨v, hvne, hv, fun i j hij r => h v hvne hv i j hij r⟩

/-- The bundled form of `isFiniteCyclicGhat_of_isFiniteCyclicGhatAll`: a family of
paper-faithful predicates over the support yields M42's `hfd` hypothesis. -/
theorem isFiniteCyclicGhat_of_isFiniteCyclicGhatAll_support
    (h : ∀ μ ∈ suppSetGhat N W, IsFiniteCyclicGhatAll N W μ) :
    ∀ μ ∈ suppSetGhat N W, IsFiniteCyclicGhat N W μ :=
  fun μ hμ => isFiniteCyclicGhat_of_isFiniteCyclicGhatAll (h μ hμ) hμ

/-- **M42's Lemma-5.1 hypothesis, re-derived from the paper-faithful one.**  The
bundled `∀ μ ∈ Supp V, IsFiniteCyclicGhat N W μ` that M42's
`AffDich.weylAff_image_suppSetGhat` and its `I(V) = ∅` variants consume follows from
`IsRealRootLocNilGhat` through the paper's `∀`-quantifier rather than through the
`∃`-weakening.  This is a consistency target: it exhibits M42's interface as a
corollary of Part 3, so no downstream statement loses its hypothesis. -/
theorem isFiniteCyclicGhat_bundled_of_isRealRootLocNilGhat (hln : IsRealRootLocNilGhat N W) :
    ∀ μ ∈ suppSetGhat N W, IsFiniteCyclicGhat N W μ :=
  isFiniteCyclicGhat_of_isFiniteCyclicGhatAll_support
    (isFiniteCyclicGhatAll_of_isRealRootLocNilGhat hln)

end GhatRecover

/-! ## Part 5 — the paper's spanning set (l. 1006-1013) at `ĝ` -/

section GhatSpanning

variable {N : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
  [LieRingModule ↥(LoopEl.ghatLieSubalgebra (N := N)) W]
  [LieModule ℂ ↥(LoopEl.ghatLieSubalgebra (N := N)) W]

/-- **The paper's proof of Lemma 5.1, at `ĝ`.**  For a weight vector `v ∈ V_μ` and a
real root `γ = ρ_ij(r)`, the cyclic span of `v` is spanned by a *finite* set of its own
`h_γ`-eigenvectors — the vectors `f_γ^a e_γ^q v` with `q < R`, `a < S_q` of
l. 1006-1013.

This is M39's `AffDich.sl2_exists_finset_span_of_locallyNilpotent` at the
`ĝ`-operators, with `Sl2Rels` supplied by M42's `AffDich.sl2Rels_triple_ghat` and the
`h_γ`-weight hypothesis by `v ∈ V_μ` (through `mem_cartanEigenGhat`).  The paper needs
`v` to be a weight vector precisely for this step (`h_γ` acts on `e_γ^q v` by a
scalar); the repository's `cyclicSpan` absorbs that reduction, which is why the
finite-dimensionality statement of Part 2 needs no weight hypothesis while this
spanning-set statement — the paper's actual construction — does. -/
theorem sl2_exists_finset_span_ghat_of_isRealRootLocNilGhat
    (hln : IsRealRootLocNilGhat N W) {μ : LoopEl.cartan N →ₗ[ℂ] ℂ}
    {v : W} (hv : v ∈ cartanEigenGhat N W μ) (i j : Fin N) (hij : i ≠ j) (r : ℤ) :
    ∃ g : Finset W,
      (∀ x ∈ g, x ∈ cyclicSpan
          (LieModule.toEnd ℂ ↥(LoopEl.ghatLieSubalgebra (N := N)) W
            ⟨sl2E i j r, LoopEl.sl2E_mem_ghat i j hij r⟩)
          (LieModule.toEnd ℂ ↥(LoopEl.ghatLieSubalgebra (N := N)) W
            ⟨sl2F i j r, LoopEl.sl2F_mem_ghat i j hij r⟩) v
        ∧ ∃ ν : ℂ, LieModule.toEnd ℂ ↥(LoopEl.ghatLieSubalgebra (N := N)) W
            ⟨sl2H i j r, LoopEl.sl2H_mem_ghat i j r⟩ x = ν • x)
      ∧ cyclicSpan
          (LieModule.toEnd ℂ ↥(LoopEl.ghatLieSubalgebra (N := N)) W
            ⟨sl2E i j r, LoopEl.sl2E_mem_ghat i j hij r⟩)
          (LieModule.toEnd ℂ ↥(LoopEl.ghatLieSubalgebra (N := N)) W
            ⟨sl2F i j r, LoopEl.sl2F_mem_ghat i j hij r⟩) v
        ≤ Submodule.span ℂ (g : Set W) :=
  sl2_exists_finset_span_of_locallyNilpotent _ _ _ (sl2Rels_triple_ghat i j r hij)
    (mem_cartanEigenGhat.mp hv ⟨sl2H i j r, sl2H_mem_cartan i j r⟩)
    (hln i j hij r).1 (hln i j hij r).2

end GhatSpanning

/-! ## Part 6 — Corollary 5.3 over `ĝ`, at the paper's quantifier -/

section GhatWeylInvariance

variable {N : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
  [LieRingModule ↥(LoopEl.ghatLieSubalgebra (N := N)) W]
  [LieModule ℂ ↥(LoopEl.ghatLieSubalgebra (N := N)) W]

/-- **`s_γ(Supp V) ⊆ Supp V` over `ĝ`, from the paper-faithful Lemma 5.1**
(Corollary 5.3, l. 1095-1096).  M42's `AffDich.sReflect_mem_suppSetGhat` consumes the
`∃`-form; here the hypothesis is the paper's `∀`-form. -/
theorem sReflect_mem_suppSetGhat_of_isFiniteCyclicGhatAll (i j : Fin N) (hij : i ≠ j) (r : ℤ)
    (h : ∀ μ ∈ suppSetGhat N W, IsFiniteCyclicGhatAll N W μ)
    {μ : LoopEl.cartan N →ₗ[ℂ] ℂ} (hμ : μ ∈ suppSetGhat N W) :
    sReflect i j r μ ∈ suppSetGhat N W :=
  sReflect_mem_suppSetGhat i j hij r (isFiniteCyclicGhat_of_isFiniteCyclicGhatAll_support h) hμ

/-- **`s_γ(Supp V) = Supp V` for a single real reflection, over `ĝ`, from the
paper-faithful Lemma 5.1** (Corollary 5.3, l. 1096-1097). -/
theorem sReflectPerm_image_suppSetGhat_of_isFiniteCyclicGhatAll (i j : Fin N) (hij : i ≠ j)
    (r : ℤ) (h : ∀ μ ∈ suppSetGhat N W, IsFiniteCyclicGhatAll N W μ) :
    sReflectPerm i j hij r '' suppSetGhat N W = suppSetGhat N W :=
  sReflectPerm_image_suppSetGhat i j hij r
    (isFiniteCyclicGhat_of_isFiniteCyclicGhatAll_support h)

/-- **The paper's `W_aff Supp V = Supp V` over `ĝ`, from the paper-faithful Lemma
5.1** (Corollary 5.3, `cor:all-real-weyl-invariance`, l. 1069-1090).  Every element of
the affine Weyl group maps the support set onto itself; the hypothesis is the paper's
`∀ 0 ≠ v ∈ V_μ`, not the `∃`-weakening. -/
theorem weylAff_image_suppSetGhat_of_isFiniteCyclicGhatAll
    (h : ∀ μ ∈ suppSetGhat N W, IsFiniteCyclicGhatAll N W μ) (w : weylAff N) :
    (w : Equiv.Perm _) '' suppSetGhat N W = suppSetGhat N W :=
  weylAff_image_suppSetGhat (isFiniteCyclicGhat_of_isFiniteCyclicGhatAll_support h) w

/-- The pointwise form of `weylAff_image_suppSetGhat_of_isFiniteCyclicGhatAll`. -/
theorem weylAff_mem_suppSetGhat_of_isFiniteCyclicGhatAll
    (h : ∀ μ ∈ suppSetGhat N W, IsFiniteCyclicGhatAll N W μ) (w : weylAff N)
    {μ : LoopEl.cartan N →ₗ[ℂ] ℂ} (hμ : μ ∈ suppSetGhat N W) :
    (w : Equiv.Perm _) μ ∈ suppSetGhat N W :=
  weylAff_mem_suppSetGhat (isFiniteCyclicGhat_of_isFiniteCyclicGhatAll_support h) w hμ

end GhatWeylInvariance

/-! ## Part 7 — the paper's §5 hypothesis chain, at the paper's quantifier -/

section GhatNoInjective

variable {N : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
  [LieRingModule ↥(LoopEl.ghatLieSubalgebra (N := N)) W]
  [LieModule ℂ ↥(LoopEl.ghatLieSubalgebra (N := N)) W]

/-- **`I(V) = ∅` at a simple `ĝ`-module gives the paper-faithful Lemma 5.1.**  The
operator dichotomy of Theorem 3.3 (M41's `dichotomy_real_root_ghat`, at the paper's
hypothesis `IsSimpleLieModule ↥ĝ W`) with `I(V) = ∅` makes every real-root operator
pointwise locally nilpotent (M42's `isRealRootLocNilGhat_of_no_injective`), and
Part 3 then yields the paper's `∀ 0 ≠ v ∈ V_μ` form. -/
theorem isFiniteCyclicGhatAll_of_no_injective
    (hsimple : IsSimpleLieModule ↥(LoopEl.ghatLieSubalgebra (N := N)) W)
    (hI : ∀ (i j : Fin N) (hij : i ≠ j) (r : ℤ),
      ¬ Function.Injective (LieModule.toEnd ℂ ↥(LoopEl.ghatLieSubalgebra (N := N)) W
          ⟨sl2E i j r, LoopEl.sl2E_mem_ghat i j hij r⟩)) :
    ∀ μ ∈ suppSetGhat N W, IsFiniteCyclicGhatAll N W μ :=
  isFiniteCyclicGhatAll_of_isRealRootLocNilGhat (isRealRootLocNilGhat_of_no_injective hsimple hI)

/-- **The `W_aff Supp V = Supp V` clause of the paper's Corollary 5.3, at the paper's
own generality and at the paper's own quantifier.**  For a simple `ĝ`-module `W` — the
typeclass context mentions `↥ĝ` and nothing else — in which no real-root operator is
injective (`I(V) = ∅`), every element of the affine Weyl group maps the support set
onto itself.  Both the Lemma-5.1 hypothesis and the support live at `ĝ`, and the
former is the paper's `∀ 0 ≠ v ∈ V_μ`, not the `∃`-weakening of M42's
`weylAff_image_suppSetGhat_of_no_injective`.  The other clauses of Corollary 5.3
(integrability, finite-part integrality, level integrality) are not addressed here. -/
theorem weylAff_image_suppSetGhat_all_of_no_injective
    (hsimple : IsSimpleLieModule ↥(LoopEl.ghatLieSubalgebra (N := N)) W)
    (hI : ∀ (i j : Fin N) (hij : i ≠ j) (r : ℤ),
      ¬ Function.Injective (LieModule.toEnd ℂ ↥(LoopEl.ghatLieSubalgebra (N := N)) W
          ⟨sl2E i j r, LoopEl.sl2E_mem_ghat i j hij r⟩))
    (w : weylAff N) : (w : Equiv.Perm _) '' suppSetGhat N W = suppSetGhat N W :=
  weylAff_image_suppSetGhat_of_isFiniteCyclicGhatAll
    (isFiniteCyclicGhatAll_of_no_injective hsimple hI) w

/-- The pointwise form of `weylAff_image_suppSetGhat_all_of_no_injective`. -/
theorem weylAff_mem_suppSetGhat_all_of_no_injective
    (hsimple : IsSimpleLieModule ↥(LoopEl.ghatLieSubalgebra (N := N)) W)
    (hI : ∀ (i j : Fin N) (hij : i ≠ j) (r : ℤ),
      ¬ Function.Injective (LieModule.toEnd ℂ ↥(LoopEl.ghatLieSubalgebra (N := N)) W
          ⟨sl2E i j r, LoopEl.sl2E_mem_ghat i j hij r⟩))
    (w : weylAff N) {μ : LoopEl.cartan N →ₗ[ℂ] ℂ} (hμ : μ ∈ suppSetGhat N W) :
    (w : Equiv.Perm _) μ ∈ suppSetGhat N W :=
  weylAff_mem_suppSetGhat_of_isFiniteCyclicGhatAll
    (isFiniteCyclicGhatAll_of_no_injective hsimple hI) w hμ

end GhatNoInjective

/-! ## Part 8 — the ambient-model companion -/

section AmbientAll

variable {N : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
  [LieRingModule (LoopEl N) W] [LieModule ℂ (LoopEl N) W]

/-- **Paper Lemma 5.1 with the paper's quantifier, on the ambient model.**  M38's
`AffDich.IsFiniteCyclic` asks for *some* nonzero `μ`-eigenvector with
finite-dimensional `sl₂`-cyclic span; this is the same predicate with the paper's
`∀ 0 ≠ v ∈ V_μ`.

The paper's algebra is `ĝ`, so the paper-faithful targets of this module are the
`...Ghat` ones; this companion keeps the repository's older ambient convention in
step.  As in Part 1, the `μ ∈ Supp V` clause is a hypothesis of the paper's sentence,
not part of the predicate. -/
def IsFiniteCyclicAll (N : ℕ) (W : Type*) [AddCommGroup W] [Module ℂ W]
    [LieRingModule (LoopEl N) W] [LieModule ℂ (LoopEl N) W]
    (μ : LoopEl.cartan N →ₗ[ℂ] ℂ) : Prop :=
  ∀ v : W, v ≠ 0 → v ∈ cartanEigen N W μ →
    ∀ (i j : Fin N), i ≠ j → ∀ r : ℤ,
      FiniteDimensional ℂ (cyclicSpan
        (LieModule.toEnd ℂ (LoopEl N) W (sl2E i j r))
        (LieModule.toEnd ℂ (LoopEl N) W (sl2F i j r)) v)

/-- **The operator-level content of Lemma 5.1 on the ambient model, for an arbitrary
vector.**  Under M39's `AffDich.IsRealRootLocNil`, the `sl₂`-cyclic span of every
`v : W` is finite-dimensional for every real root. -/
theorem finiteDimensional_cyclicSpan_of_isRealRootLocNil (hln : IsRealRootLocNil N W)
    (v : W) (i j : Fin N) (hij : i ≠ j) (r : ℤ) :
    FiniteDimensional ℂ (cyclicSpan
      (LieModule.toEnd ℂ (LoopEl N) W (sl2E i j r))
      (LieModule.toEnd ℂ (LoopEl N) W (sl2F i j r)) v) :=
  finiteDimensional_cyclicSpan_of_locallyNilpotent _ _ v (hln i j hij r).1 (hln i j hij r).2

/-- **The paper's Lemma 5.1 in its bundled `∀ μ ∈ Supp V` form, on the ambient
model.**  The ambient analogue of `isFiniteCyclicGhatAll_of_isRealRootLocNilGhat`. -/
theorem isFiniteCyclicAll_of_isRealRootLocNil (hln : IsRealRootLocNil N W) :
    ∀ μ ∈ suppSet N W, IsFiniteCyclicAll N W μ :=
  fun _ _ v _ _ i j hij r => finiteDimensional_cyclicSpan_of_isRealRootLocNil hln v i j hij r

/-- **The ambient paper-faithful form implies M38's `∃`-form.**  The ambient analogue
of `isFiniteCyclicGhat_of_isFiniteCyclicGhatAll`. -/
theorem isFiniteCyclic_of_isFiniteCyclicAll {μ : LoopEl.cartan N →ₗ[ℂ] ℂ}
    (h : IsFiniteCyclicAll N W μ) (hμ : μ ∈ suppSet N W) : IsFiniteCyclic N W μ := by
  obtain ⟨v, hv, hvne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (mem_suppSet.mp hμ)
  exact ⟨v, hvne, hv, fun i j hij r => h v hvne hv i j hij r⟩

/-- The bundled form of `isFiniteCyclic_of_isFiniteCyclicAll`: the ambient analogue of
`isFiniteCyclicGhat_of_isFiniteCyclicGhatAll_support`. -/
theorem isFiniteCyclic_of_isFiniteCyclicAll_support
    (h : ∀ μ ∈ suppSet N W, IsFiniteCyclicAll N W μ) :
    ∀ μ ∈ suppSet N W, IsFiniteCyclic N W μ :=
  fun μ hμ => isFiniteCyclic_of_isFiniteCyclicAll (h μ hμ) hμ

end AmbientAll

/-! ## Part 9 — the definitional bridge between the two quantifier forms -/

section Bridge

variable {N : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
  [LieRingModule (LoopEl N) W] [LieModule ℂ (LoopEl N) W]

/-- **The two paper-faithful predicates agree** on a module carrying the ambient
action.  As with M42's `isFiniteCyclicGhat_iff`, the `ĝ`-action is the ambient one
restricted (`LieSubalgebra.lieRingModule`), so the two predicates are the same formula
and the proof is `Iff.rfl`.  This is the precise sense in which Part 8's companion
*loses nothing*: it is the same statement on the smaller hypothesis class. -/
theorem isFiniteCyclicAll_iff {μ : LoopEl.cartan N →ₗ[ℂ] ℂ} :
    IsFiniteCyclicAll N W μ ↔ IsFiniteCyclicGhatAll N W μ := Iff.rfl

end Bridge

end AffDich
