import AffDich.Sl2Lem52
import AffDich.Sl2CycEigen
import AffDich.WeightModule
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Finsupp.Span

/-!
# M35: the paper's own module, instantiated

Two bridges are delivered here.

**Bridge 1 — instantiation.**  `AffDich.Sl2Lem52` states the abstract form of
the paper's Lemma 5.2 (`lem:all-real-integral-root-strings`, main.tex
l. 1021-1034) with the hypothesis `IsEigenSpanned h U`.  `AffDich.Sl2CycEigen`
(M34) supplies that hypothesis at the instantiation the paper actually uses,
namely `U = U(𝔰_γ)v = cyclicSpan e f w` with `w` an `h`-weight vector and
`U(𝔰_γ)v` finite-dimensional (paper Lemma 5.1, l. 999-1018).  Until now the
combination "§5 machine + discharged hypothesis" was a *manual meta-claim*;
this module makes it an auditable theorem:

* `sl2_cyclicSpan_lemma52` — Lemma 5.2's integrality clause and both
  conditional injectivity clauses, on the paper's own module, with the
  `IsEigenSpanned` hypothesis and the `e`/`f`-stability discharged.  The
  finite-dimensionality input is *not* discharged: it is the paper's own
  hypothesis from Lemma 5.1, passed through.  The remaining inputs are
  therefore exactly the paper's: `w` is an `h`-weight vector,
  `cyclicSpan e f w` is finite-dimensional, and `0 ≠ v ∈ cyclicSpan e f w`
  has `h`-weight `m`.  Complete reducibility is used nowhere (M34 replaced it
  by the spanning argument of the paper's own Lemma 5.1 proof).
* `sl2_cyclicSpan_weight_integral` — the integrality clause alone, i.e. the
  paper's `m_γ ∈ ℤ`, at the same instantiation.

Scope of the two: the paper's items (1) and (2) quantify over the *ambient*
weight space `V_μ` (l. 1024-1034), whereas these targets assert non-vanishing
of `f^q v`, resp. `e^q v`, for `v` in the finite-dimensional cyclic span
`U(𝔰_γ)w`.  The Lean statement is therefore *weaker* than the paper's literal
form; it recovers the paper's form once Lemma 5.1 is applied with `w := v` for
an arbitrary `0 ≠ v ∈ V_μ`, since `v` is itself an `h`-weight vector.
Equivalently, by linearity, the conclusion is injectivity of `f^q`, resp.
`e^q`, on the weight-`m` part `U ∩ V_m` of the cyclic span.

**Bridge 2 — the weight-module setting.**  The paper *defines* its ambient
space to be a weight module, `V = ⊕_μ V_μ` with `V_μ = {v : h v = μ(h) v}`
(main.tex l. 303-315).  The M34 review (finding F2) recorded that in that
setting `IsEigenSpanned` is elementary for *any* finite-dimensional `h`-stable
`U`, but that the repository had no Lean bridge from the weight decomposition
to `IsEigenSpanned`.  This module supplies it:

* `sl2_exists_eigenfamily_of_weightDecomposition` — every finite set of
  vectors lies in the span of a finite family of `h`-eigenvectors, given the
  weight decomposition and the eigenvalue function;
* `sl2_isEigenSpanned_of_weightDecomposition` — **the bridge**: in a weight
  module with `h` acting on `V_μ` by the scalar `χ μ`, every
  finite-dimensional `h`-stable submodule is eigen-spanned.

The proof is the Vandermonde/interpolation argument the M34 review described
(polynomial `∏_{d ≠ δ} (X - d)` applied to `h`), and it needs only the
*covering* half `⨆ μ, V_μ = ⊤` of the weight decomposition, not the
separatedness `disj`.

**Honest boundary.**  Nothing here closes the abstract-operator gap: for a
`ℂ`-module carrying only `Sl2Rels` and no weight decomposition,
`IsEigenSpanned h U` for an arbitrary finite-dimensional `e f h`-stable `U`
remains unproved (it is Weyl-strength; see `AffDich.Sl2CycEigen`'s header and
`AffDich.Sl2Semisimp`'s honest boundary).  Bridge 2 replaces that gap by an
explicit hypothesis on the module — which is exactly how the paper's own
setting is presented — it does not prove it.  The reflected-weight clause of
Lemma 5.2 (l. 1036-1037) is likewise untouched: it needs the affine Weyl
group action on weights, which is not formalized.
-/

namespace AffDich

section Sl2PaperInst

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- **Paper Lemma 5.2 at the paper's own module.**  Let `w` be an `h`-weight
vector whose cyclic span `U(𝔰_γ)w` is finite-dimensional (paper Lemma 5.1),
and let `0 ≠ v ∈ U(𝔰_γ)w` have `h`-weight `m`.  Then `m` is an integer, and
with `m = z` the lowering operator satisfies `f^q v ≠ 0` for `0 ≤ q ≤ z` while
the raising operator satisfies `e^q v ≠ 0` for `0 ≤ q ≤ -z`.

This is `AffDich.sl2_weight_integral_and_string_injective` instantiated at
`U = cyclicSpan e f w`; the `IsEigenSpanned` hypothesis of that theorem is
discharged by `AffDich.sl2_cyclicSpan_isEigenSpanned_of_finiteDimensional`
(M34), and `e`-, `f`-stability by the paper's own PBW-free stand-ins
`AffDich.cyclicSpan_stable_e` / `AffDich.cyclicSpan_stable_f`.  The paper
reaches the same conclusion through complete reducibility (l. 1043-1044);
this route does not. -/
theorem sl2_cyclicSpan_lemma52 (e f h : Module.End ℂ W) (r : Sl2Rels e f h)
    {w : W} {m₀ : ℂ} (hw : h w = m₀ • w)
    (hfd : FiniteDimensional ℂ (cyclicSpan e f w))
    {v : W} (hvU : v ∈ cyclicSpan e f w) (hvne : v ≠ 0) {m : ℂ}
    (hvm : h v = m • v) :
    ∃ z : ℤ, m = (z : ℂ) ∧
      ((0 : ℤ) ≤ z → ∀ q : ℕ, (q : ℤ) ≤ z → (f^[q]) v ≠ 0) ∧
      (z ≤ 0 → ∀ q : ℕ, (q : ℤ) ≤ -z → (e^[q]) v ≠ 0) :=
  sl2_weight_integral_and_string_injective e f h r
    (sl2_cyclicSpan_isEigenSpanned_of_finiteDimensional e f h r hw hfd)
    hfd
    (fun x hx => cyclicSpan_stable_e e f h r hw x hx)
    (fun x hx => cyclicSpan_stable_f e f w x hx)
    hvU hvne hvm

/-- **The paper's `m_γ ∈ ℤ`, at the paper's own module.**  Integrality clause
of Lemma 5.2 alone: any `h`-weight `m` of a vector of the finite-dimensional
cyclic span of an `h`-weight vector is an integer.

This is `AffDich.sl2_weight_integral_of_eigenSpanned` (M30) instantiated at
`U = cyclicSpan e f w` with the same discharge as
`AffDich.sl2_cyclicSpan_lemma52`. -/
theorem sl2_cyclicSpan_weight_integral (e f h : Module.End ℂ W) (r : Sl2Rels e f h)
    {w : W} {m₀ : ℂ} (hw : h w = m₀ • w)
    (hfd : FiniteDimensional ℂ (cyclicSpan e f w))
    {v : W} (hvU : v ∈ cyclicSpan e f w) (hvne : v ≠ 0) {m : ℂ}
    (hvm : h v = m • v) :
    ∃ z : ℤ, m = (z : ℂ) :=
  sl2_weight_integral_of_eigenSpanned e f h r
    (sl2_cyclicSpan_isEigenSpanned_of_finiteDimensional e f h r hw hfd)
    hfd
    (fun x hx => cyclicSpan_stable_e e f h r hw x hx)
    (fun x hx => cyclicSpan_stable_f e f w x hx)
    hvU hvne hvm

end Sl2PaperInst

section Sl2WeightBridge

variable {W : Type*} [AddCommGroup W] [Module ℂ W]
variable {Μ : Type*} [AddCommGroup Μ]

/-- **Extraction of a finite eigen-family from a weight decomposition.**  Let
`W` carry a weight decomposition `W = ⨆ μ, V_μ` (paper §2, l. 303-315) on
which `h` acts on `V_μ` by the scalar `χ μ`.  Then every finite set of vectors
of `W` lies in the span of a finite family of `h`-eigenvectors.

The proof uses only the covering half `⨆ μ, V_μ = ⊤` of the weight
decomposition: `Submodule.mem_iSup_iff_exists_finset` reduces `x ∈ ⨆ μ, V_μ`
to finitely many weights, the sup of those finitely many subspaces is the span
of their union, and `Submodule.mem_span_iff_exists_finset_subset` extracts an
explicit finite linear combination whose terms are weight vectors, hence
eigenvectors. -/
theorem sl2_exists_eigenfamily_of_weightDecomposition (wd : WeightDecomposition W Μ)
    (h : Module.End ℂ W) (χ : Μ → ℂ)
    (hact : ∀ μ : Μ, ∀ x ∈ wd.weights μ, h x = χ μ • x) (S : Finset W) :
    ∃ (k : ℕ) (y : Fin k → W) (ν : Fin k → ℂ),
      (∀ i, h (y i) = ν i • y i) ∧
        (↑S : Set W) ⊆ Submodule.span ℂ (Set.range y) := by
  classical
  -- a single vector is a finite combination of weight vectors
  have hsingle : ∀ x : W, ∃ t : Finset W,
      (↑t : Set W) ⊆ ⋃ μ, (wd.weights μ : Set W) ∧
        x ∈ Submodule.span ℂ (t : Set W) := by
    intro x
    have hmem : x ∈ ⨆ μ, wd.weights μ := by
      rw [wd.cover]
      exact Submodule.mem_top
    obtain ⟨s, hs⟩ := Submodule.mem_iSup_iff_exists_finset.mp hmem
    have hle : (⨆ μ ∈ s, wd.weights μ) ≤
        Submodule.span ℂ (⋃ μ ∈ s, (wd.weights μ : Set W)) := by
      refine iSup_le fun μ => iSup_le fun hμ => ?_
      intro y hy
      exact Submodule.subset_span (Set.mem_iUnion.mpr ⟨μ, Set.mem_iUnion.mpr ⟨hμ, hy⟩⟩)
    obtain ⟨f, t, ht, -, hsum⟩ :=
      Submodule.mem_span_iff_exists_finset_subset.mp (hle hs)
    refine ⟨t, ?_, ?_⟩
    · intro y hy
      have h1 := ht hy
      simp only [Set.mem_iUnion] at h1
      obtain ⟨μ, -, hμ⟩ := h1
      exact Set.mem_iUnion.mpr ⟨μ, hμ⟩
    · rw [← hsum]
      exact Submodule.sum_mem _ fun a ha => Submodule.smul_mem _ _ (Submodule.subset_span ha)
  let tOf : W → Finset W := fun x => Classical.choose (hsingle x)
  have htOf_sub : ∀ x : W, (tOf x : Set W) ⊆ ⋃ μ, (wd.weights μ : Set W) :=
    fun x => (Classical.choose_spec (hsingle x)).1
  have htOf_span : ∀ x : W, x ∈ Submodule.span ℂ (tOf x : Set W) :=
    fun x => (Classical.choose_spec (hsingle x)).2
  let T : Finset W := S.biUnion tOf
  have hTsub' : (↑T : Set W) ⊆ ⋃ μ, (wd.weights μ : Set W) := by
    intro z hz
    obtain ⟨x, -, hxz⟩ := Finset.mem_biUnion.mp hz
    exact htOf_sub x hxz
  have hSspan : (↑S : Set W) ⊆ Submodule.span ℂ (T : Set W) := by
    intro s hs
    exact Submodule.span_mono (fun z hz => Finset.mem_biUnion.mpr ⟨s, hs, hz⟩) (htOf_span s)
  let μOf : T → Μ := fun i => Classical.choose (Set.mem_iUnion.mp (hTsub' i.2))
  have hμOf : ∀ i : T, (i : W) ∈ wd.weights (μOf i) :=
    fun i => Classical.choose_spec (Set.mem_iUnion.mp (hTsub' i.2))
  refine ⟨T.card, fun i => ((T.equivFin.symm i : T) : W),
    fun i => χ (μOf (T.equivFin.symm i)), ?_, ?_⟩
  · intro i
    exact hact _ _ (hμOf (T.equivFin.symm i))
  · have hrange : Set.range (fun i : Fin T.card => ((T.equivFin.symm i : T) : W))
        = (T : Set W) := by
      ext z
      constructor
      · rintro ⟨i, rfl⟩
        exact (T.equivFin.symm i).2
      · intro hz
        exact ⟨T.equivFin ⟨z, hz⟩, by simp⟩
    rw [hrange]
    exact hSspan

/-- **The weight-module bridge to `IsEigenSpanned`** (M34 review, finding F2).
Let `W = ⨆ μ, V_μ` be a weight decomposition on which `h` acts on `V_μ` by the
scalar `χ μ`.  Then every finite-dimensional `h`-stable submodule `U ≤ W` is
spanned by finitely many of its own `h`-eigenvectors, i.e.
`IsEigenSpanned h U`.

This is the setting in which the paper's §5 actually lives: `V` is *defined*
to be a weight module with `V_μ = {v : h v = μ(h) v}` (main.tex l. 303-315,
used at l. 959).  Consequently the `IsEigenSpanned` hypothesis of
`AffDich.Sl2CRdec` / `AffDich.Sl2Lem52` is elementary in that setting for
**any** finite-dimensional `h`-stable `U`, not only for cyclic spans — the
claim recorded as a residual gap in `AffDich.Sl2CycEigen`'s honest boundary.

The proof is the interpolation argument: a finite spanning set of `U` is
written as a finite combination of weight vectors
(`sl2_exists_eigenfamily_of_weightDecomposition`), the polynomial
`∏_{d ≠ δ} (X - d)` in `h` filters out the `δ`-eigenspace component, and that
component lies in `U` because `U` is `h`-stable — this is
`AffDich.sl2_stable_sub_spanned_by_eigvecs` applied to the extracted family.
Finiteness of the resulting family comes from `Module.Finite ℂ U` via
`AffDich.sl2_exists_finset_span`.

Note the hypotheses actually used: only the covering half `cover` of
`WeightDecomposition` enters, not the separatedness `disj`. -/
theorem sl2_isEigenSpanned_of_weightDecomposition (wd : WeightDecomposition W Μ)
    (h : Module.End ℂ W) (χ : Μ → ℂ)
    (hact : ∀ μ : Μ, ∀ x ∈ wd.weights μ, h x = χ μ • x)
    {U : Submodule ℂ W} (hUh : ∀ x ∈ U, h x ∈ U) (hfdU : Module.Finite ℂ U) :
    IsEigenSpanned h U := by
  classical
  obtain ⟨S, hSU, hspanS⟩ := sl2_exists_finset_span (U := U) hfdU
  obtain ⟨k, y, ν, hy, hSspan⟩ :=
    sl2_exists_eigenfamily_of_weightDecomposition wd h χ hact S
  have hUspan : U ≤ Submodule.span ℂ (Set.range y) :=
    le_trans hspanS (Submodule.span_le.mpr hSspan)
  have hW₁ : U ≤ Submodule.span ℂ {x : W | x ∈ U ∧ ∃ ν : ℂ, h x = ν • x} :=
    sl2_stable_sub_spanned_by_eigvecs h (Submodule.span ℂ (Set.range y)) U y ν hy
      (fun i => Submodule.subset_span (Set.mem_range_self i)) le_rfl hUspan hUh
  have hD : ∀ s : W, ∃ D : Finset W,
      (s ∈ S → (↑D : Set W) ⊆ {x : W | x ∈ U ∧ ∃ ν : ℂ, h x = ν • x}) ∧
        (s ∈ S → s ∈ Submodule.span ℂ (D : Set W)) := by
    intro s
    by_cases hs : s ∈ S
    · obtain ⟨f, D, hDsub, -, hsum⟩ :=
        Submodule.mem_span_iff_exists_finset_subset.mp (hW₁ (hSU hs))
      exact ⟨D, fun _ => hDsub, fun _ => by
        rw [← hsum]
        exact Submodule.sum_mem _ fun a ha => Submodule.smul_mem _ _ (Submodule.subset_span ha)⟩
    · exact ⟨∅, fun h => absurd h hs, fun h => absurd h hs⟩
  choose D hDsub hDspan using hD
  let Dtot : Finset W := S.biUnion D
  have hDtot_sub : (↑Dtot : Set W) ⊆ {x : W | x ∈ U ∧ ∃ ν : ℂ, h x = ν • x} := by
    intro z hz
    obtain ⟨s, hs, hzs⟩ := Finset.mem_biUnion.mp hz
    exact hDsub s hs hzs
  have hDtot_span : U ≤ Submodule.span ℂ (Dtot : Set W) := by
    refine le_trans hspanS (Submodule.span_le.mpr fun s hs => ?_)
    exact Submodule.span_mono (fun z hz => Finset.mem_biUnion.mpr ⟨s, hs, hz⟩) (hDspan s hs)
  exact exists_fin_eigenfamily (Dtot : Set W) hDtot_sub Dtot.finite_toSet hDtot_span

end Sl2WeightBridge

end AffDich
