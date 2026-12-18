import AffDich.Sl2Semisimp
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# M34: closing the `h`-semisimplicity boundary for the paper's cyclic module

The paper's §5 machinery carries the "spanned by `h`-eigenvectors" hypothesis
either as an explicit `Fin`-indexed eigen-family (`AffDich.Sl2CR`,
`Sl2CRcomp`) or as the packaged predicate `IsEigenSpanned` (defined in
`AffDich.Sl2CRdec`, and used by `AffDich.Sl2CRdec` and `AffDich.Sl2Lem52`).
In the paper that hypothesis is *derived* at l. 1043-1046 from complete
reducibility of the finite-dimensional module `U(s_γ)v`.

This module **removes that dependency for the paper's own presentation of the
module**.  The observation is that the paper's proof of Lemma 5.1
(l. 999-1018, especially l. 1010-1013) already exhibits a *finite* spanning
set of *weight* vectors:
pointwise local nilpotence gives `R` with `e_γ^R v = 0`, and for each of the
finitely many vectors `e_γ^q v` (`q < R`) an integer `S_q` with
`f_γ^{S_q} e_γ^q v = 0`; the paper then says

> "Here it suffices to take `q < R` and `a < S_q`.  Moreover, `e_γ^q v` is an
> `h_γ`-weight vector, so the factor `h_γ^b` acts on it by a scalar.  Only
> finitely many vectors are therefore needed to span `U(𝔰_γ)v`."

That is exactly a finite family of `h`-eigenvectors spanning the cyclic span,
i.e. `IsEigenSpanned h (cyclicSpan e f w)` — obtained from the *same*
finite-dimensionality input, with **no** complete reducibility anywhere.

Delivered here:

* `sl2_generator_weight` — every PBW generator `f^a e^q w` of the cyclic span
  is an `h`-eigenvector, of weight `m + 2q - 2a` (the paper's "the factor
  `h_γ^b` acts on it by a scalar" step);
* `sl2_cyclicSpan_exists_finset_span` — the finite family
  `{f^a e^q w : q < R, a < S_q}` is a finite set of `h`-eigenvectors lying in
  and spanning `cyclicSpan e f w` (the paper's Lemma 5.1 spanning step);
* `sl2_cyclicSpan_isEigenSpanned` — **the main theorem**: the cyclic span of an
  `h`-weight vector is eigen-spanned, from the termination data `R`, `S_q`
  alone.  This discharges the `IsEigenSpanned` hypothesis of
  `AffDich.Sl2CRdec`/`Sl2Lem52` *at the instantiation* `U = U(𝔰_γ)v` (those
  two modules' theorems are unchanged and still carry the hypothesis);
* `sl2_e_pow_eq_zero_of_finiteDimensional`,
  `sl2_f_iterate_eq_zero_of_finiteDimensional` — conversely, the termination
  data `R`, `S_q` is *redundant*: finite-dimensionality of the cyclic span
  forces it (the `e`-string and each `f`-string consist of `h`-eigenvectors of
  pairwise distinct weights, hence are linearly independent);
* `sl2_cyclicSpan_isEigenSpanned_of_finiteDimensional` — the resulting
  hypothesis-free form: a *finite-dimensional* cyclic span of an `h`-weight
  vector is eigen-spanned.  This is the paper's Lemma 5.1 hypothesis with the
  paper's Lemma 5.2 conclusion for `IsEigenSpanned`;
* `sl2_isEigenSpanned_of_le_cyclicSpan` — hence every finite-dimensional
  `h`-stable submodule of such a cyclic span is eigen-spanned.

**Honest boundary.** What is closed here is the `IsEigenSpanned` hypothesis for
modules *presented as a cyclic span of an `h`-weight vector* — which is the
object the paper's §5 actually feeds to that hypothesis (`U = U(𝔰_γ)v` with
`v` a weight vector, main.tex l. 1041-1043).  The §5 theorems themselves still
carry the hypothesis; M34 supplies its discharge at that instantiation.

Two residual statements should not be conflated:

* *In the abstract operator setting* (a `ℂ`-module `W` carrying only `Sl2Rels`),
  `IsEigenSpanned h U` for an arbitrary finite-dimensional `e f h`-stable `U` is
  **not** proved here.  It is true, and is equivalent to `sl₂`-module
  semisimplicity (Weyl's theorem); mathlib has `Module.End.IsSemisimple` and the
  eigen-spanning direction `IsSemisimple.iSup_eigenspace_eq_top`, but no theorem
  producing semisimplicity of `h` on a finite-dimensional `sl₂`-module, and the
  two candidate routes recorded in the `Honest boundary` paragraph of
  `AffDich.Sl2Semisimp` (Casimir primary decomposition; trace/Jordan argument
  for `ad h`) remain unformalized.  `AffDich.Sl2CRcomp` still records that its
  Casimir splitting argument is not formalized.
* *In the paper's own setting* the residual statement is **not** a Weyl-strength
  gap.  The paper *defines* its ambient space to be a weight module, i.e. an
  `ĥ`-**semisimple** module `V = ⊕_μ V_μ` with `V_μ = {v : hv = μ(h)v}`
  (main.tex l. 303-315), and takes `V` to be such a module (l. 959).  Hence
  `h_γ ∈ ĥ` acts diagonally on `V`, and for *any* `h_γ`-stable subspace `U ≤ V`
  the interpolation argument (`h^k x ∈ U` for all `k`, then Vandermonde) gives
  `U ≤ span (U ∩ eigenvectors)`, so `IsEigenSpanned h_γ U` holds for every
  finite-dimensional `h_γ`-stable `U` — no complete reducibility, no Weyl, and
  **not** restricted to cyclic spans.  The interpolation device already exists in
  this repository as `AffDich.sl2_hstable_interpolation_filter`
  (`AffDich.Sl2CR`) and `AffDich.sl2_stable_sub_spanned_by_eigvecs`
  (`AffDich.Sl2CRdec`), but both currently *take* an eigen-family as a
  hypothesis; re-running the same argument against the weight decomposition is
  the next round's target.  Nothing in this module depends on that step.

Note finally that the *injectivity* clauses and the reflected-weight clause of
Lemma 5.2 (l. 1025-1037) do use complete reducibility in the paper, and are
untouched by this module.
-/

namespace AffDich

section Sl2CycEigen

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- **Every PBW generator of the cyclic span is an `h`-eigenvector.**  For an
`h`-weight vector `w` of weight `m`, the generator `f^a e^q w` of
`AffDich.cyclicSpan` has `h`-weight `m + 2q - 2a`.

This is the paper's step at l. 1011 ("`e_γ^q v` is an `h_γ`-weight vector,
so the factor `h_γ^b` acts on it by a scalar"), iterated: raising first
(`sl2_e_pow_weight`) and then lowering (`sl2_f_pow_weight`). -/
theorem sl2_generator_weight (e f h : Module.End ℂ W) (r : Sl2Rels e f h)
    {w : W} {m : ℂ} (hw : h w = m • w) (a q : ℕ) :
    h ((f^[a]) ((e^[q]) w)) =
      ((m + (2 * q : ℂ)) - (2 * a : ℂ)) • (f^[a]) ((e^[q]) w) :=
  sl2_f_pow_weight e f h r (sl2_e_pow_weight e f h r hw q) a

/-- **Paper Lemma 5.1, finite spanning form** (l. 999-1018).  If `e` is
nilpotent on the `h`-weight vector `w` (index `R`) and `f` is nilpotent on
each of the finitely many `e^q w` with `q < R` (indices `T q`), then the
cyclic span `cyclicSpan e f w` is the span of the *finite* set
`{f^a e^q w : q < R, a < T q}` — and each of those vectors is an
`h`-eigenvector lying in the cyclic span.

This extracts, as a reusable statement, the spanning argument already used
inside `AffDich.finiteDimensional_cyclicSpan` (M22), and adds the weight
computation `sl2_generator_weight`.  The pair (finite spanning set, all
eigenvectors) is exactly the input of `AffDich.exists_fin_eigenfamily`. -/
theorem sl2_cyclicSpan_exists_finset_span (e f h : Module.End ℂ W) (r : Sl2Rels e f h)
    {w : W} {m : ℂ} (hw : h w = m • w)
    (R : ℕ) (T : ℕ → ℕ) (heR : (e^[R]) w = 0)
    (hT : ∀ q : ℕ, (f^[T q]) ((e^[q]) w) = 0) :
    ∃ g : Finset W,
      (∀ x ∈ g, x ∈ cyclicSpan e f w ∧ ∃ ν : ℂ, h x = ν • x) ∧
        cyclicSpan e f w ≤ Submodule.span ℂ (g : Set W) := by
  classical
  set G : Finset (ℕ × ℕ) :=
    (Finset.range R).biUnion fun q => (Finset.range (T q)).image fun a => (a, q) with hG
  set g : Finset W := G.image fun p => (f^[p.1]) ((e^[p.2]) w) with hg
  refine ⟨g, ?_, ?_⟩
  · intro x hx
    obtain ⟨p, _hpG, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨Submodule.subset_span (Set.mem_range.mpr ⟨p, rfl⟩),
      ⟨_, sl2_generator_weight e f h r hw p.1 p.2⟩⟩
  · have hsub : Set.range (fun p : ℕ × ℕ => (f^[p.1]) ((e^[p.2]) w))
        ⊆ Submodule.span ℂ (g : Set W) := by
      intro y hy
      obtain ⟨⟨a, q⟩, rfl⟩ := Set.mem_range.mp hy
      by_cases hq : q < R
      · by_cases ha : a < T q
        · have hmem : (a, q) ∈ G := by
            refine Finset.mem_biUnion.mpr ⟨q, Finset.mem_range.mpr hq, ?_⟩
            exact Finset.mem_image.mpr ⟨a, Finset.mem_range.mpr ha, rfl⟩
          exact Submodule.subset_span (Finset.mem_image.mpr ⟨(a, q), hmem, rfl⟩)
        · obtain ⟨a', rfl⟩ : ∃ a', a = a' + T q := ⟨a - T q, by omega⟩
          rw [Function.iterate_add_apply, hT q, sl2_iterate_zero f a']
          exact Submodule.zero_mem _
      · obtain ⟨q', rfl⟩ : ∃ q', q = q' + R := ⟨q - R, by omega⟩
        rw [Function.iterate_add_apply e q' R w, heR, sl2_iterate_zero e q']
        rw [sl2_iterate_zero f a]
        exact Submodule.zero_mem _
    rw [cyclicSpan]
    exact Submodule.span_le.mpr hsub

/-- **The `h`-semisimplicity boundary closed for the paper's cyclic module.**
If `w` is an `h`-weight vector and `e` is nilpotent on `w` while `f` is
nilpotent on each `e^q w`, then `cyclicSpan e f w` is spanned by finitely many
`h`-eigenvectors lying in it — i.e. `IsEigenSpanned h (cyclicSpan e f w)`.

This is the predicate that `AffDich.Sl2CRdec` and `AffDich.Sl2Lem52` take as a
hypothesis.  The paper derives it at l. 1043-1046 from complete reducibility
of `U(𝔰_γ)v`; the derivation here needs no complete reducibility, using only
the finite weight-vector spanning set of the paper's own Lemma 5.1 proof. -/
theorem sl2_cyclicSpan_isEigenSpanned (e f h : Module.End ℂ W) (r : Sl2Rels e f h)
    {w : W} {m : ℂ} (hw : h w = m • w)
    (R : ℕ) (heR : (e^[R]) w = 0)
    (hT : ∀ q : ℕ, ∃ T : ℕ, (f^[T]) ((e^[q]) w) = 0) :
    IsEigenSpanned h (cyclicSpan e f w) := by
  classical
  choose T hT using hT
  obtain ⟨g, hg, hgspan⟩ := sl2_cyclicSpan_exists_finset_span e f h r hw R T heR hT
  exact exists_fin_eigenfamily (g : Set W) hg g.finite_toSet hgspan

/-- **Finite-dimensionality forces `e` to be nilpotent on `w`.**  If the cyclic
span of the `h`-weight vector `w` is finite-dimensional, then some iterate of
`e` kills `w`.

The proof is the paper's elementary input in reverse: the vectors `e^q w` are
`h`-eigenvectors of pairwise distinct weights `m + 2q`, hence linearly
independent (`AffDich.sl2_estring_linearIndependent`); an infinite linearly
independent family cannot live inside a finite-dimensional space. -/
theorem sl2_e_pow_eq_zero_of_finiteDimensional (e f h : Module.End ℂ W) (r : Sl2Rels e f h)
    {w : W} {m : ℂ} (hw : h w = m • w)
    (hfd : FiniteDimensional ℂ (cyclicSpan e f w)) :
    ∃ R : ℕ, (e^[R]) w = 0 := by
  classical
  by_contra hc
  push Not at hc
  have hLI : LinearIndependent ℂ (fun k : ℕ => (e^[k]) w) :=
    sl2_estring_linearIndependent e f h r hw hc
  obtain ⟨S, _hSU, hspanS⟩ := sl2_exists_finset_span (U := cyclicSpan e f w) hfd
  have hle : Set.range (fun k : ℕ => (e^[k]) w) ≤ Submodule.span ℂ (S : Set W) := by
    rintro y ⟨k, rfl⟩
    exact hspanS (Submodule.subset_span (Set.mem_range.mpr ⟨(0, k), by simp⟩))
  have hfin : Finite ℕ :=
    LinearIndependent.finite_of_le_span_finite (fun k : ℕ => (e^[k]) w) hLI (S : Set W) hle
  exact hfin.false

/-- **Finite-dimensionality forces `f` to be nilpotent on each `e^q w`.**  If
the cyclic span of the `h`-weight vector `w` is finite-dimensional, then for
every `q` some iterate of `f` kills `e^q w` (vacuously for the `q` with
`e^q w = 0`).

Again the reason is eigenvector independence: `f^a (e^q w)` has weights
`m + 2q - 2a`, pairwise distinct in `a`. -/
theorem sl2_f_iterate_eq_zero_of_finiteDimensional (e f h : Module.End ℂ W)
    (r : Sl2Rels e f h) {w : W} {m : ℂ} (hw : h w = m • w)
    (hfd : FiniteDimensional ℂ (cyclicSpan e f w)) (q : ℕ) :
    ∃ T : ℕ, (f^[T]) ((e^[q]) w) = 0 := by
  classical
  by_cases hq : (e^[q]) w = 0
  · exact ⟨0, by rw [Function.iterate_zero_apply, hq]⟩
  · by_contra hc
    push Not at hc
    have hLI : LinearIndependent ℂ (fun a : ℕ => (f^[a]) ((e^[q]) w)) :=
      sl2_string_linearIndependent e f h r (sl2_e_pow_weight e f h r hw q) hc
    obtain ⟨S, _hSU, hspanS⟩ := sl2_exists_finset_span (U := cyclicSpan e f w) hfd
    have hle : Set.range (fun a : ℕ => (f^[a]) ((e^[q]) w)) ≤
        Submodule.span ℂ (S : Set W) := by
      rintro y ⟨a, rfl⟩
      exact hspanS (Submodule.subset_span (Set.mem_range.mpr ⟨(a, q), rfl⟩))
    have hfin : Finite ℕ :=
      LinearIndependent.finite_of_le_span_finite (fun a : ℕ => (f^[a]) ((e^[q]) w)) hLI
        (S : Set W) hle
    exact hfin.false

/-- **The paper's Lemma 5.1 hypothesis with the `IsEigenSpanned` conclusion.**
If the cyclic span of an `h`-weight vector is finite-dimensional — the
hypothesis of the paper's Lemma 5.1, `lem:all-real-cyclic-sl2` — then it is
spanned by finitely many of its own `h`-eigenvectors.

This is the hypothesis-free form of `sl2_cyclicSpan_isEigenSpanned`: the
termination data `R`, `S_q` of the paper's proof is recovered from
finite-dimensionality (`sl2_e_pow_eq_zero_of_finiteDimensional`,
`sl2_f_iterate_eq_zero_of_finiteDimensional`), so no separate nilpotence input
is needed.  Consequently the `IsEigenSpanned` hypothesis of
`AffDich.Sl2CRdec`/`AffDich.Sl2Lem52` is discharged *at the instantiation*
`U = U(𝔰_γ)v` with no appeal to complete reducibility (those two modules'
theorems are unchanged and still carry the hypothesis). -/
theorem sl2_cyclicSpan_isEigenSpanned_of_finiteDimensional (e f h : Module.End ℂ W)
    (r : Sl2Rels e f h) {w : W} {m : ℂ} (hw : h w = m • w)
    (hfd : FiniteDimensional ℂ (cyclicSpan e f w)) :
    IsEigenSpanned h (cyclicSpan e f w) := by
  obtain ⟨R, heR⟩ := sl2_e_pow_eq_zero_of_finiteDimensional e f h r hw hfd
  exact sl2_cyclicSpan_isEigenSpanned e f h r hw R heR
    fun q => sl2_f_iterate_eq_zero_of_finiteDimensional e f h r hw hfd q

/-- **Descent to finite-dimensional `h`-stable submodules.**  Every
finite-dimensional `h`-stable submodule of a finite-dimensional cyclic span of
an `h`-weight vector is eigen-spanned.  This is
`AffDich.IsEigenSpanned.mono` applied to
`sl2_cyclicSpan_isEigenSpanned_of_finiteDimensional`. -/
theorem sl2_isEigenSpanned_of_le_cyclicSpan (e f h : Module.End ℂ W) (r : Sl2Rels e f h)
    {w : W} {m : ℂ} (hw : h w = m • w)
    (hfd : FiniteDimensional ℂ (cyclicSpan e f w))
    {U : Submodule ℂ W} (hU : U ≤ cyclicSpan e f w) (hUh : ∀ x ∈ U, h x ∈ U)
    (hfdU : Module.Finite ℂ U) :
    IsEigenSpanned h U :=
  (sl2_cyclicSpan_isEigenSpanned_of_finiteDimensional e f h r hw hfd).mono hU hUh hfdU

end Sl2CycEigen

end AffDich
