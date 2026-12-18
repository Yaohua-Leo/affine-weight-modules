import AffDich.Sl2CRdec
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# M31: semisimplicity-free building blocks towards `h`-semisimplicity

Every module of the paper's §5 machinery (`AffDich.Sl2CR`, `Sl2CRcomp`,
`Sl2CRdec`, `Sl2Lem52`) *takes* the "spanned by `h`-eigenvectors" hypothesis
(`IsEigenSpanned`) as an input: `sl2_min_stable_is_string` (M26),
`sl2_stable_contains_eigenvector` (M26) and `sl2_string_complement` (M28)
carry it as an explicit eigen-family `w, μ, hw, hwU, hspanU`, while
`sl2_string_decomposition_step` (M29) carries the packaged predicate
`IsEigenSpanned h U` (equivalent by definition).  In the paper that hypothesis
is *derived* at l. 1043-1046 from complete reducibility of the
finite-dimensional module `U(s_γ)v`, which is not formalized here.

This module assembles the half of that derivation which needs **no**
semisimplicity hypothesis at all:

* `sl2_stable_sub_has_eigenvector` — a nonzero finite-dimensional `h`-stable
  submodule contains a nonzero `h`-eigenvector (elementary: `ℂ` is
  algebraically closed).  This *strengthens* M26's
  `sl2_stable_contains_eigenvector`, whose hypotheses include the eigen-family;
* `IsEigenSpanned.bot` and `IsEigenSpanned.sup` — the lattice closure of the
  predicate, needed by any induction that assembles a spanning eigen-family
  from smaller pieces;
* `sl2_stringSpan_isEigenSpanned` — the string module `stringSpan f u` of a
  weight vector is eigen-spanned (no maximality needed), its weights being
  `m - 2k`;
* `sl2_maximal_weight_nat_of_fin` — a maximal vector inside a
  finite-dimensional `e f h`-stable submodule has a **natural** weight;
* `sl2_exists_finset_span` — a finite-dimensional submodule has a finite
  spanning set lying inside it;
* `sl2_exists_maximal_of_fin` — **the paper's first step (l. 1040-1046) made
  semisimplicity-free**: a nonzero finite-dimensional `e f h`-stable `U`
  contains `0 ≠ u` with `e u = 0`, natural `h`-weight `a`, exact termination
  `f^t u ≠ 0 ↔ t ≤ a`, and `stringSpan f u ≤ U`.

**Honest boundary.** This module does *not* prove `IsEigenSpanned h U` for a
finite-dimensional stable `U`.  The missing ingredient is a **stable
complement** of a string module that does not itself presuppose
h-semisimplicity; the S-lemma assembly of M28 cannot serve, because its proof
decomposes vectors along the eigen-family.  Closing that step needs either the
Casimir primary decomposition (`sl2Casimir_comm_e/f/h` of M28 are already
available) or the trace/Jordan-decomposition argument for `ad h`.
-/

namespace AffDich

section Sl2Semisimp

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- **A nonzero finite-dimensional `h`-stable submodule contains a nonzero
`h`-eigenvector** — elementary, since `ℂ` is algebraically closed and the
restriction of `h` to `U` is an endomorphism of the finite-dimensional space
`↥U`.  No eigen-family hypothesis is needed, unlike M26's
`AffDich.sl2_stable_contains_eigenvector`. -/
theorem sl2_stable_sub_has_eigenvector (h : Module.End ℂ W) {U : Submodule ℂ W}
    (hfdU : Module.Finite ℂ U) (hUh : ∀ x ∈ U, h x ∈ U) (hUne : U ≠ ⊥) :
    ∃ x : W, x ∈ U ∧ x ≠ 0 ∧ ∃ ν : ℂ, h x = ν • x := by
  classical
  have hne : ∃ y : W, y ∈ U ∧ y ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hUne ((Submodule.eq_bot_iff U).mpr fun y hy => hc y hy)
  obtain ⟨y, hyU, hyne⟩ := hne
  have hntriv : Nontrivial ↥U :=
    ⟨⟨⟨y, hyU⟩, 0, fun hxy => hyne (by simpa using congrArg Subtype.val hxy)⟩⟩
  have hfinU : Module.Finite ℂ ↥U := hfdU
  let hU : Module.End ℂ ↥U :=
    { toFun := fun z => ⟨h z.1, hUh z.1 z.2⟩
      map_add' := fun a b => Subtype.ext (by simp)
      map_smul' := fun c a => Subtype.ext (by simp) }
  obtain ⟨ν, hν⟩ := Module.End.exists_eigenvalue hU
  obtain ⟨z, hz⟩ := hν.exists_hasEigenvector
  refine ⟨z.1, z.2, fun hz0 => hz.2 (Subtype.ext hz0), ν, ?_⟩
  have hzν : hU z = ν • z := hz.apply_eq_smul
  simpa [hU] using congrArg Subtype.val hzν

/-- The zero submodule is eigen-spanned (the base case of any assembly). -/
theorem IsEigenSpanned.bot (h : Module.End ℂ W) :
    IsEigenSpanned h (⊥ : Submodule ℂ W) :=
  ⟨0, (fun i => i.elim0), (fun i => i.elim0), (fun i => i.elim0), (fun i => i.elim0),
    by simp⟩

/-- Eigen-spanning is closed under joins: the two eigen-families are
concatenated with `Fin.append`. -/
theorem IsEigenSpanned.sup {h : Module.End ℂ W} {U V : Submodule ℂ W}
    (hU : IsEigenSpanned h U) (hV : IsEigenSpanned h V) :
    IsEigenSpanned h (U ⊔ V) := by
  obtain ⟨k₁, w₁, μ₁, hw₁, hw₁U, hspan₁⟩ := hU
  obtain ⟨k₂, w₂, μ₂, hw₂, hw₂V, hspan₂⟩ := hV
  refine ⟨k₁ + k₂, Fin.append w₁ w₂, Fin.append μ₁ μ₂, ?_, ?_, ?_⟩
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left, Fin.append_left]; exact hw₁ j
    · rw [Fin.append_right, Fin.append_right]; exact hw₂ j
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]; exact Submodule.mem_sup_left (hw₁U j)
    · rw [Fin.append_right]; exact Submodule.mem_sup_right (hw₂V j)
  · refine sup_le ?_ ?_
    · refine le_trans hspan₁ (Submodule.span_mono ?_)
      rintro y ⟨j, rfl⟩
      exact ⟨Fin.castAdd k₂ j, Fin.append_left w₁ w₂ j⟩
    · refine le_trans hspan₂ (Submodule.span_mono ?_)
      rintro y ⟨j, rfl⟩
      exact ⟨Fin.natAdd k₁ j, Fin.append_right w₁ w₂ j⟩

/-- **The string module of an `h`-weight vector is eigen-spanned**: if `u ≠ 0`
has `h`-weight `m` and the `f`-string of `u` lies in the span of a finite set
(so that it terminates at some `N`), then `stringSpan f u` is spanned by the
eigenvectors `f^k u` (`0 ≤ k < N`), of weights `m - 2k`.  No maximality
(`e u = 0`) is needed: the `f`-string alone carries the weights. -/
theorem sl2_stringSpan_isEigenSpanned (e f h : Module.End ℂ W) (r : Sl2Rels e f h)
    {u : W} {m : ℂ} (hu : h u = m • u) (hune : u ≠ 0)
    (S : Finset W) (hspan : ∀ k : ℕ, (f^[k]) u ∈ Submodule.span ℂ (S : Set W)) :
    IsEigenSpanned h (stringSpan f u) := by
  classical
  obtain ⟨N, _hN1, hN0⟩ := sl2_string_terminates e f h r hu hune S hspan
  refine ⟨N, (fun k : Fin N => (f^[k.1]) u), (fun k : Fin N => m - (2 * (k.1) : ℂ)),
    ?_, ?_, ?_⟩
  · intro k
    exact sl2_f_pow_weight e f h r hu k.1
  · intro k
    exact Submodule.subset_span ⟨k.1, rfl⟩
  · rw [stringSpan, Submodule.span_le]
    rintro y ⟨k, rfl⟩
    by_cases hk : k < N
    · exact Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩
    · have hk' : N ≤ k := by omega
      have hzero : (f^[k]) u = 0 := by
        have heq : (f^[k]) u = (f^[k - N]) ((f^[N]) u) := by
          rw [← Function.iterate_add_apply]
          congr 1
          omega
        rw [heq, hN0, sl2_iterate_zero]
      have hzero' : (fun k : ℕ => (f^[k]) u) k = 0 := hzero
      rw [hzero']
      exact Submodule.zero_mem _

/-- A finite-dimensional submodule has a finite spanning set whose elements
already lie in it (a basis of `↥U`, transported to `W`). -/
theorem sl2_exists_finset_span {U : Submodule ℂ W} (hfdU : Module.Finite ℂ U) :
    ∃ S : Finset W, (↑S : Set W) ⊆ U ∧ U ≤ Submodule.span ℂ (S : Set W) := by
  classical
  have hfinU : Module.Finite ℂ ↥U := hfdU
  let b := Module.finBasis ℂ ↥U
  refine ⟨Finset.univ.image (fun i : Fin (Module.finrank ℂ ↥U) => ((b i : W))), ?_, ?_⟩
  · intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    exact Submodule.coe_mem (b i)
  · intro x hx
    have hx' : (⟨x, hx⟩ : ↥U) ∈ Submodule.span ℂ (Set.range b) := by
      rw [b.span_eq]
      exact Submodule.mem_top
    obtain ⟨cc, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (R := ℂ)).mp hx'
    have hxE : x = ∑ i, cc i • ((b i : W)) := by
      have h1 := congrArg U.subtype hc
      simpa [Submodule.subtype_apply] using h1.symm
    rw [hxE, Finset.coe_image, Finset.coe_univ, Set.image_univ]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact Set.mem_range.mpr ⟨i, rfl⟩

/-- **Naturality of the maximal weight in a finite-dimensional stable
submodule**: if `u ∈ U` is a nonzero maximal vector (`e u = 0`) of `h`-weight
`m` and `U` is a finite-dimensional `f`-stable submodule, then `m = n` for
some `n : ℕ`.  This is M22's `sl2_maximal_weight_integral` with the finite
spanning set produced by `sl2_exists_finset_span`. -/
theorem sl2_maximal_weight_nat_of_fin (e f h : Module.End ℂ W) (r : Sl2Rels e f h)
    {U : Submodule ℂ W} (hfdU : Module.Finite ℂ U)
    (hUf : ∀ x ∈ U, f x ∈ U)
    {u : W} (huU : u ∈ U) (hune : u ≠ 0) {m : ℂ} (hu : h u = m • u) (hue : e u = 0) :
    ∃ n : ℕ, m = (n : ℂ) := by
  classical
  obtain ⟨S, _hSU, hspanS⟩ := sl2_exists_finset_span (U := U) hfdU
  have hiterF : ∀ a : ℕ, (f^[a]) u ∈ U := by
    intro a
    induction a with
    | zero => simpa using huU
    | succ a ih => rw [Function.iterate_succ_apply']; exact hUf _ ih
  exact sl2_maximal_weight_integral e f h r hu hue hune S (fun a => hspanS (hiterF a))

/-- **Existence of a maximal vector with natural weight inside a
finite-dimensional stable submodule** — the paper's first step (l. 1040-1046,
"fix `0 ≠ v`, the module `U(𝔰_γ)v` is finite-dimensional") made
**semisimplicity-free**.  If `U ≠ ⊥` is a finite-dimensional `e f h`-stable
submodule, then it contains `0 ≠ u` with `e u = 0`, natural `h`-weight `a ∈ ℕ`,
**exact termination** `f^t u ≠ 0 ↔ t ≤ a`, and its string module lies in `U`.

The weight is *forced* to be the termination index: applying the master formula
`sl2_master_max` at `t = a + 1` gives `(a+1)(λ - a) • f^a u = e 0 = 0`, and
`f^a u ≠ 0`.  The caller therefore no longer has to supply a maximal vector
together with its finite spanning set (M22's inputs); the master-formula
argument itself is the same as in `sl2_maximal_weight_integral`.  See also
`sl2_maximal_weight_nat_of_fin`. -/
theorem sl2_exists_maximal_of_fin (e f h : Module.End ℂ W) (r : Sl2Rels e f h)
    {U : Submodule ℂ W} (hfdU : Module.Finite ℂ U)
    (hUe : ∀ x ∈ U, e x ∈ U) (hUf : ∀ x ∈ U, f x ∈ U) (hUne : U ≠ ⊥) :
    ∃ (u : W) (a : ℕ), u ∈ U ∧ u ≠ 0 ∧ e u = 0 ∧ h u = (a : ℂ) • u ∧
      (∀ t : ℕ, (f^[t]) u ≠ 0 ↔ t ≤ a) ∧ stringSpan f u ≤ U := by
  classical
  have hUh : ∀ x ∈ U, h x ∈ U := sl2_h_mem_of_ef_stable e f h r U hUe hUf
  obtain ⟨x, hxU, hxne, ν, hxν⟩ := sl2_stable_sub_has_eigenvector h hfdU hUh hUne
  obtain ⟨S, hSU, hspanS⟩ := sl2_exists_finset_span (U := U) hfdU
  have hiterE : ∀ q : ℕ, (e^[q]) x ∈ U := by
    intro q
    induction q with
    | zero => simpa using hxU
    | succ q ih => rw [Function.iterate_succ_apply']; exact hUe _ ih
  have hiterFE : ∀ (a q : ℕ), (f^[a]) ((e^[q]) x) ∈ U := by
    intro a q
    induction a with
    | zero => simpa using hiterE q
    | succ a ih => rw [Function.iterate_succ_apply']; exact hUf _ ih
  obtain ⟨lam, _c, u, hu, hue, hune, _hlam, huf⟩ :=
    exists_sl2_maximal e f h r hxν hxne S (fun a q => hspanS (hiterFE a q))
  have huU : u ∈ U := by
    have h0 := huf 0
    rw [Function.iterate_zero_apply] at h0
    exact (Submodule.span_le.mpr hSU) h0
  have hiterFu : ∀ k : ℕ, (f^[k]) u ∈ U := by
    intro k
    induction k with
    | zero => simpa using huU
    | succ k ih => rw [Function.iterate_succ_apply']; exact hUf _ ih
  obtain ⟨N, _hN1, hN0⟩ := sl2_string_terminates e f h r hu hune S huf
  obtain ⟨a, ha⟩ := sl2_maximal_hterm f hune N fun t ht => by
    have heq : (f^[t]) u = (f^[t - N]) ((f^[N]) u) := by
      rw [← Function.iterate_add_apply]
      congr 1
      omega
    rw [heq, hN0, sl2_iterate_zero]
  have hfap1 : (f^[a + 1]) u = 0 := by
    by_contra hc
    exact absurd ((ha (a + 1)).mp hc) (by omega)
  have hfa : (f^[a]) u ≠ 0 := (ha a).mpr (le_refl a)
  have hmast : (((a + 1 : ℕ) : ℂ) * (lam - (a : ℂ))) • (f^[a]) u = 0 := by
    have h1 := sl2_master_max e f h r hu hue a
    rw [hfap1, map_zero] at h1
    exact h1.symm
  have hcoef : ((a + 1 : ℕ) : ℂ) * (lam - (a : ℂ)) = 0 := by
    rcases smul_eq_zero.mp hmast with h | h
    · exact h
    · exact absurd h hfa
  have hla : lam = (a : ℂ) := by
    have hne : (((a + 1 : ℕ)) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero a
    have hsub : lam - (a : ℂ) = 0 := (mul_eq_zero.mp hcoef).resolve_left hne
    exact sub_eq_zero.mp hsub
  exact ⟨u, a, huU, hune, hue, by rw [hla] at hu; exact hu, ha,
    Submodule.span_le.mpr fun y hy => by
      obtain ⟨k, rfl⟩ := hy
      exact hiterFu k⟩

end Sl2Semisimp

end AffDich
