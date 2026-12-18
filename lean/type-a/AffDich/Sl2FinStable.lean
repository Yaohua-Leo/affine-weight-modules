import AffDich.Sl2Semisimp

/-!
# M33: the integrality clause of paper Lemma 5.2 without the eigen-spanned hypothesis

The paper's §5 machinery carries the "spanned by `h`-eigenvectors" hypothesis
either as an explicit `Fin`-indexed eigen-family (`AffDich.Sl2CR`,
`Sl2CRcomp`) or as the packaged predicate `IsEigenSpanned` (defined in
`AffDich.Sl2CRdec`, and used by `AffDich.Sl2CRdec` and `AffDich.Sl2Lem52`);
in the paper that hypothesis is derived from complete reducibility of
`U(𝔰_γ)v` (l. 1043-1046), which is not formalized.
M22's `sl2_weight_integral` instead takes the *finite spanning data* of the
cyclic module `U(𝔰)w` as an explicit `Finset` and a span hypothesis.

This module removes both hypotheses from the **integrality clause** of paper
Lemma 5.2 (`lem:all-real-integral-root-strings`, l. 1021-1023): it shows that
the `h`-weight of *any* nonzero `h`-eigenvector inside a finite-dimensional
`e f h`-stable submodule is an integer, with no eigen-family, no completeness,
and no explicit spanning set.

The mechanism is elementary and uses only the **ascending** string:

* the `e`-chain `v, e v, e² v, …` of an `h`-weight vector consists of
  eigenvectors of pairwise distinct weights (`sl2_e_pow_weight`), hence is
  linearly independent, hence terminates inside the finite-dimensional `U`;
* at the *last* nonzero link `u = e^(M-1) v` the chain has reached a maximal
  vector (`e u = 0`), i.e. the situation of M31's
  `sl2_maximal_weight_nat_of_fin`, whose weight is a natural number;
* the two weights differ by the *integer* `2 (M-1)`, so the original weight is
  an integer.

Nothing here is new mathematics — it uses the same ingredients as M22's
`sl2_weight_integral` together with M31's finite-span extraction.  What is new
is the *interface*: the paper's `m_γ ∈ ℤ` step (a prerequisite of STATUS round
47's next-session item 2, which also carries the unrelated finite-`S`
reduction of UPDATE 11) now no longer depends on the unformalized
complete-reducibility step.  The remaining dependency of Lemma 5.2 is confined
to the two **injectivity** clauses (l. 1024-1034) and to the lemma's final
reflected-weight clause (l. 1036-1037); the injectivity clauses genuinely do
need the string decomposition.

**Honest boundary.** This module does *not* prove `IsEigenSpanned h U`, and it
does *not* prove the injectivity clauses `f^q v ≠ 0` (`0 ≤ q ≤ m`) or
`e^q v ≠ 0` (`0 ≤ q ≤ -m`) for an arbitrary `h`-eigenvector `v`; those remain
conditional on `IsEigenSpanned` in `AffDich.Sl2Lem52`.  In particular the
paper's final reflected-weight clause (l. 1036-1037, `s_γ μ ∈ Supp V`) and
Corollary 5.3 are untouched.  The obstruction to closing the injectivity half
is unchanged and is exactly the one recorded in the `Honest boundary` paragraph
of `AffDich.Sl2Semisimp` (registry `known_gaps` UPDATE 9, "SCOPE LIMIT"): a stable
complement of a string module that does not presuppose h-semisimplicity
(equivalently: `h`'s nilpotent part on a finite-dimensional `e f h`-stable
module vanishes — `h` is always semisimple there, but the project has no
formalization of that).
-/

namespace AffDich

section Sl2FinStable

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- **The `e`-chain terminates inside a finite-dimensional stable submodule.**
If `U` is finite-dimensional and `e`-stable, `0 ≠ v ∈ U` has `h`-weight `m`,
then some positive iterate of `v` under `e` vanishes.

The proof is `sl2_string_terminates` (M22) run on the **swapped** triple
`(f, e, -h)` (`sl2_rels_swap`), where the "lowering" operator is `e` and the
Cartan element is `-h`; the hypothesis "the whole `f`-string lies in the span
of a finite set" becomes "the whole `e`-chain lies in `U`", which `e`-stability
and finite-dimensionality supply via `sl2_exists_finset_span` (M31). -/
theorem sl2_e_iterate_terminates (e f h : Module.End ℂ W) (r : Sl2Rels e f h)
    {U : Submodule ℂ W} (hfdU : Module.Finite ℂ U) (hUe : ∀ x ∈ U, e x ∈ U)
    {v : W} (hvU : v ∈ U) (hvne : v ≠ 0) {m : ℂ} (hvm : h v = m • v) :
    ∃ M : ℕ, 1 ≤ M ∧ (e^[M]) v = 0 := by
  classical
  obtain ⟨S, _hSU, hspanS⟩ := sl2_exists_finset_span (U := U) hfdU
  have hiterE : ∀ q : ℕ, (e^[q]) v ∈ U := by
    intro q
    induction q with
    | zero => simpa using hvU
    | succ q ih => rw [Function.iterate_succ_apply']; exact hUe _ ih
  have hvm' : (-h) v = (-m) • v := by
    rw [LinearMap.neg_apply, hvm, neg_smul]
  exact sl2_string_terminates f e (-h) (sl2_rels_swap e f h r) hvm' hvne S
    (fun k => hspanS (hiterE k))

/-- **The `e`-chain terminates exactly**: there is a *least* `M ≥ 1` with
`e^M v = 0`, and then `e^t v ≠ 0 ↔ t < M`.  In particular the last nonzero
link `e^(M-1) v` exists.

The "least" is `Nat.find` on the existential of `sl2_e_iterate_terminates`;
the exactness is the usual minimality/iteration argument: `e^t v = 0` with
`t ≥ 1` forces `M ≤ t`, while `t ≥ M` makes `e^t v` a multiple of `e^M v = 0`. -/
theorem sl2_e_iterate_minimal (e f h : Module.End ℂ W) (r : Sl2Rels e f h)
    {U : Submodule ℂ W} (hfdU : Module.Finite ℂ U) (hUe : ∀ x ∈ U, e x ∈ U)
    {v : W} (hvU : v ∈ U) (hvne : v ≠ 0) {m : ℂ} (hvm : h v = m • v) :
    ∃ M : ℕ, 1 ≤ M ∧ (e^[M]) v = 0 ∧ (e^[M - 1]) v ≠ 0 ∧
      (∀ t : ℕ, (e^[t]) v ≠ 0 ↔ t < M) := by
  classical
  have hex : ∃ M : ℕ, 1 ≤ M ∧ (e^[M]) v = 0 :=
    sl2_e_iterate_terminates e f h r hfdU hUe hvU hvne hvm
  let M : ℕ := Nat.find hex
  have hM1 : 1 ≤ M := (Nat.find_spec hex).1
  have hM0 : (e^[M]) v = 0 := (Nat.find_spec hex).2
  have hMmin : ∀ k : ℕ, 1 ≤ k → (e^[k]) v = 0 → M ≤ k :=
    fun k hk1 hk0 => Nat.find_min' hex ⟨hk1, hk0⟩
  refine ⟨M, hM1, hM0, ?_, ?_⟩
  · intro hcon
    rcases Nat.lt_or_ge 1 M with h | h
    · have hge : 1 ≤ M - 1 := by omega
      have hle : M ≤ M - 1 := hMmin (M - 1) hge hcon
      omega
    · have hMeq : M = 1 := by omega
      rw [hMeq] at hcon
      rw [show (1 : ℕ) - 1 = 0 from rfl, Function.iterate_zero_apply] at hcon
      exact hvne hcon
  · intro t
    constructor
    · intro ht
      by_contra hcon
      push Not at hcon
      have hzero : (e^[t]) v = 0 := by
        have heq : (e^[t]) v = (e^[t - M]) ((e^[M]) v) := by
          rw [← Function.iterate_add_apply]
          congr 1
          omega
        rw [heq, hM0, sl2_iterate_zero]
      exact ht hzero
    · intro ht hcon
      rcases Nat.eq_zero_or_pos t with ht0 | htpos
      · rw [ht0, Function.iterate_zero_apply] at hcon
        exact hvne hcon
      · have hle : M ≤ t := hMmin t htpos hcon
        omega

/-- **Integrality of the `h`-weight, semisimplicity-free** (paper Lemma 5.2,
l. 1021-1023): if `U` is a finite-dimensional `e f h`-stable submodule and
`0 ≠ v ∈ U` is an `h`-eigenvector of weight `m : ℂ`, then `m` is an integer.

This is M22's `sl2_weight_integral` with its explicit finite spanning set and
span hypothesis replaced by finite-dimensionality plus stability; the
intermediate object is the last nonzero link `e^(M-1) v` of the `e`-chain,
which is maximal (`e u = 0`) and therefore has **natural** weight
(`sl2_maximal_weight_nat_of_fin`, M31), the two weights differing by the
integer `2 (M - 1)`. -/
theorem sl2_weight_integral_of_finite_stable (e f h : Module.End ℂ W) (r : Sl2Rels e f h)
    {U : Submodule ℂ W} (hfdU : Module.Finite ℂ U)
    (hUe : ∀ x ∈ U, e x ∈ U) (hUf : ∀ x ∈ U, f x ∈ U)
    {v : W} (hvU : v ∈ U) (hvne : v ≠ 0) {m : ℂ} (hvm : h v = m • v) :
    ∃ z : ℤ, m = (z : ℂ) := by
  classical
  obtain ⟨M, _hM1, hM0, hMne, _hMiff⟩ :=
    sl2_e_iterate_minimal e f h r hfdU hUe hvU hvne hvm
  have hiterE : ∀ q : ℕ, (e^[q]) v ∈ U := by
    intro q
    induction q with
    | zero => simpa using hvU
    | succ q ih => rw [Function.iterate_succ_apply']; exact hUe _ ih
  have huU : (e^[M - 1]) v ∈ U := hiterE (M - 1)
  have hue : e ((e^[M - 1]) v) = 0 := by
    have hstep : (e^[M - 1 + 1]) v = e ((e^[M - 1]) v) :=
      Function.iterate_succ_apply' e (M - 1) v
    rw [← hstep, show M - 1 + 1 = M from by omega, hM0]
  have hu : h ((e^[M - 1]) v) = (m + 2 * ((M - 1 : ℕ) : ℂ)) • ((e^[M - 1]) v) :=
    sl2_e_pow_weight e f h r hvm (M - 1)
  obtain ⟨n, hn⟩ := sl2_maximal_weight_nat_of_fin e f h r hfdU hUf huU hMne hu hue
  refine ⟨(n : ℤ) - 2 * ((M - 1 : ℕ) : ℤ), ?_⟩
  have hcast : ((((n : ℤ) - 2 * ((M - 1 : ℕ) : ℤ) : ℤ)) : ℂ)
      = (n : ℂ) - 2 * ((M - 1 : ℕ) : ℂ) := by
    push_cast
    ring
  rw [hcast]
  have h2 : m + 2 * ((M - 1 : ℕ) : ℂ) = (n : ℂ) := by
    simpa using hn
  exact eq_sub_of_add_eq h2

/-- **Integrality on a finite-dimensional ambient module**: the whole-space
special case of `sl2_weight_integral_of_finite_stable` (the stability
hypotheses are vacuous for `U = ⊤`).  This is the form in which the paper's
`m_γ ∈ ℤ` is used. -/
theorem sl2_weight_integral_of_finite (e f h : Module.End ℂ W) (r : Sl2Rels e f h)
    [Module.Finite ℂ W] {v : W} (hvne : v ≠ 0) {m : ℂ} (hvm : h v = m • v) :
    ∃ z : ℤ, m = (z : ℂ) :=
  sl2_weight_integral_of_finite_stable e f h r
    (Module.Finite.top (R := ℂ) (M := W))
    (fun _ _ => Submodule.mem_top) (fun _ _ => Submodule.mem_top)
    Submodule.mem_top hvne hvm

end Sl2FinStable

end AffDich
