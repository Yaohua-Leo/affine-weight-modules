import AffDich.Sl2CRcomp

/-!
# M29: string decomposition and integral root strings (paper Lemma 5.2)

This module assembles the elementary complete-reducibility machinery of
`AffDich.Sl2CRcomp` into the abstract form of paper Lemma 5.2
(`lem:all-real-integral-root-strings`, l. 1020-1067): the injectivity halves

* `sl2_f_pow_ne_zero_of_weight` — a nonzero `h`-eigenvector of **natural**
  weight `m` inside a finite-dimensional `e f h`-stable submodule `U` survives
  `f^r` for every `r ≤ m`;
* `sl2_e_pow_ne_zero_of_weight` — the mirror statement for `e^r` and
  `h`-weight `-m` (obtained by the swap `(e,f,h) ↦ (f,e,-h)`).

The route follows the paper's proof of Lemma 5.2 literally:

1. a nonzero finite-dimensional stable submodule contains a *minimal* nonzero
   stable submodule `R` (`sl2_exists_min_stable_sub`), which by M26
   (`sl2_min_stable_is_string'`) is the string module of a maximal vector `u`
   with integral weight `a ∈ ℕ` and exact termination data;
2. M28 (`sl2_string_complement`) enlarges `⊥` to a stable complement `W₁` with
   `U = W₁ ⊔ R` and `W₁ ⊓ R = ⊥`;
3. an `h`-eigenvector splits along the disjoint stable pair with the weight
   preserved on both components (`sl2_sum_eigen_split`, M27a), so either the
   `R`-component is nonzero — and then the single-string layer arithmetic
   (`sl2_string_layer_eigen`, M27a) makes `f^r` nonzero for `r ≤ m` — or the
   component vanishes and one recurses on the strictly smaller `W₁`;
4. the two components live in a direct sum, so the images cannot cancel.

Supporting groundwork (`sl2_stable_sub_spanned_by_eigvecs`,
`sl2_exists_maximal_in`, `exists_finite_span_of_mem_span`,
`sl2_stable_eigenfamily`, `sl2_maximal_hterm`) is carried over from the WIP
file of the same name, together with the packaging device `IsEigenSpanned`
that lets the recursion re-supply the "spanned by `h`-eigenvectors"
hypothesis for the complement `W₁`.

Honest boundary: the module proves Lemma 5.2 (1)(2) in the abstract
operator-form setting.  The environment-model instantiation (standard triple
`e_γ, f_γ, h_γ`, integral coroot values, reflected weights `s_γ μ ∈ Supp V`)
is not part of this module.
-/

namespace AffDich

section Sl2CRdec

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- **Stable submodules are spanned by their own weight vectors**: an `h`-stable
submodule `W₁` of a module spanned by `h`-weight vectors is spanned by the
`h`-weight vectors it contains. -/
theorem sl2_stable_sub_spanned_by_eigvecs {k : ℕ} (h : Module.End ℂ W)
    (U W₁ : Submodule ℂ W) (w : Fin k → W) (μ : Fin k → ℂ)
    (hw : ∀ i, h (w i) = μ i • w i) (hwU : ∀ i, w i ∈ U)
    (hspanU : U ≤ Submodule.span ℂ (Set.range w))
    (hWU : W₁ ≤ U) (hWh : ∀ x ∈ W₁, h x ∈ W₁) :
    W₁ ≤ Submodule.span ℂ {x : W | x ∈ W₁ ∧ ∃ ν : ℂ, h x = ν • x} := by
  classical
  intro x hx
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (R := ℂ)).mp
    (hspanU (hWU hx))
  have hlay : ∀ δ ∈ Finset.image μ Finset.univ,
      (∑ i ∈ Finset.univ.filter (fun i => μ i = δ), c i • w i) ∈ W₁ := by
    intro δ hδ
    exact sl2_hstable_interpolation_filter h W₁ hWh w μ hw (by rw [hc]; exact hx) δ
  have hlaye : ∀ δ ∈ Finset.image μ Finset.univ,
      (∑ i ∈ Finset.univ.filter (fun i => μ i = δ), c i • w i)
        ∈ {x : W | x ∈ W₁ ∧ ∃ ν : ℂ, h x = ν • x} := by
    intro δ hδ
    refine ⟨hlay δ hδ, δ, ?_⟩
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi2 : μ i = δ := (Finset.mem_filter.mp hi).2
    rw [map_smul, hw i, hi2, smul_comm]
  have hxsum : ∑ δ ∈ Finset.image μ Finset.univ,
      ∑ i ∈ Finset.univ.filter (fun i => μ i = δ), c i • w i = x := by
    rw [Finset.sum_fiberwise_of_maps_to (t := Finset.image μ Finset.univ)
      (fun i (_ : i ∈ Finset.univ) => Finset.mem_image_of_mem μ (Finset.mem_univ i))]
    exact hc
  rw [← hxsum]
  exact Submodule.sum_mem _ fun δ hδ => Submodule.subset_span (hlaye δ hδ)

/-- **Maximal vector inside a nonzero stable submodule**: a nonzero `e`- and
`f`-stable submodule of a finitely spanned weight module contains a nonzero
maximal vector (`e x = 0`). -/
theorem sl2_exists_maximal_in (e f h : Module.End ℂ W) (r : Sl2Rels e f h)
    {k : ℕ} {U : Submodule ℂ W} (w : Fin k → W) (μ : Fin k → ℂ)
    (hw : ∀ i, h (w i) = μ i • w i) (hwU : ∀ i, w i ∈ U)
    (hspanU : U ≤ Submodule.span ℂ (Set.range w))
    (hUe : ∀ x ∈ U, e x ∈ U) (hUf : ∀ x ∈ U, f x ∈ U)
    (hfdU : Module.Finite ℂ U)
    (W₁ : Submodule ℂ W) (hWU : W₁ ≤ U) (hW₁ne : W₁ ≠ ⊥)
    (hW₁e : ∀ x ∈ W₁, e x ∈ W₁) (hW₁f : ∀ x ∈ W₁, f x ∈ W₁)
    (hW₁h : ∀ x ∈ W₁, h x ∈ W₁) :
    ∃ x : W, x ∈ W₁ ∧ x ≠ 0 ∧ ∃ ν : ℂ, h x = ν • x ∧ e x = 0 := by
  classical
  obtain ⟨x₀, hx₀W, hx₀ne, ν, hx₀ν⟩ :=
    sl2_stable_contains_eigenvector h U W₁ w μ hw hwU hspanU hWU hW₁h hW₁ne
  obtain ⟨S, hSU⟩ : ∃ S : Finset W, ∀ x ∈ U, x ∈ Submodule.span ℂ (↑S : Set W) := by
    have hspanimg : Submodule.span ℂ (Set.range w)
        ≤ Submodule.span ℂ (↑(Finset.univ.image w) : Set W) := by
      refine Submodule.span_mono ?_
      rintro y ⟨i, rfl⟩
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    exact ⟨Finset.univ.image w, fun x hx => hspanimg (hspanU hx)⟩
  obtain ⟨Q, _hQ1, hQ0⟩ := sl2_string_terminates f e (-h) (sl2_rels_swap e f h r)
    (by rw [LinearMap.neg_apply, hx₀ν, neg_smul]) hx₀ne S
    (fun k => hSU _ (hWU (sl2_iterate_mem e W₁ hW₁e x₀ hx₀W k)))
  set P : ℕ → Prop := fun l => (e^[l]) x₀ ≠ 0 with hPdef
  have hP0 : P 0 := hx₀ne
  have hQ' : ∀ l, Q ≤ l → ¬ P l := by
    intro l hl hPl
    rw [hPdef] at hPl
    have h1 : (e^[l]) x₀ = (e^[l - Q]) ((e^[Q]) x₀) := by
      rw [← Function.iterate_add_apply]
      congr 1
      omega
    rw [h1, hQ0, sl2_iterate_zero] at hPl
    exact absurd hPl (by simp)
  set j := Nat.findGreatest P Q with hjdef
  have hPj : P j := Nat.findGreatest_spec (Nat.zero_le Q) hP0
  have hmax : ∀ l, P l → l ≤ j := by
    intro l hl
    by_cases hlQ : l ≤ Q
    · exact Nat.le_findGreatest hlQ hl
    · exact absurd hl (hQ' l (by omega))
  refine ⟨(e^[j]) x₀, sl2_iterate_mem e W₁ hW₁e x₀ hx₀W j, ?_,
    ν + (2 * (j : ℂ)), sl2_e_pow_weight e f h r hx₀ν j, ?_⟩
  · simpa [hPdef] using hPj
  · by_contra hcon
    refine absurd (hmax (j + 1) ?_) (by omega)
    simpa [hPdef, Function.iterate_succ_apply'] using hcon

set_option maxHeartbeats 1000000 in
/-- Every element of a span is contained in the span of a finite subset of the
spanning set. -/
theorem exists_finite_span_of_mem_span {D : Set W} {x : W}
    (hx : x ∈ Submodule.span ℂ D) :
    ∃ T : Finset W, ↑T ⊆ D ∧ x ∈ Submodule.span ℂ (↑T : Set W) := by
  classical
  induction hx using Submodule.span_induction with
  | mem y hy => exact ⟨{y}, by simpa using hy, by simpa using Submodule.subset_span rfl⟩
  | zero => exact ⟨∅, by simp, Submodule.zero_mem _⟩
  | add x y _ _ hxT hyT =>
      obtain ⟨Tx, hTxD, hxT'⟩ := hxT
      obtain ⟨Ty, hTyD, hyT'⟩ := hyT
      have h1 : Submodule.span ℂ (↑Tx : Set W) ≤
          Submodule.span ℂ ((↑Tx : Set W) ∪ (↑Ty : Set W)) := by
        refine Submodule.span_le.mpr ?_
        rintro z hz
        exact Submodule.subset_span (Set.mem_union_left (↑Ty : Set W) hz)
      have h2 : Submodule.span ℂ (↑Ty : Set W) ≤
          Submodule.span ℂ ((↑Tx : Set W) ∪ (↑Ty : Set W)) := by
        refine Submodule.span_le.mpr ?_
        rintro z hz
        exact Submodule.subset_span (Set.mem_union_right (↑Tx : Set W) hz)
      refine ⟨Tx ∪ Ty, ?_, ?_⟩
      · rw [Finset.coe_union]
        exact Set.union_subset hTxD hTyD
      · rw [Finset.coe_union]
        exact Submodule.add_mem _ (h1 hxT') (h2 hyT')
  | smul c z _ hzT =>
      obtain ⟨Tz, hTzD, hzT'⟩ := hzT
      exact ⟨Tz, hTzD, Submodule.smul_mem _ c hzT'⟩

/-- **Eigenfamily extraction for a stable submodule**: a finite-dimensional
`h`-stable submodule `W₁` of a weight-spanned module is spanned by a finite set
of `h`-weight vectors inside `W₁`.  With `sl2_string_complement`
(`AffDich.Sl2CRcomp`) this yields the iterated direct-sum decomposition of `U`
into string modules. -/
theorem sl2_stable_eigenfamily (h : Module.End ℂ W)
    {k : ℕ} {U W₁ : Submodule ℂ W} (w : Fin k → W) (μ : Fin k → ℂ)
    (hw : ∀ i, h (w i) = μ i • w i) (hwU : ∀ i, w i ∈ U)
    (hspanU : U ≤ Submodule.span ℂ (Set.range w))
    (hWU : W₁ ≤ U) (hWh : ∀ x ∈ W₁, h x ∈ W₁) (hfdW₁ : Module.Finite ℂ W₁) :
    ∃ D : Set W, (∀ x ∈ D, x ∈ W₁ ∧ ∃ ν : ℂ, h x = ν • x) ∧ D.Finite ∧
      W₁ ≤ Submodule.span ℂ D := by
  classical
  have hEv : W₁ ≤ Submodule.span ℂ {x : W | x ∈ W₁ ∧ ∃ ν : ℂ, h x = ν • x} :=
    sl2_stable_sub_spanned_by_eigvecs h U W₁ w μ hw hwU hspanU hWU hWh
  -- step 1: per-element finiteness (each ↥W₁-element lifts into W₁)
  have hfin : ∀ x : ↥W₁, ∃ T : Finset W, ↑T ⊆ {x : W | x ∈ W₁ ∧ ∃ ν : ℂ, h x = ν • x} ∧
      x.1 ∈ Submodule.span ℂ (↑T : Set W) := fun x =>
    exists_finite_span_of_mem_span (hEv x.2)
  choose Tf hTfsub hTfspan using hfin
  -- step 2: the fg-top finite spanning set
  obtain ⟨S, hS⟩ := hfdW₁.fg_top
  -- step 3: the bUnion is finite and ⊆ the weight vectors of W₁
  refine ⟨↑(S.biUnion Tf), ?_, (S.biUnion Tf).finite_toSet, ?_⟩
  · rintro y hy
    obtain ⟨s, hs, hyT⟩ := Finset.mem_biUnion.mp hy
    exact (hTfsub s) hyT
  · -- step 4: the spanning (transfer the ↥W₁-span through the subtype map)
    intro x hx
    have hmem : (⟨x, hx⟩ : ↥W₁) ∈ Submodule.span ℂ (↑S : Set ↥W₁) := by
      rw [hS]; exact Submodule.mem_top
    have h2 : W₁.subtype (⟨x, hx⟩ : ↥W₁) ∈
        Submodule.map W₁.subtype (Submodule.span ℂ (↑S : Set ↥W₁)) :=
      Submodule.mem_map.mpr ⟨(⟨x, hx⟩ : ↥W₁), hmem, rfl⟩
    rw [Submodule.map_span] at h2
    have hsub : (W₁.subtype) '' (↑S : Set ↥W₁) ⊆
        Submodule.span ℂ (↑(S.biUnion Tf) : Set W) := by
      rintro y ⟨s, hs, rfl⟩
      exact Submodule.span_mono
        (fun z hz => Finset.mem_biUnion.mpr ⟨s, hs, hz⟩) (hTfspan s)
    have hfinal := Submodule.span_mono hsub h2
    rwa [Submodule.span_span] at hfinal

/-- **Exact termination of an f-string from eventual vanishing**: if `u ≠ 0`
and `f^[t] u = 0` for all `t ≥ Q`, then there is an `a` with
`f^[t] u ≠ 0 ↔ t ≤ a`. -/
theorem sl2_maximal_hterm (f : Module.End ℂ W) {u : W} (hu0 : u ≠ 0)
    (Q : ℕ) (hQ : ∀ t, Q ≤ t → (f^[t]) u = 0) :
    ∃ a : ℕ, ∀ t : ℕ, (f^[t]) u ≠ 0 ↔ t ≤ a := by
  classical
  set P : ℕ → Prop := fun t => (f^[t]) u ≠ 0 with hPdef
  have hP0 : P 0 := hu0
  have hbound : ∀ t, P t → t ≤ Q := by
    intro t ht
    by_contra hcon
    exact ht (hQ t (by omega))
  refine ⟨Nat.findGreatest P Q, fun t => ?_⟩
  constructor
  · intro ht
    exact Nat.le_findGreatest (hbound t ht) ht
  · intro ht hcon
    have hall : ∀ t' ≥ t, (f^[t']) u = 0 := by
      intro t' ht'
      have heq : (f^[t']) u = (f^[t' - t]) ((f^[t]) u) := by
        rw [← Function.iterate_add_apply]
        congr 1
        omega
      rw [heq, hcon, sl2_iterate_zero]
    by_cases ha0 : Nat.findGreatest P Q = 0
    · have ht0 : t = 0 := Nat.le_zero.mp (ht.trans (le_of_eq ha0))
      rw [ht0] at hcon
      have hcontra : ¬ P 0 := by
        rw [hPdef]
        show ¬((f^[0]) u ≠ 0)
        exact fun hne => absurd hcon hne
      exact absurd hP0 hcontra
    · have hPa : P (Nat.findGreatest P Q) :=
        Nat.findGreatest_spec (Nat.zero_le Q) hP0
      exact absurd (hall _ ht) hPa

/-- `h` preserves a submodule as soon as `e` and `f` do, because
`h = e ∘ f - f ∘ e` (the `sl₂` relation `[e,f] = h`). -/
theorem sl2_h_mem_of_ef_stable (e f h : Module.End ℂ W) (r : Sl2Rels e f h)
    (U : Submodule ℂ W) (hUe : ∀ x ∈ U, e x ∈ U) (hUf : ∀ x ∈ U, f x ∈ U) :
    ∀ x ∈ U, h x ∈ U := by
  intro x hx
  have hsub : h x = e (f x) - f (e x) := by
    rw [r.hef x]
    abel
  rw [hsub]
  exact Submodule.sub_mem _ (hUe _ (hUf _ hx)) (hUf _ (hUe _ hx))

/-- Function iterates of an endomorphism are additive. -/
theorem sl2_iterate_add (f : Module.End ℂ W) (q : ℕ) (x y : W) :
    (f^[q]) (x + y) = (f^[q]) x + (f^[q]) y := by
  induction q with
  | zero => simp
  | succ q ih => simp only [Function.iterate_succ_apply', ih, map_add]

/-- `U` is contained in the span of finitely many `h`-eigenvectors lying in
`U` — the abstract "`h`-semisimplicity" form of the hypothesis used throughout
paper §5.  In the paper this property is *derived*, not assumed: the module
`U(s_γ)v` is finite-dimensional, hence completely reducible (l. 1043-1046), so
it is spanned by `h`-eigenvectors.  Here it is taken as an explicit
hypothesis; see the honest boundary recorded in the registry `known_gaps`. -/
def IsEigenSpanned (h : Module.End ℂ W) (U : Submodule ℂ W) : Prop :=
  ∃ (k : ℕ) (w : Fin k → W) (μ : Fin k → ℂ),
    (∀ i, h (w i) = μ i • w i) ∧ (∀ i, w i ∈ U) ∧
      U ≤ Submodule.span ℂ (Set.range w)

/-- A finite set of `h`-eigenvectors inside `U` spanning `U` can be enumerated
as a `Fin`-indexed family. -/
theorem exists_fin_eigenfamily {h : Module.End ℂ W} {U : Submodule ℂ W}
    (D : Set W) (hD : ∀ x ∈ D, x ∈ U ∧ ∃ ν : ℂ, h x = ν • x)
    (hDfin : D.Finite) (hDspan : U ≤ Submodule.span ℂ D) :
    IsEigenSpanned h U := by
  classical
  set s : Finset W := hDfin.toFinset with hsdef
  have hsc : (s : Set W) = D := hDfin.coe_toFinset
  have hmem : ∀ x : s, (x : W) ∈ D := fun x => by rw [← hsc]; exact x.2
  refine ⟨s.card, fun i => ((s.equivFin.symm i : s) : W),
    fun i => Classical.choose (hD _ (hmem (s.equivFin.symm i))).2, ?_, ?_, ?_⟩
  · intro i
    exact Classical.choose_spec (hD _ (hmem (s.equivFin.symm i))).2
  · intro i
    exact (hD _ (hmem (s.equivFin.symm i))).1
  · intro x hx
    have hx' : x ∈ Submodule.span ℂ (s : Set W) := by rw [hsc]; exact hDspan hx
    have hrange : Set.range (fun i : Fin s.card => ((s.equivFin.symm i : s) : W))
        = (s : Set W) := by
      ext y
      constructor
      · rintro ⟨i, rfl⟩
        exact (s.equivFin.symm i).2
      · intro hy
        exact ⟨s.equivFin ⟨y, hy⟩, by simp⟩
    rwa [hrange]

/-- The eigen-spanning hypothesis descends to `h`-stable submodules. -/
theorem IsEigenSpanned.mono {h : Module.End ℂ W} {U W₁ : Submodule ℂ W}
    (hU : IsEigenSpanned h U) (hW₁U : W₁ ≤ U) (hW₁h : ∀ x ∈ W₁, h x ∈ W₁)
    (hfdW₁ : Module.Finite ℂ W₁) : IsEigenSpanned h W₁ := by
  obtain ⟨k, w, μ, hw, hwU, hspanU⟩ := hU
  obtain ⟨D, hD, hDfin, hDspan⟩ :=
    sl2_stable_eigenfamily h w μ hw hwU hspanU hW₁U hW₁h hfdW₁
  exact exists_fin_eigenfamily D hD hDfin hDspan

/-- The eigen-spanning hypothesis is insensitive to replacing `h` by `-h`. -/
theorem IsEigenSpanned.neg {h : Module.End ℂ W} {U : Submodule ℂ W}
    (hU : IsEigenSpanned h U) : IsEigenSpanned (-h) U := by
  obtain ⟨k, w, μ, hw, hwU, hspanU⟩ := hU
  exact ⟨k, w, fun i => -μ i,
    fun i => by rw [LinearMap.neg_apply, hw i, neg_smul], hwU, hspanU⟩

/-- **Minimal stable submodule is a string module** (finite-submodule form of
`AffDich.sl2_min_stable_is_string`, M26): the ambient module need not be
finite-dimensional; it suffices that the containing submodule `U` is. -/
theorem sl2_min_stable_is_string' (e f h : Module.End ℂ W) (r : Sl2Rels e f h)
    {k : ℕ} {U : Submodule ℂ W} {R : Submodule ℂ W}
    (w : Fin k → W) (μ : Fin k → ℂ)
    (hw : ∀ i, h (w i) = μ i • w i) (hwU : ∀ i, w i ∈ U)
    (hspanU : U ≤ Submodule.span ℂ (Set.range w))
    (hfdU : Module.Finite ℂ U)
    (hR : R ≤ U) (hRe : ∀ x ∈ R, e x ∈ R) (hRf : ∀ x ∈ R, f x ∈ R)
    (hRh : ∀ x ∈ R, h x ∈ R) (hRne : R ≠ ⊥)
    (hRmin : ∀ Q : Submodule ℂ W, Q ≤ R → (∀ x ∈ Q, e x ∈ Q) → (∀ x ∈ Q, f x ∈ Q) →
      (∀ x ∈ Q, h x ∈ Q) → Q = ⊥ ∨ Q = R) :
    ∃ (u : W) (a : ℕ), u ∈ R ∧ u ≠ 0 ∧ e u = 0 ∧ h u = (a : ℂ) • u ∧
      (∀ m : ℕ, m ≤ a → (f^[m]) u ≠ 0) ∧ (∀ m : ℕ, a < m → (f^[m]) u = 0) ∧
      R = stringSpan f u := by
  classical
  haveI hUfin : Module.Finite ℂ U := hfdU
  haveI hfinR : Module.Finite ℂ ↥R := Submodule.finiteDimensional_of_le hR
  let bR := Module.finBasis ℂ ↥R
  set S₀ : Finset W :=
    Finset.univ.image (fun i : Fin (Module.finrank ℂ ↥R) => ((bR i : W))) with hS₀def
  have hspanS₀ : ∀ x ∈ R, x ∈ Submodule.span ℂ (S₀ : Set W) := by
    intro x hx
    have hx' : (⟨x, hx⟩ : ↥R) ∈ Submodule.span ℂ (Set.range bR) := by
      rw [bR.span_eq]
      exact Submodule.mem_top
    obtain ⟨cc, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (R := ℂ)).mp hx'
    have hxE : x = ∑ i, cc i • ((bR i : W)) := by
      have h1 := congrArg R.subtype hc
      simpa [Submodule.subtype_apply] using h1.symm
    rw [hxE, hS₀def, Finset.coe_image, Finset.coe_univ, Set.image_univ]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact Set.mem_range.mpr ⟨i, rfl⟩
  have hS₀le : Submodule.span ℂ (S₀ : Set W) ≤ R := by
    rw [hS₀def, Finset.coe_image]
    refine Submodule.span_le.mpr ?_
    rintro y ⟨i, hi, rfl⟩
    exact Submodule.coe_mem (bR i)
  obtain ⟨x, hxR, hxne, ν, hxν⟩ :=
    sl2_stable_contains_eigenvector h U R w μ hw hwU hspanU hR hRh hRne
  have hiterE : ∀ q : ℕ, (e^[q]) x ∈ R := fun q => by
    induction q with
    | zero => simpa using hxR
    | succ q ih => rw [Function.iterate_succ_apply']; exact hRe _ ih
  have hiterF : ∀ y ∈ R, ∀ a : ℕ, (f^[a]) y ∈ R := by
    intro y hy a
    induction a with
    | zero => simpa using hy
    | succ a ih => rw [Function.iterate_succ_apply']; exact hRf _ ih
  obtain ⟨lam, cN, u, hu, hue, hune, hlam, huspan⟩ :=
    exists_sl2_maximal e f h r hxν hxne S₀
      (fun a q => hspanS₀ _ (hiterF _ (hiterE q) a))
  have huR : u ∈ R := hS₀le (huspan 0)
  have hLse : ∀ x ∈ stringSpan f u, e x ∈ stringSpan f u :=
    sl2_stringSpan_stable_e e f h r hu hue
  have hLsf : ∀ x ∈ stringSpan f u, f x ∈ stringSpan f u :=
    sl2_stringSpan_stable_f f u
  have hLsh : ∀ x ∈ stringSpan f u, h x ∈ stringSpan f u :=
    sl2_stringSpan_stable_h e f h r hu
  have hLne : stringSpan f u ≠ ⊥ := by
    intro hbot
    have hum : u ∈ stringSpan f u := by
      rw [stringSpan]
      exact Submodule.subset_span ⟨0, rfl⟩
    rw [hbot] at hum
    exact hune ((Submodule.mem_bot ℂ).mp hum)
  have hLR : R = stringSpan f u := by
    have hLle : stringSpan f u ≤ R := by
      rw [stringSpan]
      refine Submodule.span_le.mpr ?_
      rintro y ⟨m, rfl⟩
      show (f^[m]) u ∈ ↑R
      exact hiterF u huR m
    rcases hRmin (stringSpan f u) hLle hLse hLsf hLsh with h | h
    · exact absurd h hLne
    · exact h.symm
  obtain ⟨a, ha⟩ := sl2_maximal_weight_integral e f h r hu hue hune S₀ huspan
  obtain ⟨N, hN1, hNnonz, hNzer, hlamN⟩ :=
    sl2_maximal_least e f h r hu hue hune S₀ huspan
  have haN : a = N - 1 := by
    have hca : ((a : ℕ) : ℂ) = ((N - 1 : ℕ) : ℂ) := ha.symm.trans hlamN
    exact Nat.cast_injective hca
  refine ⟨u, a, huR, hune, hue, ?_, ?_, ?_, hLR⟩
  · rw [← ha]
    exact hu
  · intro m hm
    have hmN : m < N := by omega
    exact hNnonz m hmN
  · intro m hm
    have hmN : N ≤ m := by omega
    exact hNzer m hmN

/-- **Existence of a minimal nonzero stable submodule**: a nonzero
finite-dimensional `e f h`-stable submodule `U` contains a nonzero
`e f h`-stable submodule `R` that is minimal among the nonzero stable
submodules of `U`. -/
theorem sl2_exists_min_stable_sub (e f h : Module.End ℂ W) (r : Sl2Rels e f h)
    {U : Submodule ℂ W} (hfdU : Module.Finite ℂ U)
    (hUe : ∀ x ∈ U, e x ∈ U) (hUf : ∀ x ∈ U, f x ∈ U) (hUne : U ≠ ⊥) :
    ∃ R : Submodule ℂ W, R ≤ U ∧ R ≠ ⊥ ∧ (∀ x ∈ R, e x ∈ R) ∧ (∀ x ∈ R, f x ∈ R) ∧
      (∀ x ∈ R, h x ∈ R) ∧
      ∀ Q : Submodule ℂ W, Q ≤ R → (∀ x ∈ Q, e x ∈ Q) → (∀ x ∈ Q, f x ∈ Q) →
        (∀ x ∈ Q, h x ∈ Q) → Q = ⊥ ∨ Q = R := by
  classical
  haveI hUfin : Module.Finite ℂ U := hfdU
  have hUh : ∀ x ∈ U, h x ∈ U := sl2_h_mem_of_ef_stable e f h r U hUe hUf
  let P : ℕ → Prop := fun n => ∃ R : Submodule ℂ W, R ≤ U ∧ R ≠ ⊥ ∧ (∀ x ∈ R, e x ∈ R) ∧
      (∀ x ∈ R, f x ∈ R) ∧ (∀ x ∈ R, h x ∈ R) ∧ Module.finrank ℂ R = n
  have hP : ∃ n : ℕ, P n := ⟨_, U, le_refl _, hUne, hUe, hUf, hUh, rfl⟩
  obtain ⟨R, hRU, hRne, hRe, hRf, hRh, hRn⟩ := Nat.find_spec hP
  haveI hRfin : Module.Finite ℂ R := Submodule.finiteDimensional_of_le hRU
  refine ⟨R, hRU, hRne, hRe, hRf, hRh, ?_⟩
  intro Q hQR hQe hQf hQh
  by_cases hQbot : Q = ⊥
  · exact Or.inl hQbot
  · refine Or.inr ?_
    have hQU : Q ≤ U := le_trans hQR hRU
    have hle : Module.finrank ℂ Q ≤ Module.finrank ℂ R := Submodule.finrank_mono hQR
    have hfind : Nat.find hP ≤ Module.finrank ℂ Q :=
      Nat.find_min' hP ⟨Q, hQU, hQbot, hQe, hQf, hQh, rfl⟩
    have hfr : Module.finrank ℂ Q = Module.finrank ℂ R := by
      have hle' : Module.finrank ℂ Q ≤ Nat.find hP := by rw [← hRn]; exact hle
      have h1 : Module.finrank ℂ Q = Nat.find hP := le_antisymm hle' hfind
      rw [h1, hRn]
    exact Submodule.eq_of_le_of_finrank_eq hQR hfr

/-- **One step of the string decomposition**: a nonzero finite-dimensional
`e f h`-stable eigen-spanned submodule `U` splits as
`U = W₁ ⊔ stringSpan f u`, with `W₁` `e f h`-stable and disjoint from the
string module of a nonzero maximal vector `u` of integral weight `a ∈ ℕ` with
exact termination data, and `finrank W₁ < finrank U`. -/
theorem sl2_string_decomposition_step (e f h : Module.End ℂ W) (r : Sl2Rels e f h)
    {U : Submodule ℂ W} (hU : IsEigenSpanned h U) (hfdU : Module.Finite ℂ U)
    (hUe : ∀ x ∈ U, e x ∈ U) (hUf : ∀ x ∈ U, f x ∈ U) (hUne : U ≠ ⊥) :
    ∃ (W₁ : Submodule ℂ W) (u : W) (a : ℕ),
      W₁ ≤ U ∧ (∀ x ∈ W₁, e x ∈ W₁) ∧ (∀ x ∈ W₁, f x ∈ W₁) ∧ (∀ x ∈ W₁, h x ∈ W₁) ∧
      W₁ ⊔ stringSpan f u = U ∧ Disjoint W₁ (stringSpan f u) ∧
      u ∈ U ∧ u ≠ 0 ∧ e u = 0 ∧ h u = (a : ℂ) • u ∧
      (∀ t : ℕ, (f^[t]) u ≠ 0 ↔ t ≤ a) ∧ Module.finrank ℂ W₁ < Module.finrank ℂ U := by
  classical
  obtain ⟨k, w, μ, hw, hwU, hspanU⟩ := hU
  obtain ⟨R, hRU, hRne, hRe, hRf, hRh, hRmin⟩ :=
    sl2_exists_min_stable_sub e f h r hfdU hUe hUf hUne
  obtain ⟨u, a, huR, hune, hue, hua, hterm_le, hterm_gt, hReq⟩ :=
    sl2_min_stable_is_string' e f h r w μ hw hwU hspanU hfdU hRU hRe hRf hRh hRne hRmin
  have hterm : ∀ t : ℕ, (f^[t]) u ≠ 0 ↔ t ≤ a := fun t =>
    ⟨fun hne => le_of_not_gt fun hgt => hne (hterm_gt t hgt), fun ht => hterm_le t ht⟩
  have huU : u ∈ U := hRU huR
  have hMne : stringSpan f u ≠ ⊥ := by
    intro hbot
    have hum : u ∈ stringSpan f u := by
      rw [stringSpan]
      exact Submodule.subset_span ⟨0, rfl⟩
    rw [hbot] at hum
    exact hune ((Submodule.mem_bot ℂ).mp hum)
  obtain ⟨W₁, _hbot, hW₁U, hW₁sup, hW₁disj, hW₁e, hW₁f, hW₁h⟩ :=
    sl2_string_complement e f h r w μ hw hwU hspanU hfdU hUe hUf huU hua hue hterm
      ⊥ bot_le
      (fun x hx => by
        rw [Submodule.mem_bot] at hx
        rw [hx, map_zero]
        exact Submodule.zero_mem _)
      (fun x hx => by
        rw [Submodule.mem_bot] at hx
        rw [hx, map_zero]
        exact Submodule.zero_mem _)
      (fun x hx => by
        rw [Submodule.mem_bot] at hx
        rw [hx, map_zero]
        exact Submodule.zero_mem _)
      (disjoint_bot_left)
  refine ⟨W₁, u, a, hW₁U, hW₁e, hW₁f, hW₁h, hW₁sup, hW₁disj, huU, hune, hue, hua, hterm, ?_⟩
  haveI hfinW₁ : Module.Finite ℂ W₁ := Submodule.finiteDimensional_of_le hW₁U
  haveI hfinM : Module.Finite ℂ (stringSpan f u) :=
    Submodule.finiteDimensional_of_le (stringSpan_le_of_mem_stable f huU hUf)
  have hfr := Submodule.finrank_sup_add_finrank_inf_eq W₁ (stringSpan f u)
  rw [hW₁sup, hW₁disj.eq_bot, finrank_bot, add_zero] at hfr
  have hMpos : 0 < Module.finrank ℂ (stringSpan f u) := by
    have hlt : (⊥ : Submodule ℂ W) < stringSpan f u :=
      lt_of_le_of_ne bot_le (Ne.symm hMne)
    have := Submodule.finrank_lt_finrank_of_lt hlt
    rwa [finrank_bot] at this
  omega

/-- **Strong-induction workhorse for Lemma 5.2(1)**: a nonzero `h`-eigenvector
of natural weight `m` inside a finite-dimensional `e f h`-stable eigen-spanned
submodule of dimension `≤ n` survives `f^r` for every `r ≤ m`. -/
theorem sl2_f_pow_ne_zero_aux (e f h : Module.End ℂ W) (r : Sl2Rels e f h) :
    ∀ n : ℕ, ∀ U : Submodule ℂ W, IsEigenSpanned h U → Module.Finite ℂ U →
      (∀ x ∈ U, e x ∈ U) → (∀ x ∈ U, f x ∈ U) → Module.finrank ℂ U ≤ n →
      ∀ v ∈ U, v ≠ 0 → ∀ m : ℕ, h v = (m : ℂ) • v → ∀ q : ℕ, q ≤ m → (f^[q]) v ≠ 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro U hU hfdU hUe hUf hmeas v hvU hvne m hvm q hq
    by_cases hUbot : U = ⊥
    · exact absurd hvU (by rw [hUbot]; exact fun hmem => hvne ((Submodule.mem_bot ℂ).mp hmem))
    · obtain ⟨W₁, u, a, hW₁U, hW₁e, hW₁f, hW₁h, hW₁sup, hW₁disj, _huU, _hune, _hue,
        hua, hterm, hlt⟩ :=
        sl2_string_decomposition_step e f h r hU hfdU hUe hUf hUbot
      have hvsup : v ∈ W₁ ⊔ stringSpan f u := by rw [hW₁sup]; exact hvU
      obtain ⟨p, hpW, s, hsM, hps⟩ := Submodule.mem_sup.mp hvsup
      have hMh : ∀ x ∈ stringSpan f u, h x ∈ stringSpan f u :=
        sl2_stringSpan_stable_h e f h r hua
      obtain ⟨hph, hsh⟩ :=
        sl2_sum_eigen_split h hW₁h hMh hW₁disj hvm hps.symm hpW hsM
      by_cases hs0 : s = 0
      · -- the string component vanishes: recurse on the strictly smaller `W₁`
        have hvp : v = p := by rw [← hps, hs0, add_zero]
        have hpne : p ≠ 0 := fun hcon => hvne (by rw [hvp, hcon])
        have hW₁esp : IsEigenSpanned h W₁ :=
          hU.mono hW₁U hW₁h (Submodule.finiteDimensional_of_le hW₁U)
        rw [hvp]
        exact ih (Module.finrank ℂ W₁) (by omega) W₁ hW₁esp
          (Submodule.finiteDimensional_of_le hW₁U) hW₁e hW₁f (le_refl _)
          p hpW hpne m hph q hq
      · -- the string component survives: single-string layer arithmetic
        obtain ⟨j, _hj, hlam, c, hcne, hsc⟩ :=
          sl2_string_layer_eigen e f h r hua hterm hsh hs0 hsM
        have hm_a : m + 2 * j = a := by
          have h1 : ((m + 2 * j : ℕ) : ℂ) = (a : ℂ) := by
            push_cast
            rw [hlam]
            ring
          exact Nat.cast_injective h1
        have hjq : j + q ≤ a := by omega
        have hfs : (f^[q]) s = c • (f^[j + q]) u := by
          rw [hsc, sl2_iterate_smul f c ((f^[j]) u) q, ← Function.iterate_add_apply,
            Nat.add_comm q j]
        have hfsne : (f^[q]) s ≠ 0 := by
          rw [hfs]
          exact smul_ne_zero hcne ((hterm (j + q)).mpr hjq)
        intro hcon
        have hsum : (f^[q]) p + (f^[q]) s = 0 := by
          have h1 : (f^[q]) p + (f^[q]) s = (f^[q]) v := by
            rw [← sl2_iterate_add, hps]
          rw [h1]
          exact hcon
        have hmemW₁ : (f^[q]) p ∈ W₁ := sl2_iterate_mem f W₁ hW₁f p hpW q
        have hmemM : (f^[q]) s ∈ stringSpan f u :=
          sl2_iterate_mem f (stringSpan f u) (sl2_stringSpan_stable_f f u) s hsM q
        have hneg : (f^[q]) s = -((f^[q]) p) := by
          rw [eq_neg_iff_add_eq_zero, add_comm]
          exact hsum
        have hboth : (f^[q]) s ∈ W₁ ⊓ stringSpan f u := by
          refine ⟨?_, hmemM⟩
          rw [hneg]
          exact Submodule.neg_mem _ hmemW₁
        exact hfsne ((Submodule.mem_bot ℂ).mp (hW₁disj.le_bot hboth))

/-- **Paper Lemma 5.2(1)**, abstract form (`lem:all-real-integral-root-strings`):
let `U` be a finite-dimensional `e f h`-stable submodule spanned by
`h`-eigenvectors, and let `0 ≠ v ∈ U` have natural `h`-weight `m ≥ 0`.  Then
`f^q v ≠ 0` for every `q ≤ m`; equivalently `f^q` is injective on the
`h`-weight-`m` part of `U` for `q ≤ m`. -/
theorem sl2_f_pow_ne_zero_of_weight (e f h : Module.End ℂ W) (r : Sl2Rels e f h)
    {U : Submodule ℂ W} (hU : IsEigenSpanned h U) (hfdU : Module.Finite ℂ U)
    (hUe : ∀ x ∈ U, e x ∈ U) (hUf : ∀ x ∈ U, f x ∈ U)
    {v : W} (hvU : v ∈ U) (hvne : v ≠ 0) {m : ℕ} (hvm : h v = (m : ℂ) • v) :
    ∀ q : ℕ, q ≤ m → (f^[q]) v ≠ 0 :=
  sl2_f_pow_ne_zero_aux e f h r (Module.finrank ℂ U) U hU hfdU hUe hUf (le_refl _)
    v hvU hvne m hvm

/-- **Paper Lemma 5.2(2)**, abstract form: the mirror statement for the raising
operator, obtained by applying the lowering statement to the swapped triple
`(f, e, -h)` (`sl2_rels_swap`). -/
theorem sl2_e_pow_ne_zero_of_weight (e f h : Module.End ℂ W) (r : Sl2Rels e f h)
    {U : Submodule ℂ W} (hU : IsEigenSpanned h U) (hfdU : Module.Finite ℂ U)
    (hUe : ∀ x ∈ U, e x ∈ U) (hUf : ∀ x ∈ U, f x ∈ U)
    {v : W} (hvU : v ∈ U) (hvne : v ≠ 0) {m : ℕ} (hvm : h v = -((m : ℂ)) • v) :
    ∀ q : ℕ, q ≤ m → (e^[q]) v ≠ 0 := by
  have hvm' : (-h) v = (m : ℂ) • v := by
    rw [LinearMap.neg_apply, hvm, neg_smul, neg_neg]
  exact sl2_f_pow_ne_zero_of_weight f e (-h) (sl2_rels_swap e f h r) hU.neg hfdU
    hUf hUe hvU hvne hvm'

end Sl2CRdec

end AffDich
