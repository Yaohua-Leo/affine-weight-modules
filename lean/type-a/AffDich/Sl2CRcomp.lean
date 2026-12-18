import AffDich.Sl2CRind

/-!
# M27a outer assembly: stable complements of string modules

This module completes the Humphreys-style induction of `AffDich.Sl2CRind` by
turning the S-lemma (`sl2_stringSum_inter`) into the **existence of a stable
complement of a string module**: inside a finitely spanned weight module `U`,
every `e f h`-stable submodule `W₀` disjoint from `M = stringSpan f u` can be
enlarged to an `e f h`-stable complement `W₁` with `W₁ ⊔ M = U` and
`W₁ ⊓ M = ⊥` (`sl2_string_complement`).

The route: the dimension-induction assembly `sl2_string_complement_by_induction`
reduces everything to selecting, for every proper stage `W' ⊇ W₀` with
`W' ⊔ M ≠ U`, a weight vector `v ∈ U \ (W' ⊔ M)` with `e v ∈ W'` and terminating
`f`-string.  That selection is `sl2_string_outside_adjust`:

* `sl2_exists_outside_e_mem` — take the topmost element of the `e`-chain of a
  spanning eigenvector that still lies outside `K := W' ⊔ M` (the chain dies);
* `sl2_outside_weight_nat` — its `h`-weight is a natural number: the master
  formula, pushed through the quotient projection `W → W ⧸ K`, forces the
  coefficient `(j+1)(ν-j)` to vanish;
* `sl2_string_layer_mem_e_range` — every weight layer of `M` strictly above the
  bottom layer is an `e`-image, so the `M`-component of `e x` can be removed by
  subtracting an explicit element of `M`.

A remark in the file records that the naive "union form" of the S-lemma (with
hypothesis `e v ∈ W' ⊔ M` instead of `e v ∈ W'`) is **false**, with an explicit
counterexample in `L(4) ⊕ L(2)`; the adjustment step above is what replaces it.

The module also proves that the Casimir operator `2fe + 2ef + h²` commutes with
`e`, `f` and `h` (its centrality), via the commutator calculus
`[xy,z] = x[y,z] + [x,z]y`.  The Casimir-based *splitting* argument for complete
reducibility is **not** formalized here.
-/

namespace AffDich

section Sl2CRcomp

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- **String complement by dimension induction** (schema form).  If every
nontrivial complement situation provides an outside weight vector whose
`e`-image lands in the accumulated stable submodule, then `W₀` can be
enlarged to a stable complement `W₁` of the string module of `u`. -/
theorem sl2_string_complement_by_induction
    (e f h : Module.End ℂ W) (r : Sl2Rels e f h)
    (U : Submodule ℂ W) (hfdU : Module.Finite ℂ U)
    (hUe : ∀ x ∈ U, e x ∈ U) (hUf : ∀ x ∈ U, f x ∈ U)
    {u : W} (huU : u ∈ U) {a : ℕ} (hu : h u = (a : ℂ) • u) (hue : e u = 0)
    (hterm : ∀ t : ℕ, (f^[t]) u ≠ 0 ↔ t ≤ a)
    (W₀ : Submodule ℂ W) (hW₀U : W₀ ≤ U)
    (hW₀e : ∀ x ∈ W₀, e x ∈ W₀) (hW₀f : ∀ x ∈ W₀, f x ∈ W₀)
    (hW₀h : ∀ x ∈ W₀, h x ∈ W₀)
    (hdisj : Disjoint W₀ (stringSpan f u))
    (hschema : ∀ W' : Submodule ℂ W, W₀ ≤ W' → W' ≤ U →
      (∀ x ∈ W', e x ∈ W') → (∀ x ∈ W', f x ∈ W') → (∀ x ∈ W', h x ∈ W') →
      Disjoint W' (stringSpan f u) → W' ⊔ stringSpan f u ≠ U →
      ∃ ν : ℂ, ∃ v : W, v ∈ U ∧ h v = ν • v ∧ v ∉ W' ⊔ stringSpan f u ∧
        e v ∈ W' ∧ ∃ T : ℕ, (f^[T + 1]) v = 0) :
    ∃ W₁ : Submodule ℂ W, W₀ ≤ W₁ ∧ W₁ ≤ U ∧ W₁ ⊔ stringSpan f u = U ∧
      Disjoint W₁ (stringSpan f u) ∧ (∀ x ∈ W₁, e x ∈ W₁) ∧
      (∀ x ∈ W₁, f x ∈ W₁) ∧ (∀ x ∈ W₁, h x ∈ W₁) := by
  have main : ∀ n : ℕ, ∀ W₀ : Submodule ℂ W, W₀ ≤ U →
      (∀ W' : Submodule ℂ W, W₀ ≤ W' → W' ≤ U →
        (∀ x ∈ W', e x ∈ W') → (∀ x ∈ W', f x ∈ W') → (∀ x ∈ W', h x ∈ W') →
        Disjoint W' (stringSpan f u) → W' ⊔ stringSpan f u ≠ U →
        ∃ ν : ℂ, ∃ v : W, v ∈ U ∧ h v = ν • v ∧ v ∉ W' ⊔ stringSpan f u ∧
          e v ∈ W' ∧ ∃ T : ℕ, (f^[T + 1]) v = 0) →
      (∀ x ∈ W₀, e x ∈ W₀) → (∀ x ∈ W₀, f x ∈ W₀) → (∀ x ∈ W₀, h x ∈ W₀) →
      Disjoint W₀ (stringSpan f u) → Module.finrank ℂ U - Module.finrank ℂ W₀ ≤ n →
      ∃ W₁ : Submodule ℂ W, W₀ ≤ W₁ ∧ W₁ ≤ U ∧ W₁ ⊔ stringSpan f u = U ∧
        Disjoint W₁ (stringSpan f u) ∧ (∀ x ∈ W₁, e x ∈ W₁) ∧
        (∀ x ∈ W₁, f x ∈ W₁) ∧ (∀ x ∈ W₁, h x ∈ W₁) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro W₀ hW₀U hschema hW₀e hW₀f hW₀h hdisj hmeas
      by_cases hfull : W₀ ⊔ stringSpan f u = U
      · exact ⟨W₀, le_refl _, hW₀U, hfull, hdisj, hW₀e, hW₀f, hW₀h⟩
      · -- the schema provides the outside weight vector with `e v ∈ W₀`
        obtain ⟨ν, v, hvU, hv, hvn, hve, hT⟩ :=
          hschema W₀ (le_refl _) hW₀U hW₀e hW₀f hW₀h hdisj hfull
        obtain ⟨T, hT⟩ := hT
        have hvM2 : v ∈ stringSpan f v :=
          Submodule.subset_span (Set.mem_range.mpr ⟨0, rfl⟩)
        -- the enlarged candidate
        set W₀' : Submodule ℂ W := W₀ ⊔ stringSpan f v with hW₀'def
        have hvM : v ∈ W₀' := by
          rw [hW₀'def]
          exact Submodule.mem_sup_right hvM2
        have hW₀'U : W₀' ≤ U := by
          rw [hW₀'def]
          exact sup_le hW₀U (stringSpan_le_of_mem_stable f hvU hUf)
        -- it is `e f h`-stable (the S-lemma companion)
        obtain ⟨he', hf', hh'⟩ :=
          sl2_stringSum_stable e f h r hW₀e hW₀f hW₀h hv hve
        -- it stays disjoint from the string module of `u` (the S-lemma)
        have hdisj' : Disjoint W₀' (stringSpan f u) :=
          sl2_stringSum_inter e f h r hW₀e hW₀f hW₀h hu hue hterm hdisj hv hve hvn hT
        -- the schema is hereditary for the enlarged candidate
        have hschema' : ∀ W'' : Submodule ℂ W, W₀' ≤ W'' → W'' ≤ U →
            (∀ x ∈ W'', e x ∈ W'') → (∀ x ∈ W'', f x ∈ W'') → (∀ x ∈ W'', h x ∈ W'') →
            Disjoint W'' (stringSpan f u) → W'' ⊔ stringSpan f u ≠ U →
            ∃ ν : ℂ, ∃ v : W, v ∈ U ∧ h v = ν • v ∧ v ∉ W'' ⊔ stringSpan f u ∧
              e v ∈ W'' ∧ ∃ T : ℕ, (f^[T + 1]) v = 0 := by
          intro W'' hW''₀ hW''U he2 hf2 hh2 hd2 hf2u
          exact hschema W'' (le_trans le_sup_left hW''₀) hW''U he2 hf2 hh2 hd2 hf2u
        -- the dimension strictly increases
        have hne : W₀ ≠ W₀' := by
          intro hcon
          have h1 : stringSpan f v ≤ W₀ := by
            rw [hcon]
            exact le_sup_right
          exact hvn (Submodule.mem_sup.mpr ⟨v, h1 hvM2, 0, Submodule.zero_mem _, by simp⟩)
        have hlt : W₀ < W₀' := lt_of_le_of_ne le_sup_left hne
        haveI hfdW₀' : Module.Finite ℂ W₀' := Submodule.finiteDimensional_of_le hW₀'U
        have hfr' : Module.finrank ℂ W₀ < Module.finrank ℂ W₀' :=
          Submodule.finrank_lt_finrank_of_lt hlt
        -- the measure decreases, so the induction hypothesis applies
        have hmeas' : Module.finrank ℂ U - Module.finrank ℂ W₀' < n := by
          have h1 : Module.finrank ℂ W₀' ≤ Module.finrank ℂ U :=
            LinearMap.finrank_le_finrank_of_injective (Submodule.inclusion_injective hW₀'U)
          omega
        obtain ⟨W₁, hW₁₀, hW₁U, hW₁full, hW₁disj, hW₁e, hW₁f, hW₁h⟩ :=
          ih _ hmeas' W₀' hW₀'U hschema' he' hf' hh' hdisj' (by omega)
        exact ⟨W₁, le_trans le_sup_left hW₁₀, hW₁U, hW₁full, hW₁disj, hW₁e, hW₁f, hW₁h⟩
  obtain ⟨W₁, h1, h2, h3, h4, h5, h6, h7⟩ :=
    main (Module.finrank ℂ U - Module.finrank ℂ W₀) W₀ hW₀U
      (fun W' hW' hW'U he' hf' hh' hd' hfull' =>
        hschema W' hW' hW'U he' hf' hh' hd' hfull')
      hW₀e hW₀f hW₀h hdisj (by omega)
  exact ⟨W₁, h1, h2, h3, h4, h5, h6, h7⟩

/-! ### Refuted strengthening (recorded for the record)

The "union form" of the S-lemma — same statement as `sl2_stringSum_inter`
but with the weaker hypothesis `e v ∈ W₀ ⊔ stringSpan f u` — is **false**.
Counterexample: take `W = L(4) ⊕ L(2)` (weights of `L(4)`: `4,2,0,-2,-4`;
of `L(2)`: `2,0,-2`), `u = ` the highest weight vector of `L(4)` (so `a = 4`,
`e u = 0`), `M = stringSpan f u = L(4)`, `W₀ = 0`, and

  `v = u₁ + u₀'`,   `u₁ = f u ∈ L(4)` (weight `2`), `u₀' =` top of `L(2)`.

Then `h v = 2 • v`, `e v = e u₁ + e u₀' = 2 u₀ + 0 = 2 u₀ ∈ M = W₀ ⊔ M`,
`v ∉ M` (the `L(2)`-component is nonzero), and the `f`-string of `v`
terminates (`f^[5] v = 0`) — all hypotheses hold.  But

  `f^[3] v = f^[3] u₁ + f^[3] u₀' = u₄ + 0 = u₄ ∈ M`,  `u₄ ≠ 0`,

so `stringSpan f v ⊓ M ≠ ⊥` and the conclusion fails.  The obstruction is
that the `M`-component of `e v` regenerates `M` along the `f`-string of `v`;
only the strict hypothesis `e v ∈ W₀` (as in `sl2_stringSum_inter`) prevents
this.  The correct assembly therefore must *adjust* the outside vector by an
element of `M` so that its `e`-image lands in `W₀` — see
`sl2_string_mem_of_mem_sup` below. -/

/-- **Adjustment lemma**: inside a string module, every weight layer strictly
above the bottom layer is the `e`-image of the layer two above.  This is what
lets the assembly replace an outside vector `u` by `u - z` (`z ∈ M`) so that
`e (u - z)` no longer has an `M`-component. -/
theorem sl2_string_layer_mem_e_range (e f h : Module.End ℂ W) (r : Sl2Rels e f h)
    {u : W} {a : ℕ} (hu : h u = (a : ℂ) • u) (hue : e u = 0)
    (hterm : ∀ t : ℕ, (f^[t]) u ≠ 0 ↔ t ≤ a)
    {m : W} (hm : m ∈ stringSpan f u) {s : ℕ} (hs : s < a)
    (hmw : h m = (((a : ℂ) - 2 * (s : ℂ)) • m)) :
    ∃ z ∈ stringSpan f u, h z = (((a : ℂ) - 2 * ((s + 1 : ℕ) : ℂ)) • z) ∧ e z = m := by
  classical
  by_cases hm0 : m = 0
  · exact ⟨0, Submodule.zero_mem _, by rw [map_zero, smul_zero],
      by rw [hm0, map_zero]⟩
  · obtain ⟨j, _hj, hlam, c, _hc, hx⟩ :=
      sl2_string_layer_eigen e f h r hu hterm hmw hm0 hm
    -- the two weights agree, hence `j = s`, and `m = c • f^[s] u`
    have hjs : j = s := by
      have h2 : (2 : ℂ) * (s : ℂ) = (2 : ℂ) * (j : ℂ) := by linear_combination -hlam
      have h3 : (s : ℂ) = (j : ℂ) := mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h2
      exact (Nat.cast_injective h3).symm
    have hx' : m = c • (f^[s]) u := by rw [hjs] at hx; exact hx
    set c₀ : ℂ := (((s + 1 : ℕ) : ℂ)) * ((a : ℂ) - (s : ℂ)) with hc₀def
    have hc₀ne : c₀ ≠ 0 := by
      rw [hc₀def]
      refine mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (sub_ne_zero.mpr ?_)
      intro hcon
      exact absurd (Nat.cast_injective hcon) (by omega)
    refine ⟨(c / c₀) • (f^[s + 1]) u, ?_, ?_, ?_⟩
    · rw [stringSpan]
      exact Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_range_self (s + 1)))
    · rw [map_smul, sl2_f_pow_weight e f h r hu (s + 1), smul_comm]
    · rw [map_smul, sl2_master_max e f h r hu hue s, hx', smul_smul,
        div_mul_cancel₀ _ hc₀ne]

/-- **Outside extraction**: if a stable submodule `K` does not exhaust a finitely
spanned weight module `U`, then some weight vector `x ∈ U \ K` has `e x ∈ K`
(the chain `x, e x, e²x, …` leaves `K` only finitely often). -/
theorem sl2_exists_outside_e_mem (e f h : Module.End ℂ W) (r : Sl2Rels e f h)
    {k : ℕ} {U : Submodule ℂ W} (w' : Fin k → W) (μ' : Fin k → ℂ)
    (hw' : ∀ i, h (w' i) = μ' i • w' i)
    (hw'U : ∀ i, w' i ∈ U)
    (hspanU : U ≤ Submodule.span ℂ (Set.range w'))
    (hUe : ∀ y ∈ U, e y ∈ U)
    (K : Submodule ℂ W) (hKU : K ≤ U) (hKe : ∀ y ∈ K, e y ∈ K) (hne : K ≠ U) :
    ∃ x ∈ U, x ∉ K ∧ e x ∈ K ∧ ∃ ν : ℂ, h x = ν • x := by
  classical
  have hex : ∃ i, w' i ∉ K := by
    by_contra hc
    push_neg at hc
    exact hne (le_antisymm hKU (le_trans hspanU (Submodule.span_le.mpr (by
      rintro y ⟨i, rfl⟩
      exact hc i))))
  obtain ⟨i₀, hi₀⟩ := hex
  -- the `e`-chain of `w' i₀` terminates: swap the triple and use string termination
  have hspanimg : Submodule.span ℂ (Set.range w')
      ≤ Submodule.span ℂ (↑(Finset.univ.image w') : Set W) := by
    refine Submodule.span_mono ?_
    rintro y ⟨i, rfl⟩
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  obtain ⟨S, hSU⟩ : ∃ S : Finset W, ∀ x ∈ U, x ∈ Submodule.span ℂ (↑S : Set W) :=
    ⟨Finset.univ.image w', fun x hx => hspanimg (hspanU hx)⟩
  have hwneg : (-h) (w' i₀) = (-μ' i₀) • w' i₀ := by
    rw [LinearMap.neg_apply, hw' i₀, neg_smul]
  obtain ⟨Q, _hQ1, hQ0⟩ := sl2_string_terminates f e (-h) (sl2_rels_swap e f h r)
    hwneg (fun hcon => hi₀ (by rw [hcon]; exact Submodule.zero_mem _)) S
    (fun k => hSU _ (sl2_iterate_mem e U hUe (w' i₀) (hw'U i₀) k))
  set P : ℕ → Prop := fun l => (e^[l]) (w' i₀) ∉ K with hPdef
  have hP0 : P 0 := by simpa [hPdef] using hi₀
  have hQ' : ∀ l, Q ≤ l → ¬ P l := by
    intro l hl hPl
    rw [hPdef] at hPl
    have h1 : (e^[l]) (w' i₀) = (e^[l - Q]) ((e^[Q]) (w' i₀)) := by
      rw [← Function.iterate_add_apply]
      congr 1
      omega
    rw [h1, hQ0, sl2_iterate_zero] at hPl
    exact hPl (Submodule.zero_mem K)
  set j := Nat.findGreatest P Q with hjdef
  have hPj : P j := Nat.findGreatest_spec (Nat.zero_le Q) hP0
  have hmax : ∀ l, P l → l ≤ j := by
    intro l hl
    by_cases hlQ : l ≤ Q
    · exact Nat.le_findGreatest hlQ hl
    · exact absurd hl (hQ' l (by omega))
  refine ⟨(e^[j]) (w' i₀), sl2_iterate_mem e U hUe _ (hw'U i₀) j, hPj,
    ?_, μ' i₀ + (2 * (j : ℂ)), sl2_e_pow_weight e f h r (hw' i₀) j⟩
  by_contra hcon
  refine absurd (hmax (j + 1) ?_) (by omega)
  simpa [hPdef, Function.iterate_succ_apply'] using hcon

/-- **Outside weights are natural numbers**: if `y ∉ K` with `e y ∈ K`,
`K` stable, and the `f`-string of `y` reaches `K`, then the `h`-weight of `y`
is a natural number.  The proof pushes the master formula through the quotient
projection `W → W ⧸ K`. -/
theorem sl2_outside_weight_nat (e f h : Module.End ℂ W) (r : Sl2Rels e f h)
    {K : Submodule ℂ W} (hKe : ∀ x ∈ K, e x ∈ K) (hKf : ∀ x ∈ K, f x ∈ K)
    {y : W} {ν : ℂ} (hy : h y = ν • y) (hyn : y ∉ K) (hye : e y ∈ K)
    (hterm : ∃ T : ℕ, (f^[T]) y ∈ K) :
    ∃ n : ℕ, ν = (n : ℂ) := by
  classical
  set P : ℕ → Prop := fun l => (f^[l]) y ∈ K with hPdef
  have hP : ∃ l, P l := hterm
  set J := Nat.find hP with hJdef
  have hPJ : P J := Nat.find_spec hP
  have hmin : ∀ l, l < J → ¬ P l := by
    intro l hl hPl
    exact absurd (Nat.find_min' hP hPl) (by omega)
  have hJ0 : J ≠ 0 := by
    intro hJ
    rw [hJ] at hPJ
    exact hyn (by simpa [hPdef] using hPJ)
  obtain ⟨j, hj⟩ : ∃ j, J = j + 1 := ⟨J - 1, by omega⟩
  have hm := sl2_master e f h r hy j
  have hmem1 : (f^[j + 1]) y ∈ K := by rw [← hj]; exact hPJ
  have hmem2 : (f^[j]) y ∉ K := fun hcon => hmin j (by omega) hcon
  have h3 : (Submodule.mkQ K) ((f^[j]) y) ≠ 0 := by
    rw [Submodule.mkQ_apply]
    exact fun hcon => hmem2 ((Submodule.Quotient.mk_eq_zero K).mp hcon)
  have h4 : (Submodule.mkQ K) (e ((f^[j + 1]) y)) = 0 := by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hKe _ hmem1
  have h5 : (Submodule.mkQ K) ((f^[j + 1]) (e y)) = 0 := by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact sl2_iterate_mem f K hKf (e y) hye (j + 1)
  have h6 : ((((j + 1 : ℕ) : ℂ) * (ν - (j : ℂ)))) •
      ((Submodule.mkQ K) ((f^[j]) y)) = 0 := by
    have hcong := congrArg (Submodule.mkQ K) hm
    simp only [map_add, map_smul] at hcong
    rw [h4, h5, zero_add] at hcong
    exact hcong.symm
  have h7 : (((j + 1 : ℕ) : ℂ) * (ν - (j : ℂ))) = 0 := by
    rcases smul_eq_zero.mp h6 with h | h
    · exact h
    · exact absurd h h3
  have h8 : ν - (j : ℂ) = 0 := by
    rcases mul_eq_zero.mp h7 with h | h
    · exact absurd h (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j))
    · exact h
  exact ⟨j, sub_eq_zero.mp h8⟩

/-- **Corrected selection (the concrete replacement of the refuted union form)**:
if `W'` is an `e f h`-stable submodule of a finitely spanned weight module `U`,
disjoint from the string module `M = stringSpan f u`, and `W' ⊔ M ≠ U`, then
there is a weight vector `v ∈ U` outside `W' ⊔ M` with `e v ∈ W'` and
terminating `f`-string.

Construction: take the topmost element of the `e`-chain that still lies outside
`K := W' ⊔ M` (the chain dies, so there is such a top), show that its weight is a
natural number (the master formula pushed through the quotient projection
`W → W ⧸ K`), split `e x` along `K = W' ⊔ M` by weight, and adjust by an element
of `M` — possible because every weight layer of `M` except the bottom one is an
`e`-image — so that the `M`-component disappears. -/
theorem sl2_string_outside_adjust (e f h : Module.End ℂ W) (r : Sl2Rels e f h)
    {k : ℕ} {U : Submodule ℂ W} (w' : Fin k → W) (μ' : Fin k → ℂ)
    (hw' : ∀ i, h (w' i) = μ' i • w' i)
    (hw'U : ∀ i, w' i ∈ U)
    (hUspan : U ≤ Submodule.span ℂ (Set.range w'))
    (hUe : ∀ y ∈ U, e y ∈ U) (hUf : ∀ y ∈ U, f y ∈ U)
    {u : W} {a : ℕ} (hu : h u = (a : ℂ) • u) (hue : e u = 0)
    (hterm : ∀ t : ℕ, (f^[t]) u ≠ 0 ↔ t ≤ a)
    (huU : u ∈ U)
    (W' : Submodule ℂ W) (hW'U : W' ≤ U)
    (hW'e : ∀ x ∈ W', e x ∈ W') (hW'f : ∀ x ∈ W', f x ∈ W')
    (hW'h : ∀ x ∈ W', h x ∈ W')
    (hdisj : Disjoint W' (stringSpan f u))
    (hne : W' ⊔ stringSpan f u ≠ U) :
    ∃ ν : ℂ, ∃ v : W, v ∈ U ∧ h v = ν • v ∧ v ∉ W' ⊔ stringSpan f u ∧
      e v ∈ W' ∧ ∃ T : ℕ, (f^[T + 1]) v = 0 := by
  classical
  have hMU : stringSpan f u ≤ U := stringSpan_le_of_mem_stable f huU hUf
  have hMe : ∀ x ∈ stringSpan f u, e x ∈ stringSpan f u :=
    sl2_stringSpan_stable_e e f h r hu hue
  have hMf : ∀ x ∈ stringSpan f u, f x ∈ stringSpan f u :=
    sl2_stringSpan_stable_f f u
  have hMh : ∀ x ∈ stringSpan f u, h x ∈ stringSpan f u :=
    sl2_stringSpan_stable_h e f h r hu
  have hKU : W' ⊔ stringSpan f u ≤ U := sup_le hW'U hMU
  have hKe : ∀ x ∈ W' ⊔ stringSpan f u, e x ∈ W' ⊔ stringSpan f u := by
    intro x hx
    obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (hW'e p hp))
      (Submodule.mem_sup_right (hMe q hq))
  have hKf : ∀ x ∈ W' ⊔ stringSpan f u, f x ∈ W' ⊔ stringSpan f u := by
    intro x hx
    obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (hW'f p hp))
      (Submodule.mem_sup_right (hMf q hq))
  -- step 1: the topmost `e`-chain element outside `K`
  obtain ⟨y, hyU, hyK, hyeK, ν, hyν⟩ :=
    sl2_exists_outside_e_mem e f h r w' μ' hw' hw'U hUspan hUe
      (W' ⊔ stringSpan f u) hKU hKe hne
  -- step 2: its weight is a natural number
  have hspanimg : Submodule.span ℂ (Set.range w')
      ≤ Submodule.span ℂ (↑(Finset.univ.image w') : Set W) := by
    refine Submodule.span_mono ?_
    rintro y ⟨i, rfl⟩
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  obtain ⟨S, hSU⟩ : ∃ S : Finset W, ∀ x ∈ U, x ∈ Submodule.span ℂ (↑S : Set W) :=
    ⟨Finset.univ.image w', fun x hx => hspanimg (hUspan hx)⟩
  have hy0 : y ≠ 0 := fun hcon => hyK (by rw [hcon]; exact Submodule.zero_mem _)
  obtain ⟨Q, _hQ1, hQ0⟩ := sl2_string_terminates e f h r hyν hy0 S
    (fun k => hSU _ (sl2_iterate_mem f U hUf y hyU k))
  obtain ⟨n, hn⟩ := sl2_outside_weight_nat e f h r hKe hKf hyν hyK hyeK
    ⟨Q, by rw [hQ0]; exact Submodule.zero_mem _⟩
  -- step 3: split `e y` along `K = W' ⊔ M` by weight
  have hyeν : h (e y) = (ν + 2) • (e y) := by
    rw [r.hhe, hyν, map_smul]
    module
  obtain ⟨p, hpW, q, hqM, hpq⟩ := Submodule.mem_sup.mp hyeK
  obtain ⟨hpw, hqw⟩ := sl2_sum_eigen_split h hW'h hMh hdisj hyeν hpq.symm hpW hqM
  by_cases hq0 : q = 0
  · refine ⟨ν, y, hyU, hyν, hyK, ?_, ⟨Q, ?_⟩⟩
    · rw [← hpq, hq0, add_zero]
      exact hpW
    · rw [Function.iterate_succ_apply', hQ0, map_zero]
  · -- step 4: adjust by an element of `M` killing the `M`-component
    obtain ⟨j, _hja, hlam, c, _hc, hxq⟩ :=
      sl2_string_layer_eigen e f h r hu hterm hqw hq0 hqM
    have hja' : j < a := by
      have h2 : (n : ℂ) + 2 = (a : ℂ) - 2 * (j : ℂ) := by rw [← hn]; exact hlam
      have h1 : (a : ℂ) = ((n + 2 + 2 * j : ℕ) : ℂ) := by
        have h4 : ((n + 2 + 2 * j : ℕ) : ℂ) = (n : ℂ) + 2 + 2 * (j : ℂ) := by
          push_cast
          ring
        rw [h4, h2]
        ring
      have h3 : a = n + 2 + 2 * j := Nat.cast_injective h1
      omega
    have hqw' : h q = ((a : ℂ) - 2 * (j : ℂ)) • q := by
      rw [hqw, hlam]
    obtain ⟨z, hzM, hzw, hze⟩ :=
      sl2_string_layer_mem_e_range e f h r hu hue hterm hqM hja' hqw'
    have hνeq : ν = (a : ℂ) - 2 * ((j + 1 : ℕ) : ℂ) := by
      have h2 : ν + 2 = (a : ℂ) - 2 * (j : ℂ) := hlam
      have h3 : ((j + 1 : ℕ) : ℂ) = (j : ℂ) + 1 := by rw [Nat.cast_add, Nat.cast_one]
      rw [h3]
      linear_combination h2
    have hvU : y - z ∈ U := Submodule.sub_mem U hyU (hMU hzM)
    have hvK : y - z ∉ W' ⊔ stringSpan f u := by
      intro hcon
      exact hyK (by
        have hyy : y = (y - z) + z := by abel
        rw [hyy]
        exact Submodule.add_mem _ hcon (Submodule.mem_sup_right hzM))
    have hv0 : y - z ≠ 0 := fun hcon => hvK (by rw [hcon]; exact Submodule.zero_mem _)
    have hvw : h (y - z) = ν • (y - z) := by
      rw [map_sub, hyν, hzw, ← hνeq]
      module
    obtain ⟨Q', _hQ1', hQ0'⟩ := sl2_string_terminates e f h r hvw hv0 S
      (fun k => hSU _ (sl2_iterate_mem f U hUf (y - z) hvU k))
    refine ⟨ν, y - z, hvU, hvw, hvK, ?_, ⟨Q', ?_⟩⟩
    · rw [map_sub, hze, ← hpq]
      have hab : (p + q) - q = p := by abel
      rw [hab]
      exact hpW
    · rw [Function.iterate_succ_apply', hQ0', map_zero]

/-- **Stable complement of a string module** (M27a outer assembly, unconditional):
inside a finitely spanned weight module `U`, every `e f h`-stable submodule `W₀`
disjoint from the string module `M = stringSpan f u` can be enlarged to a stable
complement `W₁` of `M` in `U`. -/
theorem sl2_string_complement (e f h : Module.End ℂ W) (r : Sl2Rels e f h)
    {k : ℕ} {U : Submodule ℂ W} (w' : Fin k → W) (μ' : Fin k → ℂ)
    (hw' : ∀ i, h (w' i) = μ' i • w' i)
    (hw'U : ∀ i, w' i ∈ U)
    (hUspan : U ≤ Submodule.span ℂ (Set.range w'))
    (hfdU : Module.Finite ℂ U)
    (hUe : ∀ y ∈ U, e y ∈ U) (hUf : ∀ y ∈ U, f y ∈ U)
    {u : W} (huU : u ∈ U) {a : ℕ} (hu : h u = (a : ℂ) • u) (hue : e u = 0)
    (hterm : ∀ t : ℕ, (f^[t]) u ≠ 0 ↔ t ≤ a)
    (W₀ : Submodule ℂ W) (hW₀U : W₀ ≤ U)
    (hW₀e : ∀ x ∈ W₀, e x ∈ W₀) (hW₀f : ∀ x ∈ W₀, f x ∈ W₀)
    (hW₀h : ∀ x ∈ W₀, h x ∈ W₀)
    (hdisj : Disjoint W₀ (stringSpan f u)) :
    ∃ W₁ : Submodule ℂ W, W₀ ≤ W₁ ∧ W₁ ≤ U ∧ W₁ ⊔ stringSpan f u = U ∧
      Disjoint W₁ (stringSpan f u) ∧ (∀ x ∈ W₁, e x ∈ W₁) ∧
      (∀ x ∈ W₁, f x ∈ W₁) ∧ (∀ x ∈ W₁, h x ∈ W₁) :=
  sl2_string_complement_by_induction e f h r U hfdU hUe hUf huU hu hue hterm W₀ hW₀U
    hW₀e hW₀f hW₀h hdisj (fun W' _hW' hW'U he' hf' hh' hd' hfull' =>
      sl2_string_outside_adjust e f h r w' μ' hw' hw'U hUspan hUe hUf hu hue hterm
        huU W' hW'U he' hf' hh' hd' hfull')
/-! ### Casimir route to stable complements (mechanical alternative)

The Casimir element `c := 2fe + 2ef + h²` of the operator-form `sl₂`-triple
is proven below to commute with `e`, `f` and `h`.  (The Casimir-based
splitting argument for complete reducibility — via the generalized eigenspace
decomposition of `c` — is *not* formalized here; the stable complements of this
module are produced by the string/S-lemma assembly above instead.) -/

/-- The Casimir operator of an operator-form `sl₂`-triple. -/
noncomputable def sl2Casimir (e f h : Module.End ℂ W) : Module.End ℂ W :=
  (2 : ℂ) • (f * e) + (2 : ℂ) • (e * f) + h * h


/-- The commutator of two endomorphisms. -/
noncomputable def sl2Comm (x y : Module.End ℂ W) : Module.End ℂ W := x * y - y * x

/-- The commutator distributes over multiplication in the first argument. -/
theorem sl2Comm_mul_right (x y z : Module.End ℂ W) :
    sl2Comm (x * y) z = x * sl2Comm y z + sl2Comm x z * y := by
  ext w
  simp only [sl2Comm, Module.End.mul_apply, mul_sub, LinearMap.sub_apply,
    LinearMap.add_apply]
  abel

/-- The commutator of an endomorphism with itself vanishes. -/
theorem sl2Comm_self (x : Module.End ℂ W) : sl2Comm x x = 0 := by
  rw [sl2Comm, sub_self]

/-- The commutator is additive in its first argument. -/
theorem sl2Comm_add (x y z : Module.End ℂ W) :
    sl2Comm (x + y) z = sl2Comm x z + sl2Comm y z := by
  rw [sl2Comm, sl2Comm, sl2Comm, add_mul, mul_add]
  abel

/-- The commutator is `ℂ`-linear in its first argument. -/
theorem sl2Comm_smul (a : ℂ) (x z : Module.End ℂ W) :
    sl2Comm (a • x) z = a • sl2Comm x z := by
  ext w
  simp only [sl2Comm, Module.End.mul_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, map_smul]
  module

/-- The `sl₂` relations as operator-level commutators. -/
theorem sl2Comm_ef (e f h : Module.End ℂ W) (r : Sl2Rels e f h) :
    sl2Comm e f = h := by
  have hefE : e * f = f * e + h := by
    ext w
    simpa only [Module.End.mul_apply, LinearMap.add_apply] using r.hef w
  rw [sl2Comm, hefE]
  abel

theorem sl2Comm_fe (e f h : Module.End ℂ W) (r : Sl2Rels e f h) :
    sl2Comm f e = -h := by
  have hefE : e * f = f * e + h := by
    ext w
    simpa only [Module.End.mul_apply, LinearMap.add_apply] using r.hef w
  rw [sl2Comm, hefE]
  abel

theorem sl2Comm_he (e f h : Module.End ℂ W) (r : Sl2Rels e f h) :
    sl2Comm h e = (2 : ℂ) • e := by
  have hheE : h * e = e * h + (2 : ℂ) • e := by
    ext w
    simpa only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply]
      using r.hhe w
  rw [sl2Comm, hheE]
  abel

theorem sl2Comm_eh (e f h : Module.End ℂ W) (r : Sl2Rels e f h) :
    sl2Comm e h = -((2 : ℂ) • e) := by
  have hheE : h * e = e * h + (2 : ℂ) • e := by
    ext w
    simpa only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply]
      using r.hhe w
  rw [sl2Comm, hheE]
  abel

theorem sl2Comm_hf (e f h : Module.End ℂ W) (r : Sl2Rels e f h) :
    sl2Comm h f = -((2 : ℂ) • f) := by
  have hhfE : h * f = f * h - (2 : ℂ) • f := by
    ext w
    simpa only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply]
      using r.hhf w
  rw [sl2Comm, hhfE]
  abel

theorem sl2Comm_fh (e f h : Module.End ℂ W) (r : Sl2Rels e f h) :
    sl2Comm f h = (2 : ℂ) • f := by
  have hhfE : h * f = f * h - (2 : ℂ) • f := by
    ext w
    simpa only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply]
      using r.hhf w
  rw [sl2Comm, hhfE]
  abel

/-- **The Casimir commutes with `e`**: `[c,e] = 2(-he) + 2(-eh) + (2he + 2eh) = 0`
where `[fe,e] = -he`, `[ef,e] = -eh` and `[h²,e] = 2he + 2eh`. -/
theorem sl2Casimir_comm_e (e f h : Module.End ℂ W) (r : Sl2Rels e f h) :
    sl2Comm (sl2Casimir e f h) e = 0 := by
  have hfe := sl2Comm_fe e f h r
  have hhe := sl2Comm_he e f h r
  have h1 : sl2Comm (f * e) e = -(h * e) := by
    rw [sl2Comm_mul_right f e e, sl2Comm_self, mul_zero, zero_add, hfe, neg_mul]
  have h2 : sl2Comm (e * f) e = -(e * h) := by
    rw [sl2Comm_mul_right e f e, sl2Comm_self, zero_mul, add_zero, hfe, mul_neg]
  have h3 : sl2Comm (h * h) e = (2 : ℂ) • (h * e) + (2 : ℂ) • (e * h) := by
    rw [sl2Comm_mul_right h h e, hhe]
    simp only [mul_smul_comm, smul_mul_assoc]
  rw [sl2Casimir, sl2Comm_add, sl2Comm_add, sl2Comm_smul, sl2Comm_smul, h1, h2, h3]
  module

/-- **The Casimir commutes with `f`**: `[c,f] = 2fh + 2hf + (-2hf - 2fh) = 0`. -/
theorem sl2Casimir_comm_f (e f h : Module.End ℂ W) (r : Sl2Rels e f h) :
    sl2Comm (sl2Casimir e f h) f = 0 := by
  have hef := sl2Comm_ef e f h r
  have hhf := sl2Comm_hf e f h r
  have h1 : sl2Comm (f * e) f = f * h := by
    rw [sl2Comm_mul_right f e f, sl2Comm_self, zero_mul, add_zero, hef]
  have h2 : sl2Comm (e * f) f = h * f := by
    rw [sl2Comm_mul_right e f f, sl2Comm_self, mul_zero, zero_add, hef]
  have h3 : sl2Comm (h * h) f = -((2 : ℂ) • (h * f)) - (2 : ℂ) • (f * h) := by
    rw [sl2Comm_mul_right h h f, hhf]
    simp only [mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc]
    abel
  rw [sl2Casimir, sl2Comm_add, sl2Comm_add, sl2Comm_smul, sl2Comm_smul, h1, h2, h3]
  module

/-- **The Casimir commutes with `h`**: `[fe,h] = -2fe + 2fe = 0`,
`[ef,h] = 2ef - 2ef = 0` and `[h²,h] = 0`. -/
theorem sl2Casimir_comm_h (e f h : Module.End ℂ W) (r : Sl2Rels e f h) :
    sl2Comm (sl2Casimir e f h) h = 0 := by
  have heh := sl2Comm_eh e f h r
  have hfh := sl2Comm_fh e f h r
  have h1 : sl2Comm (f * e) h = 0 := by
    rw [sl2Comm_mul_right f e h, heh, hfh]
    simp only [mul_neg, mul_smul_comm, smul_mul_assoc, neg_add_cancel]
  have h2 : sl2Comm (e * f) h = 0 := by
    rw [sl2Comm_mul_right e f h, heh, hfh]
    simp only [mul_smul_comm, neg_mul, smul_mul_assoc]
    abel
  have h3 : sl2Comm (h * h) h = 0 := by
    rw [sl2Comm_mul_right h h h, sl2Comm_self, mul_zero, zero_mul, add_zero]
  rw [sl2Casimir, sl2Comm_add, sl2Comm_add, sl2Comm_smul, sl2Comm_smul, h1, h2, h3]
  module

end Sl2CRcomp

end AffDich
