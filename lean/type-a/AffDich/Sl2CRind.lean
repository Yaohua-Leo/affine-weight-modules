import AffDich.Sl2CR

/-!
# Complete reducibility of finite-dimensional h-semisimple sl2-modules (M27a)

The Humphreys-style elementary complete reducibility induction for a
finite-dimensional module for an operator-form `sl₂`-triple (`Sl2Rels`),
stated for a submodule `U` spanned by finitely many `h`-eigenvectors (the
h-semisimplicity data form of M26).  This is the infrastructure gap for the
assembly of paper Lemma 5.2 (`lem:all-real-integral-root-strings`): the
cyclic module `U(𝔰_γ)v` of Lemma 5.1 is finite-dimensional and
h-semisimple, and complete reducibility decomposes it into string modules
on which the per-factor string computation of Lemma 5.2 runs.

Contents (deliverable layer):
* independent spanning eigenfamily extraction;
* iterate termination inside a finitely spanned module;
* weight-layer identification inside a string module (any nonzero `h`-eigenvector
  of the string module is a scalar multiple of a single layer) and the kernel
  of `e` on a string module;
* the raised master formula `e^[s] (f^[t] u)` and the mirrored master
  formula `f (e^[q+1] x)`;
* the S-lemma (no-cancellation): enlarging an `h`-disjoint stable submodule
  by the string of a weight vector whose `e`-image lands in the submodule
  itself keeps disjointness from the string module of a maximal vector;
* string-span stability (`e v ∈ W₀` makes `W₀ + stringSpan f v` stable) and
  the weight-splitting lemma for eigenvectors across disjoint stable pieces;
* dimension bookkeeping (a submodule spanned by `k` vectors is
  finite-dimensional).

Honest boundary: this module delivers the technical core of the
complete-reducibility induction ONLY.  The outer assembly — the weight-maximal
selection of an outside generator, the dimension-induction producing a stable
complement of a string submodule, and the resulting statements "every
`e f h`-stable submodule of `U` has a stable complement" and "`U` is an
internal direct sum of string modules" — is NOT proved here and is work in
progress.  The ambient module `W` is arbitrary; finite-dimensionality is only
used through the finite eigenfamily spanning `U`.  The instantiation to the
ambient model (real-root operators on a weight module) and the per-factor
assembly of Lemma 5.2 (1)(2) are the next milestone (M27b).
-/

namespace AffDich

section Sl2CRind

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

/-! ### Independent spanning eigenfamilies -/

/-- A spanning family of `h`-eigenvectors can be replaced by a linearly
independent spanning family of `h`-eigenvectors. -/
theorem exists_independent_eigenfamily {k : ℕ} (h : Module.End ℂ W)
    (w : Fin k → W) (μ : Fin k → ℂ)
    (hw : ∀ i, h (w i) = μ i • w i) :
    ∃ (k' : ℕ) (w' : Fin k' → W) (μ' : Fin k' → ℂ),
      LinearIndependent ℂ w' ∧ (∀ i, h (w' i) = μ' i • w' i) ∧
        Submodule.span ℂ (Set.range w') = Submodule.span ℂ (Set.range w) := by
  classical
  obtain ⟨t, htsub, htspan, hti⟩ := exists_linearIndependent ℂ (Set.range w)
  have htf : t.Finite := Set.Finite.subset (Set.finite_range w) htsub
  have : Fintype t := htf.fintype
  -- each element of `t` is one of the `w i`, so it is an `h`-eigenvector
  have hmem : ∀ y ∈ t, ∃ i : Fin k, w i = y := by
    intro y hy
    exact htsub hy
  choose ν hν using hmem
  set e' : t ≃ Fin (Fintype.card t) := Fintype.equivFin t with he'
  refine ⟨Fintype.card t, fun j => ((e'.symm j : t) : W),
    fun j => μ (ν ((e'.symm j : t) : W) (e'.symm j).2), ?_, ?_, ?_⟩
  · exact hti.comp e'.symm e'.symm.injective
  · intro j
    dsimp only
    have h1 : w (ν ((e'.symm j : t) : W) (e'.symm j).2) = ((e'.symm j : t) : W) :=
      hν _ (e'.symm j).2
    calc h ((e'.symm j : t) : W) = h (w (ν ((e'.symm j : t) : W) (e'.symm j).2)) := by
          rw [h1]
      _ = μ (ν ((e'.symm j : t) : W) (e'.symm j).2) •
            w (ν ((e'.symm j : t) : W) (e'.symm j).2) := hw _
      _ = μ (ν ((e'.symm j : t) : W) (e'.symm j).2) • ((e'.symm j : t) : W) := by
          rw [h1]
  · have hr : Set.range (fun j => ((e'.symm j : t) : W)) = (t : Set W) := by
      ext z
      constructor
      · intro hz
        obtain ⟨j, rfl⟩ := hz
        exact (e'.symm j).2
      · intro hz
        exact ⟨e' ⟨z, hz⟩, by simp⟩
    rw [hr]
    exact htspan

/-! ### Iterate termination -/

/-- Iterates whose weights shift injectively eventually vanish inside the
span of a finite independent eigenfamily. -/
theorem sl2_iterate_eventually_zero {k : ℕ} (h : Module.End ℂ W)
    (β : ℕ → ℂ) {g : Module.End ℂ W} {x : W}
    (hβ : ∀ n : ℕ, h ((g^[n]) x) = (β n) • (g^[n]) x)
    (hinj : Function.Injective β)
    (w' : Fin k → W) (μ' : Fin k → ℂ)
    (hwi : LinearIndependent ℂ w') (hw' : ∀ i, h (w' i) = μ' i • w' i)
    (hxspan : ∀ n : ℕ, (g^[n]) x ∈ Submodule.span ℂ (Set.range w')) :
    ∃ Q : ℕ, ∀ n : ℕ, Q ≤ n → (g^[n]) x = 0 := by
  classical
  set S : Finset ℂ := Finset.image μ' Finset.univ with hSdef
  have hTfin : {n : ℕ | β n ∈ (S : Set ℂ)}.Finite := by
    have hsub : β '' {n : ℕ | β n ∈ (S : Set ℂ)} ⊆ (S : Set ℂ) := by
      rintro y ⟨n, hn, rfl⟩
      exact hn
    have hiff : (β '' {n : ℕ | β n ∈ (S : Set ℂ)}).Finite ↔
        {n : ℕ | β n ∈ (S : Set ℂ)}.Finite :=
      Set.finite_image_iff (hinj.injOn)
    exact hiff.mp (Set.Finite.subset (Finset.finite_toSet S) hsub)
  obtain ⟨Q, hQ⟩ := hTfin.bddAbove
  refine ⟨Q + 1, fun n hn => ?_⟩
  by_contra hne
  have hmem : n ∈ {n : ℕ | β n ∈ (S : Set ℂ)} := by
    have hfilter := sl2_weight_filter hwi hw' (hβ n) hne (hxspan n)
    obtain ⟨i, hi⟩ := hfilter
    have hmemS : μ' i ∈ (S : Set ℂ) :=
      Finset.mem_coe.mpr (Finset.mem_image_of_mem μ' (Finset.mem_univ i))
    have hmem2 : β n ∈ (S : Set ℂ) := by rw [hi]; exact hmemS
    exact hmem2
  have hnQ : n ≤ Q := hQ hmem
  omega

/-- Iterate stability: if `U` is stable under `g` and contains `x`, all
`g`-iterates of `x` lie in `U`. -/
theorem sl2_iterate_mem (g : Module.End ℂ W) (U : Submodule ℂ W)
    (hU : ∀ y ∈ U, g y ∈ U) (x : W) (hx : x ∈ U) (n : ℕ) : (g^[n]) x ∈ U := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hU _ ih

/-- Raising iterates of a weight vector eventually vanish inside a finitely
spanned module. -/
theorem sl2_e_iterate_eventually_zero (e f h : Module.End ℂ W) (r : Sl2Rels e f h)
    {k : ℕ} {U : Submodule ℂ W} {x : W} {ν : ℂ} (hx : h x = ν • x)
    (hxU : x ∈ U) (hUe : ∀ y ∈ U, e y ∈ U)
    (w' : Fin k → W) (μ' : Fin k → ℂ)
    (hwi : LinearIndependent ℂ w') (hw' : ∀ i, h (w' i) = μ' i • w' i)
    (hUspan : U ≤ Submodule.span ℂ (Set.range w')) :
    ∃ Q : ℕ, ∀ n : ℕ, Q ≤ n → (e^[n]) x = 0 := by
  refine sl2_iterate_eventually_zero h (fun n => ν + (2 * n : ℂ))
    (fun n => sl2_e_pow_weight e f h r hx n) ?_ w' μ' hwi hw'
    (fun n => hUspan (sl2_iterate_mem e U hUe x hxU n))
  intro a b hab
  have hab' : ν + (2 * (a : ℂ)) = ν + (2 * (b : ℂ)) := hab
  have h2 : (2 : ℂ) * (a : ℂ) = (2 : ℂ) * (b : ℂ) := by
    linear_combination hab'
  exact Nat.cast_injective (mul_left_cancel₀ (by norm_num) h2)

/-- Lowering iterates of a weight vector eventually vanish inside a finitely
spanned module. -/
theorem sl2_f_iterate_eventually_zero (e f h : Module.End ℂ W) (r : Sl2Rels e f h)
    {k : ℕ} {U : Submodule ℂ W} {x : W} {ν : ℂ} (hx : h x = ν • x)
    (hxU : x ∈ U) (hUf : ∀ y ∈ U, f y ∈ U)
    (w' : Fin k → W) (μ' : Fin k → ℂ)
    (hwi : LinearIndependent ℂ w') (hw' : ∀ i, h (w' i) = μ' i • w' i)
    (hUspan : U ≤ Submodule.span ℂ (Set.range w')) :
    ∃ Q : ℕ, ∀ n : ℕ, Q ≤ n → (f^[n]) x = 0 := by
  refine sl2_iterate_eventually_zero h (fun n => ν - (2 * n : ℂ))
    (fun n => sl2_f_pow_weight e f h r hx n) ?_ w' μ' hwi hw'
    (fun n => hUspan (sl2_iterate_mem f U hUf x hxU n))
  intro a b hab
  have hab' : ν - (2 * (a : ℂ)) = ν - (2 * (b : ℂ)) := hab
  have h2 : (2 : ℂ) * (a : ℂ) = (2 : ℂ) * (b : ℂ) := by
    linear_combination -hab'
  exact Nat.cast_injective (mul_left_cancel₀ (by norm_num) h2)

/-! ### String modules: finite presentation, layers, kernel of `e` -/

/-- Finite-string presentation: with termination above `a`, the string span
is spanned by the finite string `f^[t] u`, `t ≤ a`. -/
theorem stringSpan_eq_span_finstring (f : Module.End ℂ W)
    {u : W} {a : ℕ} (hterm0 : ∀ t : ℕ, a < t → (f^[t]) u = 0) :
    stringSpan f u = Submodule.span ℂ (Set.range fun t : Fin (a + 1) => (f^[(t : ℕ)]) u) := by
  refine le_antisymm ?_ ?_
  · rw [stringSpan]
    refine Submodule.span_le.mpr ?_
    rintro y ⟨m, rfl⟩
    show (f^[m]) u ∈ Submodule.span ℂ (Set.range fun t : Fin (a + 1) => (f^[(t : ℕ)]) u)
    rcases Nat.lt_or_ge m (a + 1) with hm | hm
    · exact Submodule.subset_span (Set.mem_range.mpr ⟨⟨m, hm⟩, rfl⟩)
    · rw [hterm0 m hm]
      exact Submodule.zero_mem _
  · rw [stringSpan]
    refine Submodule.span_le.mpr ?_
    rintro y ⟨t, rfl⟩
    show (f^[(t : ℕ)]) u ∈ stringSpan f u
    exact Submodule.subset_span (Set.mem_range.mpr ⟨(t : ℕ), rfl⟩)

/-- The finite string of a maximal vector of integral weight `a` is linearly
independent (its weights `a - 2t` are pairwise distinct). -/
theorem sl2_finstring_linearIndependent (e f h : Module.End ℂ W) (r : Sl2Rels e f h)
    {u : W} {a : ℕ} (hu : h u = (a : ℂ) • u)
    (hterm : ∀ t : ℕ, (f^[t]) u ≠ 0 ↔ t ≤ a) :
    LinearIndependent ℂ (fun t : Fin (a + 1) => (f^[(t : ℕ)]) u) := by
  refine Module.End.eigenvectors_linearIndependent' h
    (fun t : Fin (a + 1) => (a : ℂ) - (2 * (t : ℕ) : ℂ)) ?_ _ ?_
  · intro p q hpq
    have h1 : (a : ℂ) - (2 * (p : ℕ) : ℂ) = (a : ℂ) - (2 * (q : ℕ) : ℂ) := hpq
    have h2 : (2 : ℂ) * ((p : ℕ) : ℂ) = (2 : ℂ) * ((q : ℕ) : ℂ) := by
      linear_combination -h1
    exact Fin.ext (Nat.cast_injective (mul_left_cancel₀ (by norm_num) h2))
  · intro t
    refine Module.End.hasEigenvector_iff.mpr ⟨?_, ?_⟩
    · simpa [Module.End.mem_eigenspace_iff] using
        sl2_f_pow_weight e f h r hu (t : ℕ)
    · exact (hterm _).mpr (Nat.le_of_lt_succ t.isLt)

/-- **Weight-layer identification in a string module**: a nonzero eigenvector
of the string module of a maximal vector `u` (integral weight `a`, termination
data) is a nonzero scalar multiple of a single string element, and its weight
is `a - 2j`. -/
theorem sl2_string_layer_eigen (e f h : Module.End ℂ W) (r : Sl2Rels e f h)
    {u : W} {a : ℕ} (hu : h u = (a : ℂ) • u)
    (hterm : ∀ t : ℕ, (f^[t]) u ≠ 0 ↔ t ≤ a)
    {x : W} {lam : ℂ} (hx : h x = lam • x) (hxne : x ≠ 0)
    (hxM : x ∈ stringSpan f u) :
    ∃ j : ℕ, j ≤ a ∧ lam = ((a : ℂ) - (2 * (j : ℂ))) ∧
      ∃ c : ℂ, c ≠ 0 ∧ x = c • (f^[j]) u := by
  classical
  have hfin : stringSpan f u
      = Submodule.span ℂ (Set.range fun t : Fin (a + 1) => (f^[(t : ℕ)]) u) :=
    stringSpan_eq_span_finstring f
      (fun t ht => not_not.mp ((hterm t).not.mpr (by omega)))
  rw [hfin] at hxM
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (R := ℂ)).mp hxM
  have hindep := sl2_finstring_linearIndependent e f h r hu hterm
  have hL : h x = ∑ t : Fin (a + 1),
      (((a : ℂ) - (2 * (t : ℕ) : ℂ)) * c t) • ((f^[(t : ℕ)]) u) := by
    conv_lhs => rw [← hc]
    rw [map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_smul, sl2_f_pow_weight e f h r hu (t : ℕ)]
    module
  have hR : lam • x = ∑ t : Fin (a + 1),
      (lam * c t) • ((f^[(t : ℕ)]) u) := by
    conv_lhs => rw [← hc]
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun t _ => smul_smul _ _ _
  have hsub : h x - lam • x
      = ∑ t : Fin (a + 1),
        ((((a : ℂ) - (2 * (t : ℕ) : ℂ)) - lam) * c t) • ((f^[(t : ℕ)]) u) := by
    rw [hL, hR, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    module
  rw [hx, sub_self] at hsub
  have hall0 : ∀ t : Fin (a + 1),
      ((((a : ℂ) - (2 * (t : ℕ) : ℂ)) - lam) * c t) = 0 :=
    (Fintype.linearIndependent_iff).mp hindep _ hsub.symm
  have hex : ∃ t : Fin (a + 1), c t ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine hxne ?_
    rw [← hc]
    have hz : ∑ t : Fin (a + 1), c t • ((f^[(t : ℕ)]) u)
        = ∑ _t : Fin (a + 1), (0 : W) := by
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [hcon t, zero_smul]
    rw [hz]
    simp
  obtain ⟨t₀, hc₀⟩ := hex
  have hwt0 : ((a : ℂ) - (2 * (t₀ : ℕ) : ℂ)) - lam = 0 := by
    rcases mul_eq_zero.mp (hall0 t₀) with h | h
    · exact h
    · exact absurd h hc₀
  have hlam' : ((a : ℂ) - (2 * (t₀ : ℕ) : ℂ)) = lam := sub_eq_zero.mp hwt0
  have hcoef0 : ∀ t : Fin (a + 1), t ≠ t₀ → c t = 0 := by
    intro t ht
    rcases mul_eq_zero.mp (hall0 t) with h | h
    · exfalso
      apply ht
      have hz : ((a : ℂ) - (2 * (t : ℕ) : ℂ)) - ((a : ℂ) - (2 * (t₀ : ℕ) : ℂ)) = 0 := by
        rw [hlam']; exact h
      have hsimp : ((a : ℂ) - (2 * (t : ℕ) : ℂ)) - ((a : ℂ) - (2 * (t₀ : ℕ) : ℂ))
          = (2 : ℂ) * (((t₀ : ℕ) : ℂ) - ((t : ℕ) : ℂ)) := by
        ring
      rw [hsimp, mul_eq_zero] at hz
      rcases hz with h4 | h4
      · exact absurd h4 (by norm_num)
      · exact Fin.ext (Nat.cast_injective (sub_eq_zero.mp h4).symm)
    · exact h
  refine ⟨t₀, Nat.le_of_lt_succ t₀.isLt, hlam'.symm, c t₀, hc₀, ?_⟩
  rw [← hc]
  refine Finset.sum_eq_single t₀ ?_ ?_
  · intro b _ hb
    rw [hcoef0 b hb, zero_smul]
  · intro hcon
    exact absurd (Finset.mem_univ t₀) hcon

/-- **Kernel of `e` on a string module**: the only `e`-annihilated elements of
the string module of a maximal vector are the scalar multiples of `u` itself. -/
theorem sl2_string_ker_e (e f h : Module.End ℂ W) (r : Sl2Rels e f h)
    {u : W} {a : ℕ} (hu : h u = (a : ℂ) • u) (hue : e u = 0)
    (hterm : ∀ t : ℕ, (f^[t]) u ≠ 0 ↔ t ≤ a)
    {x : W} (hxM : x ∈ stringSpan f u) (hxe : e x = 0) :
    ∃ c : ℂ, x = c • u := by
  classical
  have hfin : stringSpan f u
      = Submodule.span ℂ (Set.range fun t : Fin (a + 1) => (f^[(t : ℕ)]) u) :=
    stringSpan_eq_span_finstring f
      (fun t ht => not_not.mp ((hterm t).not.mpr (by omega)))
  rw [hfin] at hxM
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (R := ℂ)).mp hxM
  have hindep := sl2_finstring_linearIndependent e f h r hu hterm
  rw [← hc] at hxe
  rw [map_sum] at hxe
  simp only [map_smul] at hxe
  rw [Fin.sum_univ_succ (n := a)] at hxe
  simp only [Fin.val_zero, Function.iterate_zero_apply] at hxe
  rw [hue, smul_zero, zero_add] at hxe
  rw [Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => by
    rw [Fin.val_succ, sl2_master_max e f h r hu hue i, smul_smul])] at hxe
  have hind : LinearIndependent ℂ (fun i : Fin a => (f^[(i : ℕ)]) u) :=
    hindep.comp Fin.castSucc (Fin.castSucc_injective a)
  have hall0 : ∀ i : Fin a,
      ((c (Fin.succ i)) * ((((i : ℕ) + 1 : ℕ) : ℂ) * ((a : ℂ) - (i : ℕ) : ℂ))) = 0 :=
    (Fintype.linearIndependent_iff).mp hind _ hxe
  have hcs : ∀ i : Fin a, c (Fin.succ i) = 0 := by
    intro i
    rcases mul_eq_zero.mp (hall0 i) with h | h
    · exact h
    · exfalso
      rcases mul_eq_zero.mp h with h1 | h1
      · have hnz : ((i : ℕ) + 1 : ℕ) ≠ 0 := by omega
        exact absurd h1 (Nat.cast_ne_zero.mpr hnz)
      · have hnz : (a - (i : ℕ) : ℕ) ≠ 0 := by omega
        have hz : ((a : ℂ) - ((i : ℕ) : ℂ)) = ((a - (i : ℕ) : ℕ) : ℂ) := by
          rw [Nat.cast_sub (by omega)]
        have hne2 : ((a : ℂ) - ((i : ℕ) : ℂ)) ≠ 0 := by
          rw [hz]
          exact Nat.cast_ne_zero.mpr hnz
        exact absurd h1 hne2
  refine ⟨c 0, ?_⟩
  rw [← hc, Fin.sum_univ_succ (n := a)]
  rw [Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => by
    rw [hcs i, zero_smul]), Finset.sum_const_zero, add_zero]
  simp

/-! ### Raised and mirrored master formulas -/

/-- **Raised master formula**: for a maximal vector `u` of weight `lam`,
`e^[s] (f^[t] u) = (∏ i ∈ range s, ((t-i)*(lam-(t-i-1)) : ℂ)) • f^[t-s] u`
whenever `s ≤ t`. -/
theorem sl2_e_pow_f_pow_max (e f h : Module.End ℂ W) (r : Sl2Rels e f h)
    {u : W} {lam : ℂ} (hu : h u = lam • u) (hue : e u = 0) :
    ∀ (s t : ℕ), s ≤ t →
      (e^[s]) ((f^[t]) u)
        = (∏ i ∈ Finset.range s,
            (((t - i : ℕ) : ℂ) * (lam - ((t - (i + 1) : ℕ) : ℂ)))) •
          ((f^[t - s]) u) := by
  intro s
  induction s with
  | zero => intro t _; simp
  | succ s ih =>
      intro t hst
      have hts1 : 1 ≤ t - s := by omega
      rw [Function.iterate_succ_apply', ih t (by omega), map_smul]
      have htq : (t - s - 1) + 1 = t - s := by omega
      conv_lhs => rw [show (t - s : ℕ) = (t - s - 1) + 1 from htq.symm]
      rw [sl2_master_max e f h r hu hue (t - s - 1), Finset.prod_range_succ, smul_smul,
        show (((t - s - 1 + 1 : ℕ) : ℂ)) = ((t - s : ℕ) : ℂ) from by rw [htq]]
      have htss : t - (s + 1) = t - s - 1 := by omega
      rw [htss]

/-- Nonvanishing of the raised master coefficient inside the nonzero range of
a string with integral weight. -/
theorem sl2_e_pow_f_pow_max_coeff_ne {a : ℕ} {s t : ℕ} (hst : s ≤ t) (hta : t ≤ a) :
    (∏ i ∈ Finset.range s,
        (((t - i : ℕ) : ℂ) * (((a : ℂ) - ((t - (i + 1) : ℕ) : ℂ))))) ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
  rw [Finset.mem_range] at hi
  have hi1 : (t - i : ℕ) ≠ 0 := by omega
  have hi2 : (a - (t - (i + 1)) : ℕ) ≠ 0 := by omega
  have hle : t - (i + 1) ≤ a := by omega
  have hi2' : ((a : ℂ) - ((t - (i + 1) : ℕ) : ℂ)) ≠ 0 := by
    rw [← Nat.cast_sub hle]
    exact Nat.cast_ne_zero.mpr hi2
  exact mul_ne_zero (Nat.cast_ne_zero.mpr hi1) hi2'

/-- Vanishing of the raised master formula past the top of the string. -/
theorem sl2_e_pow_f_pow_max_zero (e f h : Module.End ℂ W) (r : Sl2Rels e f h)
    {u : W} {lam : ℂ} (hu : h u = lam • u) (hue : e u = 0)
    {s t : ℕ} (hst : t < s) :
    (e^[s]) ((f^[t]) u) = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, s = k + t := ⟨s - t, by omega⟩
  rw [Function.iterate_add_apply,
    sl2_e_pow_f_pow_max e f h r hu hue t t (Nat.le_refl t)]
  rw [sl2_iterate_smul e ((∏ i ∈ Finset.range t,
    (((t - i : ℕ) : ℂ) * (lam - ((t - (i + 1) : ℕ) : ℂ)))))]
  rw [Nat.sub_self, Function.iterate_zero_apply,
    sl2_e_pow_max_zero e hue k (by omega), smul_zero]

/-- **Mirrored master formula**: for an `h`-weight vector `x` of weight `m`,
`f (e^[q+1] x) = e^[q+1] (f x) - (q+1)(m+q) • e^[q] x`. -/
theorem sl2_master_fe_pow (e f h : Module.End ℂ W) (r : Sl2Rels e f h)
    {x : W} {m : ℂ} (hx : h x = m • x) (q : ℕ) :
    f ((e^[q + 1]) x) =
        ((e^[q + 1]) (f x)) -
          ((((q + 1 : ℕ) : ℂ)) * (m + ((q : ℕ) : ℂ))) • ((e^[q]) x) := by
  have r₂ : Sl2Rels f e (-h) := by
    refine ⟨?_, ?_, ?_⟩
    · intro w
      rw [LinearMap.neg_apply, LinearMap.neg_apply, map_neg, r.hhf w]
      module
    · intro w
      rw [LinearMap.neg_apply, LinearMap.neg_apply, map_neg, r.hhe w]
      module
    · intro w
      rw [LinearMap.neg_apply, r.hef w]
      module
  have hx₂ : (-h) x = (-m) • x := by
    rw [LinearMap.neg_apply, hx, neg_smul]
  have h := sl2_master f e (-h) r₂ hx₂ q
  rw [h]
  push_cast
  module

/-! ### The S-lemma: no cancellation between a string and a disjoint stable summand -/

/-- Downward peeling: if `f^[T] v` lands in the stable submodule `W₀` that
already contains `e v`, and the master coefficients `t(ν-t+1)` are nonzero on
`1 ≤ t ≤ T`, then `v` itself lies in `W₀`. -/
theorem sl2_f_descent (e f h : Module.End ℂ W) (r : Sl2Rels e f h)
    {W₀ : Submodule ℂ W} (hW₀e : ∀ x ∈ W₀, e x ∈ W₀) (hW₀f : ∀ x ∈ W₀, f x ∈ W₀)
    {ν : ℂ} {v : W} (hv : h v = ν • v) (hve : e v ∈ W₀) :
    ∀ T : ℕ, (f^[T]) v ∈ W₀ →
      (∀ t : ℕ, 1 ≤ t → t ≤ T → (((t : ℂ)) * (ν - (((t - 1 : ℕ) : ℂ)))) ≠ 0) →
      v ∈ W₀ := by
  intro T
  induction T with
  | zero =>
      intro hT _
      simpa using hT
  | succ T ih =>
      intro hT hcoef
      have hEl : e ((f^[T + 1]) v)
          = (f^[T + 1]) (e v) + ((((T + 1 : ℕ) : ℂ)) * (ν - ((T : ℕ) : ℂ))) • ((f^[T]) v) :=
        sl2_master e f h r hv T
      have hET : e ((f^[T + 1]) v) ∈ W₀ := hW₀e _ hT
      have hW1 : (f^[T + 1]) (e v) ∈ W₀ := sl2_iterate_mem f W₀ hW₀f (e v) hve (T + 1)
      have hcoeff : ((((T + 1 : ℕ) : ℂ)) * (ν - ((T : ℕ) : ℂ))) ≠ 0 :=
        hcoef (T + 1) (by omega) (by omega)
      have hvec : ((((T + 1 : ℕ) : ℂ)) * (ν - ((T : ℕ) : ℂ))) • ((f^[T]) v) ∈ W₀ := by
        have hsub : e ((f^[T + 1]) v) - (f^[T + 1]) (e v) ∈ W₀ :=
          Submodule.sub_mem W₀ hET hW1
        rw [hEl, add_sub_cancel_left] at hsub
        exact hsub
      have hT' : (f^[T]) v ∈ W₀ := by
        have h3 := Submodule.smul_mem W₀
          ((((((T + 1 : ℕ) : ℂ)) * (ν - ((T : ℕ) : ℂ))))⁻¹) hvec
        rwa [inv_smul_smul₀ hcoeff] at h3
      exact ih hT' (fun t h1 h2 => hcoef t h1 (by omega))

set_option maxHeartbeats 1000000 in
/-- **S-lemma (no cancellation)**: let `W₀` be an `e f h`-stable submodule
disjoint from the string module of a maximal vector `u`, and let `v` be a
weight vector with `e v ∈ W₀` whose `f`-string terminates. Then the enlarged
submodule `W₀ + stringSpan f v` is still disjoint from the string module. -/
theorem sl2_stringSum_inter (e f h : Module.End ℂ W) (r : Sl2Rels e f h)
    {W₀ : Submodule ℂ W}
    (hW₀e : ∀ x ∈ W₀, e x ∈ W₀) (hW₀f : ∀ x ∈ W₀, f x ∈ W₀) (hW₀h : ∀ x ∈ W₀, h x ∈ W₀)
    {u : W} {a : ℕ} (hu : h u = (a : ℂ) • u) (hue : e u = 0)
    (hterm : ∀ t : ℕ, (f^[t]) u ≠ 0 ↔ t ≤ a)
    (hdisj : Disjoint W₀ (stringSpan f u))
    {ν : ℂ} {v : W} (hv : h v = ν • v) (hve : e v ∈ W₀)
    (hvn : v ∉ W₀ ⊔ stringSpan f u)
    {T : ℕ} (hT : (f^[T + 1]) v = 0) :
    Disjoint (W₀ ⊔ stringSpan f v) (stringSpan f u) := by
  classical
  -- the core induction: elements of the string module that are `Y` plus a
  -- short `v`-string all vanish
  have key : ∀ n : ℕ, ∀ z ∈ stringSpan f u, ∀ Y ∈ W₀, ∀ b : ℕ → ℂ,
      z = Y + ∑ t ∈ Finset.range n, b t • (f^[t]) v → z = 0 := by
    intro n
    induction n with
    | zero =>
        intro z hzM Y hY b hb
        rw [Finset.range_zero, Finset.sum_empty, add_zero] at hb
        subst hb
        exact (Submodule.mem_bot ℂ).mp (hdisj.le_bot ⟨hY, hzM⟩)
    | succ n ih =>
        intro z hzM Y hY b hb
        have hzM' : e z ∈ stringSpan f u := sl2_stringSpan_stable_e e f h r hu hue z hzM
        set c : ℕ → ℂ := fun t => b (t + 1) * (((t + 1 : ℕ) : ℂ) * (ν - (t : ℕ) : ℂ)) with hcdef
        have hE1 : e z = e Y + ∑ t ∈ Finset.range (n + 1), b t • e ((f^[t]) v) := by
          rw [hb, map_add, map_sum, Finset.sum_congr rfl fun t _ => map_smul e (b t) ((f^[t]) v)]
        have htermc : ∀ t : ℕ, t ∈ Finset.range n →
            b (t + 1) • e ((f^[t + 1]) v)
              = b (t + 1) • (f^[t + 1]) (e v) + c t • (f^[t]) v := by
          intro t _
          rw [sl2_master e f h r hv t, smul_add, smul_smul, hcdef]
        have hE2 : e z
            = ((e Y + ∑ t ∈ Finset.range n, b (t + 1) • (f^[t + 1]) (e v)) + b 0 • e v)
              + ∑ t ∈ Finset.range n, c t • (f^[t]) v := by
          rw [hE1, Finset.sum_range_succ', Function.iterate_zero_apply,
            Finset.sum_congr rfl (fun t ht => htermc t ht), Finset.sum_add_distrib]
          abel
        have hY' : ((e Y + ∑ t ∈ Finset.range n, b (t + 1) • (f^[t + 1]) (e v))
              + b 0 • e v) ∈ W₀ := by
          refine Submodule.add_mem W₀
            (Submodule.add_mem W₀ (hW₀e _ hY)
              (Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _
                (sl2_iterate_mem f W₀ hW₀f (e v) hve (t + 1))))
            (Submodule.smul_mem _ _ hve)
        have hez : e z = 0 := ih _ hzM' _ hY' _ hE2
        obtain ⟨γ, hγ⟩ := sl2_string_ker_e e f h r hu hue hterm hzM hez
        -- layer equation in the string module of `u`
        have hbγ : γ • u = Y + ∑ t ∈ Finset.range (n + 1), b t • (f^[t]) v := by
          rw [← hγ, ← hb]
        set y : Fin (n + 2) → W := Fin.cases u (fun i => (f^[(i : ℕ)]) v) with hydef
        set mu : Fin (n + 2) → ℂ := Fin.cases ((a : ℂ)) (fun i => ν - (2 * (i : ℕ) : ℂ)) with hudef
        have hyw : ∀ i : Fin (n + 2), h (y i) = mu i • y i := by
          intro i
          refine Fin.cases ?_ (fun s => ?_) i
          · simpa [hydef, hudef] using hu
          · simpa [hydef, hudef] using sl2_f_pow_weight e f h r hv (s : ℕ)
        set cc : Fin (n + 2) → ℂ := Fin.cases γ (fun i => -(b (i : ℕ))) with hccdef
        have hsumY : ∑ i : Fin (n + 2), cc i • y i = Y := by
          have hsucc : ∀ i : Fin (n + 1), cc (Fin.succ i) • y (Fin.succ i)
              = -(b (i : ℕ)) • (f^[(i : ℕ)]) v := by
            intro i; simp [hydef, hccdef]
          have h0 : cc 0 • y 0 = γ • u := by simp [hydef, hccdef]
          rw [Fin.sum_univ_succ (n := n + 1), h0,
            Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => hsucc i),
            Fin.sum_univ_eq_sum_range (fun t : ℕ => -(b t) • (f^[t]) v) (n + 1),
            Finset.sum_congr rfl (fun t (_ : t ∈ Finset.range (n + 1)) =>
              neg_smul (b t) ((f^[t]) v)),
            Finset.sum_neg_distrib, hbγ, add_neg_cancel_right]
        have hsumY' : ∑ i : Fin (n + 2), cc i • y i ∈ W₀ := by rw [hsumY]; exact hY
        have hlay := sl2_hstable_interpolation_filter h W₀ hW₀h y mu hyw hsumY' ((a : ℂ))
        have hua : ∀ p q : Fin (n + 1), ν - (2 * (p : ℕ) : ℂ) = (a : ℂ) →
            ν - (2 * (q : ℕ) : ℂ) = (a : ℂ) → p = q := by
          intro p q hp hq
          have h2 : (2 : ℂ) * ((p : ℕ) : ℂ) = (2 : ℂ) * ((q : ℕ) : ℂ) := by
            linear_combination -(hp.trans hq.symm)
          exact Fin.ext (Nat.cast_injective (mul_left_cancel₀ (by norm_num) h2))
        by_cases hta : ∃ p : Fin (n + 1), ν - (2 * (p : ℕ) : ℂ) = (a : ℂ)
        · obtain ⟨ta, hta⟩ := hta
          have hfilterA : Finset.univ.filter (fun j : Fin (n + 2) => mu j = (a : ℂ))
              = insert 0 {Fin.succ ta} := by
            refine Finset.ext fun i => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton]
            refine Fin.cases ?_ (fun s => ?_) i
            · exact ⟨fun _ => Or.inl rfl, fun _ => rfl⟩
            · constructor
              · intro hm
                have hs : s = ta := hua s ta (by simpa [hudef] using hm) hta
                rw [hs]
                exact Or.inr rfl
              · intro hi
                rcases hi with h | h
                · exact absurd h (by simp)
                · rw [h]
                  simpa [hudef] using hta
          rw [hfilterA, Finset.sum_insert (by rw [Finset.mem_singleton]; exact (Fin.succ_ne_zero ta).symm),
            Finset.sum_singleton] at hlay
          simp only [hydef, hccdef, Fin.cases_zero, Fin.cases_succ] at hlay
          rcases eq_or_ne γ 0 with hγ0 | hγ0
          · rw [hγ, hγ0, zero_smul]
          · rcases eq_or_ne (b (ta : ℕ)) 0 with hbta | hbta
            · have hlay' : γ • u ∈ W₀ := by
                rw [hbta, neg_zero, zero_smul, add_zero] at hlay
                exact hlay
              have hzero2 : γ • u = 0 :=
                (Submodule.mem_bot ℂ).mp (hdisj.le_bot ⟨hlay', by rw [← hγ]; exact hzM⟩)
              rcases smul_eq_zero.mp hzero2 with hγ0' | hu0
              · rw [hγ, hγ0', zero_smul]
              · exact absurd hu0 ((hterm 0).mpr (Nat.zero_le a))
            · exfalso
              rcases Nat.eq_zero_or_pos (ta : ℕ) with hta0 | hta0
              · -- `ta = 0`: `v` itself lands in `W₀ + M`, contradicting the choice of `v`
                rw [show ((ta : ℕ)) = 0 from hta0, Function.iterate_zero_apply, neg_smul] at hlay
                have hsub : γ • u + -(b 0 • v) ∈ W₀ ⊔ stringSpan f u := by
                  refine Submodule.mem_sup.mpr ⟨γ • u + -(b 0 • v), hlay, 0, ?_, by simp⟩
                  exact Submodule.zero_mem _
                have huM : u ∈ stringSpan f u := by
                  rw [stringSpan]
                  exact Submodule.subset_span (Set.mem_range.mpr ⟨0, rfl⟩)
                have hmemM : γ • u ∈ W₀ ⊔ stringSpan f u := by
                  refine Submodule.mem_sup.mpr ⟨0, Submodule.zero_mem _, γ • u, ?_, by simp⟩
                  rw [stringSpan]
                  exact Submodule.smul_mem _ γ huM
                have hbta0 : (b 0) ≠ 0 := by
                  rw [hta0] at hbta
                  exact hbta
                have hvin : (b 0) • v ∈ W₀ ⊔ stringSpan f u := by
                  have hZ : γ • u - (γ • u + -(b 0 • v)) ∈ W₀ ⊔ stringSpan f u :=
                    Submodule.sub_mem _ hmemM hsub
                  have hZeq : γ • u - (γ • u + -(b 0 • v)) = (b 0) • v := by
                    abel
                  rw [hZeq] at hZ
                  exact hZ
                have hv' : v ∈ W₀ ⊔ stringSpan f u := by
                  have h4 := Submodule.smul_mem (W₀ ⊔ stringSpan f u) ((b 0)⁻¹) hvin
                  rwa [inv_smul_smul₀ hbta0] at h4
                exact hvn hv'
              · -- `ta ≥ 1`: the `e`-image peels one layer off and forces `v ∈ W₀`
                have hta1 : 1 ≤ (ta : ℕ) := by omega
                have hlaye : e (γ • u + (-(b (ta : ℕ))) • (f^[(ta : ℕ)]) v) ∈ W₀ :=
                  hW₀e _ hlay
                rw [map_add, map_smul, hue, smul_zero, zero_add, map_smul,
                  show ((ta : ℕ)) = (ta - 1) + 1 from by omega,
                  sl2_master e f h r hv (ta - 1), smul_add, smul_smul] at hlaye
                have hEW : (-(b (ta : ℕ))) • ((f^[(ta : ℕ)]) (e v)) ∈ W₀ :=
                  Submodule.smul_mem _ _ (sl2_iterate_mem f W₀ hW₀f (e v) hve (ta : ℕ))
                rw [show ((ta : ℕ)) = (ta - 1) + 1 from by omega] at hEW
                have hE2c : ((-(b (((ta - 1) + 1) : ℕ))) *
                    ((((ta - 1) + 1 : ℕ) : ℂ) * (ν - (((ta - 1 : ℕ) : ℂ))))) •
                    (f^[ta - 1] v) ∈ W₀ := by
                  have h9 := Submodule.sub_mem W₀ hlaye hEW
                  rwa [add_sub_cancel_left] at h9
                have hnu : ν - (((ta - 1 : ℕ) : ℂ)) = (((a + (ta : ℕ) + 1 : ℕ) : ℂ)) := by
                  have h2q : ν = ((a : ℂ) + (2 * ((ta : ℕ) : ℂ))) := by
                    linear_combination hta
                  have hc1 : ((ta - 1 : ℕ) : ℂ) = ((ta : ℕ) : ℂ) - 1 := by
                    rw [Nat.cast_sub (show (1:ℕ) ≤ (ta:ℕ) from by omega), Nat.cast_one]
                  rw [h2q, hc1]
                  push_cast
                  ring
                have hbta1 : (b (((ta - 1) + 1) : ℕ)) ≠ 0 := by
                  rw [show ((ta : ℕ)) = (ta - 1) + 1 from by omega] at hbta
                  exact hbta
                have hne : ((-(b (((ta - 1) + 1) : ℕ))) *
                    ((((ta - 1) + 1 : ℕ) : ℂ) * (ν - (((ta - 1 : ℕ) : ℂ))))) ≠ 0 :=
                  mul_ne_zero (neg_ne_zero.mpr hbta1) (by
                    rw [hnu]
                    have hk : (((ta : Fin (n + 1)) : ℕ) - 1 + 1 : ℕ) = ((ta : Fin (n + 1)) : ℕ) :=
                      Nat.sub_add_cancel hta1
                    rw [hk]
                    exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
                      (Nat.cast_ne_zero.mpr (by
                        have hpos : 1 ≤ a + ((ta : Fin (n + 1)) : ℕ) + 1 := by omega
                        omega)))
                have hf : ((f^[ta - 1]) v) ∈ W₀ := by
                  have h3 := Submodule.smul_mem W₀
                    ((((-(b (((ta - 1) + 1) : ℕ))) *
                        ((((ta - 1) + 1 : ℕ) : ℂ) * (ν - (((ta - 1 : ℕ) : ℂ))))))⁻¹) hE2c
                  rwa [inv_smul_smul₀ hne] at h3
                refine hvn (Submodule.mem_sup.mpr ⟨v, sl2_f_descent e f h r hW₀e hW₀f hv hve
                  (ta - 1) hf (fun t h1 h2 => by
                    have hnut : ν - (((t - 1 : ℕ) : ℂ))
                        = (((a + 2 * (ta : ℕ) - t + 1 : ℕ) : ℂ)) := by
                      have h2q : ν = ((a : ℂ) + (2 * ((ta : ℕ) : ℂ))) := by
                        linear_combination hta
                      rw [h2q, Nat.cast_sub (show (1:ℕ) ≤ (t:ℕ) from by omega), Nat.cast_add,
                        Nat.cast_sub (show (t:ℕ) ≤ a + 2 * (ta : ℕ) from by omega), Nat.cast_one]
                      push_cast
                      ring
                    rw [hnut]
                    exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
                      (Nat.cast_ne_zero.mpr (by omega))), 0, Submodule.zero_mem _, by simp⟩)
        · push Not at hta
          have hfilterA : Finset.univ.filter (fun j : Fin (n + 2) => mu j = (a : ℂ)) = {0} := by
            refine Finset.ext fun i => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            refine Fin.cases ?_ (fun s => ?_) i
            · exact ⟨fun _ => rfl, fun _ => rfl⟩
            · constructor
              · intro hm
                exact absurd (by simpa [hudef] using hm) (hta s)
              · intro hcon
                exact absurd hcon (Fin.succ_ne_zero s)
          rw [hfilterA, Finset.sum_singleton] at hlay
          simp only [hydef, hccdef, Fin.cases_zero] at hlay
          have hzero2 : γ • u = 0 :=
            (Submodule.mem_bot ℂ).mp (hdisj.le_bot ⟨hlay, by rw [← hγ]; exact hzM⟩)
          rcases smul_eq_zero.mp hzero2 with hγ0' | hu0
          · rw [hγ, hγ0', zero_smul]
          · exact absurd hu0 ((hterm 0).mpr (Nat.zero_le a))
  refine Submodule.disjoint_def.mpr ?_
  intro x hx₁ hx₂
  have hxM : x ∈ stringSpan f u := hx₂
  obtain ⟨Y, hY, s, hs, hxsum⟩ := Submodule.mem_sup.mp hx₁
  -- collapse the `v`-string to a finite one
  have hzero : ∀ t : ℕ, T < t → (f^[t]) v = 0 := by
    intro t ht
    obtain ⟨d, rfl⟩ : ∃ d, t = d + (T + 1) := ⟨t - (T + 1), by omega⟩
    rw [Function.iterate_add_apply, hT]
    exact sl2_iterate_zero f d
  have hsrep : stringSpan f v
      = Submodule.span ℂ (Set.range fun t : Fin (T + 1) => (f^[t]) v) :=
    stringSpan_eq_span_finstring f (fun t ht => hzero t ht)
  rw [hsrep] at hs
  obtain ⟨bb, hbb⟩ := (Submodule.mem_span_range_iff_exists_fun (R := ℂ)).mp hs
  have hconv : ∑ t ∈ Finset.range (T + 1),
      (fun t : ℕ => if h : t < T + 1 then bb ⟨t, h⟩ else 0) t • (f^[t]) v = s := by
    rw [← hbb, ← Fin.sum_univ_eq_sum_range
      (fun t : ℕ => (if h : t < T + 1 then bb ⟨t, h⟩ else 0) • (f^[t]) v) (T + 1)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dite_eq_left i.isLt]
  have hx0 : x = 0 := by
    have h1 : x = Y + ∑ t ∈ Finset.range (T + 1),
        (fun t : ℕ => if h : t < T + 1 then bb ⟨t, h⟩ else 0) t • (f^[t]) v := by
      rw [← hxsum, hconv]
    exact key (T + 1) x hxM Y hY _ h1
  exact hx0

/-! ### The string-complement theorem (Humphreys induction step) -/

/-- The `sl₂` relations are invariant under swapping `e` and `f` and negating
`h`. -/
theorem sl2_rels_swap (e f h : Module.End ℂ W) (r : Sl2Rels e f h) :
    Sl2Rels f e (-h) := by
  refine ⟨?_, ?_, ?_⟩
  · intro w
    rw [LinearMap.neg_apply, LinearMap.neg_apply, map_neg, r.hhf w]
    module
  · intro w
    rw [LinearMap.neg_apply, LinearMap.neg_apply, map_neg, r.hhe w]
    module
  · intro w
    rw [LinearMap.neg_apply, r.hef w]
    module

/-- The string span of `u` sits inside any `f`-stable submodule containing
`u`. -/
theorem stringSpan_le_of_mem_stable (f : Module.End ℂ W) {U : Submodule ℂ W} {u : W}
    (huU : u ∈ U) (hUf : ∀ x ∈ U, f x ∈ U) : stringSpan f u ≤ U := by
  rw [stringSpan]
  refine Submodule.span_le.mpr ?_
  rintro y ⟨t, rfl⟩
  exact sl2_iterate_mem f U hUf u huU t

/-- Splitting an eigenvector along a disjoint `h`-stable pair preserves the
weight on both components. -/
theorem sl2_sum_eigen_split (h : Module.End ℂ W) {P Q : Submodule ℂ W}
    (hPh : ∀ x ∈ P, h x ∈ P) (hQh : ∀ x ∈ Q, h x ∈ Q) (hdisj : Disjoint P Q)
    {x y p : W} {lam : ℂ} (hx : h x = lam • x) (hxp : x = y + p) (hyP : y ∈ P)
    (hpQ : p ∈ Q) :
    h y = lam • y ∧ h p = lam • p := by
  have h1 : h y + h p = h x := by rw [hxp, map_add]
  have h2 : (h y - lam • y) + (h p - lam • p) = 0 := by
    have hre : (h y - lam • y) + (h p - lam • p) = (h y + h p) - (lam • y + lam • p) := by
      abel
    rw [hre, h1, hx, hxp, smul_add, sub_self]
  have h4 : h y - lam • y = 0 := by
    have h5 : (h y - lam • y) ∈ P ⊓ Q :=
      ⟨Submodule.sub_mem _ (hPh y hyP) (Submodule.smul_mem _ _ hyP), ?_⟩
    · exact (Submodule.mem_bot ℂ).mp (hdisj.le_bot h5)
    · have hq : h y - lam • y = -(h p - lam • p) := by
        rw [eq_neg_iff_add_eq_zero]
        exact h2
      rw [hq]
      exact Submodule.neg_mem _ (Submodule.sub_mem _ (hQh p hpQ) (Submodule.smul_mem _ _ hpQ))
  have h6 : h p - lam • p = 0 := by
    rw [← add_eq_zero_iff_neg_eq.mp h2, h4, neg_zero]
  rw [sub_eq_zero] at h4 h6
  exact ⟨h4, h6⟩

/-- `W₀ + stringSpan f v` is `e f h`-stable as soon as `W₀` is stable and
`e v ∈ W₀` for the weight vector `v`. -/
theorem sl2_stringSum_stable (e f h : Module.End ℂ W) (r : Sl2Rels e f h)
    {W₀ : Submodule ℂ W}
    (hW₀e : ∀ x ∈ W₀, e x ∈ W₀) (hW₀f : ∀ x ∈ W₀, f x ∈ W₀) (hW₀h : ∀ x ∈ W₀, h x ∈ W₀)
    {ν : ℂ} {v : W} (hv : h v = ν • v) (hve : e v ∈ W₀) :
    (∀ x ∈ W₀ ⊔ stringSpan f v, e x ∈ W₀ ⊔ stringSpan f v) ∧
    (∀ x ∈ W₀ ⊔ stringSpan f v, f x ∈ W₀ ⊔ stringSpan f v) ∧
    (∀ x ∈ W₀ ⊔ stringSpan f v, h x ∈ W₀ ⊔ stringSpan f v) := by
  classical
  have he : ∀ x ∈ stringSpan f v, e x ∈ W₀ ⊔ stringSpan f v := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
        obtain ⟨t, rfl⟩ := hy
        rcases Nat.eq_zero_or_pos t with ht | ht
        · subst ht
          show e v ∈ W₀ ⊔ stringSpan f v
          exact Submodule.mem_sup.mpr ⟨e v, hve, 0, Submodule.zero_mem _, by simp⟩
        · obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
          refine Submodule.mem_sup.mpr ⟨(f^[t' + 1]) (e v), ?_,
            (((t' + 1 : ℕ) : ℂ) * (ν - (t' : ℕ) : ℂ)) • (f^[t']) v,
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨t', rfl⟩), ?_⟩
          · exact sl2_iterate_mem f W₀ hW₀f (e v) hve (t' + 1)
          · rw [sl2_master e f h r hv t']
    | zero => simp only [map_zero]; exact Submodule.zero_mem _
    | add x y hx hy ihx ihy =>
        obtain ⟨p, hp, q, hq, hpx⟩ := Submodule.mem_sup.mp ihx
        obtain ⟨p', hp', q', hq', hpy⟩ := Submodule.mem_sup.mp ihy
        refine Submodule.mem_sup.mpr ⟨p + p', Submodule.add_mem _ hp hp', q + q',
          Submodule.add_mem _ hq hq', ?_⟩
        rw [map_add, ← hpx, ← hpy]
        abel
    | smul c x hx ihx =>
        obtain ⟨p, hp, q, hq, hpx⟩ := Submodule.mem_sup.mp ihx
        refine Submodule.mem_sup.mpr ⟨c • p, Submodule.smul_mem _ _ hp, c • q,
          Submodule.smul_mem _ _ hq, ?_⟩
        rw [map_smul, ← hpx, ← smul_add]
  constructor
  · intro x hx
    obtain ⟨p, hp, q, hq, hpxq⟩ := Submodule.mem_sup.mp hx
    obtain ⟨p', hp', q', hq', hp'q'⟩ := Submodule.mem_sup.mp (he q hq)
    refine Submodule.mem_sup.mpr ⟨e p + p', Submodule.add_mem _ (hW₀e p hp) hp',
      q', hq', ?_⟩
    rw [← hpxq, map_add, ← hp'q', ← add_assoc]
  constructor
  · intro x hx
    obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.mp hx
    exact Submodule.mem_sup.mpr ⟨f p, hW₀f p hp, f q, sl2_stringSpan_stable_f f v q hq,
      by rw [map_add]⟩
  · intro x hx
    obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.mp hx
    exact Submodule.mem_sup.mpr ⟨h p, hW₀h p hp, h q, sl2_stringSpan_stable_h e f h r hv q hq,
      by rw [map_add]⟩

/-- A submodule spanned by `k` vectors is finite-dimensional. -/
theorem finiteDimensional_of_le_span_range {k : ℕ} {V : Type*} [AddCommGroup V]
    [Module ℂ V] {w : Fin k → V} {U : Submodule ℂ V}
    (hU : U ≤ Submodule.span ℂ (Set.range w)) : Module.Finite ℂ U := by
  set φ : (Fin k → ℂ) →ₗ[ℂ] V :=
    ∑ i : Fin k, LinearMap.smulRight (LinearMap.proj i) (w i) with hφdef
  have hφapp : ∀ c : Fin k → ℂ, φ c = ∑ i, c i • w i := by
    intro c
    rw [hφdef]
    simp [LinearMap.sum_apply]
  have hrange : U ≤ LinearMap.range φ := by
    intro x hx
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (R := ℂ)).mp (hU hx)
    refine ⟨c, ?_⟩
    rw [hφapp]
    exact hc
  have hrange_fd : Module.Finite ℂ (LinearMap.range φ) := Module.Finite.range φ
  exact Submodule.finiteDimensional_of_le hrange

end Sl2CRind

end AffDich





