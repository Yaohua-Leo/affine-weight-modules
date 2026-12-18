import Mathlib.LinearAlgebra.Eigenspace.Basic
import AffDich.EigenInd2

/-!
# `sl₂` operator strings (groundwork for paper §5.1, Lemmas 5.1–5.2)

Abstract development: three operators `e f h` on a `ℂ`-module `W` satisfying
the `sl₂` commutation relations in operator form (`[h,e] = 2e`, `[h,f] = -2f`,
`[e,f] = h`, applied pointwise through the module action), packaged as
`Sl2Rels`.  In this setting the file delivers the elementary core of the
paper's finite real-root cyclic module theory:

* `sl2_e_pow_weight`, `sl2_f_pow_weight` — the `h`-weights of the iterates;
* `sl2_master` / `sl2_master_max` — the master formula
  `e (f^(q+1) w) = f^(q+1) (e w) + (q+1)(m - q) • f^q w` for an `h`-weight
  vector of weight `m` (maximal form when additionally `e w = 0`);
* `sl2_string_linearIndependent`, `sl2_string_terminates` — the strings
  `f^k w` are eigenvectors with pairwise distinct `h`-weights, hence linearly
  independent, hence terminate inside any finitely-spanned submodule;
* `exists_sl2_maximal` — a maximal vector (`e u = 0`) of weight `m + 2k`
  exists, whose own `f`-string is finitely spanned;
* `sl2_maximal_weight_integral` — the maximal weight is a natural number
  (termination of its string + master formula);
* `sl2_weight_integral` — hence the weight `m` itself is an integer (first
  half of paper Lemma 5.2, `lem:all-real-integral-root-strings`);
* `cyclicSpan`, its stability under `e f h`, and
  `finiteDimensional_cyclicSpan` — the paper's Lemma 5.1
  (`lem:all-real-cyclic-sl2`): with `e` nilpotent on `w` and `f` nilpotent on
  each `e^q w`, the cyclic span is finite-dimensional.

**Honest boundary**: the paper's proof of Lemma 5.1 uses the PBW theorem;
here the cyclic span and its stability under `e f h` are proved directly
(an equivalent abstract route, as in M12/M13).  The paper's proof of
Lemma 5.2 uses complete reducibility of finite-dimensional `sl₂`-modules;
the integrality half proved here uses only maximal vectors and eigenvector
independence.  The injectivity halves (Lemma 5.2 (1),(2)) and the reflected
weight `s_γ μ ∈ Supp V` are future work (they need the irreducible
classification or a replacement for complete reducibility).
-/

namespace AffDich

section Sl2String

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- The `sl₂` commutation relations in operator form for three endomorphisms
`e f h` of `W`: `[h, e] = 2e`, `[h, f] = -2f`, `[e, f] = h`, applied
pointwise. -/
structure Sl2Rels (e f h : Module.End ℂ W) : Prop where
  hhe : ∀ w : W, h (e w) = e (h w) + (2 : ℂ) • e w
  hhf : ∀ w : W, h (f w) = f (h w) - (2 : ℂ) • f w
  hef : ∀ w : W, e (f w) = f (e w) + h w

/-- Iterates of a linear endomorphism kill zero. -/
theorem sl2_iterate_zero (g : Module.End ℂ W) (k : ℕ) : (g^[k]) (0 : W) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, map_zero]

/-- Raising iterates: `h (e^q w) = (m + 2q) • e^q w` for an `h`-weight vector
`w` of weight `m`. -/
theorem sl2_e_pow_weight (e f h : Module.End ℂ W) (r : Sl2Rels e f h)
    {w : W} {m : ℂ} (hw : h w = m • w) (q : ℕ) :
    h ((e^[q]) w) = (m + (2 * q : ℂ)) • (e^[q]) w := by
  induction q with
  | zero => simpa using hw
  | succ q ih =>
    rw [Function.iterate_succ_apply', r.hhe, ih, LinearMap.map_smul]
    module

/-- Lowering iterates: `h (f^r w) = (m - 2r) • f^r w` for an `h`-weight vector
`w` of weight `m`. -/
theorem sl2_f_pow_weight (e f h : Module.End ℂ W) (r : Sl2Rels e f h)
    {w : W} {m : ℂ} (hw : h w = m • w) (r' : ℕ) :
    h ((f^[r']) w) = (m - (2 * r' : ℂ)) • (f^[r']) w := by
  induction r' with
  | zero => simpa using hw
  | succ q ih =>
    rw [Function.iterate_succ_apply', r.hhf, ih, LinearMap.map_smul]
    module

/-- Linear independence of a family of eigenvectors of `h` whose eigenvalues
are pairwise distinct. -/
theorem sl2_iterates_linearIndependent (h : Module.End ℂ W) {w : W}
    (g : Module.End ℂ W) (ν : ℕ → ℂ) (hν : Function.Injective ν)
    (hw : ∀ k : ℕ, h ((g^[k]) w) = (ν k) • (g^[k]) w)
    (hnon : ∀ k : ℕ, (g^[k]) w ≠ 0) :
    LinearIndependent ℂ (fun k : ℕ => (g^[k]) w) :=
  Module.End.eigenvectors_linearIndependent' h ν hν _ (fun k =>
    Module.End.hasEigenvector_iff.mpr ⟨by
      simpa [Module.End.mem_eigenspace_iff] using hw k, hnon k⟩)

/-- The `f`-string of an `h`-weight vector with all iterates nonzero is
linearly independent (eigenvectors with pairwise distinct `h`-weights). -/
theorem sl2_string_linearIndependent (e f h : Module.End ℂ W) (r : Sl2Rels e f h)
    {w : W} {m : ℂ} (hw : h w = m • w) (hnon : ∀ k : ℕ, (f^[k]) w ≠ 0) :
    LinearIndependent ℂ (fun k : ℕ => (f^[k]) w) := by
  refine sl2_iterates_linearIndependent h f (fun k => m - (2 * k : ℂ)) ?_ ?_ hnon
  · intro a b hab
    have hab' : m - (2 * (a : ℂ)) = m - (2 * (b : ℂ)) := hab
    have h2 : (2 : ℂ) * (a : ℂ) = (2 : ℂ) * (b : ℂ) := by
      linear_combination -hab'
    exact Nat.cast_injective (mul_left_cancel₀ (by norm_num) h2)
  · intro k
    exact sl2_f_pow_weight e f h r hw k

/-- The `e`-string of an `h`-weight vector with all iterates nonzero is
linearly independent. -/
theorem sl2_estring_linearIndependent (e f h : Module.End ℂ W) (r : Sl2Rels e f h)
    {w : W} {m : ℂ} (hw : h w = m • w) (hnon : ∀ k : ℕ, (e^[k]) w ≠ 0) :
    LinearIndependent ℂ (fun k : ℕ => (e^[k]) w) := by
  refine sl2_iterates_linearIndependent h e (fun k => m + (2 * k : ℂ)) ?_ ?_ hnon
  · intro a b hab
    have hab' : m + (2 * (a : ℂ)) = m + (2 * (b : ℂ)) := hab
    have h2 : (2 : ℂ) * (a : ℂ) = (2 : ℂ) * (b : ℂ) := by
      linear_combination hab'
    exact Nat.cast_injective (mul_left_cancel₀ (by norm_num) h2)
  · intro k
    exact sl2_e_pow_weight e f h r hw k

/-- **Master formula** (general form): for an `h`-weight vector `w` of weight
`m`, `e (f^(q+1) w) = f^(q+1) (e w) + (q+1)(m - q) • f^q w`. -/
theorem sl2_master (e f h : Module.End ℂ W) (r : Sl2Rels e f h)
    {w : W} {m : ℂ} (hw : h w = m • w) (q : ℕ) :
    e ((f^[q+1]) w) = (f^[q+1]) (e w) + (((q + 1 : ℕ) : ℂ) * (m - (q : ℂ))) • (f^[q]) w := by
  induction q with
  | zero =>
    rw [Function.iterate_one, Function.iterate_zero_apply, r.hef, hw]
    simp
  | succ q ih =>
    rw [Function.iterate_succ_apply', r.hef, ih,
      sl2_f_pow_weight e f h r hw (q + 1),
      LinearMap.map_add, LinearMap.map_smul,
      ← Function.iterate_succ_apply' (f := f) (n := q + 1) (x := e w),
      ← Function.iterate_succ_apply' (f := f) (n := q) (x := w)]
    module

/-- **Master formula** (maximal form): if `w` has weight `m` and `e w = 0`,
then `e (f^(q+1) w) = (q+1)(m - q) • f^q w`. -/
theorem sl2_master_max (e f h : Module.End ℂ W) (r : Sl2Rels e f h)
    {w : W} {m : ℂ} (hw : h w = m • w) (hwe : e w = 0) (q : ℕ) :
    e ((f^[q+1]) w) = (((q + 1 : ℕ) : ℂ) * (m - (q : ℂ))) • (f^[q]) w := by
  rw [sl2_master e f h r hw q, hwe, sl2_iterate_zero f (q + 1), zero_add]

/-- **String termination**: inside the span of a finite set, every
`f`-string of an `h`-weight vector terminates. -/
theorem sl2_string_terminates (e f h : Module.End ℂ W) (r : Sl2Rels e f h)
    {w : W} {m : ℂ} (hw : h w = m • w) (hne : w ≠ 0)
    (S : Finset W) (hspan : ∀ k : ℕ, (f^[k]) w ∈ Submodule.span ℂ (S : Set W)) :
    ∃ n : ℕ, 1 ≤ n ∧ (f^[n]) w = 0 := by
  by_contra hall
  push Not at hall
  have hnon : ∀ k : ℕ, (f^[k]) w ≠ 0 := by
    intro k
    match k with
    | 0 => simpa using hne
    | (k + 1) => exact hall (k + 1) (by omega)
  have hli := sl2_string_linearIndependent e f h r hw hnon
  have hfin := @LinearIndependent.finite_of_le_span_finite ℂ W _ _ _ _ ℕ
    (fun k : ℕ => (f^[k]) w) hli (S : Set W) S.finite_toSet
    (Set.range_subset_iff.mpr hspan)
  exact @not_finite ℕ inferInstance hfin

/-- **Maximal vector existence**: with `w ≠ 0` an `h`-weight vector of weight
`m` and a finite set `S` spanning all `f^a e^q w`, there is a nonzero `u`
with `e u = 0` whose `h`-weight `lam` satisfies `lam = m + 2k`, and whose own
`f`-string lies in the span of `S`. -/
theorem exists_sl2_maximal (e f h : Module.End ℂ W) (r : Sl2Rels e f h)
    {w : W} {m : ℂ} (hw : h w = m • w) (hne : w ≠ 0)
    (S : Finset W)
    (hspan : ∀ (a q : ℕ), (f^[a]) ((e^[q]) w) ∈ Submodule.span ℂ (S : Set W)) :
    ∃ lam : ℂ, ∃ c : ℤ, ∃ u : W, h u = lam • u ∧ e u = 0 ∧ u ≠ 0 ∧
      lam = m + (c : ℂ) ∧ ∀ a : ℕ, (f^[a]) u ∈ Submodule.span ℂ (S : Set W) := by
  classical
  by_contra hmax
  push Not at hmax
  by_cases hstop : ∃ k : ℕ, e ((e^[k]) w) = 0
  · -- take the least stopping index; `u := e^[k] w` is then a maximal vector
    have hmin_ex : ∀ n : ℕ, e ((e^[n]) w) = 0 →
        ∃ k : ℕ, e ((e^[k]) w) = 0 ∧ ∀ j : ℕ, j < k → e ((e^[j]) w) ≠ 0 := by
      intro n hn
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        by_cases hall : ∀ j : ℕ, j < n → e ((e^[j]) w) ≠ 0
        · exact ⟨n, hn, hall⟩
        · push Not at hall
          obtain ⟨j, hjn, hj⟩ := hall
          exact ih j hjn hj
    obtain ⟨N, hN⟩ := hstop
    obtain ⟨N, heN, hmin⟩ := hmin_ex N hN
    set u : W := (e^[N]) w with hu_eq
    have hwei : h u = (m + (2 * N : ℂ)) • u :=
      sl2_e_pow_weight e f h r hw N
    have hune : u ≠ 0 := by
      by_cases hN0 : N = 0
      · rw [hu_eq, hN0, Function.iterate_zero_apply]; exact hne
      · have h1 := hmin (N - 1) (Nat.pred_lt hN0)
        obtain ⟨j, rfl⟩ : ∃ j, N = j + 1 := ⟨N - 1, by omega⟩
        rw [hu_eq, Function.iterate_succ_apply']
        exact h1
    have hD : (m + (2 * N : ℂ)) = m + (((2 * N : ℕ) : ℤ) : ℂ) := by
      push_cast
      ring
    have hex := hmax (m + (2 * N : ℂ)) ((2 * N : ℕ) : ℤ) u hwei heN hune hD
    obtain ⟨a, ha⟩ := hex
    rw [hu_eq] at ha
    exact absurd (hspan a N) ha
  · -- the e-chain never stops: infinitely many eigenvectors with distinct
    -- weights inside the span of S — contradiction
    have hnon : ∀ k : ℕ, (e^[k]) w ≠ 0 := by
      intro k
      by_cases hk : k = 0
      · rw [hk]; exact hne
      · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        rw [Function.iterate_succ_apply']
        intro hcontra
        exact hstop ⟨j, hcontra⟩
    have hli := sl2_estring_linearIndependent e f h r hw hnon
    have hfin := @LinearIndependent.finite_of_le_span_finite ℂ W _ _ _ _ ℕ
      (fun k : ℕ => (e^[k]) w) hli (S : Set W) S.finite_toSet
      (Set.range_subset_iff.mpr (fun k => hspan 0 k))
    exact @not_finite ℕ inferInstance hfin

/-- **Integrality of the maximal weight**: a nonzero maximal vector (`e u =
0`) of `h`-weight `lam` whose `f`-string lies in the span of a finite set has
`lam = n` for some `n : ℕ`. -/
theorem sl2_maximal_weight_integral (e f h : Module.End ℂ W) (r : Sl2Rels e f h)
    {u : W} {lam : ℂ} (hu : h u = lam • u) (hue : e u = 0) (hne : u ≠ 0)
    (S : Finset W)
    (hspan : ∀ a : ℕ, (f^[a]) u ∈ Submodule.span ℂ (S : Set W)) :
    ∃ n : ℕ, lam = (n : ℂ) := by
  classical
  obtain ⟨N, hN1, hN0⟩ := sl2_string_terminates e f h r hu hne S hspan
  -- the least such N
  have hmin_ex : ∀ n : ℕ, 1 ≤ n → (f^[n]) u = 0 →
      ∃ k : ℕ, 1 ≤ k ∧ (f^[k]) u = 0 ∧ ∀ j : ℕ, 1 ≤ j → j < k → (f^[j]) u ≠ 0 := by
    intro n hn1 hn0
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hall : ∀ j : ℕ, 1 ≤ j → j < n → (f^[j]) u ≠ 0
      · exact ⟨n, hn1, hn0, hall⟩
      · push Not at hall
        obtain ⟨j, hj1, hjn, hj0⟩ := hall
        exact ih j hjn hj1 hj0
  obtain ⟨N, h1, h0, hmin⟩ := hmin_ex N hN1 hN0
  obtain ⟨j, rfl⟩ : ∃ j, N = j + 1 := ⟨N - 1, by omega⟩
  -- the master formula at the last nonzero string element
  have hmaster : e ((f^[j+1]) u) =
      ((((j + 1 : ℕ) : ℂ)) * (lam - ((j : ℕ) : ℂ))) • (f^[j]) u :=
    sl2_master_max e f h r hu hue j
  rw [h0, map_zero] at hmaster
  have hne' : (f^[j]) u ≠ 0 := by
    by_cases hj0 : j = 0
    · rw [hj0, Function.iterate_zero_apply]; exact hne
    · exact hmin j (by omega) (by omega)
  have hcoeff : ((((j + 1 : ℕ) : ℂ)) * (lam - ((j : ℕ) : ℂ))) = 0 := by
    rcases smul_eq_zero.mp hmaster.symm with h | h
    · exact h
    · exact absurd h hne'
  have hJne : (((j + 1 : ℕ) : ℂ)) ≠ 0 := by
    rw [Nat.cast_ne_zero]
    omega
  refine ⟨j, ?_⟩
  have hlam : lam - ((j : ℕ) : ℂ) = 0 := by
    rcases mul_eq_zero.mp hcoeff with h | h
    · exact absurd h hJne
    · exact h
  exact sub_eq_zero.mp hlam

/-- **Integrality of the weight** (first half of paper Lemma 5.2): with `w ≠ 0`
an `h`-weight vector of weight `m` whose cyclic-span data is finitely spanned,
`m` is an integer. -/
theorem sl2_weight_integral (e f h : Module.End ℂ W) (r : Sl2Rels e f h)
    {w : W} {m : ℂ} (hw : h w = m • w) (hne : w ≠ 0)
    (S : Finset W)
    (hspan : ∀ (a q : ℕ), (f^[a]) ((e^[q]) w) ∈ Submodule.span ℂ (S : Set W)) :
    ∃ z : ℤ, m = (z : ℂ) := by
  obtain ⟨lam, c, u, hu, hue, hune, hlam, huspan⟩ :=
    exists_sl2_maximal e f h r hw hne S hspan
  obtain ⟨n, hn⟩ := sl2_maximal_weight_integral e f h r hu hue hune S huspan
  refine ⟨(n : ℤ) - c, ?_⟩
  have h3 : m + (c : ℂ) = (n : ℂ) := hlam.symm.trans hn
  rw [eq_sub_of_add_eq h3]
  push_cast
  ring

/-- The cyclic span of `w` under `f` and `e` — the PBW-free stand-in for the
cyclic module `U(𝔰)w` of paper Lemma 5.1. -/
def cyclicSpan (e f : Module.End ℂ W) (w : W) : Submodule ℂ W :=
  Submodule.span ℂ (Set.range fun p : ℕ × ℕ => (f^[p.1]) ((e^[p.2]) w))

/-- The cyclic span contains `w`. -/
theorem w_mem_cyclicSpan (e f : Module.End ℂ W) (w : W) : w ∈ cyclicSpan e f w := by
  refine Submodule.subset_span ⟨(0, 0), ?_⟩
  simp

/-- The cyclic span is stable under `f`. -/
theorem cyclicSpan_stable_f (e f : Module.End ℂ W) (w : W)
    (x : W) (hx : x ∈ cyclicSpan e f w) : f x ∈ cyclicSpan e f w := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨p, rfl⟩ := hy
    refine Submodule.subset_span (Set.mem_range.mpr ⟨(p.1 + 1, p.2), ?_⟩)
    show (f^[p.1 + 1]) ((e^[p.2]) w) = f ((f^[p.1]) ((e^[p.2]) w))
    rw [Function.iterate_succ_apply']
  | zero => simp only [map_zero]; exact Submodule.zero_mem _
  | add x y hx hy ihx ihy => simp only [map_add]; exact Submodule.add_mem _ ihx ihy
  | smul c x hx ihx => simp only [map_smul]; exact Submodule.smul_mem _ c ihx

/-- The cyclic span is stable under `e` (the master formula closes the
induction; this is where PBW is replaced). -/
theorem cyclicSpan_stable_e (e f h : Module.End ℂ W) (r : Sl2Rels e f h)
    {w : W} {m : ℂ} (hw : h w = m • w)
    (x : W) (hx : x ∈ cyclicSpan e f w) : e x ∈ cyclicSpan e f w := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨a, q⟩, rfl⟩ := hy
    by_cases ha : a = 0
    · rw [ha]
      show e ((f^[0]) ((e^[q]) w)) ∈ cyclicSpan e f w
      rw [Function.iterate_zero_apply]
      refine Submodule.subset_span (Set.mem_range.mpr ⟨(0, q + 1), ?_⟩)
      show (f^[0]) ((e^[q + 1]) w) = e ((e^[q]) w)
      rw [Function.iterate_zero_apply, Function.iterate_succ_apply']
    · obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
      have huw := sl2_e_pow_weight e f h r hw q
      have hmaster := sl2_master e f h r huw a'
      have h1 : (f^[a' + 1]) (e ((e^[q]) w)) ∈ cyclicSpan e f w := by
        refine Submodule.subset_span (Set.mem_range.mpr ⟨(a' + 1, q + 1), ?_⟩)
        show (f^[a' + 1]) ((e^[q + 1]) w) = (f^[a' + 1]) (e ((e^[q]) w))
        rw [Function.iterate_succ_apply' (f := e) (n := q) (x := w)]
      have h2 : (f^[a']) ((e^[q]) w) ∈ cyclicSpan e f w :=
        Submodule.subset_span ⟨(a', q), rfl⟩
      show e ((f^[a' + 1]) ((e^[q]) w)) ∈ cyclicSpan e f w
      rw [hmaster]
      exact Submodule.add_mem _ h1 (Submodule.smul_mem _ _ h2)
  | zero => simp only [map_zero]; exact Submodule.zero_mem _
  | add x y hx hy ihx ihy => simp only [map_add]; exact Submodule.add_mem _ ihx ihy
  | smul c x hx ihx => simp only [map_smul]; exact Submodule.smul_mem _ c ihx

/-- The cyclic span is stable under `h` (weight vectors scale). -/
theorem cyclicSpan_stable_h (e f h : Module.End ℂ W) (r : Sl2Rels e f h)
    {w : W} {m : ℂ} (hw : h w = m • w)
    (x : W) (hx : x ∈ cyclicSpan e f w) : h x ∈ cyclicSpan e f w := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨a, q⟩, rfl⟩ := hy
    rw [sl2_f_pow_weight e f h r (sl2_e_pow_weight e f h r hw q) a]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(a, q), rfl⟩)
  | zero => simp only [map_zero]; exact Submodule.zero_mem _
  | add x y hx hy ihx ihy => simp only [map_add]; exact Submodule.add_mem _ ihx ihy
  | smul c x hx ihx => simp only [map_smul]; exact Submodule.smul_mem _ c ihx

/-- **Finite-dimensionality of the cyclic span** (paper Lemma 5.1,
`lem:all-real-cyclic-sl2`): if `e^[R] w = 0` and `f` kills each `e^q w`
eventually, the cyclic span is finite-dimensional.  The paper derives this
from the PBW expansion `f^a h^b e^q v`; here the span is closed directly. -/
theorem finiteDimensional_cyclicSpan (e f : Module.End ℂ W)
    {w : W}
    (R : ℕ) (heR : (e^[R]) w = 0)
    (hT : ∀ q : ℕ, ∃ T : ℕ, (f^[T]) ((e^[q]) w) = 0) :
    FiniteDimensional ℂ (cyclicSpan e f w) := by
  classical
  choose T hT using hT
  set G : Finset (ℕ × ℕ) :=
    (Finset.range R).biUnion fun q => (Finset.range (T q)).image fun a => (a, q) with hG
  set g : Finset W := G.image fun p => (f^[p.1]) ((e^[p.2]) w) with hg
  have hsub : Set.range (fun p : ℕ × ℕ => (f^[p.1]) ((e^[p.2]) w))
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
  exact @Submodule.finiteDimensional_of_le ℂ W inferInstance inferInstance
    inferInstance (cyclicSpan e f w) (Submodule.span ℂ (g : Set W))
    (FiniteDimensional.span_of_finite ℂ g.finite_toSet)
    (Submodule.span_le.mpr hsub)

end Sl2String

end AffDich
