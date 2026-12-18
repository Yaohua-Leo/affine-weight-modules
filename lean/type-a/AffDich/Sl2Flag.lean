import AffDich.Sl2Irrep

/-!
# Flag-based injectivity lifting (composition-series induction step)

Groundwork for Lemma 5.2's injectivity halves: instead of complete
reducibility, injectivity of an operator `t` is lifted along a finite flag of
submodules whose every step is saturated ("no vector of the next level lands
in the current level under `t`") - the quotient-injectivity condition in
submodule form, avoiding quotient modules entirely. Per-level injectivity is
then obtained by induction; the mathematical content of any application lives
in verifying the saturations.

Honest boundary: applying this to the ambient model needs the actual flag
(the h_eigenvalue filtration built from M22's sl2_e_pow_weight /
sl2_f_pow_weight weight shifts, with the saturation verified on h-weight
vectors and extended to sums via a weight-decomposition cover/disj in the
style of M12's WeightDecomposition) and the per-step saturation checks -
future work.
-/

namespace AffDich

section Sl2Flag

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- Chain lemma: if a finite flag `F` starts at `⊥` and every step is
saturated for `t`, then any vector of `F n` annihilated by `t` is zero. -/
theorem sl2_flag_inj {t : W →ₗ[ℂ] W} (F : ℕ → Submodule ℂ W) (n : ℕ)
    (hbot : F 0 = ⊥)
    (hsat : ∀ i, ∀ x ∈ F (i + 1), t x ∈ F i → x ∈ F i) :
    ∀ x ∈ F n, t x = 0 → x = 0 := by
  induction n with
  | zero =>
    intro x hx _
    rw [hbot] at hx
    exact (Submodule.mem_bot ℂ).mp hx
  | succ k ih =>
    intro x hx hx0
    have hxk : x ∈ F k :=
      hsat k x hx (by rw [hx0]; exact Submodule.zero_mem (F k))
    exact ih x hxk hx0

variable {h : Module.End ℂ W}

/-- Schur saturation: if `q/p` is an irreducible interval (`p` and `q` are
the only intermediate submodules) and `t` acts nontrivially somewhere on `q`
outside `p`, then `t` is injective on the interval in the saturated form:
a vector of `q` mapped into `p` already lies in `p`. -/
theorem sl2_sat_of_irred {t : W →ₗ[ℂ] W} {p q : Submodule ℂ W} (hpq : p ≤ q)
    (hstab : ∀ x ∈ p, t x ∈ p)
    (hirr : ∀ r : Submodule ℂ W, p ≤ r → r ≤ q → r = p ∨ r = q)
    (hnon : ∃ x ∈ q, t x ∉ p)
    {x : W} (hxq : x ∈ q) (hxp : t x ∈ p) : x ∈ p := by
  classical
  let φ : W →ₗ[ℂ] (W ⧸ p) := Submodule.mkQ p ∘ₗ t
  have hmem : ∀ y : W, y ∈ LinearMap.ker φ ⊓ q ↔ y ∈ q ∧ t y ∈ p := by
    intro y
    rw [Submodule.mem_inf, LinearMap.mem_ker]
    dsimp only [φ]
    rw [LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    tauto
  have hpK : p ≤ LinearMap.ker φ ⊓ q := fun y hy =>
    (hmem y).mpr ⟨hpq hy, hstab y hy⟩
  have hKq : LinearMap.ker φ ⊓ q ≤ q := inf_le_right
  have hne : LinearMap.ker φ ⊓ q ≠ q := by
    intro hcon
    obtain ⟨w, hwq, hwnp⟩ := hnon
    have hw : w ∈ LinearMap.ker φ ⊓ q := by rw [hcon]; exact hwq
    exact hwnp ((hmem w).mp hw).2
  rcases hirr (LinearMap.ker φ ⊓ q) hpK hKq with h | h
  · exact h ▸ ((hmem x).mpr ⟨hxq, hxp⟩)
  · exact absurd h hne

/-- Existence of an inclusion-minimal element of a nonempty family of
submodules avoiding `⊥` (finite-dimensional ambient). The flag-construction
cornerstone: applied to the family of nonzero `t`-stable submodules it gives
a minimal one, whose quotient is irreducible for `t`. -/
theorem exists_min_submodule {W : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (S : Set (Submodule ℂ W))
    (hSne : S.Nonempty) (_hS0 : (⊥ : Submodule ℂ W) ∉ S) :
    ∃ M ∈ S, ∀ N ∈ S, N ≤ M → N = M := by
  classical
  have hd : ∃ d : ℕ, ∃ M ∈ S, Module.finrank ℂ M = d := by
    obtain ⟨M, hM⟩ := hSne
    refine ⟨Module.finrank ℂ M, M, hM, rfl⟩
  obtain ⟨M₀, hM₀S, hM₀d⟩ := Nat.find_spec hd
  refine ⟨M₀, hM₀S, fun N hNS hNM => ?_⟩
  have hdN : ∃ M ∈ S, Module.finrank ℂ M = Module.finrank ℂ N := ⟨N, hNS, rfl⟩
  have hge : ¬ (Module.finrank ℂ N < Nat.find hd) := fun hlt =>
    Nat.find_min hd hlt hdN
  have hle1 : Module.finrank ℂ M₀ ≤ Module.finrank ℂ N := by omega
  exact Submodule.eq_of_le_of_finrank_le hNM hle1

/-- Minimal stable submodule (flag-base cornerstone): a nonzero
finite-dimensional module with a nontrivial action of `t` contains a minimal
nonzero `t`-stable submodule, which is irreducible as a `t`-module (no
nonzero proper `t`-stable submodules). -/
theorem sl2_min_stable_irred {W : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] {t : W →ₗ[ℂ] W} (hne : Nontrivial W) :
    ∃ M : Submodule ℂ W, M ≠ ⊥ ∧ (∀ x ∈ M, t x ∈ M) ∧
      ∀ r : Submodule ℂ W, r ≤ M → (∀ y ∈ r, t y ∈ r) → r = ⊥ ∨ r = M := by
  classical
  set S : Set (Submodule ℂ W) :=
    {N : Submodule ℂ W | N ≠ ⊥ ∧ ∀ x ∈ N, t x ∈ N} with hSdef
  have hSne : S.Nonempty := ⟨⊤, by
    rw [hSdef]
    exact ⟨Ne.symm bot_ne_top, fun x _ => Submodule.mem_top⟩⟩
  have hS0 : (⊥ : Submodule ℂ W) ∉ S := by
    intro hcon
    rw [hSdef] at hcon
    exact hcon.1 rfl
  obtain ⟨M, hMS, hmin⟩ := exists_min_submodule S hSne hS0
  rw [hSdef] at hMS
  obtain ⟨hMne, hMstab⟩ := hMS
  refine ⟨M, hMne, hMstab, ?_⟩
  intro r hrM hrstab
  by_cases hr0 : r = ⊥
  · exact Or.inl hr0
  · have hrS : r ∈ S := by rw [hSdef]; exact ⟨hr0, hrstab⟩
    exact Or.inr (hmin r hrS hrM)

/-- Maximal proper stable submodule (composition-flag cornerstone): a
nonzero finite-dimensional module with a nontrivial endomorphism `t` has a
`t`-stable proper submodule maximal among the `t`-stable proper ones; the
quotient is `t`-irreducible. -/
theorem exists_max_stable_proper {W : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] {t : W →ₗ[ℂ] W} (hne : Nontrivial W) :
    ∃ M : Submodule ℂ W, (∀ x ∈ M, t x ∈ M) ∧ M ≠ ⊤ ∧
      ∀ N : Submodule ℂ W, (∀ x ∈ N, t x ∈ N) → M ≤ N → N ≠ M → N = ⊤ := by
  classical
  have hd : ∃ c : ℕ, ∃ M : Submodule ℂ W, (∀ x ∈ M, t x ∈ M) ∧ M ≠ ⊤ ∧
      Module.finrank ℂ (W ⧸ M) = c := by
    refine ⟨Module.finrank ℂ W, ⊥, ?_, bot_ne_top, ?_⟩
    · intro x hx
      have hx0 : x = 0 := (Submodule.mem_bot ℂ).mp hx
      subst hx0
      simp
    · rw [Submodule.finrank_quotient, finrank_bot, Nat.sub_zero]
  obtain ⟨M₀, hM₀stab, hM₀t, hM₀d⟩ := Nat.find_spec hd
  refine ⟨M₀, hM₀stab, hM₀t, fun N hNstab hNM hNne => ?_⟩
  have hfinN : Module.finrank ℂ M₀ < Module.finrank ℂ N := by
    by_contra hcon
    exact absurd (Submodule.eq_of_le_of_finrank_le hNM (Nat.not_lt.mp hcon)).symm hNne
  have hNW : Module.finrank ℂ N ≤ Module.finrank ℂ W :=
    Submodule.finrank_le N
  have hcodN : Module.finrank ℂ (W ⧸ N) < Nat.find hd := by
    rw [← hM₀d, Submodule.finrank_quotient, Submodule.finrank_quotient]
    omega
  by_cases hNtop : N = ⊤
  · exact hNtop
  · exact absurd ⟨N, hNstab, hNtop, rfl⟩ (Nat.find_min hd hcodN)

/-- Maximal proper submodule among ALL proper submodules (no stability
constraint): its quotient has no intermediate submodules at all, i.e. the
interval `[⊥, M]` is simple in the full lattice sense - the form required by
`sl2_sat_of_irred`. -/
theorem exists_max_proper {W : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (hne : Nontrivial W) :
    ∃ M : Submodule ℂ W, M ≠ ⊤ ∧
      ∀ N : Submodule ℂ W, M ≤ N → N ≠ M → N = ⊤ := by
  classical
  have hd : ∃ c : ℕ, ∃ M : Submodule ℂ W, M ≠ ⊤ ∧
      Module.finrank ℂ (W ⧸ M) = c := by
    refine ⟨Module.finrank ℂ W, ⊥, bot_ne_top, ?_⟩
    rw [Submodule.finrank_quotient, finrank_bot, Nat.sub_zero]
  obtain ⟨M₀, hM₀t, hM₀d⟩ := Nat.find_spec hd
  refine ⟨M₀, hM₀t, fun N hNM hNne => ?_⟩
  have hfinN : Module.finrank ℂ M₀ < Module.finrank ℂ N := by
    by_contra hcon
    exact hNne (Submodule.eq_of_le_of_finrank_le hNM (Nat.not_lt.mp hcon)).symm
  have hNW : Module.finrank ℂ N ≤ Module.finrank ℂ W :=
    Submodule.finrank_le N
  have hcodN : Module.finrank ℂ (W ⧸ N) < Nat.find hd := by
    rw [← hM₀d, Submodule.finrank_quotient, Submodule.finrank_quotient]
    omega
  by_cases hNtop : N = ⊤
  · exact hNtop
  · exact absurd ⟨N, hNtop, rfl⟩ (Nat.find_min hd hcodN)

/-- Chain transitivity: a step-monomotone family of submodules is globally
monotone. (Bookkeeping helper for the saturated-flag assembly.) -/
theorem sl2_flag_chain {F : ℕ → Submodule ℂ W}
    (hmono : ∀ i, F i ≤ F (i + 1)) : ∀ i j, i ≤ j → F i ≤ F j := by
  intro i j hij
  induction j with
  | zero =>
    have hi0 : i = 0 := Nat.le_zero.mp hij
    rw [hi0]
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 1) with h | h
    · have hle : i ≤ j := by omega
      exact le_trans (ih hle) (hmono j)
    · rw [show i = j + 1 from le_antisymm hij h]

/-- Weight filter: a nonzero `h`-eigenvector of weight `ν` lying in the span
of an independent family of `h`-weight vectors with weights `μ k` has `ν = μ k`
for some index. The key saturation tool for the flag verification. -/
theorem sl2_weight_filter {N : ℕ} {v : Fin N → W}
    (hindep : LinearIndependent ℂ v) {μ : Fin N → ℂ}
    (hw : ∀ k : Fin N, h (v k) = μ k • (v k))
    {x : W} {ν : ℂ} (hx : h x = ν • x) (hne : x ≠ 0)
    (hspan : x ∈ Submodule.span ℂ (Set.range v)) :
    ∃ k : Fin N, ν = μ k := by
  by_contra hcontra
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (R := ℂ)).mp hspan
  have hL : h x = ∑ k, (μ k * c k) • v k := by
    rw [← hc, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, hw k, smul_smul, mul_comm]
  have hR : ν • x = ∑ k, (ν * c k) • v k := by
    rw [← hc, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_smul]
  have hsum0 : ∑ k, ((μ k - ν) * c k) • v k = 0 := by
    have hsplit : ∑ k, ((μ k - ν) * c k) • v k
        = ∑ k, (μ k * c k) • v k - ∑ k, (ν * c k) • v k := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← sub_smul]
      module
    rw [hsplit, ← hL, hx, hR, sub_self]
  have hall0 : ∀ k : Fin N, (μ k - ν) * c k = 0 := fun k =>
    (Fintype.linearIndependent_iff).mp hindep
      (fun k => (μ k - ν) * c k) hsum0 k
  have hcall0 : ∀ k : Fin N, c k = 0 := by
    intro k
    rcases mul_eq_zero.mp (hall0 k) with h1 | h2
    · exact absurd (Exists.intro k (sub_eq_zero.mp h1).symm) hcontra
    · exact h2
  apply hne
  rw [← hc]
  have hz : ∑ k, c k • v k = ∑ _k : Fin N, (0 : W) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hcall0 k, zero_smul]
  rw [hz]
  simp

set_option maxHeartbeats 600000 in
/-- `f` is injective on the low string layers: on the span of `f^k u` with
`k <= i` (where every `f^[k] u` is nonzero, e.g. inside the nonzero range of
a string of length `N > i`), `f` has trivial kernel. -/
theorem sl2_string_f_inj_on_low (r : Sl2Rels e f h) {u : W} {lam : ℂ}
    (hw : h u = lam • u) (hnon : ∀ k : ℕ, (f^[k]) u ≠ 0)
    (i : ℕ) {x : W}
    (hx : x ∈ Submodule.span ℂ
      (Set.range fun k : Fin (i + 1) => (f^[(k : ℕ)]) u))
    (hfx : f x = 0) : x = 0 := by
  have hindep0 : LinearIndependent ℂ (fun k : ℕ => (f^[k]) u) :=
    sl2_string_linearIndependent e f h r hw hnon
  have hindep : LinearIndependent ℂ
      (fun k : Fin (i + 1) => (f^[(k : ℕ)]) u) :=
    hindep0.comp (fun k : Fin (i + 1) => (k : ℕ)) Fin.val_injective
  have hindep1 : LinearIndependent ℂ
      (fun k : Fin (i + 1) => (f^[(k + 1 : ℕ)]) u) :=
    hindep0.comp (fun k : Fin (i + 1) => (k + 1 : ℕ))
      (fun a b hab => by
        dsimp only at hab
        exact Fin.val_injective (by omega))
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (R := ℂ)).mp hx
  have hfx0 : f x = ∑ k, c k • ((f^[(k + 1 : ℕ)]) u) := by
    conv_lhs => rw [← hc, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul]
    congr 1
    exact (Function.iterate_succ_apply' f (k : ℕ) u).symm
  have hall0 : ∀ k : Fin (i + 1), c k = 0 := fun k =>
    (Fintype.linearIndependent_iff).mp hindep1 (fun k => c k) (by
      rw [← hfx0, hfx]) k
  have hxzero : x = 0 := by
    rw [← hc]
    have hz : ∑ k, c k • ((f^[(k : ℕ)]) u) = ∑ _k : Fin (i + 1), (0 : W) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hall0 k, zero_smul]
    rw [hz]
    simp
  exact hxzero

/-- Irreducibility characterization: a nonzero `e`/`f`-stable irreducible
submodule containing a maximal vector `u'` is exactly the string module of
`u'`. (The factor-classification cornerstone for the composition-series
route.) -/
theorem sl2_irred_stringSpan {_e f : Module.End ℂ W} {p : Submodule ℂ W}
    (hpf : ∀ x ∈ p, f x ∈ p)
    (hirr : ∀ q : Submodule ℂ W, q ≠ ⊥ → q ≤ p → q = p)
    {u' : W} (hu'p : u' ∈ p) (hu'ne : u' ≠ 0) :
    p = stringSpan f u' := by
  have hfstr : ∀ k : ℕ, (f^[k]) u' ∈ p := by
    intro k
    induction k with
    | zero => simpa using hu'p
    | succ k ih => rw [Function.iterate_succ_apply']; exact hpf _ ih
  have hle : stringSpan f u' ≤ p := by
    rw [stringSpan]
    refine Submodule.span_le.mpr ?_
    rintro y ⟨k, rfl⟩
    exact hfstr k
  have hne : stringSpan f u' ≠ ⊥ := by
    intro hbot
    have hm : u' ∈ stringSpan f u' := by
      rw [stringSpan]
      refine Submodule.subset_span ?_
      exact ⟨0, rfl⟩
    rw [hbot] at hm
    exact hu'ne ((Submodule.mem_bot ℂ).mp hm)
  exact (hirr (stringSpan f u') hne hle).symm

/-! ### Composition flags (pure lattice theory) and the injectivity bridge

The quotient-free replacement of the composition-series induction: levels,
stability, saturation and simplicity all live in the submodule lattice of `W`,
with no quotient module ever formed. -/

/-- One-point flag on a zero module (base-case helper for the composition-flag
construction). -/
theorem exists_trivial_flag {W : Type*} [AddCommGroup W] [Module ℂ W]
    (h0 : ∀ x : W, x = 0) :
    ∃ (n : ℕ) (F : ℕ → Submodule ℂ W), F 0 = ⊥ ∧ F n = ⊤ ∧
      (∀ i, F i ≤ F (i + 1)) ∧
      (∀ i, ∀ r : Submodule ℂ W, F i ≤ r → r ≤ F (i + 1) → r = F i ∨ r = F (i + 1)) := by
  refine ⟨0, fun _ => (⊥ : Submodule ℂ W), rfl, ?_, ?_, ?_⟩
  · have heq : (⊥ : Submodule ℂ W) = ⊤ := by
      ext x
      simp [h0 x]
    exact heq
  · exact fun _ => bot_le
  · intro _i r _ hrl
    exact Or.inl (le_antisymm hrl bot_le)

/-- Composition flag, auxiliary form with a dimension bound for the strong
induction (the module ranges over all finite-dimensional `ℂ`-modules of
dimension at most `k`). -/
theorem exists_composition_flag_aux (k : ℕ) :
    ∀ {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W],
      Module.finrank ℂ W ≤ k →
      ∃ (n : ℕ) (F : ℕ → Submodule ℂ W), F 0 = ⊥ ∧ F n = ⊤ ∧
        (∀ i, F i ≤ F (i + 1)) ∧
        (∀ i, ∀ r : Submodule ℂ W, F i ≤ r → r ≤ F (i + 1) → r = F i ∨ r = F (i + 1)) := by
  induction k with
  | zero =>
    intro W _ _ _ hk
    exact exists_trivial_flag (finrank_zero_iff_forall_zero.mp (Nat.le_zero.mp hk))
  | succ k ih =>
    intro W _ _ _ hk
    by_cases hW0 : ∀ x : W, x = 0
    · exact exists_trivial_flag hW0
    · have hne : Nontrivial W := by
        by_contra hcon
        exact hW0 fun x => Classical.byContradiction fun hx => hcon ⟨x, 0, hx⟩
      obtain ⟨M₀, hM₀t, hmax⟩ := exists_max_proper hne
      have hM₀lt : Module.finrank ℂ ↥M₀ < Module.finrank ℂ W := Submodule.finrank_lt hM₀t
      have hM₀k : Module.finrank ℂ ↥M₀ ≤ k := by omega
      obtain ⟨n₀, G, hG0, hGn, hGmono, hGsimp⟩ := ih hM₀k
      refine ⟨n₀ + 2, fun i =>
        if h : i ≤ n₀ then Submodule.map M₀.subtype (G i)
        else if h : i = n₀ + 1 then M₀ else ⊤, ?_, ?_, ?_, ?_⟩
      · simp only [dite_eq_left (Nat.zero_le n₀), hG0, Submodule.map_bot]
      · simp only [dite_eq_right (show ¬(n₀ + 2 ≤ n₀) by omega),
          dite_eq_right (show ¬(n₀ + 2 = n₀ + 1) by omega)]
      · intro i
        rcases Nat.lt_trichotomy i (n₀ + 1) with h | h | h
        · by_cases h2 : i + 1 ≤ n₀
          · have h1 : i ≤ n₀ := by omega
            simp only [dite_eq_left h1, dite_eq_left h2]
            exact Submodule.map_mono (hGmono i)
          · have hie : i = n₀ := by omega
            rw [hie]
            simp only [dite_eq_left (Nat.le_refl n₀),
              dite_eq_right (show ¬(n₀ + 1 ≤ n₀) by omega),
              dite_eq_left trivial]
            rw [hGn, Submodule.map_subtype_top]
        · subst h
          simp only [dite_eq_right (show ¬(n₀ + 1 ≤ n₀) by omega),
            dite_eq_left trivial,
            dite_eq_right (show ¬(n₀ + 2 ≤ n₀) by omega),
            dite_eq_right (show ¬(n₀ + 2 = n₀ + 1) by omega)]
          exact le_top
        · simp only [dite_eq_right (show ¬(i ≤ n₀) by omega),
            dite_eq_right (show ¬(i = n₀ + 1) by omega),
            dite_eq_right (show ¬(i + 1 ≤ n₀) by omega),
            dite_eq_right (show ¬(i + 1 = n₀ + 1) by omega)]
          exact le_refl ⊤
      · intro i r hleft hright
        rcases Nat.lt_trichotomy i (n₀ + 1) with h | h | h
        · by_cases h2 : i + 1 ≤ n₀
          · have h1 : i ≤ n₀ := by omega
            simp only [dite_eq_left h1, dite_eq_left h2] at hleft hright ⊢
            have hsubM : r ≤ M₀ := le_trans hright (Submodule.map_subtype_le M₀ (G (i + 1)))
            have hinj : Function.Injective (M₀.subtype : ↥M₀ → W) :=
              fun a b hab => Subtype.ext hab
            have hrM : r = Submodule.map M₀.subtype (Submodule.comap M₀.subtype r) := by
              rw [Submodule.map_comap_subtype, inf_of_le_right hsubM]
            have hclg : G i ≤ Submodule.comap M₀.subtype r := by
              rw [← Submodule.comap_map_eq_of_injective hinj (G i)]
              exact Submodule.comap_mono hleft
            have hcle : Submodule.comap M₀.subtype r ≤ G (i + 1) := by
              rw [← Submodule.comap_map_eq_of_injective hinj (G (i + 1))]
              exact Submodule.comap_mono hright
            rcases hGsimp i (Submodule.comap M₀.subtype r) hclg hcle with heq | heq
            · exact Or.inl (hrM.trans (congrArg (Submodule.map M₀.subtype) heq))
            · exact Or.inr (hrM.trans (congrArg (Submodule.map M₀.subtype) heq))
          · have hie : i = n₀ := by omega
            rw [hie] at hleft hright ⊢
            simp only [dite_eq_left (Nat.le_refl n₀),
              dite_eq_right (show ¬(n₀ + 1 ≤ n₀) by omega),
              dite_eq_left trivial] at hleft hright ⊢
            rw [hGn, Submodule.map_subtype_top] at hleft ⊢
            exact Or.inl (le_antisymm hright hleft)
        · subst h
          simp only [dite_eq_right (show ¬(n₀ + 1 ≤ n₀) by omega),
            dite_eq_left trivial,
            dite_eq_right (show ¬(n₀ + 2 ≤ n₀) by omega),
            dite_eq_right (show ¬(n₀ + 2 = n₀ + 1) by omega)] at hleft ⊢
          by_cases hrM : r = M₀
          · exact Or.inl hrM
          · exact Or.inr (hmax r hleft hrM)
        · simp only [dite_eq_right (show ¬(i ≤ n₀) by omega),
            dite_eq_right (show ¬(i = n₀ + 1) by omega),
            dite_eq_right (show ¬(i + 1 ≤ n₀) by omega),
            dite_eq_right (show ¬(i + 1 = n₀ + 1) by omega)] at hleft hright ⊢
          exact Or.inr (le_antisymm hright hleft)

/-- Composition flag (pure lattice theory, independent of any operator): every
finite-dimensional `ℂ`-module admits a finite flag `⊥ = F 0 ≤ F 1 ≤ ⋯ ≤ F n = ⊤`
whose every step `[F i, F (i+1)]` has no intermediate submodule - a composition
series in submodule-lattice form, with no quotient module formed. Levelwise
operator-stability is deliberately not asserted here: in the applications it is
supplied by the applied (weight-filtration) flag construction. -/
theorem exists_composition_flag {W : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] :
    ∃ (n : ℕ) (F : ℕ → Submodule ℂ W), F 0 = ⊥ ∧ F n = ⊤ ∧
      (∀ i, F i ≤ F (i + 1)) ∧
      (∀ i, ∀ r : Submodule ℂ W, F i ≤ r → r ≤ F (i + 1) → r = F i ∨ r = F (i + 1)) :=
  exists_composition_flag_aux (Module.finrank ℂ W) (le_refl (Module.finrank ℂ W))

/-- Injectivity through irreducible steps: for a flag `⊥ = F 0 ≤ ⋯ ≤ F n = ⊤`
whose every step is lattice-simple, every level is `t`-stable, and `t` acts
nontrivially on every step (some vector of the next level leaves the current
level under `t`), the operator `t` is injective on the whole space. Schur
saturation (`sl2_sat_of_irred`) converts each nontrivial simple step into the
stepwise saturation consumed by `sl2_flag_inj`. -/
theorem sl2_flag_inj_of_irred_steps {t : W →ₗ[ℂ] W} {F : ℕ → Submodule ℂ W} {n : ℕ}
    (hbot : F 0 = ⊥) (htop : F n = ⊤)
    (hmono : ∀ i, F i ≤ F (i + 1))
    (hstab : ∀ i, ∀ x ∈ F i, t x ∈ F i)
    (hirr : ∀ i, ∀ r : Submodule ℂ W, F i ≤ r → r ≤ F (i + 1) → r = F i ∨ r = F (i + 1))
    (hnon : ∀ i, ∃ x ∈ F (i + 1), t x ∉ F i) :
    Function.Injective t := by
  have hsat : ∀ i, ∀ x ∈ F (i + 1), t x ∈ F i → x ∈ F i := fun i x hx htx =>
    sl2_sat_of_irred (hmono i) (hstab i) (hirr i) (hnon i) hx htx
  have hker : ∀ x ∈ F n, t x = 0 → x = 0 := sl2_flag_inj F n hbot hsat
  intro x y hxy
  have hsub : t (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  have h0 : x - y = 0 := hker (x - y) (by rw [htop]; exact Submodule.mem_top) hsub
  exact sub_eq_zero.mp h0

end Sl2Flag

end AffDich
