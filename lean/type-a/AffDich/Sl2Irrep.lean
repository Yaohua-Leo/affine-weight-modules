import AffDich.Sl2String

/-!
# Simplicity of the string module L(λ) (groundwork for Lemma 5.2's injectivity)

Abstract development, continuing M22 (`Sl2String`): let `u ≠ 0` be a maximal
vector (`e u = 0`) of `h`-weight `lam`, with terminating `f`-string of length
`N` (least index; all shorter iterates nonzero) — the data extracted from a
finitely spanned cyclic module.  Then:

* `sl2_master_epow_fpow` — the raised master formula
  `e^j (f^j u) = (∏ t < j, (t+1)(lam - t)) • u`;
* `sl2_stringSpan_simple` — the string module `stringSpan f u` is **simple**:
  every nonzero `e f h`-stable submodule `p ≤ stringSpan f u` equals it.

Proof route (registry-authored, elementary): a nonzero `x ∈ p` expands over
the string family `f^k u` (`k < N`); taking the largest index `j` with a
nonzero coefficient, the maximality of `u` kills all lower-index terms of
`e^j x` (via `e^(j-k) u = 0`) while the `j`-term is
`c_j (∏ t < j, (t+1)(lam - t)) • u ≠ 0` — so `u ∈ p`, and `p` is `f`-stable.

**Honest boundary**: this is the elementary substitute for the irreducible
module `L(λ)` of the paper's Lemma 5.2 proof (l. 1044–1052), which uses
complete reducibility; the composition-series step (lifting the simplicity to
the injectivity of `f^r` on the whole weight space and the reflected weight
`s_γ μ ∈ Supp V`) is future work.
-/

namespace AffDich

section Sl2Irrep

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- Iterates of `e` beyond the first kill a maximal vector's images:
`1 ≤ s → e^[s] u = 0` when `e u = 0`. -/
theorem sl2_e_pow_max_zero (e : Module.End ℂ W) {u : W} (hue : e u = 0)
    (s : ℕ) (hs : 1 ≤ s) : (e^[s]) u = 0 := by
  induction s with
  | zero => omega
  | succ s ih =>
    by_cases hs0 : s = 0
    · rw [hs0, Function.iterate_one]; exact hue
    · rw [Function.iterate_succ_apply', ih (by omega), map_zero]

/-- `g` commutes with its own iterates. -/
theorem sl2_iterate_comm_apply (g : Module.End ℂ W) (k : ℕ) :
    ∀ (y : W), g ((g^[k]) y) = (g^[k]) (g y) := by
  induction k with
  | zero => intro y; simp
  | succ k ih =>
    intro y
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact ih (g y)

/-- Iterates of a linear endomorphism commute with scalar multiplication. -/
theorem sl2_iterate_smul (g : Module.End ℂ W) (c : ℂ) :
    ∀ (x : W) (k : ℕ), (g^[k]) (c • x) = c • (g^[k]) x := by
  intro x k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, map_smul, Function.iterate_succ_apply,
      sl2_iterate_comm_apply g k x]

/-- Iterates of a linear endomorphism distribute over finite sums. -/
theorem sl2_iterate_sum (g : Module.End ℂ W) {ι : Type*} [Fintype ι]
    (t : ι → W) (k : ℕ) : (g^[k]) (∑ i, t i) = ∑ i, (g^[k]) (t i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    exact Finset.sum_congr rfl fun i _ =>
      (Function.iterate_succ_apply' g k (t i)).symm

/-- **Raised master formula**: for a maximal vector `u` of weight `lam`,
`e^[j] (f^[j] u) = (∏ t < j, (t+1)(lam - t)) • u`. -/
theorem sl2_master_epow_fpow (e f h : Module.End ℂ W) (r : Sl2Rels e f h)
    {u : W} {lam : ℂ} (hu : h u = lam • u) (hue : e u = 0) (j : ℕ) :
    (e^[j]) ((f^[j]) u)
      = (∏ t ∈ Finset.range j, (((t + 1 : ℕ) : ℂ) * (lam - (t : ℂ)))) • u := by
  induction j with
  | zero => simp
  | succ q ih =>
    rw [Function.iterate_succ_apply e q, sl2_master_max e f h r hu hue q,
      sl2_iterate_smul e (↑(q + 1) * (lam - ↑q)) (f^[q] u) q, ih,
      Finset.prod_range_succ]
    module

/-- Least termination data of a maximal vector's string (extracted once from
M22's termination + integrality). -/
theorem sl2_maximal_least (e f h : Module.End ℂ W) (r : Sl2Rels e f h)
    {u : W} {lam : ℂ} (hu : h u = lam • u) (hue : e u = 0) (hne : u ≠ 0)
    (S : Finset W)
    (hspan : ∀ a : ℕ, (f^[a]) u ∈ Submodule.span ℂ (S : Set W)) :
    ∃ N : ℕ, 1 ≤ N ∧ (∀ k : ℕ, k < N → (f^[k]) u ≠ 0)
      ∧ (∀ k : ℕ, N ≤ k → (f^[k]) u = 0) ∧ lam = ((N - 1 : ℕ) : ℂ) := by
  classical
  obtain ⟨N, hN1, hN0⟩ := sl2_string_terminates e f h r hu hne S hspan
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
  set j : ℕ := N - 1 with hjdef
  have hjeq : N = j + 1 := by omega
  have hmaster := sl2_master_max e f h r hu hue j
  have h0j : (f^[j + 1]) u = 0 := by rw [← hjeq]; exact h0
  rw [h0j, map_zero] at hmaster
  have hne' : (f^[j]) u ≠ 0 := by
    by_cases hj0 : j = 0
    · rw [hj0, Function.iterate_zero_apply]; exact hne
    · exact hmin j (Nat.pos_of_ne_zero hj0) (by omega)
  have hcoeff : ((((j + 1 : ℕ) : ℂ)) * (lam - ((j : ℕ) : ℂ))) = 0 := by
    rcases smul_eq_zero.mp hmaster.symm with h | h
    · exact h
    · exact absurd h hne'
  have hJne : ((((j + 1 : ℕ) : ℂ)) ≠ 0) := by
    rw [Nat.cast_ne_zero]
    omega
  refine ⟨N, h1, ?_, ?_, ?_⟩
  · intro k hk
    by_cases hk0 : k = 0
    · rw [hk0, Function.iterate_zero_apply]; exact hne
    · exact hmin k (by omega) (by omega)
  · intro k hk
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + N := ⟨k - N, by omega⟩
    rw [Function.iterate_add_apply, h0, sl2_iterate_zero f k']
  · have hlam : lam - ((j : ℕ) : ℂ) = 0 := by
      rcases mul_eq_zero.mp hcoeff with h | h
      · exact absurd h hJne
      · exact h
    exact sub_eq_zero.mp hlam

/-- The string module spanned by the `f`-string of a maximal vector. -/
def stringSpan (f : Module.End ℂ W) (u : W) : Submodule ℂ W :=
  Submodule.span ℂ (Set.range fun k : ℕ => (f^[k]) u)

/-- **Simplicity of the string module**: every nonzero `e f h`-stable
submodule of `stringSpan f u` equals it (the elementary substitute for the
irreducible `L(λ)` of the paper's Lemma 5.2 proof). -/
theorem sl2_stringSpan_simple (e f h : Module.End ℂ W) (r : Sl2Rels e f h)
    {u : W} {lam : ℂ} (hu : h u = lam • u) (hue : e u = 0) (hne : u ≠ 0)
    (S : Finset W)
    (hspan : ∀ a : ℕ, (f^[a]) u ∈ Submodule.span ℂ (S : Set W))
    (p : Submodule ℂ W) (hle : p ≤ stringSpan f u)
    (hpe : ∀ x ∈ p, e x ∈ p) (hpf : ∀ x ∈ p, f x ∈ p)
    (hpne : p ≠ ⊥) :
    p = stringSpan f u := by
  classical
  obtain ⟨N, hN1, hnonz, hzer, hlam⟩ :=
    sl2_maximal_least e f h r hu hue hne S hspan
  obtain ⟨x, hx0, hxne⟩ : ∃ x : W, x ∈ p ∧ x ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hpne ((Submodule.eq_bot_iff p).mpr fun y hy => hc y hy)
  have hspaneq : Submodule.span ℂ (Set.range fun k : Fin N => (f^[(k : ℕ)]) u)
      = stringSpan f u := by
    refine le_antisymm ?_ ?_
    · rw [stringSpan]
      refine Submodule.span_le.mpr ?_
      intro y hy
      obtain ⟨k, rfl⟩ := Set.mem_range.mp hy
      by_cases hk : k < N
      · exact Submodule.subset_span (Set.mem_range.mpr ⟨(k : ℕ), rfl⟩)
      · rw [hzer k (by omega)]
        exact Submodule.zero_mem _
    · refine Submodule.span_le.mpr ?_
      intro y hy
      obtain ⟨k, rfl⟩ := Set.mem_range.mp hy
      by_cases hk : k < N
      · exact Submodule.subset_span (Set.mem_range.mpr ⟨⟨k, hk⟩, rfl⟩)
      · rw [hzer k (by omega)]
        exact Submodule.zero_mem _
  have hxmem : x ∈ Submodule.span ℂ (Set.range fun k : Fin N => (f^[(k : ℕ)]) u) := by
    rw [hspaneq]
    exact hle hx0
  obtain ⟨c, hcsum⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hxmem
  have hsupp_ne : (Finset.univ.filter fun k : Fin N => c k ≠ 0).Nonempty := by
    by_contra hcempty
    apply hxne
    rw [← hcsum]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hck : c k = 0
    · rw [hck, zero_smul]
    · exact absurd ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hck⟩⟩ hcempty
  set j : Fin N := (Finset.univ.filter fun k : Fin N => c k ≠ 0).max' hsupp_ne with hj
  have hmemj : j ∈ Finset.univ.filter (fun k : Fin N => c k ≠ 0) :=
    hj ▸ Finset.max'_mem _ hsupp_ne
  have hcj : c j ≠ 0 := (Finset.mem_filter.mp hmemj).2
  have hjN : (j : ℕ) < N := j.isLt
  have hcollapse : e^[j] x = ((c j) * (∏ t ∈ Finset.range (j : ℕ),
      (((t + 1 : ℕ) : ℂ) * (lam - (t : ℂ))))) • u := by
    have hstep : e^[j] x = e^[j] (∑ k : Fin N, c k • (f^[(k : ℕ)]) u) := by
      rw [hcsum]
    have hzero : ∀ b : Fin N, b ≠ j → (e^[j]) (c b • (f^[(b : ℕ)]) u) = 0 := by
      intro b hb
      by_cases hbj : (b : ℕ) < (j : ℕ)
      · have hsplit : (e^[j]) (f^[b] u) = (e^[j - b]) ((e^[b]) (f^[b] u)) := by
          rw [show ((j : ℕ)) = (j : ℕ) - b + b from by omega,
            Function.iterate_add_apply, Nat.add_sub_cancel]
        rw [sl2_iterate_smul e (c b) (f^[b] u) j, hsplit,
          sl2_master_epow_fpow e f h r hu hue b,
          sl2_iterate_smul e (∏ t ∈ Finset.range b,
            (((t + 1 : ℕ) : ℂ) * (lam - (t : ℂ)))) u (j - b),
          sl2_e_pow_max_zero e hue (j - b) (by omega), smul_zero,
          smul_zero]
      · have hcb : c b = 0 := by
          by_contra hcb'
          have hmem : b ∈ Finset.univ.filter (fun k : Fin N => c k ≠ 0) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ b, hcb'⟩
          have hle : (b : ℕ) ≤ (j : ℕ) := by
            rw [hj]
            exact Finset.le_max' (Finset.univ.filter (fun k : Fin N => c k ≠ 0)) b hmem
          exact hb (Fin.ext (le_antisymm hle (Nat.le_of_not_gt hbj)))
        rw [hcb, zero_smul, sl2_iterate_zero]
    rw [hstep, sl2_iterate_sum e (fun k : Fin N => c k • (f^[(k : ℕ)]) u) j,
      Finset.sum_eq_single_of_mem j (Finset.mem_univ j)
        (fun b _ hb => hzero b hb),
      sl2_iterate_smul e (c j) (f^[j] u) j,
      sl2_master_epow_fpow e f h r hu hue j, smul_smul]
  have hprod : (∏ t ∈ Finset.range (j : ℕ),
      (((t + 1 : ℕ) : ℂ) * (lam - (t : ℂ)))) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun t ht => ?_
    have ht1 : ((t + 1 : ℕ) : ℂ) ≠ 0 := by
      rw [Nat.cast_ne_zero]
      omega
    have hlt : t < (j : ℕ) := Finset.mem_range.mp ht
    have ht2 : (lam - (t : ℂ)) ≠ 0 := by
      rw [hlam]
      have h1 : ((N - 1 : ℕ) : ℂ) - (t : ℂ) = (((N - 1 - t : ℕ)) : ℂ) := by
        rw [eq_comm, Nat.cast_sub (by omega)]
      rw [h1, Nat.cast_ne_zero]
      omega
    exact mul_ne_zero ht1 ht2
  have hnej : (c j) * (∏ t ∈ Finset.range (j : ℕ),
      (((t + 1 : ℕ) : ℂ) * (lam - (t : ℂ)))) ≠ 0 :=
    mul_ne_zero hcj hprod
  have hejx : ∀ s : ℕ, (e^[s]) x ∈ p := by
    intro s
    induction s with
    | zero => simpa using hx0
    | succ k ih => rw [Function.iterate_succ_apply']; exact hpe _ ih
  have hu_in_p : u ∈ p := by
    have huEq : u = ((c j) * (∏ t ∈ Finset.range (j : ℕ),
        (((t + 1 : ℕ) : ℂ) * (lam - (t : ℂ)))))⁻¹ • (e^[(j : ℕ)]) x := by
      rw [hcollapse, inv_smul_smul₀ hnej]
    rw [huEq]
    exact Submodule.smul_mem _ _ (hejx (j : ℕ))
  have hfgen : ∀ k : ℕ, (f^[k]) u ∈ p := by
    intro k
    induction k with
    | zero => simpa using hu_in_p
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hpf _ ih
  refine le_antisymm hle ?_
  rw [stringSpan]
  refine Submodule.span_le.mpr ?_
  intro y hy
  obtain ⟨k, rfl⟩ := Set.mem_range.mp hy
  exact hfgen k

end Sl2Irrep

end AffDich
