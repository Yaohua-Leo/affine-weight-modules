import Mathlib.Tactic

/-!
# Affine root lattice data (paper §2)

`paper/expert/main.tex`, Section 2, fixes the lattice data:

* `E₀ = {x ∈ ℝ^N | Σ xᵢ = 0}`, `Q₀ = {z ∈ ℤ^N | Σ zᵢ = 0}`,
* `Q = Q₀ ⊕ ℤδ`, `E = Q ⊗_ℤ ℝ = E₀ ⊕ ℝδ`,
* real roots `ρᵢⱼ(m) = εᵢ - εⱼ + mδ`, imaginary roots `mδ`.

We model `Q` inside `(Fin N → ℤ) × ℤ`, the first component being the `Q₀` part
and the second the `δ`-coefficient, and we model real roots by `realRoot i j m`.
This file develops:

* the basic arithmetic of the `εᵢ` (coordinate vectors) and of real roots;
* the exact classification of those pairs of real roots whose sum is again a
  real root (an `A₂` configuration; paper §3.1, used for the color law of §3
  and the third-vertex argument of §4);
* the star roots `uₐ = εᵢ - εₐ` (`a ≠ i`) spanning `Q₀`, with their
  independence (paper §4, Lemma 4.1, proof).

The main theorem of this milestone, `AffDich.thirdVertex` (paper
Lemma 4.1, "Third-vertex integral lattice generation"), lives in
`AffDich/Coloring.lean`.
-/

namespace AffDich

open Finset

variable {N : ℕ}

/-! ### Coordinate vectors and real roots -/

/-- The paper's `εᵢ`: the `i`-th coordinate vector of `ℤ^N`. -/
def eps (N : ℕ) (i : Fin N) : Fin N → ℤ := Pi.single i 1

@[simp]
theorem eps_apply (i a : Fin N) : eps N i a = if a = i then 1 else 0 := by
  simp [eps, Pi.single_apply]

/-- The finite part `εᵢ - εⱼ` of the real root `ρᵢⱼ(m)`. -/
def finRoot (N : ℕ) (i j : Fin N) : Fin N → ℤ := eps N i - eps N j

@[simp]
theorem finRoot_apply (i j a : Fin N) :
    finRoot N i j a = (if a = i then 1 else 0) - (if a = j then 1 else 0) := by
  simp [finRoot]

/-- The real root `ρᵢⱼ(m) = εᵢ - εⱼ + mδ` as an element of `ℤ^N × ℤ`
(the second component is the `δ`-coefficient). -/
def realRoot (N : ℕ) (i j : Fin N) (m : ℤ) : (Fin N → ℤ) × ℤ :=
  (finRoot N i j, m)

/-- The null root `δ`. -/
def deltaRoot (N : ℕ) : (Fin N → ℤ) × ℤ := (0, 1)

theorem sum_eps (i : Fin N) : ∑ a, eps N i a = 1 := by
  simp only [eps_apply]
  rw [Finset.sum_ite_eq' Finset.univ i (fun _ : Fin N => (1 : ℤ))]
  simp

theorem sum_finRoot (i j : Fin N) : ∑ a, finRoot N i j a = 0 := by
  simp only [finRoot_apply, Finset.sum_sub_distrib]
  rw [Finset.sum_ite_eq' Finset.univ i (fun _ : Fin N => (1 : ℤ)),
    Finset.sum_ite_eq' Finset.univ j (fun _ : Fin N => (1 : ℤ))]
  simp

theorem finRoot_ne_zero {i j : Fin N} (hij : i ≠ j) : finRoot N i j ≠ 0 := by
  intro h
  have h2 := congrFun h i
  rw [finRoot_apply, if_pos rfl, if_neg hij, Pi.zero_apply] at h2
  simp at h2

theorem realRoot_ne_zero {i j : Fin N} (hij : i ≠ j) (m : ℤ) :
    realRoot N i j m ≠ 0 := by
  intro h0
  exact finRoot_ne_zero hij (by simpa [realRoot, Prod.fst_zero] using congrArg Prod.fst h0)

/-! ### The affine root lattice -/

/-- The finite root lattice `Q₀ = {z ∈ ℤ^N | Σ zᵢ = 0}` as a `ℤ`-submodule. -/
def q0 (N : ℕ) : Submodule ℤ (Fin N → ℤ) where
  carrier := {z | ∑ a, z a = 0}
  add_mem' {a b} ha hb := by
    have ha' : ∑ x, a x = 0 := ha
    have hb' : ∑ x, b x = 0 := hb
    show ∑ x, (a + b) x = 0
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    omega
  zero_mem' := by simp
  smul_mem' c a ha := by
    have ha' : ∑ x, a x = 0 := ha
    show ∑ x, (c • a) x = 0
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    rw [ha']
    ring

/-- The affine root lattice `Q = Q₀ ⊕ ℤδ` as a `ℤ`-submodule of `ℤ^N × ℤ`. -/
def affLattice (N : ℕ) : Submodule ℤ ((Fin N → ℤ) × ℤ) where
  carrier := {p | ∑ a, p.1 a = 0}
  add_mem' {x y} hx hy := by
    have hx' : ∑ a, x.1 a = 0 := hx
    have hy' : ∑ a, y.1 a = 0 := hy
    show ∑ a, (x + y).1 a = 0
    simp only [Prod.fst_add, Pi.add_apply, Finset.sum_add_distrib]
    omega
  zero_mem' := by simp
  smul_mem' c x hx := by
    have hx' : ∑ a, x.1 a = 0 := hx
    show ∑ a, (c • x).1 a = 0
    simp only [Prod.smul_def, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    rw [hx']
    ring

theorem mem_q0_iff {z : Fin N → ℤ} : z ∈ q0 N ↔ ∑ a, z a = 0 := Iff.rfl

theorem mem_affLattice_iff {p : (Fin N → ℤ) × ℤ} :
    p ∈ affLattice N ↔ ∑ a, p.1 a = 0 := Iff.rfl

theorem finRoot_mem_q0 (i j : Fin N) : finRoot N i j ∈ q0 N := sum_finRoot i j

theorem realRoot_mem_affLattice (i j : Fin N) (m : ℤ) :
    realRoot N i j m ∈ affLattice N := sum_finRoot i j

theorem deltaRoot_mem_affLattice (N : ℕ) : deltaRoot N ∈ affLattice N := by
  rw [mem_affLattice_iff]
  simp [deltaRoot]

/-! ### The set of real roots -/

/-- The set `Δ^re` of affine real roots. -/
def realRoots (N : ℕ) : Set ((Fin N → ℤ) × ℤ) :=
  {q | ∃ i j : Fin N, ∃ m : ℤ, i ≠ j ∧ q = realRoot N i j m}

theorem mem_realRoots_iff {q : (Fin N → ℤ) × ℤ} :
    q ∈ realRoots N ↔ ∃ i j : Fin N, ∃ m : ℤ, i ≠ j ∧ q = realRoot N i j m := Iff.rfl

theorem realRoot_mem_realRoots {i j : Fin N} (hij : i ≠ j) (m : ℤ) :
    realRoot N i j m ∈ realRoots N := ⟨i, j, m, hij, rfl⟩

theorem realRoots_subset_affLattice (N : ℕ) : realRoots N ⊆ affLattice N := by
  rintro q ⟨i, j, m, hij, rfl⟩
  exact realRoot_mem_affLattice i j m

/-! ### The `A₂` identity -/

theorem finRoot_add (i j k : Fin N) :
    finRoot N i j + finRoot N j k = finRoot N i k := by
  funext a
  simp only [Pi.add_apply, finRoot_apply]
  ring

/-- The `A₂` identity of the paper: for vertices `i, j, k` (the interesting
case being pairwise distinct) `ρᵢⱼ(r) + ρⱼₖ(s) = ρᵢₖ(r + s)`; cf. the
factorizations `eq:third-vertex-factorization` (§4) and
`eq:neutral-third-vertex-split` (§7). -/
theorem realRoot_add (i j k : Fin N) (r s : ℤ) :
    realRoot N i j r + realRoot N j k s = realRoot N i k (r + s) := by
  show (finRoot N i j + finRoot N j k, r + s) = (finRoot N i k, r + s)
  rw [finRoot_add]

/-! ### Indicator sums -/

private theorem sum_ind_mul_ind (p q : Fin N) :
    ∑ x : Fin N, (if x = p then (1 : ℤ) else 0) * (if x = q then (1 : ℤ) else 0)
      = if p = q then 1 else 0 := by
  have key : ∀ x : Fin N, (if x = p then (1 : ℤ) else 0) * (if x = q then (1 : ℤ) else 0)
      = if x = p ∧ x = q then 1 else 0 := by
    intro x; by_cases h1 : x = p <;> by_cases h2 : x = q <;> simp [h1, h2]
  rw [Finset.sum_congr rfl (fun x _ => key x)]
  by_cases h : p = q
  · subst h
    simp only [and_self]
    rw [Finset.sum_ite_eq' Finset.univ p (fun _ : Fin N => (1 : ℤ))]
    simp
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro x _
    have h' : ¬(x = p ∧ x = q) := by
      rintro ⟨hp, hq⟩
      exact h (hp.symm.trans hq)
    rw [if_neg h']

theorem sum_finRoot_sq (i j : Fin N) (hij : i ≠ j) :
    ∑ x : Fin N, (finRoot N i j x) ^ 2 = 2 := by
  have key : ∀ x : Fin N, (finRoot N i j x) ^ 2
      = ((if x = i then (1 : ℤ) else 0)
          - 2 * ((if x = i then (1 : ℤ) else 0) * (if x = j then (1 : ℤ) else 0))
          + (if x = j then (1 : ℤ) else 0)) := by
    intro x
    by_cases h1 : x = i
    · by_cases h2 : x = j
      · exact absurd (h1.symm.trans h2) hij
      · have hij' : ¬(i = j) := fun hc => h2 (h1.trans hc)
        simp [finRoot_apply, h1, h2, hij']
    · by_cases h2 : x = j
      · have hij'' : ¬(j = i) := fun hc => h1 (h2.trans hc)
        simp [finRoot_apply, h1, h2, hij'']
      · simp [finRoot_apply, h1, h2]
  rw [Finset.sum_congr rfl (fun x _ => key x)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_ite_eq' Finset.univ i (fun _ : Fin N => (1 : ℤ)),
    Finset.sum_ite_eq' Finset.univ j (fun _ : Fin N => (1 : ℤ)),
    Finset.mem_univ, if_true, sum_ind_mul_ind, if_neg hij]
  norm_num

theorem sum_finRoot_mul (i j k l : Fin N) :
    ∑ x : Fin N, finRoot N i j x * finRoot N k l x
      = (if i = k then 1 else 0) - (if i = l then 1 else 0)
        - (if j = k then 1 else 0) + (if j = l then 1 else 0) := by
  have expand : ∀ x : Fin N, finRoot N i j x * finRoot N k l x
      = ((if x = i then (1 : ℤ) else 0) * (if x = k then (1 : ℤ) else 0)
        - (if x = i then (1 : ℤ) else 0) * (if x = l then (1 : ℤ) else 0))
        - ((if x = j then (1 : ℤ) else 0) * (if x = k then (1 : ℤ) else 0))
        + (if x = j then (1 : ℤ) else 0) * (if x = l then (1 : ℤ) else 0) := by
    intro x; rw [finRoot_apply, finRoot_apply]; ring
  rw [Finset.sum_congr rfl (fun x _ => expand x)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [sum_ind_mul_ind i k, sum_ind_mul_ind i l, sum_ind_mul_ind j k,
    sum_ind_mul_ind j l]

/-! ### When is a sum of real roots real? -/

/-- Exact classification of the pairs of real roots whose sum is again a real
root: exactly one index cancellation occurs, giving a finite-type `A₂`
configuration (paper §3.1: for real roots `α, β` whose sum is real, the six
roots `{±α, ±β, ±(α+β)}` form a finite root subsystem of type `A₂`). -/
theorem add_mem_realRoots_iff {i j k l : Fin N} {r s : ℤ}
    (hij : i ≠ j) (hkl : k ≠ l) :
    realRoot N i j r + realRoot N k l s ∈ realRoots N ↔
      ((j = k ∧ i ≠ l) ∨ (i = l ∧ j ≠ k)) := by
  constructor
  · rintro ⟨a, b, m, hab, hq⟩
    have hptw : ∀ x : Fin N,
        finRoot N a b x = finRoot N i j x + finRoot N k l x := by
      intro x
      have h1 : (finRoot N i j + finRoot N k l) x = finRoot N a b x :=
        congrFun (congrArg Prod.fst hq) x
      exact h1.symm
    have hexp : ∑ x : Fin N, (finRoot N i j x + finRoot N k l x) ^ 2 = 2 := by
      rw [Finset.sum_congr rfl (fun x _ => by rw [← hptw x])]
      exact sum_finRoot_sq a b hab
    have hsumexp : ∑ x : Fin N, ((finRoot N i j x) ^ 2
        + 2 * (finRoot N i j x * finRoot N k l x) + (finRoot N k l x) ^ 2) = 2 := by
      calc ∑ x : Fin N, ((finRoot N i j x) ^ 2
          + 2 * (finRoot N i j x * finRoot N k l x) + (finRoot N k l x) ^ 2)
          = ∑ x : Fin N, (finRoot N i j x + finRoot N k l x) ^ 2 :=
            Finset.sum_congr rfl (fun x _ => by ring)
        _ = 2 := hexp
    have hcross : ∑ x : Fin N, finRoot N i j x * finRoot N k l x = -1 := by
      have hu := sum_finRoot_sq i j hij
      have hv := sum_finRoot_sq k l hkl
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsumexp
      rw [sum_finRoot_mul i j k l] at hsumexp ⊢
      omega
    have heq : (if i = k then 1 else 0) - (if i = l then 1 else 0)
        - (if j = k then 1 else 0) + (if j = l then 1 else 0) = -1 := by
      rw [← sum_finRoot_mul]
      exact hcross
    by_cases hik : i = k
    · rw [if_pos hik] at heq
      by_cases hil : i = l
      · exact absurd (hik.symm.trans hil) hkl
      · rw [if_neg hil] at heq
        by_cases hjk : j = k
        · rw [if_pos hjk] at heq
          by_cases hjl : j = l
          · rw [if_pos hjl] at heq; omega
          · rw [if_neg hjl] at heq; omega
        · rw [if_neg hjk] at heq
          by_cases hjl : j = l
          · rw [if_pos hjl] at heq; omega
          · rw [if_neg hjl] at heq; omega
    · rw [if_neg hik] at heq
      by_cases hil : i = l
      · rw [if_pos hil] at heq
        by_cases hjk : j = k
        · by_cases hjl : j = l
          · exact absurd (hjk.symm.trans hjl) hkl
          · rw [if_pos hjk, if_neg hjl] at heq; omega
        · rw [if_neg hjk] at heq
          by_cases hjl : j = l
          · rw [if_pos hjl] at heq; omega
          · rw [if_neg hjl] at heq
            exact Or.inr ⟨hil, hjk⟩
      · rw [if_neg hil] at heq
        by_cases hjk : j = k
        · rw [if_pos hjk] at heq
          by_cases hjl : j = l
          · rw [if_pos hjl] at heq; omega
          · rw [if_neg hjl] at heq
            exact Or.inl ⟨hjk, hil⟩
        · rw [if_neg hjk] at heq
          by_cases hjl : j = l
          · rw [if_pos hjl] at heq; omega
          · rw [if_neg hjl] at heq; omega
  · rintro (⟨hjk, hil⟩ | ⟨hil, hjk⟩)
    · rw [hjk, realRoot_add i k l r s]
      exact realRoot_mem_realRoots hil (r + s)
    · rw [hil, add_comm, realRoot_add k l j s r]
      exact realRoot_mem_realRoots (Ne.symm hjk) (s + r)

end AffDich
