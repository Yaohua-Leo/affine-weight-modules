import AffDich.Lattice

/-!
# Colorings of the real roots and third-vertex generation (paper §3–§4)

Paper §3 equips a `ĝ`-module `W` with the disjoint exhaustive coloring
`Δ^re = F(W) ⊔ I(W)` (locally nilpotent vs injective real roots) satisfying
the color law, and §4 Lemma 4.1 (`lem:third-vertex-integral-lattice`) derives
from it that `ℤ I(V) = Q` whenever `N ≥ 3` and `I(V) ≠ ∅`.

The color law itself needs the affine Lie algebra (later milestone); this file
consumes it as an abstract hypothesis in its contrapositive form
(`eq:a2-color-contrapositive`), which is exactly how Lemma 4.1 uses it.

The supporting lattice facts (star roots `uₐ = εᵢ - εₐ` spanning `Q₀`, their
independence) are part of the proof of Lemma 4.1 in the paper and live here.
-/

namespace AffDich

open Finset

/-! ### Star roots span `Q₀` (paper §4, Lemma 4.1, proof) -/

/-- Expansion of a vector of `Q₀` in the star roots `uₐ = εᵢ - εₐ`: the paper's
`z = -∑_{a≠i} zₐ (εᵢ - εₐ)`. -/
theorem eq_neg_sum_finRoot (N : ℕ) (i : Fin N) {z : Fin N → ℤ} (hz : ∑ a, z a = 0) :
    z = ∑ a ∈ Finset.univ.erase i, (-(z a)) • finRoot N i a := by
  funext x
  have hsum : ∑ a ∈ Finset.univ.erase i, z a = -z i := by
    have h1 := Finset.sum_erase_add Finset.univ z (Finset.mem_univ i)
    omega
  rw [Finset.sum_apply]
  by_cases hx : x = i
  · have hxa : ∀ a ∈ Finset.univ.erase i, x ≠ a := fun a ha hc =>
      Finset.ne_of_mem_erase ha (hx.symm.trans hc).symm
    have terms : ∀ a ∈ Finset.univ.erase i,
        ((-(z a)) • finRoot N i a) x = -(z a) := by
      intro a ha
      rw [Pi.smul_apply, zsmul_eq_mul, finRoot_apply, if_pos hx, if_neg (hxa a ha)]
      simp
    rw [Finset.sum_congr rfl (fun a ha => terms a ha), Finset.sum_neg_distrib,
      hsum]
    simp [hx]
  · have terms : ∀ a ∈ Finset.univ.erase i,
        ((-(z a)) • finRoot N i a) x = if x = a then z a else 0 := by
      intro a ha
      rw [Pi.smul_apply, zsmul_eq_mul, finRoot_apply, if_neg hx]
      by_cases hxa : x = a <;> simp [hxa] <;> ring
    rw [Finset.sum_congr rfl (fun a ha => terms a ha), Finset.sum_ite_eq]
    rw [if_pos (Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩)]

theorem q0_le_span_star (N : ℕ) (i : Fin N) :
    q0 N ≤ Submodule.span ℤ (finRoot N i '' {a : Fin N | a ≠ i}) := by
  intro z hz
  have h1 : ∑ a, z a = 0 := hz
  rw [eq_neg_sum_finRoot N i h1]
  refine Submodule.sum_mem _ fun a ha => ?_
  refine Submodule.smul_mem _ _ ?_
  exact Submodule.subset_span ⟨a, Finset.ne_of_mem_erase ha, rfl⟩

/-- The star roots are `ℤ`-independent: "their independence follows by reading
the `a`-coordinate" (paper §4, Lemma 4.1). -/
theorem star_independent (N : ℕ) (i : Fin N) (c : Fin N → ℤ)
    (h : ∑ a ∈ Finset.univ.erase i, c a • finRoot N i a = 0) (a : Fin N)
    (ha : a ≠ i) : c a = 0 := by
  have h2 := congrFun h a
  rw [Finset.sum_apply, Pi.zero_apply] at h2
  have terms : ∀ b ∈ Finset.univ.erase i,
      (c b • finRoot N i b) a = -(if a = b then c b else 0) := by
    intro b hb
    rw [Pi.smul_apply, zsmul_eq_mul, finRoot_apply, if_neg ha]
    by_cases hab : a = b <;> simp [hab] <;> ring
  rw [Finset.sum_congr rfl (fun b hb => terms b hb), Finset.sum_neg_distrib,
    Finset.sum_ite_eq,
    if_pos (Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩)] at h2
  simpa using h2

/-- The embedding `z ↦ (z, 0)` of the finite part into the affine lattice. -/
def embed (N : ℕ) : (Fin N → ℤ) →ₗ[ℤ] ((Fin N → ℤ) × ℤ) where
  toFun z := (z, (0 : ℤ))
  map_add' a b := by ext1 <;> simp
  map_smul' c a := by ext1 <;> simp

theorem embed_apply (N : ℕ) (z : Fin N → ℤ) : embed N z = (z, (0 : ℤ)) := rfl

/-- If a submodule `L` of the affine lattice contains `δ` and all star roots
at `i`, then it contains all of `Q` (paper §4, Lemma 4.1, final step). -/
theorem affLattice_le_of_star (N : ℕ) (i : Fin N)
    (L : Submodule ℤ ((Fin N → ℤ) × ℤ))
    (hδ : deltaRoot N ∈ L)
    (hstar : ∀ a : Fin N, a ≠ i → (finRoot N i a, (0 : ℤ)) ∈ L) :
    affLattice N ≤ L := by
  intro p hp
  have h1 : ∑ a, p.1 a = 0 := hp
  have key : (p.1, (0 : ℤ)) ∈ L := by
    have hexp : p.1 = ∑ a ∈ Finset.univ.erase i, (-(p.1 a)) • finRoot N i a :=
      eq_neg_sum_finRoot N i h1
    have hemb : (p.1, (0 : ℤ)) = embed N p.1 := rfl
    rw [hemb, hexp, map_sum]
    refine Submodule.sum_mem _ fun a ha => ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (hstar a (Finset.ne_of_mem_erase ha))
  have hd : ((0 : Fin N → ℤ), p.2) ∈ L := by
    have hz2 : ((0 : Fin N → ℤ), p.2) = p.2 • deltaRoot N := by
      ext1
      · simp [deltaRoot]
      · simp [deltaRoot]
    rw [hz2]
    exact Submodule.smul_mem _ _ hδ
  have hp' : p = (p.1, (0 : ℤ)) + ((0 : Fin N → ℤ), p.2) := by
    ext1 <;> simp
  rw [hp']
  exact L.add_mem key hd

/-! ### Third-vertex integral lattice generation (paper Lemma 4.1) -/

/-- Existence of a third vertex when `N ≥ 3` (the only point where the rank
condition `N ≥ 3` enters the paper's argument). -/
theorem exists_third_vertex (N : ℕ) (hN : 3 ≤ N) (i k : Fin N) :
    ∃ j : Fin N, j ≠ i ∧ j ≠ k := by
  by_contra hcon
  push_neg at hcon
  have hsub : (Finset.univ : Finset (Fin N)) ⊆ ({i} ∪ {k} : Finset (Fin N)) := by
    intro x _
    by_cases hx : x = i
    · exact Finset.mem_union_left _ (Finset.mem_singleton.mpr hx)
    · exact Finset.mem_union_right _
        (Finset.mem_singleton.mpr (hcon x hx))
  have hcard : (Finset.univ : Finset (Fin N)).card
      ≤ ({i} ∪ {k} : Finset (Fin N)).card := Finset.card_le_card hsub
  rw [Finset.card_univ, Fintype.card_fin] at hcard
  have hcard2 : ({i} ∪ {k} : Finset (Fin N)).card ≤ 2 := by
    have h3 := Finset.card_union_le ({i} : Finset (Fin N)) ({k} : Finset (Fin N))
    rw [Finset.card_singleton, Finset.card_singleton] at h3
    omega
  omega

/-- Paper Lemma 4.1 (`lem:third-vertex-integral-lattice`), abstracted over the
coloring: if a nonempty set `I` of real roots satisfies the contrapositive
color law `eq:a2-color-contrapositive` (an injective sum forces an injective
summand), then `ℤ I = Q` — the full affine root lattice.  Together with the
color law (a later milestone) this is the paper's `ℤ I(V) = Q`. -/
theorem thirdVertex (N : ℕ) (hN : 3 ≤ N) (I : Set ((Fin N → ℤ) × ℤ))
    (hI : I ⊆ realRoots N)
    (hcontra : ∀ α ∈ realRoots N, ∀ β ∈ realRoots N,
      α + β ∈ realRoots N → α + β ∈ I → (α ∈ I ∨ β ∈ I))
    (hne : I.Nonempty) :
    Submodule.span ℤ I = affLattice N := by
  obtain ⟨γ, hγI⟩ := hne
  obtain ⟨i, k, t, hik, hγ⟩ := mem_realRoots_iff.mp (hI hγI)
  have hγI' : realRoot N i k t ∈ I := by rw [← hγ]; exact hγI
  set L : Submodule ℤ ((Fin N → ℤ) × ℤ) := Submodule.span ℤ I with hL
  obtain ⟨j, hj1, hj2⟩ := exists_third_vertex N hN i k
  -- core step: both summands of the third-vertex factorization lie in L
  have core : ∀ a : Fin N, a ≠ i → a ≠ k → ∀ r : ℤ,
      realRoot N i a r ∈ L ∧ realRoot N a k (t - r) ∈ L := by
    intro a ha1 ha2 r
    have hsum : realRoot N i a r + realRoot N a k (t - r) = realRoot N i k t := by
      have hrr := realRoot_add i a k r (t - r)
      rw [show r + (t - r) = t from by omega] at hrr
      exact hrr
    have hmem : realRoot N i a r + realRoot N a k (t - r) ∈ I := by
      rw [hsum]
      exact hγI'
    rcases hcontra (realRoot N i a r) (realRoot_mem_realRoots (Ne.symm ha1) r)
      (realRoot N a k (t - r)) (realRoot_mem_realRoots ha2 (t - r))
      (by rw [hsum]; exact realRoot_mem_realRoots hik t) hmem with h | h
    · refine ⟨Submodule.subset_span h, ?_⟩
      have hother : realRoot N a k (t - r)
          = realRoot N i k t - realRoot N i a r := by
        rw [← hsum]
        abel
      rw [hother]
      exact L.sub_mem (Submodule.subset_span hγI') (Submodule.subset_span h)
    · refine ⟨?_, Submodule.subset_span h⟩
      have hother : realRoot N i a r
          = realRoot N i k t - realRoot N a k (t - r) := by
        rw [← hsum]
        abel
      rw [hother]
      exact L.sub_mem (Submodule.subset_span hγI') (Submodule.subset_span h)
  -- δ ∈ L
  have hδ : deltaRoot N ∈ L := by
    have h1 := (core j hj1 hj2 1).1
    have h2 := (core j hj1 hj2 0).1
    have hdecomp : deltaRoot N = realRoot N i j 1 - realRoot N i j 0 := by
      ext1
      · simp [deltaRoot, realRoot, finRoot, sub_apply]
      · simp [deltaRoot, realRoot]
    rw [hdecomp]
    exact L.sub_mem h1 h2
  -- all star roots at i lie in L
  have hstar : ∀ a : Fin N, a ≠ i → (finRoot N i a, (0 : ℤ)) ∈ L := by
    intro a ha
    by_cases hak : a = k
    · rw [hak]
      have h1 : (finRoot N i k, (0 : ℤ)) = realRoot N i k t - t • deltaRoot N := by
        ext1
        · simp [realRoot, deltaRoot]
        · simp [realRoot, deltaRoot]
      rw [h1]
      refine L.sub_mem (Submodule.subset_span hγI') ?_
      exact Submodule.smul_mem _ _ hδ
    · have h2 : (finRoot N i a, (0 : ℤ)) = realRoot N i a 0 := rfl
      rw [h2]
      exact (core a ha hak 0).1
  refine le_antisymm ?_ (affLattice_le_of_star N i L hδ hstar)
  rw [hL, Submodule.span_le]
  exact hI.trans (realRoots_subset_affLattice N)

end AffDich
