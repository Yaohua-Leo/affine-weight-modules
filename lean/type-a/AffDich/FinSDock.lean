import AffDich.EntryTrichotomyFinS

/-!
# Docking the concrete generators of `Q` into the finite-`S` restoration

Paper Theorem 4.5 (`thm:rank-uniform-entry-trichotomy`, l. 815–863), branch 2, the
**Dense** alternative (l. 842–849), reads:

> One has `I(V) ≠ ∅` and `C = E`.  There is a **finite** subset `S ⊆ I(V)` such that
> `ℕ S = Q`, `Supp V = λ + Q`.

`AffDich.EntryTrichotomyFinS` (M37) restored the *finite* `S` in the abstract form
`exists_finite_subset_closure_eq_top` (AD-M37-001), which consumes a finite `T` with
`AddSubgroup.closure T = ⊤`, and exhibited the paper's own concrete generating set
`affLatticeGens N = {ε_i - ε_j : i ≠ j} ∪ {δ}` together with `span_affLatticeGens`
(AD-M37-006) and `affLatticeGens_finite` (AD-M37-007).

The two halves were **not connected**, and both registry entries say so explicitly.
AD-M37-006: "NOT FORMALIZED HERE: the DOCKING of this set into the finite `T` consumed by
AD-M37-001 / AD-M37-004 — converting the span equality into an `AddSubgroup.closure`
equality on `↥(affLattice N)` and then extracting a `Finset`; no declaration in this
module performs those steps, so 'the `T` may be taken to be this set' is a true but
UNPROVED prose claim".  AD-M37-007: "the connection is only through the (unformalized)
docking noted in AD-M37-006".  This module performs exactly those steps and thereby
closes the residual of the M37 review's F5.

**The three steps.**

* `affLatticeGens_preimage_finite` — the paper's concrete generating set, viewed inside
  the lattice `Q = affLattice N` (i.e. inside the abelian group `↥(affLattice N)`), is
  finite; `affLatticeGensFinset N` is that set as a `Finset`
  (`coe_affLatticeGensFinset`, `mem_affLatticeGensFinset`), so the finite `T` of the
  restoration now has a *named, concrete* witness.  The explicit bound
  `affLatticeGensFinset_card_le : (affLatticeGensFinset N).card ≤ N * N + 1` is proved.
* `addSubgroup_closure_affLatticeGensFinset` — the docking equality
  `AddSubgroup.closure ↑(affLatticeGensFinset N) = ⊤` on `↥(affLattice N)`, with its
  `ℤ`-submodule form `span_affLatticeGensFinset`.  Proof: `span_affLatticeGens` together
  with `Submodule.span_int_eq_addSubgroupClosure` turns membership in `Q` into membership
  in `AddSubgroup.closure (affLatticeGens N)`; `AddSubgroup.closure_induction` transports
  that along the subtype `↥(affLattice N)`, the generator case being membership in the
  preimage by definition.
* `exists_finset_subset_closure_eq_top_affLattice` — the *docked* form of the paper's
  conclusion on the paper's own `Q`: from `AddSubmonoid.closure A = ⊤` on
  `↥(affLattice N)` one obtains a finite `S ⊆ A` with `AddSubmonoid.closure S = ⊤`, the
  finite-generation input being supplied by `affLatticeGensFinset N` rather than assumed.
  This is `exists_finset_subset_closure_eq_top` (AD-M37-002) instantiated at
  `Q = affLattice N` with the paper's own generating set.

These three steps are exactly the correction prescribed by the M37 review's finding F5
("either add a two-line lemma producing a `Finset Q` from `span_affLatticeGens` +
`affLatticeGens_finite` and state the docking as a theorem, or reword"): convert the span
equality into an `AddSubgroup.closure` equality on `↥(affLattice N)` via
`Submodule.span_int_eq_addSubgroupClosure`, transport it along the subtype, and extract the
`Finset`.

**Honest boundary.**

* The paper's `S` is a subset of `I(V)`, **not** of this lattice generating set.  What is
  formalized here is the *lattice* half of the docking: that the finite-generation input
  of the restoration may be taken to be the paper's own concrete set.  The hypothesis
  `AddSubmonoid.closure A = ⊤` — the paper's `ℕ I(V) = Q`, which the paper *derives* from
  the cone condition `C = E` of branch 2 via Lemmas 4.1 + 4.4 — is **unchanged and still
  not formalized**; neither `C = E` nor `ℕ I(V) = Q` is formalized.  It remains a
  hypothesis of `exists_finset_subset_closure_eq_top_affLattice`, exactly as in
  AD-M37-001 / AD-M37-004 (M16-review finding D1).
* `affLatticeGensFinset N` is built with `Set.Finite.toFinset`, hence with `Classical`; it
  is a concrete set but not a computable enumeration.  No `DecidableEq` hypothesis is
  needed beyond the ambient one (`ℤ`), which is available.
* The sharper cardinality bound `N * (N - 1) + 1` (which the `i ≠ j` restriction would
  give) is **not** formalized here — the same boundary as AD-M37-007.
* **Disclosure (M46c F1, Medium).**  The *statements* of `affLatticeGens_preimage_finite`
  (AD-M46-028) and `exists_finset_subset_closure_eq_top_affLattice` (AD-M46-035) are
  already derivable from pre-existing registered targets: the former from
  `affLatticeGens_finite` (AD-M37-007) together with injectivity of `Subtype.val`, the
  latter from `exists_finite_subset_closure_eq_top_of_fg` (AD-M37-003) together with
  `affLattice_fg` (AD-M37-005), which discharges finite generation of `Q` abstractly
  through the Noetherian route without exhibiting a generating set.  What this module adds
  for those two is the *proof route* through the paper's own concrete generating set (and,
  for AD-M46-028, its subtype form).  The new *statements* of this round are the docking
  equality `addSubgroup_closure_affLatticeGensFinset` (AD-M46-033) together with
  AD-M46-029 / AD-M46-030 / AD-M46-031 / AD-M46-032 / AD-M46-034.
* The `N = 0` case is degenerate rather than vacuous: `Fin 0` has no pair `i ≠ j`, so
  `affLatticeGens 0` is the singleton `{deltaRoot 0}` by definition, and `affLattice 0 = ⊤`
  (AD-M37-006), so the docking equality reads `AddSubgroup.closure {δ} = ⊤` on
  `↥(affLattice 0)`.  The exact cardinality `(affLatticeGensFinset 0).card = 1` is **not**
  formalized here.
-/

namespace AffDich

section ConcreteGenerators

/-- The paper's concrete generating set, viewed inside the lattice `Q = affLattice N`
(equivalently: inside the abelian group `↥(affLattice N)`), is finite.

The set is described as the range of `(i, j) ↦ realRoot N i j 0` over the pairs with
`i ≠ j` — a finite type — together with the singleton `deltaRoot N`. -/
theorem affLatticeGens_preimage_finite (N : ℕ) :
    (Subtype.val ⁻¹' affLatticeGens N : Set ↥(affLattice N)).Finite := by
  have hset : (Subtype.val ⁻¹' affLatticeGens N : Set ↥(affLattice N))
      = Set.range (fun x : {x : Fin N × Fin N // x.1 ≠ x.2} =>
            (⟨realRoot N x.1.1 x.1.2 0, realRoot_mem_affLattice x.1.1 x.1.2 0⟩ :
              ↥(affLattice N)))
        ∪ {⟨deltaRoot N, deltaRoot_mem_affLattice N⟩} := by
    ext p
    constructor
    · intro hp
      rcases hp with ⟨i, j, hij, hq⟩ | hq
      · exact Or.inl ⟨⟨(i, j), hij⟩, (Subtype.ext_iff.mpr hq).symm⟩
      · exact Or.inr (Subtype.ext_iff.mpr hq)
    · intro hp
      rcases hp with ⟨⟨⟨i, j⟩, hij⟩, hq⟩ | hq
      · exact Or.inl ⟨i, j, hij, Subtype.ext_iff.mp hq.symm⟩
      · exact Or.inr (Subtype.ext_iff.mp hq)
  rw [hset]
  exact (Set.finite_range _).union (Set.finite_singleton _)

/-- The finite `Finset` of the paper's lattice `Q`: the concrete generating set
`{ε_i - ε_j : i ≠ j} ∪ {δ}` of AD-M37-006 / AD-M37-007, carried into `↥(affLattice N)`.

This is the finite `T` consumed by the finite-`S` restoration
(`exists_finite_subset_closure_eq_top`, AD-M37-001 / AD-M37-002 / AD-M37-004): the
docking that AD-M37-006 and AD-M37-007 recorded as **not formalized** is performed by
`addSubgroup_closure_affLatticeGensFinset` below. -/
noncomputable def affLatticeGensFinset (N : ℕ) : Finset ↥(affLattice N) :=
  (affLatticeGens_preimage_finite N).toFinset

/-- The `Finset` `affLatticeGensFinset N` is exactly the concrete generating set of the
paper's `Q`, carried into the subtype: its coercion is the preimage of `affLatticeGens N`
under `Subtype.val`. -/
theorem coe_affLatticeGensFinset (N : ℕ) :
    (affLatticeGensFinset N : Set ↥(affLattice N)) = Subtype.val ⁻¹' affLatticeGens N :=
  (affLatticeGens_preimage_finite N).coe_toFinset

/-- Membership in the finite `Finset` of generators, in the paper's own terms: an element
of `↥(affLattice N)` lies in it exactly when its underlying lattice vector is one of the
`m = 0` real roots (AD-M1-004) or the null root (AD-M1-002). -/
theorem mem_affLatticeGensFinset (N : ℕ) (p : ↥(affLattice N)) :
    p ∈ affLatticeGensFinset N ↔ p.val ∈ affLatticeGens N := by
  rw [← Finset.mem_coe, coe_affLatticeGensFinset]
  exact Iff.rfl

/-- The finite `Finset` of generators has at most `N * N + 1` elements: the images of the
`N * N` pairs `(i, j)`, together with the null root.  This is the explicit count of the
witness `T`; the sharper bound `N * (N - 1) + 1` obtained from the `i ≠ j` restriction is
**not** formalized here (same boundary as AD-M37-007). -/
theorem affLatticeGensFinset_card_le (N : ℕ) : (affLatticeGensFinset N).card ≤ N * N + 1 := by
  have hcard : (affLatticeGensFinset N).card
      = (Subtype.val ⁻¹' affLatticeGens N : Set ↥(affLattice N)).ncard :=
    (Set.ncard_eq_toFinset_card (Subtype.val ⁻¹' affLatticeGens N)
      (affLatticeGens_preimage_finite N)).symm
  rw [hcard]
  have hsub : (Subtype.val ⁻¹' affLatticeGens N : Set ↥(affLattice N)) ⊆
      Set.range (fun x : Fin N × Fin N =>
          (⟨realRoot N x.1 x.2 0, realRoot_mem_affLattice x.1 x.2 0⟩ : ↥(affLattice N)))
        ∪ {⟨deltaRoot N, deltaRoot_mem_affLattice N⟩} := by
    intro p hp
    rcases hp with ⟨i, j, _hij, hq⟩ | hq
    · exact Or.inl ⟨(i, j), (Subtype.ext_iff.mpr hq).symm⟩
    · exact Or.inr (Subtype.ext_iff.mpr hq)
  calc (Subtype.val ⁻¹' affLatticeGens N : Set ↥(affLattice N)).ncard
      ≤ (Set.range (fun x : Fin N × Fin N =>
            (⟨realRoot N x.1 x.2 0, realRoot_mem_affLattice x.1 x.2 0⟩ : ↥(affLattice N)))
          ∪ {⟨deltaRoot N, deltaRoot_mem_affLattice N⟩}).ncard :=
        Set.ncard_le_ncard hsub
    _ ≤ (Set.range (fun x : Fin N × Fin N =>
            (⟨realRoot N x.1 x.2 0, realRoot_mem_affLattice x.1 x.2 0⟩ : ↥(affLattice N)))).ncard
          + ({⟨deltaRoot N, deltaRoot_mem_affLattice N⟩} : Set ↥(affLattice N)).ncard :=
        Set.ncard_union_le _ _
    _ = (Set.range (fun x : Fin N × Fin N =>
            (⟨realRoot N x.1 x.2 0, realRoot_mem_affLattice x.1 x.2 0⟩ : ↥(affLattice N)))).ncard
          + 1 := by
        rw [Set.ncard_singleton]
    _ ≤ Nat.card (Fin N × Fin N) + 1 := by
        refine Nat.add_le_add_right ?_ 1
        have hle : (Set.range (fun x : Fin N × Fin N =>
              (⟨realRoot N x.1 x.2 0, realRoot_mem_affLattice x.1 x.2 0⟩ : ↥(affLattice N)))).ncard
            ≤ (Set.univ : Set (Fin N × Fin N)).ncard := by
          rw [← Set.image_univ]
          exact Set.ncard_image_le (hs := Set.finite_univ)
        rwa [Set.ncard_univ] at hle
    _ = N * N + 1 := by
        rw [Nat.card_eq_fintype_card, Fintype.card_prod]
        simp

/-- **The docking equality.**  The concrete finite generating set of the paper's `Q`,
carried into `↥(affLattice N)`, generates `↥(affLattice N)` as an abelian group.  This is
the step AD-M37-006 recorded as not formalized: the span equality `span_affLatticeGens`
converted into an `AddSubgroup.closure` equality on the lattice. -/
theorem addSubgroup_closure_affLatticeGensFinset (N : ℕ) :
    AddSubgroup.closure ((affLatticeGensFinset N : Set ↥(affLattice N))) = ⊤ := by
  have hclos : ∀ x : (Fin N → ℤ) × ℤ,
      x ∈ AddSubgroup.closure (affLatticeGens N) ↔ x ∈ affLattice N := by
    intro x
    rw [← Submodule.span_int_eq_addSubgroupClosure, span_affLatticeGens]
    simp
  have key : ∀ x ∈ AddSubgroup.closure (affLatticeGens N),
      ∀ hx : x ∈ affLattice N,
        (⟨x, hx⟩ : ↥(affLattice N))
          ∈ AddSubgroup.closure (Subtype.val ⁻¹' affLatticeGens N) := by
    intro x hxclos
    induction hxclos using AddSubgroup.closure_induction with
    | mem y hy => intro _; exact AddSubgroup.subset_closure hy
    | zero =>
        intro hx
        have h0 : (⟨(0 : (Fin N → ℤ) × ℤ), hx⟩ : ↥(affLattice N)) = 0 := Subtype.ext rfl
        rw [h0]
        exact AddSubgroup.zero_mem _
    | add y z hy hz ihy ihz =>
        intro _
        exact AddSubgroup.add_mem _ (ihy ((hclos y).mp hy)) (ihz ((hclos z).mp hz))
    | neg y hy ihy => intro _; exact AddSubgroup.neg_mem _ (ihy ((hclos y).mp hy))
  rw [coe_affLatticeGensFinset]
  refine le_antisymm le_top ?_
  intro p _
  exact key p.val ((hclos p.val).mpr p.2) p.2

/-- The `ℤ`-submodule form of the docking equality: `↥(affLattice N)` is spanned over `ℤ`
by the concrete finite generating set.  This is the `↥(affLattice N)` counterpart of
`span_affLatticeGens` (AD-M37-006), derived from
`addSubgroup_closure_affLatticeGensFinset` through
`AddSubgroup.toIntSubmodule_closure`. -/
theorem span_affLatticeGensFinset (N : ℕ) :
    Submodule.span ℤ ((affLatticeGensFinset N : Set ↥(affLattice N))) = ⊤ := by
  have htop : (⊤ : AddSubgroup ↥(affLattice N)).toIntSubmodule = ⊤ := by
    ext x
    simp
  calc Submodule.span ℤ ((affLatticeGensFinset N : Set ↥(affLattice N)))
      = (AddSubgroup.closure ((affLatticeGensFinset N : Set ↥(affLattice N)))).toIntSubmodule := by
        rw [AddSubgroup.toIntSubmodule_closure]
    _ = (⊤ : AddSubgroup ↥(affLattice N)).toIntSubmodule := by
        rw [addSubgroup_closure_affLatticeGensFinset]
    _ = ⊤ := htop

/-- **The docked finite-`S` restoration on the paper's own `Q`.**  If the monoid closure
of `A ⊆ ↥(affLattice N)` is everything, then a *finite* `S ⊆ A` already has monoid closure
everything — with the finite-generation input supplied by the paper's own concrete
generating set `affLatticeGensFinset N` instead of being assumed.

This is `exists_finset_subset_closure_eq_top` (AD-M37-002) instantiated at
`Q = affLattice N`; together with AD-M37-001 / AD-M37-004 it is the lattice half of the
paper's "there is a finite subset `S ⊆ I(V)`" (l. 842–849).  The hypothesis
`AddSubmonoid.closure A = ⊤` is the paper's `ℕ I(V) = Q`, which is **not** formalized
(see the module honest boundary). -/
theorem exists_finset_subset_closure_eq_top_affLattice (N : ℕ) (A : Set ↥(affLattice N))
    (hA : AddSubmonoid.closure A = ⊤) :
    ∃ S : Finset ↥(affLattice N),
      (↑S : Set ↥(affLattice N)) ⊆ A ∧
        AddSubmonoid.closure (↑S : Set ↥(affLattice N)) = ⊤ :=
  exists_finset_subset_closure_eq_top A (affLatticeGensFinset N)
    (addSubgroup_closure_affLatticeGensFinset N) hA

end ConcreteGenerators

end AffDich
