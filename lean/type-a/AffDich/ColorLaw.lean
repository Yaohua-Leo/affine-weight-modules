import AffDich.Coloring
import AffDich.LoopLieAlgebra
import AffDich.Shadow

/-!
# The color law for affine real roots (paper Theorem 3.6, main.tex l. 543–567)

Paper Theorem 3.6 (`thm:actual-affine-a2-color-law`) says, for a
`ĝ`-module `W` with locally nilpotent real roots `F(W)` and injective real
roots `I(W)`:

* the color law `eq:a2-color-law`: `α, β ∈ F(W)` and `α + β ∈ Δ^re` imply
  `α + β ∈ F(W)`;
* under the dichotomy `Δ^re = F(W) ⊔ I(W)` its contrapositive
  `eq:a2-color-contrapositive`: `α + β ∈ I(W)` implies `α ∈ I(W)` or
  `β ∈ I(W)`.

The paper's proof combines Lemma 3.4 (the `A₂` bracket law, delivered as
AD-M3-020..022/AD-M4-010/AD-M7-018) with Lemma 3.5 (the two-step commutator
lemma, delivered as AD-M1-020).  This module performs that assembly for
modules over the ambient loop model:

* `actW`/`actW_brk`: the action of `LoopEl N` on a `LieModule ℂ (LoopEl N) W`
  transfers the ambient bracket `brk` to the operator commutator
  (`mathlib`'s `LieModule.toEnd` is a morphism of Lie algebras — here phrased
  without the local `Module.End` Lie-ring instance, as a plain identity
  between endomorphisms);
* **`color_law_a2`**: the color law for an `A₂` configuration of basis
  root vectors — if `x_ij(r)` and `x_jk(s)` act pointwise locally nilpotently
  then so does `x_ik(r+s)`;
* `color_law_a2_contrapositive`: the contrapositive form;
* `color_law_roots`/`injRoots_hcontra`: the same at the level of roots, using
  the classification `add_mem_realRoots_iff` (AD-M1-013) to reduce an
  arbitrary pair of real roots with real sum to the two `A₂` orientations;
* `locNilRoots`/`injRoots`: the concrete coloring of the real roots of `W`
  (the paper's `F(W)`/`I(W)`), well defined because the representation
  `ρ_ij(m)` of a real root is unique (`realRoot_injective`);
* **`thirdVertex_of_module`**: the closed loop — the abstract color-law
  hypothesis under which AD-M1-031 (`thirdVertex`) proves `ℤ I = Q` is now
  *satisfied* by the concrete `I(W)`, giving the paper's Lemma 4.1 conclusion
  `ℤ I(W) = Q` for any concretely colored module over the ambient model with
  `N ≥ 3` and `I(W) ≠ ∅`.

Honest boundaries (as registered in `known_gaps`): everything is proved for
modules over the *ambient* model `gl_N ⊗ ℂ[t,t⁻¹] ⊕ ℂc ⊕ ℂd`, not over the
paper's traceless `ĝ` (that subalgebra and the reduction to it are not
formalized); the coloring is defined through the *distinguished basis* root
vectors `x_ij(m)`, not through arbitrary nonzero vectors of the root spaces
(the one-dimensionality of the real root spaces is not formalized); and the
dichotomy `Δ^re = F(W) ⊔ I(W)` (paper Theorem 3.3, delivered abstractly as
AD-M1-024/025) is not here re-derived for the concrete coloring.
-/

namespace AffDich

/-! ### Uniqueness of the root representation -/

section RootUnique

variable {N : ℕ}

/-- A finite root takes the value `1` exactly at its positive vertex. -/
theorem finRoot_eq_one_iff {i j a : Fin N} (hij : i ≠ j) :
    finRoot N i j a = 1 ↔ a = i := by
  by_cases h1 : a = i
  · subst h1
    simp [finRoot_apply, hij]
  · constructor
    · intro h
      rw [finRoot_apply] at h
      by_cases h2 : a = j
      · rw [ite_eq_right h1, ite_eq_left h2] at h; omega
      · rw [ite_eq_right h1, ite_eq_right h2] at h; omega
    · intro h
      exact absurd h h1

/-- A finite root takes the value `-1` exactly at its negative vertex. -/
theorem finRoot_eq_neg_one_iff {i j a : Fin N} (hij : i ≠ j) :
    finRoot N i j a = -1 ↔ a = j := by
  by_cases h2 : a = j
  · subst h2
    have hai : a ≠ i := Ne.symm hij
    simp [finRoot_apply, hai]
  · constructor
    · intro h
      rw [finRoot_apply] at h
      by_cases h1 : a = i
      · rw [ite_eq_left h1, ite_eq_right h2] at h; omega
      · rw [ite_eq_right h1, ite_eq_right h2] at h; omega
    · intro h
      exact absurd h h2

/-- **Uniqueness of the root representation**: a real root `ρ_ij(m)` with
`i ≠ j` determines `i`, `j` and `m`.  This is what makes the concrete
coloring below independent of the chosen representation. -/
theorem realRoot_injective {i j i' j' : Fin N} {m m' : ℤ}
    (hij : i ≠ j) (hi'j' : i' ≠ j')
    (h : realRoot N i j m = realRoot N i' j' m') :
    i = i' ∧ j = j' ∧ m = m' := by
  have hfun : finRoot N i j = finRoot N i' j' := congrArg Prod.fst h
  have hm : m = m' := congrArg Prod.snd h
  have hji : j ≠ i := Ne.symm hij
  refine ⟨?_, ?_, hm⟩
  · refine (finRoot_eq_one_iff hi'j').mp ?_
    rw [← hfun]
    simp [finRoot_apply, hij]
  · refine (finRoot_eq_neg_one_iff hi'j').mp ?_
    rw [← hfun]
    simp [finRoot_apply, hji]

end RootUnique

namespace LoopEl

variable {N : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
  [LieRingModule (LoopEl N) W] [LieModule ℂ (LoopEl N) W]

/-! ### The action on a module and the transferred bracket -/

/-- The action of a loop element on the module `W`, as an endomorphism
(`mathlib`'s `LieModule.toEnd`, named for the color law). -/
noncomputable def actW (x : LoopEl N) : Module.End ℂ W :=
  LieModule.toEnd ℂ (LoopEl N) W x

theorem actW_apply (x : LoopEl N) (w : W) : actW x w = ⁅x, w⁆ := rfl

theorem actW_zero : actW (0 : LoopEl N) = (0 : Module.End ℂ W) := map_zero _

/-- **The representation transfers the ambient bracket to the operator
commutator**: `actW x * actW y - actW y * actW x = actW (brk x y)` — the
representation property of `eq:loop-bracket`-modules, phrased as a plain
identity between endomorphisms. -/
theorem actW_brk (x y : LoopEl N) :
    (actW x * actW y - actW y * actW x : Module.End ℂ W) = actW (brk x y) := by
  ext w
  simp only [LinearMap.sub_apply, Module.End.mul_apply, actW_apply]
  rw [← bracket_eq_brk, lie_lie]

/-- The first `A₂` bracket identity (AD-M3-020), transferred to the action:
for pairwise distinct `i, j, k` the acting operators satisfy
`[actW x_ij(r), actW x_jk(s)] = actW x_ik(r+s)` as endomorphisms. -/
theorem actW_pairwise_one (i j k : Fin N) (r s : ℤ)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    (actW (el i j r) * actW (el j k s) - actW (el j k s) * actW (el i j r)
        : Module.End ℂ W)
      = actW (el i k (r + s)) := by
  rw [actW_brk, brk_el_el_of_pairwise_one i j k r s hij hjk hik]

/-- The second `A₂` bracket identity (AD-M3-021), transferred to the action:
`actW x_ij(r)` commutes with `actW x_ik(r+s)`. -/
theorem actW_pairwise_comm_two (i j k : Fin N) (r s : ℤ)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    Commute (actW (el i j r) : Module.End ℂ W) (actW (el i k (r + s))) := by
  have h : (actW (el i j r) * actW (el i k (r + s))
      - actW (el i k (r + s)) * actW (el i j r) : Module.End ℂ W) = 0 := by
    rw [actW_brk, brk_el_el_of_pairwise_two i j k r s hij hjk hik, actW_zero]
  exact sub_eq_zero.mp h

/-- The third `A₂` bracket identity (AD-M3-022), transferred to the action:
`actW x_jk(s)` commutes with `actW x_ik(r+s)`. -/
theorem actW_pairwise_comm_three (i j k : Fin N) (r s : ℤ)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    Commute (actW (el j k s) : Module.End ℂ W) (actW (el i k (r + s))) := by
  have h : (actW (el j k s) * actW (el i k (r + s))
      - actW (el i k (r + s)) * actW (el j k s) : Module.End ℂ W) = 0 := by
    rw [actW_brk, brk_el_el_of_pairwise_three i j k r s hij hjk hik, actW_zero]
  exact sub_eq_zero.mp h

/-! ### The color law (paper Theorem 3.6) -/

/-- **The color law for an `A₂` configuration** (paper Theorem 3.6,
`eq:a2-color-law`, first implication): for pairwise distinct `i, j, k` and
modes `r, s`, if the basis root vectors `x_ij(r)` and `x_jk(s)` act pointwise
locally nilpotently on the module `W` over the ambient loop model, then so
does their bracket target `x_ik(r+s)`.  Proof: Lemma 3.4 in κ-form (here
`κ = 1`, AD-M3-020..022, transferred to the action by `actW_brk`) plus the
two-step commutator lemma (AD-M1-020). -/
theorem color_law_a2 (i j k : Fin N) (r s : ℤ)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hx : IsLocallyNilpotent (actW (el i j r) : Module.End ℂ W))
    (hy : IsLocallyNilpotent (actW (el j k s) : Module.End ℂ W)) :
    IsLocallyNilpotent (actW (el i k (r + s)) : Module.End ℂ W) :=
  twoStep_locallyNilpotent (κ := 1) one_ne_zero
    (by rw [actW_pairwise_one i j k r s hij hjk hik, one_smul])
    (actW_pairwise_comm_two i j k r s hij hjk hik)
    (actW_pairwise_comm_three i j k r s hij hjk hik) hx hy

/-- The contrapositive form of the color law (`eq:a2-color-contrapositive` at
the vector level): if `x_ik(r+s)` fails to act locally nilpotently, then one
of the two summand vectors fails to. -/
theorem color_law_a2_contrapositive (i j k : Fin N) (r s : ℤ)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hz : ¬ IsLocallyNilpotent (actW (el i k (r + s)) : Module.End ℂ W)) :
    ¬ IsLocallyNilpotent (actW (el i j r) : Module.End ℂ W)
      ∨ ¬ IsLocallyNilpotent (actW (el j k s) : Module.End ℂ W) := by
  by_contra hcon
  simp only [not_or, not_not] at hcon
  exact hz (color_law_a2 i j k r s hij hjk hik hcon.1 hcon.2)

/-! ### The concrete coloring and the root-level color law -/

/-- **The locally nilpotent real roots of `W`** — the paper's `F(W)` — at the
level of the basis root vectors `x_ij(m)`: a real root is colored locally
nilpotent when the corresponding basis vector acts pointwise locally
nilpotently.  The definition is representation-independent by
`realRoot_injective`. -/
def locNilRoots : Set ((Fin N → ℤ) × ℤ) :=
  {γ | ∃ i j : Fin N, ∃ m : ℤ, i ≠ j ∧ γ = realRoot N i j m ∧
    IsLocallyNilpotent (actW (el i j m) : Module.End ℂ W)}

/-- **The injective real roots of `W`** — the paper's `I(W)` — as the
complement of `F(W)` in `Δ^re`. -/
def injRoots : Set ((Fin N → ℤ) × ℤ) :=
  realRoots N \ locNilRoots (N := N) (W := W)

theorem locNilRoots_subset : locNilRoots (N := N) (W := W) ⊆ realRoots N := by
  rintro γ ⟨i, j, m, hij, rfl, -⟩
  exact realRoot_mem_realRoots hij m

theorem injRoots_subset : injRoots (N := N) (W := W) ⊆ realRoots N :=
  Set.sdiff_subset

theorem mem_locNilRoots {i j : Fin N} {m : ℤ} (hij : i ≠ j)
    (h : IsLocallyNilpotent (actW (el i j m) : Module.End ℂ W)) :
    realRoot N i j m ∈ locNilRoots (N := N) (W := W) :=
  ⟨i, j, m, hij, rfl, h⟩

theorem not_mem_locNilRoots {i j : Fin N} {m : ℤ} (hij : i ≠ j)
    (h : ¬ IsLocallyNilpotent (actW (el i j m) : Module.End ℂ W)) :
    realRoot N i j m ∉ locNilRoots (N := N) (W := W) := by
  rintro ⟨i', j', m', hi'j', hγ, h'⟩
  obtain ⟨e1, e2, e3⟩ := realRoot_injective hij hi'j' hγ
  rw [← e1, ← e2, ← e3] at h'
  exact h h'

theorem mem_injRoots {i j : Fin N} {m : ℤ} (hij : i ≠ j)
    (h : ¬ IsLocallyNilpotent (actW (el i j m) : Module.End ℂ W)) :
    realRoot N i j m ∈ injRoots (N := N) (W := W) :=
  ⟨realRoot_mem_realRoots hij m, not_mem_locNilRoots hij h⟩

/-- **The color law at the level of roots** (paper Theorem 3.6,
`eq:a2-color-law`): two locally nilpotently colored real roots with real sum
color their sum locally nilpotently.  The reduction of an arbitrary pair of
real roots with real sum to an `A₂` configuration is the classification
`add_mem_realRoots_iff` (AD-M1-013); the two disjuncts are the two
orientations of the configuration. -/
theorem color_law_roots {α β : (Fin N → ℤ) × ℤ}
    (hα : α ∈ locNilRoots (N := N) (W := W))
    (hβ : β ∈ locNilRoots (N := N) (W := W))
    (hsum : α + β ∈ realRoots N) :
    α + β ∈ locNilRoots (N := N) (W := W) := by
  obtain ⟨i, j, r, hij, rfl, hx⟩ := hα
  obtain ⟨k, l, s, hkl, rfl, hy⟩ := hβ
  rcases (add_mem_realRoots_iff hij hkl).mp hsum with ⟨hjk, hil⟩ | ⟨hil, hjk⟩
  · rw [← hjk] at hy hkl ⊢
    rw [realRoot_add i j l r s]
    exact mem_locNilRoots hil (color_law_a2 i j l r s hij hkl hil hx hy)
  · rw [← hil] at hy hkl ⊢
    rw [add_comm, realRoot_add k i j s r]
    exact mem_locNilRoots (Ne.symm hjk)
      (color_law_a2 k i j s r hkl hij (Ne.symm hjk) hy hx)

/-- **The contrapositive color law for the concrete coloring** (paper
Theorem 3.6, `eq:a2-color-contrapositive`): an injectively colored sum forces
an injectively colored summand.  This is exactly the abstract hypothesis
`hcontra` consumed by `thirdVertex` (AD-M1-031). -/
theorem injRoots_hcontra {α β : (Fin N → ℤ) × ℤ}
    (hα : α ∈ realRoots N) (hβ : β ∈ realRoots N)
    (hsum : α + β ∈ realRoots N) (hI : α + β ∈ injRoots (N := N) (W := W)) :
    α ∈ injRoots (N := N) (W := W) ∨ β ∈ injRoots (N := N) (W := W) := by
  obtain ⟨i, j, r, hij, rfl⟩ := mem_realRoots_iff.mp hα
  obtain ⟨k, l, s, hkl, rfl⟩ := mem_realRoots_iff.mp hβ
  have hI' := hI.2
  rcases (add_mem_realRoots_iff hij hkl).mp hsum with ⟨hjk, hil⟩ | ⟨hil, hjk⟩
  · rw [← hjk] at hI' hkl ⊢
    rw [realRoot_add i j l r s] at hI'
    have hz : ¬ IsLocallyNilpotent (actW (el i l (r + s)) : Module.End ℂ W) :=
      fun hloc => hI' (mem_locNilRoots hil hloc)
    rcases color_law_a2_contrapositive i j l r s hij hkl hil hz with h | h
    · exact Or.inl (mem_injRoots hij h)
    · exact Or.inr (mem_injRoots hkl h)
  · rw [← hil] at hI' hkl ⊢
    rw [add_comm, realRoot_add k i j s r] at hI'
    have hz : ¬ IsLocallyNilpotent (actW (el k j (s + r)) : Module.End ℂ W) :=
      fun hloc => hI' (mem_locNilRoots (Ne.symm hjk) hloc)
    rcases color_law_a2_contrapositive k i j s r hkl hij (Ne.symm hjk) hz with h | h
    · exact Or.inr (mem_injRoots hkl h)
    · exact Or.inl (mem_injRoots hij h)

/-- **The paper's `ℤ I(V) = Q` for a concretely colored module** (paper
Lemma 4.1, `lem:third-vertex-integral-lattice`, instantiated): for a module
`W` over the ambient loop model with `N ≥ 3` and nonempty injective-root set,
the injective roots generate the full affine root lattice.  This closes the
loop that AD-M1-031 (`thirdVertex`) left abstract: the contrapositive color
law, there a hypothesis, is now a theorem (`injRoots_hcontra`) for the
concrete coloring. -/
theorem thirdVertex_of_module (hN : 3 ≤ N)
    (hne : (injRoots (N := N) (W := W)).Nonempty) :
    Submodule.span ℤ (injRoots (N := N) (W := W)) = affLattice N :=
  thirdVertex N hN _ Set.sdiff_subset
    (fun _ hα _ hβ hsum hI => injRoots_hcontra hα hβ hsum hI) hne

end LoopEl

end AffDich
