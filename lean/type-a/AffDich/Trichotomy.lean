import AffDich.Lemma21

/-!
# Theorem 4.5 assembly: entry trichotomy — the Dense-support core

Paper §4, Theorem 4.5 (`thm:rank-uniform-entry-trichotomy`, l. 815–947).
This module delivers the module-theoretic core of the **Dense** alternative:

* `shift_step` — one application of an injective degree-shifting operator
  sends a nonzero weight vector to a nonzero vector of the shifted weight
  space (paper l. 896–903: "every factor is injective, so every intermediate
  vector and the final vector are nonzero");
* `dense_reach` — if the injectively colored shifts generate `Q` as an
  additive monoid (`ℕS = Q`, from Lemmas 4.1 + 4.4), then every translate
  `λ₀ + q` carries a nonzero weight vector (paper l. 891–903);
* `dense_support` — combining `single_coset_gen` (M13) with `dense_reach`
  gives `Supp V = λ₀ + Q` (paper l. 904–908).

**Honest boundary**: as in M13, the weight decomposition, shift property and
simplicity are explicit hypotheses; the real-vector-space cone assembly
(`E = Q ⊗ ℝ`, the polar `P = C°`) is not part of this module.
-/

namespace AffDich

section Abstract

variable {L W Μ Q : Type*} [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup W] [Module ℂ W] [LieRingModule L W] [LieModule ℂ L W]
  [AddCommGroup Μ] [AddCommGroup Q]

/-- One application of an injective degree-shifting operator sends a nonzero
weight vector to a nonzero vector of the shifted weight space (paper
l. 896–903). -/
theorem shift_step
    (wd : WeightDecomposition W Μ) (shift : Q →+ Μ)
    {x : L} {qx : Q}
    (hinj : Function.Injective (LieModule.toEnd ℂ L W x))
    (hsh : ∀ μ : Μ, Submodule.map (LieModule.toEnd ℂ L W x) (wd.weights μ)
        ≤ wd.weights (shift qx + μ))
    {μ : Μ} {v : W} (hv0 : v ≠ 0) (hvm : v ∈ wd.weights μ) :
    LieModule.toEnd ℂ L W x v ≠ 0 ∧
      LieModule.toEnd ℂ L W x v ∈ wd.weights (shift qx + μ) :=
  ⟨fun hzero => hv0 (hinj (hzero.trans (map_zero (LieModule.toEnd ℂ L W x)).symm)),
    hsh μ (Submodule.mem_map_of_mem hvm)⟩

/-- Apply a list of operator pairs (each a shift value paired with an acting
element) to a vector; the head acts outermost. -/
noncomputable def iterAct (l : List (Q × L)) (v : W) : W :=
  l.foldr (fun p acc => LieModule.toEnd ℂ L W p.2 acc) v

/-- **Iterated shift with injectivity** (paper l. 896–903): applying a list
of injective shifting operators to a nonzero weight vector keeps the vector
nonzero and lands in the weight space of the total shift. -/
theorem iterAct_nonzero
    (wd : WeightDecomposition W Μ) (shift : Q →+ Μ)
    (l : List (Q × L))
    (hgood : ∀ p ∈ l, Function.Injective (LieModule.toEnd ℂ L W p.2) ∧
      ∀ μ : Μ, Submodule.map (LieModule.toEnd ℂ L W p.2) (wd.weights μ)
        ≤ wd.weights (shift p.1 + μ))
    (μ₀ : Μ) (v : W) (hv0 : v ≠ 0) (hvm : v ∈ wd.weights μ₀) :
    iterAct l v ≠ 0 ∧
      iterAct l v ∈ wd.weights (shift (l.map Prod.fst).sum + μ₀) := by
  induction l with
  | nil =>
    simp only [iterAct, List.foldr_nil, List.map_nil, List.sum_nil]
    refine ⟨hv0, ?_⟩
    rw [map_zero, zero_add]
    exact hvm
  | cons p rest ih =>
    obtain ⟨hinj, hsh⟩ := hgood p List.mem_cons_self
    obtain ⟨hrest0, hrestm⟩ := ih (fun p' hp' => hgood p' (List.mem_cons_of_mem _ hp'))
    show LieModule.toEnd ℂ L W p.2 (iterAct rest v) ≠ 0 ∧
      LieModule.toEnd ℂ L W p.2 (iterAct rest v) ∈
        wd.weights (shift ((p :: rest).map Prod.fst).sum + μ₀)
    refine ⟨fun hzero => hrest0 (hinj (hzero.trans (map_zero _).symm)), ?_⟩
    have hm := hsh (shift (rest.map Prod.fst).sum + μ₀) (Submodule.mem_map_of_mem hrestm)
    rw [← add_assoc, ← map_add] at hm
    rw [List.map_cons, List.sum_cons]
    exact hm

/-- **Dense-reach** (Theorem 4.5 Dense case, paper l. 891–903): if the
injectively colored shifts `S` generate `Q` as an additive monoid
(`ℕS = Q`), then every translate `shift q + μ₀` carries a nonzero vector. -/
theorem dense_reach
    (wd : WeightDecomposition W Μ) (shift : Q →+ Μ)
    (μ₀ : Μ) (v₀ : W) (hv0 : v₀ ≠ 0) (hvm : v₀ ∈ wd.weights μ₀)
    (S : Set Q) (φ : (q : Q) → q ∈ S → L)
    (hφinj : ∀ q (hq : q ∈ S), Function.Injective (LieModule.toEnd ℂ L W (φ q hq)))
    (hφsh : ∀ q (hq : q ∈ S), ∀ μ : Μ,
      Submodule.map (LieModule.toEnd ℂ L W (φ q hq)) (wd.weights μ)
        ≤ wd.weights (shift q + μ))
    (hNS : AddSubmonoid.closure S = ⊤)
    (q : Q) : ∃ w ≠ 0, w ∈ wd.weights (shift q + μ₀) := by
  -- realize q by a pair-list via closure induction
  have hreal : ∀ x : Q, x ∈ AddSubmonoid.closure S →
      ∃ l : List (Q × L),
        (∀ p ∈ l, ∃ hq : p.1 ∈ S, p.2 = φ p.1 hq) ∧ (l.map Prod.fst).sum = x := by
    intro x hx
    apply AddSubmonoid.closure_induction
      (motive := fun y _ => ∃ l : List (Q × L),
        (∀ p ∈ l, ∃ hq : p.1 ∈ S, p.2 = φ p.1 hq) ∧ (l.map Prod.fst).sum = y)
    · -- generator
      intro s hs
      refine ⟨[(s, φ s hs)], ?_, ?_⟩
      · rintro p hp
        have hpeq : p = (s, φ s hs) := List.mem_singleton.mp hp
        subst hpeq
        exact ⟨hs, rfl⟩
      · simp
    · -- zero
      exact ⟨[], by simp, rfl⟩
    · -- addition: concatenate the realizing lists
      rintro x y _ _ ⟨lx, hlx, hsumx⟩ ⟨ly, hly, hsumy⟩
      refine ⟨lx ++ ly, ?_, ?_⟩
      · intro p hp
        rcases List.mem_append.mp hp with h | h
        · exact hlx p h
        · exact hly p h
      · rw [List.map_append, List.sum_append, hsumx, hsumy]
    · exact hx
  have hqin : q ∈ AddSubmonoid.closure S := by
    rw [hNS]
    exact AddSubmonoid.mem_top q
  obtain ⟨l, hlop, hsum⟩ := hreal q hqin
  -- all pairs are good
  have hgood : ∀ p ∈ l, Function.Injective (LieModule.toEnd ℂ L W p.2) ∧
      ∀ μ : Μ, Submodule.map (LieModule.toEnd ℂ L W p.2) (wd.weights μ)
        ≤ wd.weights (shift p.1 + μ) := by
    intro p hp
    obtain ⟨hq, hpeq⟩ := hlop p hp
    rw [hpeq]
    exact ⟨hφinj p.1 hq, hφsh p.1 hq⟩
  obtain ⟨h0, h1⟩ := iterAct_nonzero wd shift l hgood μ₀ v₀ hv0 hvm
  refine ⟨iterAct l v₀, h0, ?_⟩
  rw [hsum] at h1
  exact h1

/-- **Dense support** (Theorem 4.5 Dense case conclusion, paper l. 904–908):
with `ℕS = Q`, the support is exactly the coset `λ₀ + Q`. -/
theorem dense_support
    (wd : WeightDecomposition W Μ) (shift : Q →+ Μ) {gens : Set L}
    (hspan : Submodule.span ℂ gens = ⊤)
    (hshift : ∀ x ∈ gens, ∃ q : Q, ∀ μ : Μ,
      Submodule.map (LieModule.toEnd ℂ L W x) (wd.weights μ)
        ≤ wd.weights (shift q + μ))
    (hsimple : IsSimpleLieModule L W)
    (μ₀ : Μ) (hne : wd.weights μ₀ ≠ ⊥)
    (S : Set Q) (φ : (q : Q) → q ∈ S → L)
    (hφinj : ∀ q (hq : q ∈ S), Function.Injective (LieModule.toEnd ℂ L W (φ q hq)))
    (hφsh : ∀ q (hq : q ∈ S), ∀ μ : Μ,
      Submodule.map (LieModule.toEnd ℂ L W (φ q hq)) (wd.weights μ)
        ≤ wd.weights (shift q + μ))
    (hNS : AddSubmonoid.closure S = ⊤)
    (v₀ : W) (hv0 : v₀ ≠ 0) (hvm : v₀ ∈ wd.weights μ₀) :
    (∀ q : Q, wd.weights (shift q + μ₀) ≠ ⊥) ∧
      (∀ μ : Μ, wd.weights μ ≠ ⊥ → ∃ q : Q, μ = shift q + μ₀) := by
  refine ⟨fun q => ?_, fun μ hμne =>
    single_coset_gen wd shift hspan hshift hsimple μ₀ hne μ hμne⟩
  obtain ⟨w, hw0, hwm⟩ :=
    dense_reach wd shift μ₀ v₀ hv0 hvm S φ hφinj hφsh hNS q
  intro hbot
  rw [hbot] at hwm
  exact hw0 ((Submodule.mem_bot ℂ).mp hwm)

end Abstract

end AffDich
