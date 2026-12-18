import AffDich.ConeGen
import AffDich.Shadow

/-!
# The entry trichotomy (paper §4, Theorem 4.5, l. 815–863) — abstract core

Let `V` be a nonzero simple weight module with a weight decomposition, a
shift-assignable lattice, and the real-root two-coloring `F` (locally
nilpotent shifts, the paper's `F(V)`) versus its complement `Fᶜ = I(V)`
(injective shifts — the partition is justified abstractly by Theorem 3.3,
AD-M1-024/025, and concretely for the ambient model by M9's
`locNilRoots`/`injRoots`).

Exactly one of the following holds:

1. `F = univ` — i.e. `I(V) = ∅`: all real-root shifts are locally nilpotent
   (paper alternative 1, l. 839–841);
2. `I(V) ≠ ∅` and `AddSubmonoid.closure I(V) = ⊤` (the paper's `ℕ I(V) = Q`,
   from Lemmas 4.1 + 4.4) — the **Dense** alternative: every translate of
   the support weight carries a nonzero vector and `Supp V = λ₀ + Q`
   (paper alternative 2, l. 842–849, via M14's `dense_reach`/`dense_support`);
3. `I(V) ≠ ∅` and `AddSubmonoid.closure I(V) ≠ ⊤` — the proper-cone case.
   In this abstract formulation we record the properness of the monoid
   closure; the concrete polar statement (with `E = Q ⊗_ℤ ℝ`, `P = C°`
   nonzero and pointed) is derived in the ambient-model instantiation via
   M2's separation.

**Honest boundary**: the ambient-model `WeightDecomposition` instance, the
real vector space `E = Q ⊗_ℤ ℝ`, and the polar `P = C°` are not part of this
module; the abstract trichotomy records the case distinction with the
Dense case fully assembled.
-/

namespace AffDich

section Abstract

variable {L W Μ Q : Type*} [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup W] [Module ℂ W] [LieRingModule L W] [LieModule ℂ L W]
  [AddCommGroup Μ] [AddCommGroup Q]

/-- **Entry trichotomy** (paper Theorem 4.5, `thm:rank-uniform-entry-trichotomy`).
Given the weight-decomposition data of `single_coset_gen` together with a
total shift assignment `σ : Q → L` and the two-coloring `F` (locally
nilpotent) versus its complement (injective), exactly one of the paper's
three alternatives holds. -/
theorem entry_trichotomy
    (wd : WeightDecomposition W Μ) (shift : Q →+ Μ) {gens : Set L}
    (hspan : Submodule.span ℂ gens = ⊤)
    (hshift : ∀ x ∈ gens, ∃ q : Q, ∀ μ : Μ,
      Submodule.map (LieModule.toEnd ℂ L W x) (wd.weights μ)
        ≤ wd.weights (shift q + μ))
    (hsimple : IsSimpleLieModule L W)
    (μ₀ : Μ) (hne : wd.weights μ₀ ≠ ⊥)
    (v₀ : W) (hv0 : v₀ ≠ 0) (hvm : v₀ ∈ wd.weights μ₀)
    (σ : Q → L)
    (hσsh : ∀ q : Q, ∀ μ : Μ,
      Submodule.map (LieModule.toEnd ℂ L W (σ q)) (wd.weights μ)
        ≤ wd.weights (shift q + μ))
    (F : Set Q)
    (_hF : ∀ q ∈ F, IsLocallyNilpotent (LieModule.toEnd ℂ L W (σ q)))
    (hI : ∀ q ∉ F, Function.Injective (LieModule.toEnd ℂ L W (σ q))) :
    (F = Set.univ) ∨
      ((Fᶜ).Nonempty ∧ AddSubmonoid.closure Fᶜ = ⊤ ∧
        (∀ q : Q, wd.weights (shift q + μ₀) ≠ ⊥) ∧
        (∀ μ : Μ, wd.weights μ ≠ ⊥ → ∃ q : Q, μ = shift q + μ₀)) ∨
      ((Fᶜ).Nonempty ∧ AddSubmonoid.closure Fᶜ ≠ ⊤) := by
  by_cases hIempty : (Fᶜ : Set Q) = ∅
  · -- I = ∅: every shift is locally nilpotent
    refine Or.inl ?_
    have huniv : ∀ q : Q, q ∈ F := by
      intro q
      have hq' : q ∉ Fᶜ := by
        intro hq
        rw [hIempty, Set.mem_empty_iff_false] at hq
        exact hq
      rw [Set.mem_compl_iff] at hq'
      exact Classical.byContradiction hq'
    exact Set.eq_univ_of_forall huniv
  · have hIne : (Fᶜ : Set Q).Nonempty := Set.nonempty_iff_ne_empty.mpr hIempty
    by_cases hclosI : AddSubmonoid.closure Fᶜ = ⊤
    · -- Dense alternative
      refine Or.inr (Or.inl ⟨hIne, hclosI, fun q => ?_, fun μ hμne => ?_⟩)
      · obtain ⟨w, hw0, hwm⟩ :=
          dense_reach wd shift μ₀ v₀ hv0 hvm Fᶜ (fun q hq => σ q)
            (fun q hq => hI q hq) (fun q hq μ => hσsh q μ) hclosI q
        intro hbot
        rw [hbot] at hwm
        exact hw0 ((Submodule.mem_bot ℂ).mp hwm)
      · obtain ⟨_, hd2⟩ := dense_support wd shift hspan hshift hsimple μ₀ hne Fᶜ
          (fun q hq => σ q) (fun q hq => hI q hq) (fun q hq μ => hσsh q μ)
          hclosI v₀ hv0 hvm
        exact hd2 μ hμne
    · -- Proper cone case (polar content deferred to the ambient instantiation)
      exact Or.inr (Or.inr ⟨hIne, hclosI⟩)

end Abstract

end AffDich
