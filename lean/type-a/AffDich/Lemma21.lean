import AffDich.WeightModule

/-!
# The ambient-model Lemma 2.1: weight spaces, lattice shifts, single coset

Paper Lemma 2.1 (`lem:single-root-lattice-coset`, main.tex l. 328–346) for a
nonzero simple weight `ĝ`-module: `Supp V ⊆ λ₀ + Q` for a support weight
`λ₀`.

This module delivers the generator version of the single-coset principle
(`single_coset_gen`), capturing the proof core of Lemma 2.1 with the weight
decomposition, shift property, and simplicity as explicit hypotheses.
-/

namespace AffDich

section Abstract

variable {L W Μ Q : Type*} [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup W] [Module ℂ W] [LieRingModule L W] [LieModule ℂ L W]
  [AddCommGroup Μ] [AddCommGroup Q]

/-- **Single-coset principle, generator version**: same conclusion as
`single_coset`, but the shift property is only required on a set `gens`
spanning `L` as a vector space; the stability of the `λ₀`-coset weight sum
then extends to all of `L` by linearity of the action. -/
theorem single_coset_gen
    (wd : WeightDecomposition W Μ) (shift : Q →+ Μ) {gens : Set L}
    (hspan : Submodule.span ℂ gens = ⊤)
    (hshift : ∀ x ∈ gens, ∃ q : Q, ∀ μ : Μ,
      Submodule.map (LieModule.toEnd ℂ L W x) (wd.weights μ)
        ≤ wd.weights (shift q + μ))
    (hsimple : IsSimpleLieModule L W)
    (μ₀ : Μ) (hne : wd.weights μ₀ ≠ ⊥)
    (μ : Μ) (hμne : wd.weights μ ≠ ⊥) :
    ∃ q : Q, μ = shift q + μ₀ := by
  classical
  set T : Set W := {v : W | ∃ q : Q, v ∈ wd.weights (shift q + μ₀)} with hT
  set W₀ : Submodule ℂ W := Submodule.span ℂ T with hW₀sp
  have h0 : shift 0 + μ₀ = μ₀ := by rw [map_zero, zero_add]
  have hw₀ : wd.weights μ₀ ≤ W₀ := by
    intro z hz
    exact Submodule.subset_span ⟨0, by rw [h0]; exact hz⟩
  -- Step 1: generators stabilize W₀
  have hstabgen : ∀ x ∈ gens, ∀ v ∈ W₀, LieModule.toEnd ℂ L W x v ∈ W₀ := by
    intro x hx v hv
    induction hv using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨q, hq⟩ := hw
      obtain ⟨q₀, hq₀⟩ := hshift x hx
      refine Submodule.subset_span ⟨q₀ + q, ?_⟩
      rw [map_add, add_assoc]
      exact hq₀ (shift q + μ₀) (Submodule.mem_map_of_mem hq)
    | zero =>
      rw [map_zero]
      exact Submodule.zero_mem W₀
    | add v₁ v₂ _ _ h1 h2 =>
      rw [map_add]
      exact Submodule.add_mem _ h1 h2
    | smul a v _ h1 =>
      rw [map_smul]
      exact W₀.smul_mem a h1
  -- Step 2: stability extends to all of L
  have hstab : ∀ x : L, ∀ v ∈ W₀, LieModule.toEnd ℂ L W x v ∈ W₀ := by
    intro x
    have hxmem : x ∈ Submodule.span ℂ gens := by
      rw [hspan]
      exact Submodule.mem_top
    induction hxmem using Submodule.span_induction with
    | mem u hu => exact hstabgen u hu
    | zero =>
      intro v _
      rw [map_zero]
      exact Submodule.zero_mem _
    | add x₁ x₂ _ _ h1 h2 =>
      intro v hv
      rw [map_add]
      exact Submodule.add_mem _ (h1 v hv) (h2 v hv)
    | smul a x _ h1 =>
      intro v hv
      rw [map_smul]
      exact W₀.smul_mem a (h1 v hv)
  -- Step 3: W₀ is a Lie submodule
  have hW₀exists : ∃ p : LieSubmodule ℂ L W, (p : Submodule ℂ W) = W₀ := by
    refine ⟨{ toSubmodule := W₀, lie_mem := ?_ }, rfl⟩
    intro x y hy
    exact hstab x y hy
  obtain ⟨W₀lie, hW₀liesub⟩ := hW₀exists
  -- Step 4: W₀ ≠ ⊥ (as a Submodule, since LieSubmodule bottom coerces to Submodule bottom)
  have hne0sub : (W₀lie : Submodule ℂ W) ≠ ⊥ := by
    intro hbot
    refine hne ((Submodule.eq_bot_iff (wd.weights μ₀)).mpr fun x hx => ?_)
    have hxW : x ∈ (W₀lie : Submodule ℂ W) := by
      rw [hW₀liesub]
      exact hw₀ hx
    rw [hbot] at hxW
    exact (Submodule.mem_bot ℂ).mp hxW
  -- Step 5: simplicity forces W₀ = ⊤
  have htop : (W₀lie : Submodule ℂ W) = ⊤ :=
    (hsimple W₀lie).resolve_left hne0sub
  -- Step 6: take a nonzero vector from weights μ
  obtain ⟨v, hvμ, hv0⟩ : ∃ v ∈ wd.weights μ, v ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hμne ((Submodule.eq_bot_iff (wd.weights μ)).mpr fun x hx => hc x hx)
  -- Step 7: separation gives the contradiction
  by_contra hcon
  push Not at hcon
  have hdisj : Disjoint (wd.weights μ) W₀ := by
    refine (wd.disj μ).mono_right ?_
    refine Submodule.span_le.mpr ?_
    rintro w ⟨q, hq⟩
    exact Submodule.mem_iSup_of_mem (⟨shift q + μ₀, Ne.symm (hcon q)⟩ : {ν : Μ // ν ≠ μ}) hq
  have hvin : v ∈ W₀ := by
    rw [← hW₀liesub, htop]
    exact Submodule.mem_top
  have hmem : v ∈ (wd.weights μ ⊓ W₀ : Submodule ℂ W) :=
    Submodule.mem_inf.mpr ⟨hvμ, hvin⟩
  rw [hdisj.eq_bot] at hmem
  exact hv0 ((Submodule.mem_bot ℂ).mp hmem)

end Abstract

end AffDich
