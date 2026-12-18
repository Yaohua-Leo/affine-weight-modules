import AffDich.EntryTrichotomy

/-!
# Alternative 1 of the entry trichotomy, made self-contained

The M16 semantic review recorded finding **D2** (low): `entry_trichotomy`
(`AffDich/EntryTrichotomy.lean`) states its first alternative as `F = univ`
alone, and its proof never uses the hypothesis
`∀ q ∈ F, IsLocallyNilpotent (toEnd (σ q))`.  Consequently the paper's actual
alternative 1 — "`I(V) = ∅`, *so every real-root operator is pointwise locally
nilpotent on `V`*" (l. 839-841) — is not reachable from the trichotomy without
the caller composing it with that hypothesis by hand.  D2 asked for a corollary
making alternative 1 self-contained.

**Delivery note.** D2's suggestion was carried for a while by the scratch file
`_wip_AltOne.lean`, which turned out **not to compile** (`σ` and `F` were never
bound, and the proof's `rw [hfirst] at q` matched nothing).  The corollary is
therefore *proved* here from scratch rather than transcribed.  This module
supplies three statements:

* `all_locNil_of_first` — the corollary D2 asked for: from `F = univ` together
  with the defining property of `F`, every shift operator is locally nilpotent;
* `entry_trichotomy_alt1_locNil` — the trichotomy restated so that alternative 1
  *literally* carries the paper's conclusion (`F = univ` **and** every shift
  locally nilpotent).  Given the same hypotheses the two formulations are
  equivalent, so this is a faithful repackaging rather than a weakening:
  `F = univ` implies the local nilpotence by `all_locNil_of_first`, and the
  other two alternatives are copied verbatim;
* `all_locNil_iff_first` — the converse, showing that the coloring is *exact*:
  over a module with a nonzero vector, "every shift is locally nilpotent" holds
  if and only if `F = univ`.  The forward direction is where the injectivity
  half of the coloring (`hI`) is used: an injective endomorphism of a module
  with a nonzero vector is never locally nilpotent.

**Honest boundary.** These are packaging statements about the abstract
trichotomy: they add no mathematical content beyond `entry_trichotomy`, the
definition of `IsLocallyNilpotent`, and the pre-existing mutual exclusivity
`AffDich.dichotomy_exclusive` (paper Theorem 3.3, `AffDich/Shadow.lean`), which
is exactly the input that `all_locNil_iff_first`'s forward direction consumes —
that direction re-proves it rather than calling it.  In particular these
statements say nothing about the ambient-model instantiation, and nothing about
the polar content of alternative 3.
-/

namespace AffDich

section AltOne

variable {L W Μ Q : Type*} [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup W] [Module ℂ W] [LieRingModule L W] [LieModule ℂ L W]
  [AddCommGroup Μ] [AddCommGroup Q]

omit [AddCommGroup Q] in
/-- **Alternative 1, self-contained** (M16 review, finding D2): if the
trichotomy's first alternative holds (`F = univ`) and membership in `F` means
local nilpotence, then **every** shift operator is pointwise locally nilpotent —
the paper's "every real-root operator is pointwise locally nilpotent on `V`"
(l. 840-841). -/
theorem all_locNil_of_first (σ : Q → L) (F : Set Q)
    (hfirst : F = Set.univ)
    (hF : ∀ q ∈ F, IsLocallyNilpotent (LieModule.toEnd ℂ L W (σ q))) :
    ∀ q : Q, IsLocallyNilpotent (LieModule.toEnd ℂ L W (σ q)) := by
  intro q
  exact hF q (hfirst.symm ▸ Set.mem_univ q)

/-- **The trichotomy with alternative 1 self-contained**: the same statement as
`entry_trichotomy` except that the first alternative now carries the paper's
conclusion as well — `F = univ` **and** every shift operator locally nilpotent.
Given `hF` the two formulations are equivalent, so no information is lost. -/
theorem entry_trichotomy_alt1_locNil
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
    (hF : ∀ q ∈ F, IsLocallyNilpotent (LieModule.toEnd ℂ L W (σ q)))
    (hI : ∀ q ∉ F, Function.Injective (LieModule.toEnd ℂ L W (σ q))) :
    (F = Set.univ ∧ ∀ q : Q, IsLocallyNilpotent (LieModule.toEnd ℂ L W (σ q))) ∨
      ((Fᶜ).Nonempty ∧ AddSubmonoid.closure Fᶜ = ⊤ ∧
        (∀ q : Q, wd.weights (shift q + μ₀) ≠ ⊥) ∧
        (∀ μ : Μ, wd.weights μ ≠ ⊥ → ∃ q : Q, μ = shift q + μ₀)) ∨
      ((Fᶜ).Nonempty ∧ AddSubmonoid.closure Fᶜ ≠ ⊤) := by
  rcases entry_trichotomy wd shift hspan hshift hsimple μ₀ hne v₀ hv0 hvm σ hσsh F
      hF hI with h | h | h
  · exact Or.inl ⟨h, all_locNil_of_first σ F h hF⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

omit [AddCommGroup Q] in
/-- **The coloring is exact**: over a module carrying a nonzero vector, every
shift operator is pointwise locally nilpotent if and only if `F = univ`.  The
forward direction is where the injectivity half of the coloring (`hI`) enters:
an injective endomorphism of a module with a nonzero vector is never locally
nilpotent. -/
theorem all_locNil_iff_first (σ : Q → L) (F : Set Q)
    (hF : ∀ q ∈ F, IsLocallyNilpotent (LieModule.toEnd ℂ L W (σ q)))
    (hI : ∀ q ∉ F, Function.Injective (LieModule.toEnd ℂ L W (σ q)))
    (hW : ∃ v : W, v ≠ 0) :
    (∀ q : Q, IsLocallyNilpotent (LieModule.toEnd ℂ L W (σ q))) ↔
      F = Set.univ := by
  constructor
  · intro h
    refine Set.eq_univ_of_forall fun q => ?_
    by_contra hq
    obtain ⟨v, hv⟩ := hW
    obtain ⟨n, hn⟩ := h q v
    have hinj : Function.Injective ((LieModule.toEnd ℂ L W (σ q)) ^ n) :=
      injective_pow (hI q hq) n
    exact hv (hinj (by rw [hn, map_zero]))
  · intro hfirst
    exact all_locNil_of_first σ F hfirst hF

end AltOne

end AffDich
