import AffDich.GhatSupport
import AffDich.Lemma51

/-!
# `ĝ`-simplicity implies ambient simplicity (M46, item 2)

The paper's §5 standing hypothesis is that `V` is a **simple `ĝ`-module**: l. 421
("`V` is a simple `ĝ`-module"), restated at l. 959-960 as "the fixed nonzero simple
**weight** `ĝ`-module".  The repository's M38/M39 ambient model (`AffDich.Lemma51`)
instead assumes `IsSimpleLieModule (LoopEl N) W` — simplicity for the *bigger*
algebra `LoopEl N`.

`AffDich.GhatSupport`'s honest boundary (M42) recorded that the two hypotheses are
**not equivalent**, that only one direction holds, and that the true direction was
**not formalized**:

> "The **converse does hold** in the canonical restriction setting:
> `LieSubmodule.restr` sends an `LoopEl N`-submodule to a `ĝ`-submodule with the
> *same carrier* (`LieSubmodule.restr_toSubmodule` is `rfl`), so
> `IsSimpleLieModule ↥ĝ W` implies `IsSimpleLieModule (LoopEl N) W` —
> `ĝ`-simplicity is the *stronger* hypothesis.  That implication is **not**
> formalized in this repository."

This module formalizes exactly that implication, and its consequence: the paper's
own hypothesis `IsSimpleLieModule ↥ĝ W` is **enough** to run M38/M39's ambient-model
Theorem 3.3 / Corollary 5.3 chain (`dichotomy_real_root`,
`isRealRootLocNil_of_no_injective`, `weylAff_image_suppSet_of_no_injective`,
`weylAff_mem_suppSet_of_no_injective`), so the simplicity input of those theorems
need no longer be *assumed* separately from the paper's.

**Why this direction is the one that holds.**  Every `LoopEl N`-submodule is
`ĝ`-stable (the `ĝ`-action on `W` is the restriction of the `LoopEl N`-action,
`LieSubalgebra.lieRingModule`), so the `ĝ`-submodules of `W` are *more* numerous
than the `LoopEl N`-submodules; a module with fewer trivial submodules is the
simpler one.  The proof is therefore the carrier transport
`LieSubmodule.restr_toSubmodule`: restrict an arbitrary `LoopEl N`-submodule `p` to
`ĝ`, apply `ĝ`-simplicity, and transport the conclusion back along the *same*
carrier.  Nothing else is needed — no finite-dimensionality, no `ĥ`-semisimplicity,
no `Nontrivial W`.

**Honest boundary.**

* **This does not remove the ambient action.**  Every theorem below still lives in a
  typeclass context containing `[LieRingModule (LoopEl N) W]` /
  `[LieModule ℂ (LoopEl N) W]`.  What the module removes is the need to *assume*
  ambient simplicity — not the need for the ambient action itself.  Rebuilding the
  support machinery on the bare `ĝ`-module is M42's item 1 and remains open.
* **The four Part-3 statements are already carried by M41.**  `AffDich.GhatDichotomy`
  (AD-M41-012..015) states all four under the same `↥ĝ`-hypothesis, by a different
  route; the Part-3 theorems restate them along the M39 ambient chain.  This module's
  *new statement* content is therefore Parts 1-2 (AD-M46-022/023) alone.
* **The reverse implication is false and is not formalized.**
  `IsSimpleLieModule (LoopEl N) W` does **not** imply `IsSimpleLieModule ↥ĝ W`: a
  `ĝ`-submodule need not be `LoopEl N`-stable.  As in `GhatSupport` (M42's review F2)
  and `GhatDichotomy` (`known_gaps` UPDATE 22), the counterexample is asserted but
  **not formalized**.
* **The `ĥ ≤ ĝ` analogue is the same lemma and is not stated.**  `ĥ`-simplicity
  implies `ĝ`-simplicity by `LoopEl.cartan_le_ghat` through the very same argument;
  the paper never uses it, so no target is spent on it.
* **`Nontrivial W` is not assumed.**  As in M41/M42, the Lean hypotheses are
  strictly weaker than the paper's and the statements strictly stronger; every
  statement is also true for `W = 0`.
-/

namespace AffDich

/-! ## Part 1 — simplicity transfers up a Lie subalgebra -/

/-- **Simplicity transfers from a Lie subalgebra to the whole algebra.**  If `M` is
a simple `↥H`-module for a Lie subalgebra `H ≤ L`, then `M` is a simple `L`-module.

Every `L`-submodule `p` restricts (`LieSubmodule.restr`) to an `H`-submodule with
the *same carrier* (`LieSubmodule.restr_toSubmodule` is `rfl`), so `p` is trivial
whenever its restriction is.  This is the abstract core of M42's outstanding item;
the `ĝ` case below is its instantiation. -/
theorem isSimpleLieModule_of_isSimpleLieModule_subalgebra
    {L M : Type*} [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup M] [Module ℂ M] [LieRingModule L M] [LieModule ℂ L M]
    (H : LieSubalgebra ℂ L) (h : IsSimpleLieModule ↥H M) :
    IsSimpleLieModule L M := by
  intro p
  rcases h (p.restr H) with hp | hp
  · left
    rwa [LieSubmodule.restr_toSubmodule] at hp
  · right
    rwa [LieSubmodule.restr_toSubmodule] at hp

/-! ## Part 2 — the `ĝ` case: M42's outstanding item -/

section Ghat

variable {N : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
  [LieRingModule (LoopEl N) W] [LieModule ℂ (LoopEl N) W]

/-- **M42's outstanding item: `ĝ`-simplicity implies ambient simplicity.**  The
paper's hypothesis `IsSimpleLieModule ↥ĝ W` (l. 421, l. 959-960) is *stronger* than
the ambient `IsSimpleLieModule (LoopEl N) W` used by the M38/M39 ambient model, so
it may be fed to that model directly.  This is
`isSimpleLieModule_of_isSimpleLieModule_subalgebra` at `H = ĝ`. -/
theorem isSimpleLieModule_of_isSimpleLieModule_ghat
    (h : IsSimpleLieModule ↥(LoopEl.ghatLieSubalgebra (N := N)) W) :
    IsSimpleLieModule (LoopEl N) W :=
  isSimpleLieModule_of_isSimpleLieModule_subalgebra
    (LoopEl.ghatLieSubalgebra (N := N)) h

end Ghat

/-! ## Part 3 — the ambient-model chain under the paper's hypothesis

`AffDich.Lemma51` states Theorem 3.3 at the real roots and Corollary 5.3 under the
ambient hypothesis `IsSimpleLieModule (LoopEl N) W`.  The four theorems below are
the same statements with that hypothesis replaced by the paper's own
`IsSimpleLieModule ↥ĝ W`, routed through Part 2.

**What is new here is the route, not the statements.**  `AffDich.GhatDichotomy`
(M41) already carries all four propositions under the paper's `↥ĝ`-hypothesis --
`dichotomy_real_root_ghat_ambient`, `isRealRootLocNil_of_no_injective_ghat`,
`weylAff_image_suppSet_of_no_injective_ghat`, `weylAff_mem_suppSet_of_no_injective_ghat`
(AD-M41-012..015) -- proved through that module's definitional bridge; the four
below reach the *same* propositions along the M39 ambient chain instead.  They are
registered separately because they are distinct declarations with an independent
proof path, and the registry states the type identity explicitly (`paper_statement`
of AD-M46-024..027).  M41's own "assembly half" -- rebuilding `suppSet`, `weylAff`
and `IsRealRootLocNil` on the **bare** `ĝ`-module -- is *not* what these four do, and
it remains open. -/

section Assembly

variable {N : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
  [LieRingModule (LoopEl N) W] [LieModule ℂ (LoopEl N) W]

/-- **Theorem 3.3 (`lem:real-root-operator-dichotomy`) at the real roots, under the
paper's own simplicity hypothesis.**  For a module whose restriction to `ĝ` is
simple, every real-root operator `x_γ` is injective or pointwise locally nilpotent.
Same statement as `dichotomy_real_root`, with `IsSimpleLieModule (LoopEl N) W`
derived from `IsSimpleLieModule ↥ĝ W`. -/
theorem dichotomy_real_root_of_ghat_simple
    (hsimple : IsSimpleLieModule ↥(LoopEl.ghatLieSubalgebra (N := N)) W)
    (i j : Fin N) (hij : i ≠ j) (r : ℤ) :
    Function.Injective (LieModule.toEnd ℂ (LoopEl N) W (sl2E i j r))
      ∨ IsLocallyNilpotent (LieModule.toEnd ℂ (LoopEl N) W (sl2E i j r)) :=
  dichotomy_real_root (isSimpleLieModule_of_isSimpleLieModule_ghat hsimple) i j hij r

/-- **The paper's l. 875-876 under the paper's own simplicity hypothesis**: if no
real-root operator is injective, every real-root operator is pointwise locally
nilpotent.  Same statement as `isRealRootLocNil_of_no_injective`, with the
simplicity hypothesis weakened to the paper's `ĝ`-form. -/
theorem isRealRootLocNil_of_no_injective_of_ghat_simple
    (hsimple : IsSimpleLieModule ↥(LoopEl.ghatLieSubalgebra (N := N)) W)
    (hI : ∀ (i j : Fin N), i ≠ j → ∀ r : ℤ,
      ¬ Function.Injective (LieModule.toEnd ℂ (LoopEl N) W (sl2E i j r))) :
    IsRealRootLocNil N W :=
  isRealRootLocNil_of_no_injective
    (isSimpleLieModule_of_isSimpleLieModule_ghat hsimple) hI

/-- **Corollary 5.3 (`cor:all-real-weyl-invariance`) under the paper's own
simplicity hypothesis**: `W_aff Supp V = Supp V`.  Same statement as
`weylAff_image_suppSet_of_no_injective`, with the simplicity hypothesis weakened to
the paper's `ĝ`-form. -/
theorem weylAff_image_suppSet_of_no_injective_of_ghat_simple
    (hsimple : IsSimpleLieModule ↥(LoopEl.ghatLieSubalgebra (N := N)) W)
    (hI : ∀ (i j : Fin N), i ≠ j → ∀ r : ℤ,
      ¬ Function.Injective (LieModule.toEnd ℂ (LoopEl N) W (sl2E i j r)))
    (w : weylAff N) : (w : Equiv.Perm _) '' suppSet N W = suppSet N W :=
  weylAff_image_suppSet_of_no_injective
    (isSimpleLieModule_of_isSimpleLieModule_ghat hsimple) hI w

/-- The pointwise form of `weylAff_image_suppSet_of_no_injective_of_ghat_simple`. -/
theorem weylAff_mem_suppSet_of_no_injective_of_ghat_simple
    (hsimple : IsSimpleLieModule ↥(LoopEl.ghatLieSubalgebra (N := N)) W)
    (hI : ∀ (i j : Fin N), i ≠ j → ∀ r : ℤ,
      ¬ Function.Injective (LieModule.toEnd ℂ (LoopEl N) W (sl2E i j r)))
    (w : weylAff N) {μ : LoopEl.cartan N →ₗ[ℂ] ℂ} (hμ : μ ∈ suppSet N W) :
    (w : Equiv.Perm _) μ ∈ suppSet N W :=
  weylAff_mem_suppSet_of_no_injective
    (isSimpleLieModule_of_isSimpleLieModule_ghat hsimple) hI w hμ

end Assembly

end AffDich
