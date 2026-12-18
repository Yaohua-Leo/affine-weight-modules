import AffDich.GhatDichotomy

/-!
# M42: the support machinery at the paper's own algebra `ĝ`

The paper's Lie algebra is `ĝ = sl_N ⊗ ℂ[t,t⁻¹] ⊕ ℂc ⊕ ℂd` (main.tex l. 208-216)
and its module `V` of §5 is a **`ĝ`-module**; the support `Supp V ⊆ ĥ*` is
defined (l. 311-313) from the Cartan eigenspaces `V_μ = {v : hv = μ(h)v, h ∈ ĥ}`
(l. 307-308).  Corollary 5.3 (`cor:all-real-weyl-invariance`, l. 1069-1090)
concludes `W_aff Supp V = Supp V`.

M41 (`AffDich.GhatDichotomy`) closed the *simplicity-hypothesis* half of M39's
review finding F1 by running the operator dichotomy (Theorem 3.3) at `ĝ`, so that
`dichotomy_real_root_ghat` carries the paper's own hypothesis
`IsSimpleLieModule ↥ĝ W`.  Its honest boundary recorded the remaining half as
follows (verbatim):

> **The dichotomy (Theorem 3.3) is formalized at the paper's generality; the
> assembly (Corollary 5.3) is not.**  [...]  The theorems of Deliverable 3's last
> three bullets, and the whole support machinery they conclude about
> (`AffDich.suppSet`, `AffDich.weylAff`, `AffDich.IsRealRootLocNil`), live on the
> ambient model and therefore assume that `W` carries an `LoopEl N`-action from
> which the `ĝ`-action is derived by restriction.  The paper's `V` is a `ĝ`-module
> with no such extra structure, so those three statements ask for **strictly more**
> structure than the paper does.  Reducing them to the paper's bare `ĝ`-module
> generality would require the support machinery to be rebuilt over `ĝ`; that is
> not attempted here.

**This module performs that rebuild.**  Every object of Deliverables 1, 2 and 4
below lives on a module that carries a `ĝ`-action and nothing more; no ambient
`LoopEl N`-action appears in the typeclass context of any of those.  The
definitional bridge of Deliverable 3 is the deliberate exception: it is stated
for a module carrying *both* an `LoopEl N`-action and the `ĝ`-action obtained
from it by restriction, precisely so that the two objects can be compared.

**Deliverable 1 — `ĥ ≤ ĝ` and the inclusion.**

Paper §2 puts the Cartan subalgebra `ĥ = h₀ ⊕ ℂc ⊕ ℂd` inside `ĝ`.  The module
records this as `LoopEl.cartan_le_ghat` (its generators `hEl i j`, `cEl`, `dEl`
already lie in `ĝ` by M41's `hEl_mem_ghat` and M10's `cEl_mem_ghat` /
`dEl_mem_ghat`), and packages it as the `ℂ`-linear inclusion
`LoopEl.cartanIncl N : ↥(LoopEl.cartan N) →ₗ[ℂ] ↥ĝ`.  **This is what makes the
`ĥ`-action available on a bare `ĝ`-module**, and hence what makes the rebuild
possible at all.

**Deliverable 2 — the `ĝ`-model support machinery.**

* `cartanEigenGhat N W μ` — the paper's `V_μ` (l. 307-308) for a bare `ĝ`-module:
  `{v : ∀ h ∈ ĥ, (cartanIncl N h) • v = μ(h) • v}`, the `ĝ`-analogue of M17's
  `AffDich.cartanEigen`;
* `suppSetGhat N W` — the paper's `Supp V` (l. 311-313), `{μ : V_μ ≠ 0}`;
* `IsFiniteCyclicGhat N W μ` — M38's Lemma-5.1 stand-in `IsFiniteCyclic`
  (some nonzero `μ`-eigenvector has finite-dimensional `sl₂`-cyclic span for every
  real root), with the operators read in `ĝ`;
* `IsRealRootLocNilGhat N W` — M39's `IsRealRootLocNil` (every real-root operator
  is pointwise locally nilpotent), with the operators read in `ĝ`.

**Deliverable 3 — the definitional bridge back to the ambient-model definitions.**

For a module that carries *both* an `LoopEl N`-action and the `ĝ`-action obtained
from it by restriction, the new objects **are** the old ones — not merely
equivalent: mathlib's `LieSubalgebra.lieRingModule` defines the restricted bracket
as `⁅(x : LoopEl N), m⁆`, so `LoopEl.toEnd_cartanIncl` is `rfl`, and the
consequence is the family `cartanEigenGhat_eq_cartanEigen`,
`suppSetGhat_eq_suppSet`, `isFiniteCyclicGhat_iff`, `isRealRootLocNilGhat_iff`.
This is the precise sense in which the rebuild *loses nothing*: it is the same
mathematics, on a smaller hypothesis class.  M39's and M41's ambient-model
theorems are left **byte-identical** and remain valid statements about the
ambient convention.

**Deliverable 4 — Corollary 5.3 at the paper's own generality.**

* `root_vector_eigen_shift_ghat`, `hshift_root_ghat`,
  `el_iterate_mem_cartanEigenGhat` — the §2 root-vector shift
  `x_γ : V_μ → V_{μ+γ}` (l. 312-315, 338-345) and its iterates (l. 1027, 1033),
  re-run at `ĝ`.  These are the `ĝ`-analogues of M17's `root_vector_eigen_shift`,
  M20's `hshift_root` and M36's `el_iterate_mem_cartanEigen`; the proofs are the
  same Leibniz computations, with `↥ĝ` in place of `LoopEl N`;
* `sl2Rels_triple_ghat` — the `sl₂` relations of the standard triple of a real
  root, read in `ĝ`;
* `cartanEigenGhat_reflected_ne_bot` — **the paper's `s_γ μ ∈ Supp V`** (Lemma 5.2,
  l. 1036-1037) at `ĝ`, the `ĝ`-analogue of M36's `cartanEigen_reflected_ne_bot`;
* `sReflect_mem_suppSetGhat`, `sReflectPerm_image_suppSetGhat` — the single
  reflection maps the support onto itself (l. 1095-1097);
* `weylAff_image_suppSetGhat`, `weylAff_mem_suppSetGhat` — **`W_aff Supp V = Supp V`**
  for a bare `ĝ`-module, from the Lemma-5.1 stand-in `IsFiniteCyclicGhat`;
* `weylAff_image_suppSetGhat_of_no_injective`,
  `weylAff_mem_suppSetGhat_of_no_injective` — **the paper's Corollary 5.3 with its
  §5 standing hypothesis `I(V) = ∅` and its own simplicity hypothesis
  `IsSimpleLieModule ↥ĝ W`**, the Lemma-5.1 hypothesis discharged via
  `IsRealRootLocNilGhat` and the operator dichotomy `dichotomy_real_root_ghat`
  (M41).  These are the `ĝ`-module statements M41's honest boundary recorded as
  missing.

**A note on `weylAff` — it does *not* need rebuilding.**  M41's next-round list
grouped `weylAff` with `suppSet`, `cartanEigen` and `IsRealRootLocNil` as
"defined by the `LoopEl N`-action".  That grouping is too coarse: M38's
`weylAffGens`, `weylAff`, `sReflect` and `sReflectPerm` (`AffDich.WeylAffine`)
live on `Equiv.Perm (LoopEl.cartan N →ₗ[ℂ] ℂ)`, i.e. on the dual of `ĥ`, and their
definitions mention neither `W` nor any `LoopEl N`-action.  Only the objects that
quantify over the *module* (`cartanEigen`, `suppSet`, `IsFiniteCyclic`,
`IsRealRootLocNil`) needed migrating.  The group `weylAff N` is used here
verbatim, from `AffDich.WeylAffine`, and the generation step
`AffDich.closure_le_setStabilizer` is reused as is.

**Honest boundary.**

* **Lemma 5.1 is still not discharged.**  `IsFiniteCyclicGhat` and
  `IsRealRootLocNilGhat` are the same Lemma-5.1 stand-ins as M38's and M39's,
  merely read in `ĝ`.  The derivation of finite-dimensionality of `U(𝔰_γ)v` for
  all of `Supp V` from pointwise local nilpotence is still carried as a hypothesis
  (`IsRealRootLocNilGhat`) or weakened to an `∃` (`IsFiniteCyclicGhat`); see M38's
  and M39's boundaries, unchanged.
* **`I(V) = ∅` is read at the basis real-root vectors.**  `hI` below quantifies
  the basis vector `x_ij(r) = sl2E i j r` of the (one-dimensional) real root space,
  not an arbitrary nonzero element of it.  The paper's normalization-independence
  (l. 454-455) remains the unformalized step recorded as M41's boundary.
* **`W_aff` is still not identified with the Coxeter group of type `A_n^{(1)}`,
  and its `Q`-preservation is still not proved** (M38 boundary (c)).  The
  statements are vacuous for `N ≤ 1` (`weylAffGens N = ∅`).
* **The two simplicity hypotheses are not equivalent, and only one direction is
  formalized.**  `IsSimpleLieModule ↥ĝ W` does **not** follow from
  `IsSimpleLieModule (LoopEl N) W`: an `LoopEl N`-submodule need not be `ĝ`-stable,
  so restricting a simple `LoopEl N`-module to `ĝ` can destroy simplicity (M41's
  boundary records why; the counterexample is not formalized).  The **converse does
  hold** in the canonical restriction setting: `LieSubmodule.restr` sends an
  `LoopEl N`-submodule to a `ĝ`-submodule with the *same carrier*
  (`LieSubmodule.restr_toSubmodule` is `rfl`), so `IsSimpleLieModule ↥ĝ W` implies
  `IsSimpleLieModule (LoopEl N) W` — `ĝ`-simplicity is the *stronger* hypothesis.
  That implication is **not** formalized in this repository.  The earlier wording
  called the two hypotheses "independent"; M42's review refuted that (F2), and the
  same false sentence survives in the review-bound `AffDich/GhatDichotomy` module,
  where it is registered in `known_gaps` UPDATE 22 rather than edited.  This module
  uses the paper's `IsSimpleLieModule ↥ĝ W`; M41's ambient form remains available.
* **The bridge does not create a `LoopEl N`-action.**  `cartanEigenGhat_eq_cartanEigen`
  and its siblings are implications *given* an ambient action; they do not assert
  that the paper's `V` has one.  The paper-faithful statements are the `...Ghat`
  ones, whose typeclass contexts mention `↥ĝ` alone.
* **`Nontrivial W` is not assumed.**  As in M41, every statement is also true for
  `W = 0`; the Lean hypotheses are strictly weaker than the paper's, and the
  statements strictly stronger — a safe direction.
* **`ĥ`-semisimplicity is not assumed either.**  The paper's §5 standing hypothesis
  is a *weight* `ĝ`-module: `V = ⊕_μ V_μ` with `V` `ĥ`-semisimple (l. 303-305),
  "the fixed nonzero simple **weight** `ĝ`-module" (l. 959-960, repeated at
  l. 1131).  Nothing here requires `ĥ`-semisimplicity — `cartanEigenGhat` is the
  *defined* joint eigenspace, which may be `⊥` or may fail to span.  So the Lean
  hypotheses are again strictly weaker and the statements strictly stronger; on the
  paper's semisimple modules the `...Ghat` objects agree with the paper's `V_μ` and
  `Supp V`.  (M42 review F3.)
-/

namespace AffDich

/-! ## Part 1 — `ĥ ≤ ĝ` and the inclusion `ĥ → ĝ` -/

namespace LoopEl

variable {N : ℕ}

/-- **`ĥ ≤ ĝ`** (paper §2, l. 217-222: `ĥ = h₀ ⊕ ℂc ⊕ ℂd` and `ĥ ⊆ ĝ`).  Each
generator of `ĥ = span {hEl i j} ∪ {cEl, dEl}` lies in `ĝ`: `hEl i j = E_ii - E_jj`
has trace `1 - 1 = 0` (M41's `hEl_mem_ghat`), and `cEl`, `dEl` have zero matrix
part (M10's `cEl_mem_ghat`, `dEl_mem_ghat`).  Closure under sums and scalar
multiples is `ghat`'s being a submodule. -/
theorem cartan_le_ghat (N : ℕ) : cartan N ≤ ghat (N := N) := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem u hu =>
    rcases hu with ⟨p, rfl⟩ | rfl | rfl
    · exact hEl_mem_ghat p.1 p.2
    · exact cEl_mem_ghat
    · exact dEl_mem_ghat
  | zero => exact (ghat (N := N)).zero_mem
  | add x y _ _ h1 h2 => exact (ghat (N := N)).add_mem h1 h2
  | smul a x _ h1 => exact (ghat (N := N)).smul_mem a h1

/-- The inclusion `ĥ → ĝ` as a `ℂ`-linear map.  This is the map along which the
`ĥ`-action on a bare `ĝ`-module is read: the paper's `V_μ` quantifies over
`h ∈ ĥ`, and `cartanIncl N h` is that `h` seen inside `ĝ`. -/
noncomputable def cartanIncl (N : ℕ) :
    LoopEl.cartan N →ₗ[ℂ] ↥(ghatLieSubalgebra (N := N)) where
  toFun h := ⟨h.val, cartan_le_ghat N h.2⟩
  map_add' h₁ h₂ := by ext; rfl
  map_smul' c h := by ext; rfl

/-- The inclusion is the identity on the underlying ambient element. -/
@[simp] theorem cartanIncl_coe (N : ℕ) (h : LoopEl.cartan N) :
    ((cartanIncl N h : ↥(ghatLieSubalgebra (N := N))) : LoopEl N) = h.val := rfl

end LoopEl

/-! ## Part 2 — the `ĝ`-model support machinery -/

section GhatModel

variable {N : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
  [LieRingModule ↥(LoopEl.ghatLieSubalgebra (N := N)) W]
  [LieModule ℂ ↥(LoopEl.ghatLieSubalgebra (N := N)) W]

/-- **The Cartan eigenspace of a bare `ĝ`-module** — the paper's `V_μ`
(l. 307-308: `V_μ = {v : hv = μ(h)v for every h ∈ ĥ}`), for a module that carries
a `ĝ`-action and no ambient `LoopEl N`-action.  The `ĥ`-action is read through the
inclusion `LoopEl.cartanIncl N` of Part 1.  This is the `ĝ`-analogue of M17's
`AffDich.cartanEigen`. -/
noncomputable def cartanEigenGhat (N : ℕ) (W : Type*) [AddCommGroup W] [Module ℂ W]
    [LieRingModule ↥(LoopEl.ghatLieSubalgebra (N := N)) W]
    [LieModule ℂ ↥(LoopEl.ghatLieSubalgebra (N := N)) W]
    (μ : LoopEl.cartan N →ₗ[ℂ] ℂ) : Submodule ℂ W where
  carrier := {v : W | ∀ h : LoopEl.cartan N,
    LieModule.toEnd ℂ ↥(LoopEl.ghatLieSubalgebra (N := N)) W (LoopEl.cartanIncl N h) v
      = μ h • v}
  add_mem' := fun ha hb h => by rw [map_add, ha h, hb h, ← smul_add]
  zero_mem' := fun h => by rw [map_zero, smul_zero]
  smul_mem' := fun c v hv h => by rw [map_smul, hv h, smul_comm]

/-- Membership in the `ĝ`-model Cartan eigenspace. -/
theorem mem_cartanEigenGhat {μ : LoopEl.cartan N →ₗ[ℂ] ℂ} {v : W} :
    v ∈ cartanEigenGhat N W μ ↔ ∀ h : LoopEl.cartan N,
      LieModule.toEnd ℂ ↥(LoopEl.ghatLieSubalgebra (N := N)) W (LoopEl.cartanIncl N h) v
        = μ h • v := Iff.rfl

/-- **The support of `V`** — the paper's `Supp V = {μ ∈ ĥ* : V_μ ≠ 0}`
(l. 311-313), for a bare `ĝ`-module.  The `ĝ`-analogue of M38's
`AffDich.suppSet`. -/
noncomputable def suppSetGhat (N : ℕ) (W : Type*) [AddCommGroup W] [Module ℂ W]
    [LieRingModule ↥(LoopEl.ghatLieSubalgebra (N := N)) W]
    [LieModule ℂ ↥(LoopEl.ghatLieSubalgebra (N := N)) W] :
    Set (LoopEl.cartan N →ₗ[ℂ] ℂ) :=
  {μ | cartanEigenGhat N W μ ≠ ⊥}

/-- Membership in the `ĝ`-model support is nonvanishing of the eigenspace. -/
theorem mem_suppSetGhat {μ : LoopEl.cartan N →ₗ[ℂ] ℂ} :
    μ ∈ suppSetGhat N W ↔ cartanEigenGhat N W μ ≠ ⊥ := Iff.rfl

/-- **The Lemma-5.1 hypothesis at a single weight, over `ĝ`.**  Some nonzero
`μ`-eigenvector has finite-dimensional `sl₂`-cyclic span for every real root —
M38's `AffDich.IsFiniteCyclic` with the operators read in `ĝ`.  The cyclic span
`cyclicSpan` and its finite-dimensionality are statements about the two
endomorphisms alone (`AffDich.cyclicSpan`, `AffDich.Sl2String`), so nothing about
`LoopEl N` enters beyond `sl2E i j r`, `sl2F i j r ∈ ĝ`. -/
def IsFiniteCyclicGhat (N : ℕ) (W : Type*) [AddCommGroup W] [Module ℂ W]
    [LieRingModule ↥(LoopEl.ghatLieSubalgebra (N := N)) W]
    [LieModule ℂ ↥(LoopEl.ghatLieSubalgebra (N := N)) W]
    (μ : LoopEl.cartan N →ₗ[ℂ] ℂ) : Prop :=
  ∃ v : W, v ≠ 0 ∧ v ∈ cartanEigenGhat N W μ ∧
    ∀ (i j : Fin N) (hij : i ≠ j) (r : ℤ),
      FiniteDimensional ℂ (cyclicSpan
        (LieModule.toEnd ℂ ↥(LoopEl.ghatLieSubalgebra (N := N)) W
          ⟨sl2E i j r, LoopEl.sl2E_mem_ghat i j hij r⟩)
        (LieModule.toEnd ℂ ↥(LoopEl.ghatLieSubalgebra (N := N)) W
          ⟨sl2F i j r, LoopEl.sl2F_mem_ghat i j hij r⟩) v)

/-- **The paper's §5 hypothesis on real-root operators, over `ĝ`.**  Every real
root `γ = ρ_ij(r)` (`i ≠ j`, `r ∈ ℤ`, l. 259-265) acts pointwise locally
nilpotently in both root directions (l. 967-969), with the operators read in `ĝ`.
This is M39's `AffDich.IsRealRootLocNil` at the paper's own algebra. -/
def IsRealRootLocNilGhat (N : ℕ) (W : Type*) [AddCommGroup W] [Module ℂ W]
    [LieRingModule ↥(LoopEl.ghatLieSubalgebra (N := N)) W]
    [LieModule ℂ ↥(LoopEl.ghatLieSubalgebra (N := N)) W] : Prop :=
  ∀ (i j : Fin N) (hij : i ≠ j) (r : ℤ),
    IsLocallyNilpotent (LieModule.toEnd ℂ ↥(LoopEl.ghatLieSubalgebra (N := N)) W
      ⟨sl2E i j r, LoopEl.sl2E_mem_ghat i j hij r⟩) ∧
      IsLocallyNilpotent (LieModule.toEnd ℂ ↥(LoopEl.ghatLieSubalgebra (N := N)) W
        ⟨sl2F i j r, LoopEl.sl2F_mem_ghat i j hij r⟩)

/-- A weight satisfying the Lemma-5.1 hypothesis over `ĝ` is a support weight. -/
theorem suppSetGhat_of_isFiniteCyclicGhat {μ : LoopEl.cartan N →ₗ[ℂ] ℂ}
    (h : IsFiniteCyclicGhat N W μ) : μ ∈ suppSetGhat N W := by
  obtain ⟨v, hvne, hv, -⟩ := h
  intro hbot
  rw [hbot] at hv
  exact hvne ((Submodule.mem_bot ℂ).mp hv)

end GhatModel

/-! ## Part 3 — the definitional bridge to the ambient-model definitions -/

section Bridge

variable {N : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
  [LieRingModule (LoopEl N) W] [LieModule ℂ (LoopEl N) W]

/-- **The `ĥ`-inclusion acts as the ambient `ĥ`-element.**  For `h ∈ ĥ`, the
endomorphism attached to the `ĝ`-element `cartanIncl N h` equals the ambient
endomorphism of `h`.  This holds by `rfl`: mathlib's `LieSubalgebra.lieRingModule`
defines the restricted bracket as `⁅(x : LoopEl N), m⁆`, and `cartanIncl N h`
coerces to `h`. -/
theorem toEnd_cartanIncl (h : LoopEl.cartan N) :
    LieModule.toEnd ℂ ↥(LoopEl.ghatLieSubalgebra (N := N)) W (LoopEl.cartanIncl N h)
      = LieModule.toEnd ℂ (LoopEl N) W h.val := rfl

/-- **The `ĝ`-model eigenspace *is* the ambient one** on a module carrying the
ambient action.  Not merely equivalent: the two `Submodule`s are equal by `rfl`,
because the carriers are the same formula (`toEnd_cartanIncl`) and the structure
proofs are irrelevant. -/
theorem cartanEigenGhat_eq_cartanEigen (μ : LoopEl.cartan N →ₗ[ℂ] ℂ) :
    cartanEigenGhat N W μ = cartanEigen N W μ := rfl

/-- **The `ĝ`-model support *is* the ambient support** on a module carrying the
ambient action (by `cartanEigenGhat_eq_cartanEigen`). -/
theorem suppSetGhat_eq_suppSet : suppSetGhat N W = suppSet N W := rfl

/-- **The two finite-cyclicity predicates agree** on a module carrying the
ambient action. -/
theorem isFiniteCyclicGhat_iff {μ : LoopEl.cartan N →ₗ[ℂ] ℂ} :
    IsFiniteCyclicGhat N W μ ↔ IsFiniteCyclic N W μ := Iff.rfl

/-- **The two local-nilpotence predicates agree** on a module carrying the
ambient action. -/
theorem isRealRootLocNilGhat_iff :
    IsRealRootLocNilGhat N W ↔ IsRealRootLocNil N W := Iff.rfl

end Bridge

/-! ## Part 4 — the root-vector shift over `ĝ` -/

section Shift

variable {N : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
  [LieRingModule ↥(LoopEl.ghatLieSubalgebra (N := N)) W]
  [LieModule ℂ ↥(LoopEl.ghatLieSubalgebra (N := N)) W]

/-- **The Leibniz identity for the `ĝ`-action**: `x • (y • w) = [x, y] • w + y • (x • w)`.
The `ĝ`-analogue of M8's `AffDich.toEnd_brk_leibniz` (`AffDich.Sl2Inst`), which is
stated at the ambient model; here it is stated at `ĝ`, so that it is available to
a bare `ĝ`-module. -/
theorem toEnd_brk_leibniz_ghat (x y : ↥(LoopEl.ghatLieSubalgebra (N := N))) (w : W) :
    LieModule.toEnd ℂ ↥(LoopEl.ghatLieSubalgebra (N := N)) W x
        (LieModule.toEnd ℂ ↥(LoopEl.ghatLieSubalgebra (N := N)) W y w)
      = LieModule.toEnd ℂ ↥(LoopEl.ghatLieSubalgebra (N := N)) W ⁅x, y⁆ w
        + LieModule.toEnd ℂ ↥(LoopEl.ghatLieSubalgebra (N := N)) W y
            (LieModule.toEnd ℂ ↥(LoopEl.ghatLieSubalgebra (N := N)) W x w) := by
  simp only [LieModule.toEnd_apply_apply]
  exact LieRingModule.leibniz_lie x y w

/-- **The characteristic relation over `ĝ`** (paper §2): for `h ∈ ĥ` and the
basis root vector `x_γ = el i j r ∈ ĝ` (`i ≠ j`),
`[h, x_γ] = ρ_γ(h) · x_γ`, with `ρ_γ = rootFunctionalOnCartan i j r` *constructed*
(M36).  The `ĝ`-analogue of M36's `brk_el_eq_rootFunctionalOnCartan_smul`: the
`ĝ`-bracket of the coerced elements is the ambient bracket, so the proof is the
ambient statement read through `Subtype.ext`. -/
theorem brk_el_eq_rootFunctionalOnCartan_smul_ghat (i j : Fin N) (hij : i ≠ j) (r : ℤ)
    (h : LoopEl.cartan N) :
    ⁅LoopEl.cartanIncl N h, (⟨LoopEl.el i j r, LoopEl.el_mem_ghat i j hij r⟩ :
        ↥(LoopEl.ghatLieSubalgebra (N := N)))⁆
      = rootFunctionalOnCartan i j r h •
        (⟨LoopEl.el i j r, LoopEl.el_mem_ghat i j hij r⟩ :
          ↥(LoopEl.ghatLieSubalgebra (N := N))) := by
  apply Subtype.ext
  show LoopEl.brk h.val (LoopEl.el i j r) = rootFunctionalOnCartan i j r h • LoopEl.el i j r
  exact brk_el_eq_rootFunctional_smul i j r h.2

/-- **The root-vector eigenvalue shift over `ĝ`** (paper §2, the
`[h, x_γ] = γ(h) x_γ` computation driving Lemma 2.1): if `v` is a weight vector of
weight `μ` and `x = el i j r ∈ ĝ` has Cartan eigen-functional `ρ`, then `x • v`
lies in the `(μ + ρ)`-weight space.  The `ĝ`-analogue of M17's
`AffDich.root_vector_eigen_shift`; the proof is the same Leibniz computation. -/
theorem root_vector_eigen_shift_ghat
    (N : ℕ) (W : Type*) [AddCommGroup W] [Module ℂ W]
    [LieRingModule ↥(LoopEl.ghatLieSubalgebra (N := N)) W]
    [LieModule ℂ ↥(LoopEl.ghatLieSubalgebra (N := N)) W]
    (μ : LoopEl.cartan N →ₗ[ℂ] ℂ) (i j : Fin N) (hij : i ≠ j) (r : ℤ)
    (ρ : LoopEl.cartan N →ₗ[ℂ] ℂ)
    (hρ : ∀ h : LoopEl.cartan N,
      ⁅LoopEl.cartanIncl N h, (⟨LoopEl.el i j r, LoopEl.el_mem_ghat i j hij r⟩ :
          ↥(LoopEl.ghatLieSubalgebra (N := N)))⁆
        = ρ h • (⟨LoopEl.el i j r, LoopEl.el_mem_ghat i j hij r⟩ :
            ↥(LoopEl.ghatLieSubalgebra (N := N))))
    (v : W) (hvm : ∀ h : LoopEl.cartan N,
      LieModule.toEnd ℂ ↥(LoopEl.ghatLieSubalgebra (N := N)) W (LoopEl.cartanIncl N h) v
        = μ h • v) :
    LieModule.toEnd ℂ ↥(LoopEl.ghatLieSubalgebra (N := N)) W
        (⟨LoopEl.el i j r, LoopEl.el_mem_ghat i j hij r⟩ :
          ↥(LoopEl.ghatLieSubalgebra (N := N))) v
      ∈ cartanEigenGhat N W (μ + ρ) := by
  intro h
  have key := fun (g : ↥(LoopEl.ghatLieSubalgebra (N := N))) (w : W) =>
    toEnd_brk_leibniz_ghat (LoopEl.cartanIncl N h) g w
  have hbr : ⁅LoopEl.cartanIncl N h, (⟨LoopEl.el i j r, LoopEl.el_mem_ghat i j hij r⟩ :
      ↥(LoopEl.ghatLieSubalgebra (N := N)))⁆
      = ρ h • (⟨LoopEl.el i j r, LoopEl.el_mem_ghat i j hij r⟩ :
          ↥(LoopEl.ghatLieSubalgebra (N := N))) := hρ h
  show LieModule.toEnd ℂ ↥(LoopEl.ghatLieSubalgebra (N := N)) W (LoopEl.cartanIncl N h)
      (LieModule.toEnd ℂ ↥(LoopEl.ghatLieSubalgebra (N := N)) W
        (⟨LoopEl.el i j r, LoopEl.el_mem_ghat i j hij r⟩ :
          ↥(LoopEl.ghatLieSubalgebra (N := N))) v)
    = (μ + ρ) h • LieModule.toEnd ℂ ↥(LoopEl.ghatLieSubalgebra (N := N)) W
        (⟨LoopEl.el i j r, LoopEl.el_mem_ghat i j hij r⟩ :
          ↥(LoopEl.ghatLieSubalgebra (N := N))) v
  rw [key, hbr, map_smul, LinearMap.smul_apply, hvm h, map_smul, LinearMap.add_apply,
    add_smul, add_comm (ρ h • _) (μ h • _)]

/-- **The shift property in the shape consumed downstream**, over `ĝ`: the image
of the `μ`-eigenspace under `x_γ = el i j r` lies in the `(μ + ρ_γ)`-eigenspace,
with `ρ_γ = rootFunctionalOnCartan i j r` supplied by
`brk_el_eq_rootFunctionalOnCartan_smul_ghat`.  The `ĝ`-analogue of M20's
`AffDich.hshift_root` / M36's `hshift_root_ambient`. -/
theorem hshift_root_ghat (i j : Fin N) (hij : i ≠ j) (r : ℤ)
    (μ : LoopEl.cartan N →ₗ[ℂ] ℂ) :
    Submodule.map
        (LieModule.toEnd ℂ ↥(LoopEl.ghatLieSubalgebra (N := N)) W
          ⟨LoopEl.el i j r, LoopEl.el_mem_ghat i j hij r⟩)
        (cartanEigenGhat N W μ)
      ≤ cartanEigenGhat N W (μ + rootFunctionalOnCartan i j r) := by
  intro w' hw'
  obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hw'
  exact root_vector_eigen_shift_ghat N W μ i j hij r (rootFunctionalOnCartan i j r)
    (fun h => brk_el_eq_rootFunctionalOnCartan_smul_ghat i j hij r h) w
    (mem_cartanEigenGhat.mp hw)

/-- **The iterated shift over `ĝ`**: `(x_γ)^q` carries the `μ`-eigenspace into
the `(μ + qγ)`-eigenspace — the paper's `e_γ^r : V_μ → V_{μ+rγ}` (l. 1033) and,
with `el j i (-r)` in place of `el i j r`, `f_γ^r : V_μ → V_{μ-rγ}` (l. 1027).
The `ĝ`-analogue of M36's `el_iterate_mem_cartanEigen`. -/
theorem el_iterate_mem_cartanEigenGhat (i j : Fin N) (hij : i ≠ j) (r : ℤ)
    (μ : LoopEl.cartan N →ₗ[ℂ] ℂ) {v : W} (hv : v ∈ cartanEigenGhat N W μ) (q : ℕ) :
    ((LieModule.toEnd ℂ ↥(LoopEl.ghatLieSubalgebra (N := N)) W
        ⟨LoopEl.el i j r, LoopEl.el_mem_ghat i j hij r⟩)^[q]) v
      ∈ cartanEigenGhat N W (μ + (q : ℂ) • rootFunctionalOnCartan i j r) := by
  induction q with
  | zero =>
    rw [Function.iterate_zero_apply, Nat.cast_zero, zero_smul, add_zero]
    exact hv
  | succ q ih =>
    rw [Function.iterate_succ_apply']
    have h1 := hshift_root_ghat i j hij r
      (μ + (q : ℂ) • rootFunctionalOnCartan i j r) (Submodule.mem_map_of_mem ih)
    convert h1 using 1
    push_cast
    rw [add_smul, one_smul]
    abel_nf

end Shift

/-! ## Part 5 — the single real reflection over `ĝ` -/

section Reflection

variable {N : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
  [LieRingModule ↥(LoopEl.ghatLieSubalgebra (N := N)) W]
  [LieModule ℂ ↥(LoopEl.ghatLieSubalgebra (N := N)) W]

/-- **The `sl₂` relations of the standard triple of a real root, read in `ĝ`.**
`Sl2Rels` is a purely operator-level predicate (`AffDich.Sl2String`), so this is
M23's `AffDich.sl2Rels_triple` transported to `ĝ`: the three elements
`sl2E i j m`, `sl2F i j m`, `sl2H i j m` lie in `ĝ` (M41), and their
`ĝ`-brackets are the ambient brackets read through `Subtype.ext`.  The proof is
the same Leibniz computation as M23's, with the `ĝ`-brackets supplied by M23's
element-level relations `brk_sl2H_sl2E`, `brk_sl2H_sl2F`, `brk_sl2E_sl2F`. -/
theorem sl2Rels_triple_ghat (i j : Fin N) (m : ℤ) (hij : i ≠ j) :
    Sl2Rels
      (LieModule.toEnd ℂ ↥(LoopEl.ghatLieSubalgebra (N := N)) W
        ⟨sl2E i j m, LoopEl.sl2E_mem_ghat i j hij m⟩)
      (LieModule.toEnd ℂ ↥(LoopEl.ghatLieSubalgebra (N := N)) W
        ⟨sl2F i j m, LoopEl.sl2F_mem_ghat i j hij m⟩)
      (LieModule.toEnd ℂ ↥(LoopEl.ghatLieSubalgebra (N := N)) W
        ⟨sl2H i j m, LoopEl.sl2H_mem_ghat i j m⟩) where
  hhe := fun w => by
    have hHE : ⁅(⟨sl2H i j m, LoopEl.sl2H_mem_ghat i j m⟩ :
          ↥(LoopEl.ghatLieSubalgebra (N := N))),
        (⟨sl2E i j m, LoopEl.sl2E_mem_ghat i j hij m⟩ :
          ↥(LoopEl.ghatLieSubalgebra (N := N)))⁆
        = (2 : ℂ) • (⟨sl2E i j m, LoopEl.sl2E_mem_ghat i j hij m⟩ :
            ↥(LoopEl.ghatLieSubalgebra (N := N))) := by
      apply Subtype.ext
      exact brk_sl2H_sl2E i j m hij
    rw [toEnd_brk_leibniz_ghat, hHE, map_smul, LinearMap.smul_apply]
    abel
  hhf := fun w => by
    have hHF : ⁅(⟨sl2H i j m, LoopEl.sl2H_mem_ghat i j m⟩ :
          ↥(LoopEl.ghatLieSubalgebra (N := N))),
        (⟨sl2F i j m, LoopEl.sl2F_mem_ghat i j hij m⟩ :
          ↥(LoopEl.ghatLieSubalgebra (N := N)))⁆
        = (-(2 : ℂ)) • (⟨sl2F i j m, LoopEl.sl2F_mem_ghat i j hij m⟩ :
            ↥(LoopEl.ghatLieSubalgebra (N := N))) := by
      apply Subtype.ext
      exact brk_sl2H_sl2F i j m hij
    rw [toEnd_brk_leibniz_ghat, hHF, map_smul, LinearMap.smul_apply]
    module
  hef := fun w => by
    have hEF : ⁅(⟨sl2E i j m, LoopEl.sl2E_mem_ghat i j hij m⟩ :
          ↥(LoopEl.ghatLieSubalgebra (N := N))),
        (⟨sl2F i j m, LoopEl.sl2F_mem_ghat i j hij m⟩ :
          ↥(LoopEl.ghatLieSubalgebra (N := N)))⁆
        = (⟨sl2H i j m, LoopEl.sl2H_mem_ghat i j m⟩ :
            ↥(LoopEl.ghatLieSubalgebra (N := N))) := by
      apply Subtype.ext
      exact brk_sl2E_sl2F i j m
    rw [toEnd_brk_leibniz_ghat, hEF]
    abel

/-- **The reflected weight is a support weight, over `ĝ`** (paper Lemma 5.2,
final clause, l. 1036-1037).  With `γ = ρ_ij(r)` real, `0 ≠ v ∈ V_μ` and
`U(𝔰_γ)v` finite-dimensional, the reflected weight `s_γ μ = μ - m_γ γ`
(`m_γ = μ(h_γ)`) again carries a nonzero weight space.

The `ĝ`-analogue of M36's `AffDich.cartanEigen_reflected_ne_bot`, and the same
proof: M35's `AffDich.sl2_cyclicSpan_lemma52` (purely operator-level) supplies a
nonzero vector in the reflected eigenspace — `f_γ^z v` when `0 ≤ z`, `e_γ^{-z} v`
when `z ≤ 0` — landed there by the iterated shift `el_iterate_mem_cartanEigenGhat`
(the root of the lowering operator being `-γ`, i.e. `rootFunctionalOnCartan_swap`).
Every operator here is a `ĝ`-operator; no ambient action is used. -/
theorem cartanEigenGhat_reflected_ne_bot (i j : Fin N) (hij : i ≠ j) (r : ℤ)
    (μ : LoopEl.cartan N →ₗ[ℂ] ℂ) {v : W}
    (hv : v ∈ cartanEigenGhat N W μ) (hvne : v ≠ 0)
    (hfd : FiniteDimensional ℂ (cyclicSpan
      (LieModule.toEnd ℂ ↥(LoopEl.ghatLieSubalgebra (N := N)) W
        ⟨sl2E i j r, LoopEl.sl2E_mem_ghat i j hij r⟩)
      (LieModule.toEnd ℂ ↥(LoopEl.ghatLieSubalgebra (N := N)) W
        ⟨sl2F i j r, LoopEl.sl2F_mem_ghat i j hij r⟩) v)) :
    cartanEigenGhat N W
      (μ - (μ ⟨sl2H i j r, sl2H_mem_cartan i j r⟩) • rootFunctionalOnCartan i j r)
      ≠ ⊥ := by
  have hweight : LieModule.toEnd ℂ ↥(LoopEl.ghatLieSubalgebra (N := N)) W
      ⟨sl2H i j r, LoopEl.sl2H_mem_ghat i j r⟩ v
      = (μ ⟨sl2H i j r, sl2H_mem_cartan i j r⟩) • v :=
    mem_cartanEigenGhat.mp hv ⟨sl2H i j r, sl2H_mem_cartan i j r⟩
  obtain ⟨z, hz, hzlow, hzup⟩ := sl2_cyclicSpan_lemma52
    (LieModule.toEnd ℂ ↥(LoopEl.ghatLieSubalgebra (N := N)) W
      ⟨sl2E i j r, LoopEl.sl2E_mem_ghat i j hij r⟩)
    (LieModule.toEnd ℂ ↥(LoopEl.ghatLieSubalgebra (N := N)) W
      ⟨sl2F i j r, LoopEl.sl2F_mem_ghat i j hij r⟩)
    (LieModule.toEnd ℂ ↥(LoopEl.ghatLieSubalgebra (N := N)) W
      ⟨sl2H i j r, LoopEl.sl2H_mem_ghat i j r⟩)
    (sl2Rels_triple_ghat i j r hij) (w := v) hweight hfd
    (w_mem_cyclicSpan _ _ v) hvne hweight
  rcases le_total (0 : ℤ) z with hz0 | hz0
  · -- `0 ≤ z`: the lowering operator, `f_γ^z v ≠ 0`
    have hzq : ((z.toNat : ℕ) : ℤ) = z := Int.toNat_of_nonneg hz0
    have hqc : ((z.toNat : ℕ) : ℂ) = (z : ℂ) := by exact_mod_cast hzq
    have hne := hzlow hz0 z.toNat (le_of_eq hzq)
    have hmem := el_iterate_mem_cartanEigenGhat (i := j) (j := i) hij.symm (-r)
      μ hv z.toNat
    have h2 : μ + ((z.toNat : ℕ) : ℂ) • rootFunctionalOnCartan j i (-r)
        = μ - (μ ⟨sl2H i j r, sl2H_mem_cartan i j r⟩) • rootFunctionalOnCartan i j r := by
      rw [rootFunctionalOnCartan_swap, hqc, ← hz, smul_neg, sub_eq_add_neg]
    rw [h2] at hmem
    intro hbot
    rw [hbot] at hmem
    exact hne ((Submodule.mem_bot ℂ).mp hmem)
  · -- `z ≤ 0`: the raising operator, `e_γ^{-z} v ≠ 0`
    have hzq : (((-z).toNat : ℕ) : ℤ) = -z := Int.toNat_of_nonneg (neg_nonneg.mpr hz0)
    have hqc : (((-z).toNat : ℕ) : ℂ) = -(z : ℂ) := by exact_mod_cast hzq
    have hne := hzup hz0 (-z).toNat (le_of_eq hzq)
    have hmem := el_iterate_mem_cartanEigenGhat (i := i) (j := j) hij r μ hv (-z).toNat
    have h2 : μ + (((-z).toNat : ℕ) : ℂ) • rootFunctionalOnCartan i j r
        = μ - (μ ⟨sl2H i j r, sl2H_mem_cartan i j r⟩) • rootFunctionalOnCartan i j r := by
      rw [hqc, ← hz, neg_smul, sub_eq_add_neg]
    rw [h2] at hmem
    intro hbot
    rw [hbot] at hmem
    exact hne ((Submodule.mem_bot ℂ).mp hmem)

end Reflection

/-! ## Part 6 — Corollary 5.3 over `ĝ`, at the paper's own generality -/

section WeylInvariance

variable {N : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
  [LieRingModule ↥(LoopEl.ghatLieSubalgebra (N := N)) W]
  [LieModule ℂ ↥(LoopEl.ghatLieSubalgebra (N := N)) W]

/-- **Lemma 5.1 at every support weight, over `ĝ`.**  Under `IsRealRootLocNilGhat`,
every weight with a nonzero weight space satisfies `IsFiniteCyclicGhat`.  The
`ĝ`-analogue of M39's `AffDich.isFiniteCyclic_of_isRealRootLocNil`; the
finite-dimensionality is supplied by M39's
`AffDich.finiteDimensional_cyclicSpan_of_locallyNilpotent`, a purely
operator-level statement. -/
theorem isFiniteCyclicGhat_of_isRealRootLocNilGhat (hln : IsRealRootLocNilGhat N W)
    {μ : LoopEl.cartan N →ₗ[ℂ] ℂ} (hμ : μ ∈ suppSetGhat N W) :
    IsFiniteCyclicGhat N W μ := by
  obtain ⟨v, hv, hvne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (mem_suppSetGhat.mp hμ)
  exact ⟨v, hvne, hv, fun i j hij r =>
    finiteDimensional_cyclicSpan_of_locallyNilpotent _ _ v (hln i j hij r).1
      (hln i j hij r).2⟩

/-- **`s_γ` maps support weights to support weights, over `ĝ`** — the paper's
`s_γ(Supp V) ⊆ Supp V` (Corollary 5.3, l. 1095-1096), for a single real
reflection.  The `ĝ`-analogue of M38's `AffDich.sReflect_mem_suppSet`, with
`cartanEigenGhat_reflected_ne_bot` supplying the reflected weight. -/
theorem sReflect_mem_suppSetGhat (i j : Fin N) (hij : i ≠ j) (r : ℤ)
    (hfd : ∀ μ ∈ suppSetGhat N W, IsFiniteCyclicGhat N W μ)
    {μ : LoopEl.cartan N →ₗ[ℂ] ℂ} (hμ : μ ∈ suppSetGhat N W) :
    sReflect i j r μ ∈ suppSetGhat N W := by
  obtain ⟨v, hvne, hv, hfin⟩ := hfd μ hμ
  exact cartanEigenGhat_reflected_ne_bot i j hij r μ hv hvne (hfin i j hij r)

/-- **`s_γ(Supp V) = Supp V` for a single real reflection, over `ĝ`** (paper
Corollary 5.3, l. 1096-1097).  The `ĝ`-analogue of M38's
`AffDich.sReflectPerm_image_suppSet`: forward by `sReflect_mem_suppSetGhat`,
reverse by the involution `sReflect_involutive` (M38, on the dual of `ĥ`). -/
theorem sReflectPerm_image_suppSetGhat (i j : Fin N) (hij : i ≠ j) (r : ℤ)
    (hfd : ∀ μ ∈ suppSetGhat N W, IsFiniteCyclicGhat N W μ) :
    sReflectPerm i j hij r '' suppSetGhat N W = suppSetGhat N W := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro ν ⟨μ, hμ, rfl⟩
    exact sReflect_mem_suppSetGhat i j hij r hfd hμ
  · intro ν hν
    exact ⟨sReflect i j r ν, sReflect_mem_suppSetGhat i j hij r hfd hν,
      sReflect_involutive i j hij r ν⟩

/-- **The paper's `W_aff Supp V = Supp V` over `ĝ`** (Corollary 5.3,
`cor:all-real-weyl-invariance`, l. 1069-1090), from the Lemma-5.1 stand-in
`IsFiniteCyclicGhat`.  The `ĝ`-analogue of M38's `AffDich.weylAff_image_suppSet`;
the generation step is M38's `AffDich.closure_le_setStabilizer`, reused verbatim
(it is a statement about permutation groups, not about `ĝ`). -/
theorem weylAff_image_suppSetGhat (hfd : ∀ μ ∈ suppSetGhat N W, IsFiniteCyclicGhat N W μ)
    (w : weylAff N) : (w : Equiv.Perm _) '' suppSetGhat N W = suppSetGhat N W :=
  closure_le_setStabilizer (suppSetGhat N W) (weylAffGens N)
    (fun σ hσ => by
      obtain ⟨i, j, hij, r, rfl⟩ := hσ
      exact sReflectPerm_image_suppSetGhat i j hij r hfd)
    w.2

/-- The pointwise form of `weylAff_image_suppSetGhat`. -/
theorem weylAff_mem_suppSetGhat (hfd : ∀ μ ∈ suppSetGhat N W, IsFiniteCyclicGhat N W μ)
    (w : weylAff N) {μ : LoopEl.cartan N →ₗ[ℂ] ℂ} (hμ : μ ∈ suppSetGhat N W) :
    (w : Equiv.Perm _) μ ∈ suppSetGhat N W := by
  have h := weylAff_image_suppSetGhat (N := N) (W := W) hfd w
  rw [← h]
  exact ⟨μ, hμ, rfl⟩

/-- **`W_aff Supp V = Supp V` over `ĝ`, with the Lemma-5.1 hypothesis discharged**
by pointwise local nilpotence of the real-root operators. -/
theorem weylAff_image_suppSetGhat_of_isRealRootLocNilGhat (hln : IsRealRootLocNilGhat N W)
    (w : weylAff N) : (w : Equiv.Perm _) '' suppSetGhat N W = suppSetGhat N W :=
  weylAff_image_suppSetGhat (fun _ hμ => isFiniteCyclicGhat_of_isRealRootLocNilGhat hln hμ) w

/-- The pointwise form of `weylAff_image_suppSetGhat_of_isRealRootLocNilGhat`. -/
theorem weylAff_mem_suppSetGhat_of_isRealRootLocNilGhat (hln : IsRealRootLocNilGhat N W)
    (w : weylAff N) {μ : LoopEl.cartan N →ₗ[ℂ] ℂ} (hμ : μ ∈ suppSetGhat N W) :
    (w : Equiv.Perm _) μ ∈ suppSetGhat N W :=
  weylAff_mem_suppSetGhat (fun _ hμ => isFiniteCyclicGhat_of_isRealRootLocNilGhat hln hμ) w hμ

/-- **The paper's l. 875-876 over `ĝ`**: the operator dichotomy of Theorem 3.3
(M41's `dichotomy_real_root_ghat`, at the paper's own hypothesis
`IsSimpleLieModule ↥ĝ W`) together with `¬ Inj` at every real root gives pointwise
local nilpotence of every real-root operator.  The `ĝ`-analogue of M39's
`AffDich.isRealRootLocNil_of_dichotomy_no_injective`. -/
theorem isRealRootLocNilGhat_of_dichotomy_no_injective
    (hdich : ∀ (i j : Fin N) (hij : i ≠ j) (r : ℤ),
      Function.Injective (LieModule.toEnd ℂ ↥(LoopEl.ghatLieSubalgebra (N := N)) W
          ⟨sl2E i j r, LoopEl.sl2E_mem_ghat i j hij r⟩)
        ∨ IsLocallyNilpotent (LieModule.toEnd ℂ ↥(LoopEl.ghatLieSubalgebra (N := N)) W
          ⟨sl2E i j r, LoopEl.sl2E_mem_ghat i j hij r⟩))
    (hI : ∀ (i j : Fin N) (hij : i ≠ j) (r : ℤ),
      ¬ Function.Injective (LieModule.toEnd ℂ ↥(LoopEl.ghatLieSubalgebra (N := N)) W
          ⟨sl2E i j r, LoopEl.sl2E_mem_ghat i j hij r⟩)) :
    IsRealRootLocNilGhat N W := by
  intro i j hij r
  exact ⟨(hdich i j hij r).resolve_left (hI i j hij r),
    (hdich j i hij.symm (-r)).resolve_left (hI j i hij.symm (-r))⟩

/-- **`I(V) = ∅` at a simple `ĝ`-module makes every real-root operator pointwise
locally nilpotent** — the paper's l. 875-876 with Theorem 3.3 supplied by M41's
`dichotomy_real_root_ghat`. -/
theorem isRealRootLocNilGhat_of_no_injective
    (hsimple : IsSimpleLieModule ↥(LoopEl.ghatLieSubalgebra (N := N)) W)
    (hI : ∀ (i j : Fin N) (hij : i ≠ j) (r : ℤ),
      ¬ Function.Injective (LieModule.toEnd ℂ ↥(LoopEl.ghatLieSubalgebra (N := N)) W
          ⟨sl2E i j r, LoopEl.sl2E_mem_ghat i j hij r⟩)) :
    IsRealRootLocNilGhat N W :=
  isRealRootLocNilGhat_of_dichotomy_no_injective
    (fun i j hij r => dichotomy_real_root_ghat (N := N) (W := W) hsimple i j hij r) hI

/-- **The paper's Corollary 5.3 at the paper's own generality.**  For a simple
`ĝ`-module `W` — the typeclass context mentions `↥ĝ` and nothing else — in which
no real-root operator is injective (`I(V) = ∅`), every element of the affine Weyl
group maps the support set onto itself.

This is the statement M41's honest boundary recorded as missing: the hypothesis
is the paper's `IsSimpleLieModule ↥ĝ W`, and both the support `suppSetGhat` and
the operator-level conclusion `IsRealRootLocNilGhat` live at `ĝ`. -/
theorem weylAff_image_suppSetGhat_of_no_injective
    (hsimple : IsSimpleLieModule ↥(LoopEl.ghatLieSubalgebra (N := N)) W)
    (hI : ∀ (i j : Fin N) (hij : i ≠ j) (r : ℤ),
      ¬ Function.Injective (LieModule.toEnd ℂ ↥(LoopEl.ghatLieSubalgebra (N := N)) W
          ⟨sl2E i j r, LoopEl.sl2E_mem_ghat i j hij r⟩))
    (w : weylAff N) : (w : Equiv.Perm _) '' suppSetGhat N W = suppSetGhat N W :=
  weylAff_image_suppSetGhat_of_isRealRootLocNilGhat
    (isRealRootLocNilGhat_of_no_injective hsimple hI) w

/-- The pointwise form of `weylAff_image_suppSetGhat_of_no_injective`: if
`μ ∈ Supp V` then `w · μ ∈ Supp V`, for a simple `ĝ`-module with `I(V) = ∅`. -/
theorem weylAff_mem_suppSetGhat_of_no_injective
    (hsimple : IsSimpleLieModule ↥(LoopEl.ghatLieSubalgebra (N := N)) W)
    (hI : ∀ (i j : Fin N) (hij : i ≠ j) (r : ℤ),
      ¬ Function.Injective (LieModule.toEnd ℂ ↥(LoopEl.ghatLieSubalgebra (N := N)) W
          ⟨sl2E i j r, LoopEl.sl2E_mem_ghat i j hij r⟩))
    (w : weylAff N) {μ : LoopEl.cartan N →ₗ[ℂ] ℂ} (hμ : μ ∈ suppSetGhat N W) :
    (w : Equiv.Perm _) μ ∈ suppSetGhat N W :=
  weylAff_mem_suppSetGhat_of_isRealRootLocNilGhat
    (isRealRootLocNilGhat_of_no_injective hsimple hI) w hμ

end WeylInvariance

end AffDich
