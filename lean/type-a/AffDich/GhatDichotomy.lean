import AffDich.GhatSubalgebra
import AffDich.Lemma51

/-!
# M41: the real-root operator dichotomy at the paper's own algebra `ĝ`

The paper's Lie algebra is `ĝ = sl_N ⊗ ℂ[t,t⁻¹] ⊕ ℂc ⊕ ℂd` (main.tex l. 208-216),
and its module `V` of §5 is a **simple `ĝ`-module**.  The operator dichotomy
(`lem:real-root-operator-dichotomy`, l. 419-431, cited again at l. 875-876 and at
l. 967-969) is applied to `x_γ ∈ ĝ`.

The repository's abstract dichotomy `AffDich.dichotomy_exists` (`AffDich.Shadow`)
is stated for an arbitrary Lie algebra `g` and an arbitrary `g`-module, so it can
be instantiated either way.  M39's `AffDich.Lemma51` (Part 4) instantiated it at
the **ambient model** `g := LoopEl N` — the `gl_N`-loop model containing `ĝ` —
and consequently had to carry the simplicity hypothesis as
`IsSimpleLieModule (LoopEl N) W`.  M39's own independent review recorded that as
finding F1 (Medium): the paper's hypothesis is simplicity over `ĝ`, and the
reduction from `LoopEl N` to `ĝ` is a pre-existing gap.  **This module closes the
simplicity-hypothesis half of that gap by running the dichotomy itself at `ĝ`**,
so that the flagship theorem below carries the paper's own hypothesis.  The other
half — the `LoopEl N` → `ĝ` reduction for the *assembly* (Corollary 5.3), whose
support machinery is defined on the ambient model — is still not attempted; see
the honest boundary below.

`ĝ` is `AffDich.LoopEl.ghatLieSubalgebra N` (M10, `AffDich.GhatSubalgebra`): the
`LieSubalgebra ℂ (LoopEl N)` whose carrier `AffDich.LoopEl.ghat` is the set of
ambient elements whose matrix part is traceless at every degree (paper §2).  Two
definitional facts make the re-run cheap, and both are recorded below as API:

* `AffDich.LoopEl.toEnd_ghat_coe` — for `x ∈ ĝ`, the `ĝ`-action on `W` is the
  restriction of the `LoopEl N`-action, so the two endomorphisms are **equal by
  `rfl`** (mathlib's `LieSubalgebra.lieRingModule` defines the restricted bracket
  as `⁅(x : LoopEl N), m⁆`);
* `AffDich.LoopEl.coe_ad_ghat` — likewise `(ad_ĝ x) z`, coerced to `LoopEl N`, is
  the ambient `(ad x) z`, again by `rfl`.

**Deliverable 1 — the real-root generators and the Cartan subalgebra lie in `ĝ`.**
Paper §2 puts the root vectors `x_ij(m) = E_ij t^m` (`i ≠ j`) and the Cartan
subalgebra `ĥ = h_0 ⊕ ℂc ⊕ ℂd` inside `ĝ`; the module records the ambient-model
form of that:

* `el_mem_ghat` — `E_ij t^m ∈ ĝ` for `i ≠ j` (the trace of `E_ij` is `0` exactly
  when `i ≠ j`, which is the paper's real-root condition);
* `hEl_mem_ghat` — the Cartan generator `E_ii - E_jj` lies in `ĝ` (no
  distinctness needed: its trace is `1 - 1 = 0`);
* `sl2E_mem_ghat` / `sl2F_mem_ghat` / `sl2H_mem_ghat` — the M23 standard `sl₂`-triple
  `(sl2E i j r, sl2F i j r, sl2H i j r)` of the real root `ρ_ij(r)` lies in `ĝ` for
  `i ≠ j`, the lowering element using `j ≠ i`.

**Deliverable 2 — Lemma 3.1 inside `ĝ`.**

* `ad_cube_zero_ghat` — paper Lemma 3.1 (`lem:adjoint-nilpotence`, l. 360-367) as
  an identity inside `ĝ`: for `x = A t^m` with `A * A = 0`, the third power of the
  honest adjoint `LieAlgebra.ad ℂ ↥ĝ x` vanishes.  It is obtained from the ambient
  M6/M9 theorem `LoopEl.adEl_cube_zero` by coercion, not reproved — the proof body
  below is the call to `adEl_cube_zero`, and the ambient restatement
  `LoopEl.ad_cube_zero` (`AffDich/LoopLieAlgebra.lean`) is the same identity;
* `isLocallyNilpotent_ad_ghat_elOf` — hence `ad_ĝ x` is pointwise locally
  nilpotent, which is the input `dichotomy_exists` consumes;
* `isLocallyNilpotent_ad_ghat_sl2E` — the form used for the real-root generators
  `x_ij(m) = sl2E i j m = elOf m (E_ij)`, using `E_ij * E_ij = 0` for `i ≠ j`
  (`LoopEl.eMat_mul_eMat_self`).

**Deliverable 3 — Theorem 3.3 at `ĝ`, and Corollary 5.3 with the paper's own
hypothesis.**

* `dichotomy_real_root_ghat` — **Theorem 3.3 (`lem:real-root-operator-dichotomy`,
  l. 419-431) at the paper's own generality**: `W` is assumed to be a `ĝ`-module
  and nothing more (no ambient `LoopEl N`-action appears in its typeclass
  context), and the conclusion is about the `ĝ`-valued operator.  For a simple
  `ĝ`-module `W` and every real root `ρ_ij(r)` (`i ≠ j`), the basis root vector
  `x_ij(r) = sl2E i j r` acts injectively or pointwise locally nilpotently;
* `dichotomy_real_root_ghat_ambient` — the same disjunction read at the
  `LoopEl N`-valued operator `LieModule.toEnd ℂ (LoopEl N) W (sl2E i j r)`, for a
  module carrying an `LoopEl N`-action, which is the form
  `AffDich.IsRealRootLocNil` is defined with.  The passage is the definitional
  bridge `LoopEl.toEnd_ghat_coe` (`rfl`), so this is a restatement, not a second
  proof;
* `isRealRootLocNil_of_no_injective_ghat` — the paper's l. 875-876 ("If `I(V) = ∅`,
  the operator dichotomy makes every real-root operator pointwise locally
  nilpotent") from the ambient form of the `ĝ`-dichotomy;
* `weylAff_image_suppSet_of_no_injective_ghat` and
  `weylAff_mem_suppSet_of_no_injective_ghat` — **the paper's Corollary 5.3
  (`cor:all-real-weyl-invariance`) with its §5 standing hypothesis `I(V) = ∅` and
  with the paper's own simplicity hypothesis `IsSimpleLieModule ↥ĝ W`**, the
  Lemma-5.1 hypothesis having been discharged by M39.

**Honest boundary.**

* **The dichotomy (Theorem 3.3) is formalized at the paper's generality; the
  assembly (Corollary 5.3) is not.**  `dichotomy_real_root_ghat` needs only a
  `ĝ`-module.  The theorems of Deliverable 3's last three bullets, and the whole
  support machinery they conclude about (`AffDich.suppSet`, `AffDich.weylAff`,
  `AffDich.IsRealRootLocNil`), live on the ambient model and therefore assume
  that `W` carries an `LoopEl N`-action from which the `ĝ`-action is derived by
  restriction.  The paper's `V` is a `ĝ`-module with no such extra structure, so
  those three statements ask for **strictly more** structure than the paper does.
  Reducing them to the paper's bare `ĝ`-module generality would require the
  support machinery to be rebuilt over `ĝ`; that is not attempted here.
* Theorem 3.3's final clause — "the alternative is independent of the chosen
  nonzero vector in the real-root space" (l. 429-430) — is **not** formalized:
  every statement here uses the basis vector `x_ij(m) = sl2E i j m`, one
  representative per real root.  The paper's normalization-independence argument
  (l. 454-455) is the same unformalized step recorded as the boundary of
  `AffDich.AdNilpotent` and carried by M39's `AD-M39-018`/`AD-M39-019`.
* The paper's Theorem 3.3 assumes `V ≠ 0`.  `AffDich.IsSimpleLieModule` carries no
  `Nontrivial W`, so every statement here — `dichotomy_real_root_ghat` included —
  is also stated for `W = 0`, where the disjunction holds trivially (the zero map
  of the zero module is injective).  The Lean hypotheses are therefore **strictly
  weaker** than the paper's, and the statements strictly stronger: a safe
  direction, recorded here for completeness rather than as a defect.
* The two simplicity hypotheses are **independent**, and no implication between
  them is formalized here.  `IsSimpleLieModule ↥ĝ W` does **not** follow from
  `IsSimpleLieModule (LoopEl N) W`: a `ĝ`-submodule of `W` need not be
  `LoopEl N`-stable, so restricting a simple `LoopEl N`-module can destroy
  simplicity.  Two facts about the subalgebra itself are worth recording, because
  neither of them yields the bridge: `ĝ` is a **subalgebra** of `LoopEl N` — the
  closure statement `AffDich.LoopEl.brk_mem_ghat` has **both** of its arguments in
  `ĝ` — and `ĝ` is **not** an ideal, since `[d, I t^1] = I t^1`, that is
  `brk dEl (elOf 1 1) = elOf 1 1`, whose degree-one matrix part is the identity and
  has trace `N ≠ 0`.  Concretely, for `N = 1` the subalgebra `ĝ` is `ℂc ⊕ ℂd`, and
  the `LoopEl 1`-module `ℂ(t)` — on which the loop part acts by multiplication, `c`
  acts by `0`, and `d` acts by the **Euler operator** `t d/dt` — is simple over
  `LoopEl 1`, while `ℂ·1` is a nonzero proper `ĝ`-submodule (both `c` and `d` kill
  `1`).  It is simple because its `ℂ[t,t⁻¹]`-submodules are the fractional ideals
  `f·ℂ[t,t⁻¹]`, and `d`-stability forces `f` to be a unit `λ t^k`.  Letting `d`
  act by `0` instead would **not** do: the submodule generated by `1` is then all
  of `ℂ[t,t⁻¹]`, a nonzero proper subspace, so `ℂ(t)` would fail to be simple over
  `LoopEl 1`.  **That counterexample is not formalized**; it is recorded here as
  the reason no bridge lemma between the two hypotheses is claimed.  What this
  module delivers is the paper-faithful branch: the chain run at `ĝ`, with the
  paper's hypothesis.  M39's `LoopEl N`-branch (`AffDich.Lemma51` Part 4) is left
  **byte-identical** and remains available as the repository's ambient convention.
* The `LoopEl N`-valued conclusions (`IsRealRootLocNil N W`, hence `suppSet`) are
  unchanged: the new theorems conclude the *same* ambient statements as M39's,
  only from the paper's hypothesis.
* The three boundaries recorded by M39 stand unchanged: (i) `I(V) = ∅` is read at
  the **basis** real-root vectors, as above; (ii) the `W_aff Supp V = Supp V`
  statements are still vacuous for `N ≤ 1` (`weylAffGens N = ∅`); (iii) M38's
  boundary (c) stands — `W_aff` is not identified with the Coxeter group of type
  `A_n^{(1)}` and its `Q`-preservation is not proved.
* `ĝ` is the traceless **matrix** subalgebra with unrestricted `c`- and `d`-parts;
  the equivalence with the spanning description `sl_N ⊗ ℂ[t,t⁻¹] ⊕ ℂc ⊕ ℂd` is the
  pre-existing boundary of `AffDich.GhatSubalgebra`, unchanged here.
* The module does **not** claim that the paper's `V` is a `LoopEl N`-module.  The
  ambient action is a Lean-level device: `LoopEl N` is the ambient model in which
  `ĝ` and the Cartan subalgebra `ĥ = LoopEl.cartan N` are constructed, and `W`
  carries the `LoopEl N`-action from which the `ĝ`-action is derived by
  restriction.  Every theorem whose conclusion mentions `LoopEl N` is stated with
  the `LoopEl N`-action as an explicit typeclass assumption; the one theorem that
  does not is `dichotomy_real_root_ghat`.
-/

namespace AffDich

namespace LoopEl

variable {N : ℕ}

/-! ## Part 1 — the real-root generators and the Cartan subalgebra lie in `ĝ` -/

/-- **The real-root vector `x_ij(m) = E_ij t^m` lies in `ĝ` when `i ≠ j`.**  The
paper's real roots are `ρ_ij(m) = ε_i - ε_j + mδ` with `i ≠ j` (l. 259-265), and
`tr E_ij = 0` exactly in that case; the traceless condition is the defining
condition of `ĝ` (paper §2, l. 208-216). -/
theorem el_mem_ghat (i j : Fin N) (hij : i ≠ j) (r : ℤ) : el i j r ∈ ghat (N := N) := by
  rw [mem_ghat_iff]
  intro k
  rw [el_mat, Finsupp.single_apply]
  by_cases hk : r = k
  · rw [ite_eq_left hk, trace_eMat, ite_eq_right hij]
  · rw [ite_eq_right hk]; simp

/-- **The Cartan generator `E_ii - E_jj` at degree zero lies in `ĝ`** (paper §2,
l. 217-222: `ĥ = h_0 ⊕ ℂc ⊕ ℂd` is spanned by these together with `c` and `d`,
and `ĥ ⊆ ĝ`).  No distinctness hypothesis is needed: the trace is `1 - 1 = 0`
even for `i = j`. -/
theorem hEl_mem_ghat (i j : Fin N) : hEl (N := N) i j ∈ ghat (N := N) := by
  rw [mem_ghat_iff]
  intro k
  show ((Finsupp.single 0 (eMat i i - eMat j j)) k).trace = 0
  rw [Finsupp.single_apply]
  by_cases hk : (0 : ℤ) = k
  · rw [ite_eq_left hk, Matrix.trace_sub, trace_eMat, trace_eMat, ite_eq_left rfl,
      ite_eq_left rfl]
    ring
  · rw [ite_eq_right hk]; simp

/-- **The raising element `x_ij(m) = E_ij t^m` of the standard `sl₂`-triple of the
real root `ρ_ij(m)` lies in `ĝ`** (M23's `AffDich.sl2E`; paper l. 259-265, 975-983). -/
theorem sl2E_mem_ghat (i j : Fin N) (hij : i ≠ j) (r : ℤ) :
    sl2E i j r ∈ ghat (N := N) :=
  el_mem_ghat i j hij r

/-- **The lowering element `x_ji(-m)` of that triple lies in `ĝ`.**  Its root is
`-ρ_ij(m) = ρ_ji(-m)`, real as well, so the distinctness hypothesis is `j ≠ i`. -/
theorem sl2F_mem_ghat (i j : Fin N) (hij : i ≠ j) (r : ℤ) :
    sl2F i j r ∈ ghat (N := N) :=
  el_mem_ghat j i hij.symm (-r)

/-- **The coroot element `h_γ = α^∨ + m c = (E_ii - E_jj) + m c` lies in `ĝ`**
(paper l. 277).  It is a sum of a Cartan generator and a multiple of the central
element, both of which lie in `ĝ`. -/
theorem sl2H_mem_ghat (i j : Fin N) (r : ℤ) : sl2H i j r ∈ ghat (N := N) :=
  (ghat (N := N)).add_mem (hEl_mem_ghat i j)
    ((ghat (N := N)).smul_mem (r : ℂ) (cEl_mem_ghat (N := N)))

/-! ## Part 2 — the two definitional bridges between `ĝ` and the ambient model -/

/-- **The `ĝ`-action is the restriction of the `LoopEl N`-action.**  For
`x ∈ ĝ`, the endomorphism `LieModule.toEnd ℂ ↥ĝ W x` of the restricted module
equals the ambient endomorphism of `x`.  This holds by `rfl`: mathlib's
`LieSubalgebra.lieRingModule` defines the restricted bracket as
`⁅(x : LoopEl N), m⁆`, and `LieModule.toEnd` is `fun x => fun m => ⁅x, m⁆`.

This is the bridge that lets the dichotomy be proved at `ĝ` and consumed at
`LoopEl N`, where `AffDich.IsRealRootLocNil`, `AffDich.suppSet` and
`AffDich.weylAff` live. -/
theorem toEnd_ghat_coe {W : Type*} [AddCommGroup W] [Module ℂ W]
    [LieRingModule (LoopEl N) W] [LieModule ℂ (LoopEl N) W]
    (x : ↥(ghatLieSubalgebra (N := N))) :
    LieModule.toEnd ℂ ↥(ghatLieSubalgebra (N := N)) W x
      = LieModule.toEnd ℂ (LoopEl N) W (x : LoopEl N) := rfl

/-- **The adjoint of `ĝ` is the restriction of the ambient adjoint.**  For
`x, z ∈ ĝ`, coercing `(ad_ĝ x) z` back to the ambient model gives the ambient
`(ad x) z`.  Again `rfl`: both sides are `⁅x, z⁆`, and the bracket of a
`LieSubalgebra` is the ambient bracket of the coerced elements. -/
theorem coe_ad_ghat (x z : ↥(ghatLieSubalgebra (N := N))) :
    ((LieAlgebra.ad ℂ ↥(ghatLieSubalgebra (N := N)) x) z : LoopEl N)
      = (LieAlgebra.ad ℂ (LoopEl N) (x : LoopEl N)) (z : LoopEl N) := rfl

/-! ## Part 3 — Lemma 3.1 inside `ĝ` -/

/-- **Paper Lemma 3.1 inside `ĝ`** (`lem:adjoint-nilpotence`, l. 360-367): for
`x = A t^m` with `A * A = 0`, the third power of the honest adjoint
`LieAlgebra.ad ℂ ↥ĝ x` vanishes.  This is the ambient M6/M9 theorem
`AffDich.LoopEl.adEl_cube_zero` (`(ad x)³ = 0` on `LoopEl N`, `AffDich/AdNilpotent.lean`;
its ambient restatement `AffDich.LoopEl.ad_cube_zero` in
`AffDich/LoopLieAlgebra.lean` is the same identity) coerced along `coe_ad_ghat`,
the proof body being the call to `adEl_cube_zero`; the hypothesis `elOf m A ∈ ĝ`
is what makes `x` an element of `ĝ` at all. -/
theorem ad_cube_zero_ghat (m : ℤ) (A : Matrix (Fin N) (Fin N) ℂ) (hA : A * A = 0)
    (hx : elOf m A ∈ ghat (N := N)) :
    (LieAlgebra.ad ℂ ↥(ghatLieSubalgebra (N := N)) ⟨elOf m A, hx⟩) ^ 3 = 0 := by
  have h3 : ∀ (g : Module.End ℂ ↥(ghatLieSubalgebra (N := N)))
      (y : ↥(ghatLieSubalgebra (N := N))), (g ^ 3) y = g (g (g y)) := by
    intro g y
    rw [show (3 : ℕ) = 1 + 1 + 1 by norm_num, pow_add, pow_add]
    simp only [pow_one, Module.End.mul_apply]
  ext y
  rw [h3]
  show (LieAlgebra.ad ℂ (LoopEl N) (elOf m A))
      ((LieAlgebra.ad ℂ (LoopEl N) (elOf m A))
        ((LieAlgebra.ad ℂ (LoopEl N) (elOf m A)) (y : LoopEl N))) = 0
  exact adEl_cube_zero m A hA (y : LoopEl N)

/-- **`ad_ĝ x` is pointwise locally nilpotent** for `x = A t^m ∈ ĝ` with
`A * A = 0` — the input that the abstract dichotomy `AffDich.dichotomy_exists`
consumes (`hx : IsLocallyNilpotent ((LieAlgebra.ad ℂ g) x : Module.End ℂ g)`).
The witness exponent is `3`, from `ad_cube_zero_ghat`. -/
theorem isLocallyNilpotent_ad_ghat_elOf (m : ℤ) (A : Matrix (Fin N) (Fin N) ℂ)
    (hA : A * A = 0) (hx : elOf m A ∈ ghat (N := N)) :
    IsLocallyNilpotent
      ((LieAlgebra.ad ℂ ↥(ghatLieSubalgebra (N := N)) ⟨elOf m A, hx⟩ :
        Module.End ℂ ↥(ghatLieSubalgebra (N := N)))) := by
  intro y
  exact ⟨3, by rw [ad_cube_zero_ghat m A hA hx]; rfl⟩

/-- **Lemma 3.1 for the real-root generators.**  For the basis real-root vector
`x_ij(m) = sl2E i j m = elOf m (E_ij)` with `i ≠ j`, the adjoint `ad_ĝ x` is
pointwise locally nilpotent, using `E_ij * E_ij = 0`
(`AffDich.LoopEl.eMat_mul_eMat_self`) and `sl2E_mem_ghat`. -/
theorem isLocallyNilpotent_ad_ghat_sl2E (i j : Fin N) (hij : i ≠ j) (r : ℤ) :
    IsLocallyNilpotent
      ((LieAlgebra.ad ℂ ↥(ghatLieSubalgebra (N := N))
        ⟨sl2E i j r, sl2E_mem_ghat i j hij r⟩ :
        Module.End ℂ ↥(ghatLieSubalgebra (N := N)))) :=
  isLocallyNilpotent_ad_ghat_elOf (N := N) r (eMat i j) (eMat_mul_eMat_self i j hij)
    (by rw [← el_eq_elOf]; exact sl2E_mem_ghat i j hij r)

end LoopEl

/-! ## Part 4 — Theorem 3.3 at `ĝ`, at the paper's own generality -/

section PaperGenerality

variable {N : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
  [LieRingModule ↥(LoopEl.ghatLieSubalgebra (N := N)) W]
  [LieModule ℂ ↥(LoopEl.ghatLieSubalgebra (N := N)) W]

/-- **Paper Theorem 3.3 (`lem:real-root-operator-dichotomy`, l. 419-431) verbatim.**
'Let `V ≠ 0` be a simple `ĝ`-module.  For every `γ ∈ Δ^re` and every
`0 ≠ x_γ ∈ ĝ_γ`, exactly one of the following alternatives holds: (1) `x_γ : V → V`
is injective; (2) `x_γ` is pointwise locally nilpotent on all of `V`.'

This statement is at the paper's **own generality**: `W` is assumed to be a
`ĝ`-module only — the typeclass context mentions the subalgebra
`↥(ghatLieSubalgebra N)` and nothing else, in particular no ambient
`LoopEl N`-action.  The root vector is the basis vector `x_ij(m) = sl2E i j m`
of the one-dimensional real root space (l. 279-280); the paper's Theorem 3.3
additionally asserts that the alternative is independent of the chosen nonzero
vector in that space (l. 429-430), which is **not** formalized (see the honest
boundary).  The disjunctive (not exclusive) form is the repository's convention:
exclusivity needs `Nontrivial W` and is `AffDich.dichotomy_exclusive`.

The proof runs `AffDich.dichotomy_exists` with `g := ↥(ghatLieSubalgebra N)`, its
adjoint-local-nilpotence input being Lemma 3.1 inside `ĝ`
(`LoopEl.isLocallyNilpotent_ad_ghat_sl2E`, from `LoopEl.ad_cube_zero_ghat`), and
its simplicity input being the paper's `IsSimpleLieModule ↥ĝ W` read through
`AffDich.isSimpleLieModule_lieSubmodule`. -/
theorem dichotomy_real_root_ghat
    (hsimple : IsSimpleLieModule ↥(LoopEl.ghatLieSubalgebra (N := N)) W)
    (i j : Fin N) (hij : i ≠ j) (r : ℤ) :
    Function.Injective (LieModule.toEnd ℂ ↥(LoopEl.ghatLieSubalgebra (N := N)) W
        ⟨sl2E i j r, LoopEl.sl2E_mem_ghat i j hij r⟩)
      ∨ IsLocallyNilpotent (LieModule.toEnd ℂ ↥(LoopEl.ghatLieSubalgebra (N := N)) W
        ⟨sl2E i j r, LoopEl.sl2E_mem_ghat i j hij r⟩) :=
  dichotomy_exists (g := ↥(LoopEl.ghatLieSubalgebra (N := N))) (V := W)
    (x := ⟨sl2E i j r, LoopEl.sl2E_mem_ghat i j hij r⟩)
    (LoopEl.isLocallyNilpotent_ad_ghat_sl2E i j hij r)
    (isSimpleLieModule_lieSubmodule hsimple)

end PaperGenerality

/-! ## Part 5 — the ambient form consumed by `IsRealRootLocNil` and Corollary 5.3 -/

section GhatDichotomy

variable {N : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
  [LieRingModule (LoopEl N) W] [LieModule ℂ (LoopEl N) W]

/-- **Theorem 3.3 in the ambient form consumed by the repository's support
machinery.**  For a module `W` carrying an `LoopEl N`-action — from which the
`ĝ`-action is derived by restriction — the conclusion of
`dichotomy_real_root_ghat` is read at the `LoopEl N`-valued operator
`LieModule.toEnd ℂ (LoopEl N) W (sl2E i j r)`, which is the operator
`AffDich.IsRealRootLocNil` (`AffDich.Lemma51`) is defined with.

The passage is the definitional bridge `LoopEl.toEnd_ghat_coe` (equal by `rfl`),
so this is a restatement of Part 4 rather than a second proof.  It is registered
separately because the *conclusion* lives at a different algebra from the
statement's hypothesis, and because it is the form the chain to Corollary 5.3
consumes. -/
theorem dichotomy_real_root_ghat_ambient
    (hsimple : IsSimpleLieModule ↥(LoopEl.ghatLieSubalgebra (N := N)) W)
    (i j : Fin N) (hij : i ≠ j) (r : ℤ) :
    Function.Injective (LieModule.toEnd ℂ (LoopEl N) W (sl2E i j r))
      ∨ IsLocallyNilpotent (LieModule.toEnd ℂ (LoopEl N) W (sl2E i j r)) :=
  dichotomy_real_root_ghat (N := N) (W := W) hsimple i j hij r

/-- **The paper's l. 875-876 at the paper's algebra**: if in addition no
real-root operator is injective — the paper's `I(V) = ∅` read at the basis
real-root vectors — then all of them are pointwise locally nilpotent.  The step
is the propositional one `Inj ∨ LocNil` together with `¬ Inj`; the dichotomy
input is `dichotomy_real_root_ghat_ambient`, i.e. Theorem 3.3 at `ĝ` read at the
ambient model.

The hypothesis `hI` is indexed by `sl2E` alone because `sl2F i j r` **is**
`sl2E j i (-r)`, so one family of real roots covers both directions. -/
theorem isRealRootLocNil_of_no_injective_ghat
    (hsimple : IsSimpleLieModule ↥(LoopEl.ghatLieSubalgebra (N := N)) W)
    (hI : ∀ (i j : Fin N), i ≠ j → ∀ r : ℤ,
      ¬ Function.Injective (LieModule.toEnd ℂ (LoopEl N) W (sl2E i j r))) :
    IsRealRootLocNil N W :=
  isRealRootLocNil_of_dichotomy_no_injective
    (fun i j hij r => dichotomy_real_root_ghat_ambient hsimple i j hij r) hI

/-- **The paper's Corollary 5.3 (`cor:all-real-weyl-invariance`, l. 1069-1090)
with the paper's own hypothesis.**  For a simple `ĝ`-module `W` in which no
real-root operator is injective, every element of the affine Weyl group maps the
support set onto itself.

This differs from M39's `AffDich.weylAff_image_suppSet_of_no_injective` in
exactly one place: the simplicity hypothesis is now
`IsSimpleLieModule ↥(ghatLieSubalgebra N) W`, the paper's, instead of the ambient
`IsSimpleLieModule (LoopEl N) W`.  The Lemma-5.1 hypothesis of M38's
`weylAff_image_suppSet` was already discharged by M39, and the operator-level
conclusion `IsRealRootLocNil N W` is the same object as in M39. -/
theorem weylAff_image_suppSet_of_no_injective_ghat
    (hsimple : IsSimpleLieModule ↥(LoopEl.ghatLieSubalgebra (N := N)) W)
    (hI : ∀ (i j : Fin N), i ≠ j → ∀ r : ℤ,
      ¬ Function.Injective (LieModule.toEnd ℂ (LoopEl N) W (sl2E i j r)))
    (w : weylAff N) : (w : Equiv.Perm _) '' suppSet N W = suppSet N W :=
  weylAff_image_suppSet_of_isRealRootLocNil
    (isRealRootLocNil_of_no_injective_ghat hsimple hI) w

/-- The pointwise form of `weylAff_image_suppSet_of_no_injective_ghat`: if
`μ ∈ Supp V` then `w · μ ∈ Supp V`, for `W` a simple `ĝ`-module with
`I(V) = ∅`. -/
theorem weylAff_mem_suppSet_of_no_injective_ghat
    (hsimple : IsSimpleLieModule ↥(LoopEl.ghatLieSubalgebra (N := N)) W)
    (hI : ∀ (i j : Fin N), i ≠ j → ∀ r : ℤ,
      ¬ Function.Injective (LieModule.toEnd ℂ (LoopEl N) W (sl2E i j r)))
    (w : weylAff N) {μ : LoopEl.cartan N →ₗ[ℂ] ℂ} (hμ : μ ∈ suppSet N W) :
    (w : Equiv.Perm _) μ ∈ suppSet N W :=
  weylAff_mem_suppSet_of_isRealRootLocNil
    (isRealRootLocNil_of_no_injective_ghat hsimple hI) w hμ

end GhatDichotomy

end AffDich
