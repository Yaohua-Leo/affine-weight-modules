import AffDich.GhatSupport

/-!
# M43: one-dimensionality of the real root space, and normalization independence

Theorem 3.3 of the paper (`lem:real-root-operator-dichotomy`, main.tex l. 419-431)
is stated for **every** real root `γ` and **every** nonzero `x_γ ∈ ĝ_γ`:

> For each real root `γ` and each `0 ≠ x_γ ∈ ĝ_γ`, exactly one of the following
> holds: `x_γ` is injective, or `x_γ` is pointwise locally nilpotent.

and its final clause (l. 429-430) reads

> No weight-space finiteness assumption is required, and the alternative is
> **independent of the chosen nonzero vector in the real-root space**.

The proof (l. 433-441) supplies the two ingredients: the real root space is
**one-dimensional** (l. 279-280, *"The real root space of `ρ_ij(m)` is
one-dimensional and is spanned by `E_ij t^m`"*), and

> The alternatives are mutually exclusive on a nonzero module, and **both are
> unchanged by nonzero rescaling in the one-dimensional real-root space**.

The same independence is asserted of the colouring (l. 454-455):

> The definitions are **independent of the choice of nonzero root vector**, and
> Theorem~\ref{lem:real-root-operator-dichotomy} gives the disjoint exhaustive
> coloring `Δ^re = F(V) ⊔ I(V)`.

**What M41 and M42 left open.**  M41's `AffDich.dichotomy_real_root_ghat` and
M42's whole `...Ghat` support chain read their hypotheses at the *basis* vector
`x_ij(r) = sl2E i j r` only — one representative per real root.  M42's honest
boundary records this verbatim:

> **`I(V) = ∅` is read at the basis real-root vectors.**  `hI` below quantifies
> the basis vector `x_ij(r) = sl2E i j r` of the (one-dimensional) real root
> space, not an arbitrary nonzero element of it.  The paper's
> normalization-independence (l. 454-455) remains the unformalized step recorded
> as M41's boundary.

**This module discharges that step.**  Its content is the paper's own argument,
in four parts.

**Part 1 — rescaling invariance (abstract).**  For a nonzero scalar `c` and an
endomorphism `f`, the three properties the dichotomy speaks about are unchanged
by `f ↦ c • f`: injectivity (`injective_smul_iff`), pointwise local nilpotence
(`isLocallyNilpotent_smul_iff`), and hence the alternative
(`dichotomy_smul_iff`) and its negation (`not_injective_smul_iff`).  The key
input is `smul_pow_apply`, `(c • f)^n = c^n • f^n`, together with `c^n ≠ 0`.
Composed with the `ℂ`-linearity of `LieModule.toEnd` (`toEnd_smul`,
`map_smul`), this gives the same invariance for the *root-vector* operator
`x ↦ toEnd x` (`dichotomy_toEnd_smul_iff`).

**Part 2 — one-dimensionality of a line.**  `eq_smul_of_mem_span_singleton`:
a nonzero element of `span {v}` is a nonzero multiple of `v`.  Its consequence
`span_singleton_eq_span_singleton_of_mem_of_ne_zero`: every nonzero element of
the line spans the same line.  And the lattice form
`eq_bot_or_eq_of_le_span_singleton`: the line has **no proper nonzero
submodule** — the statement that it is one-dimensional, in the form the paper
uses (there is no room for a second, independent root vector).

**Part 3 — Theorem 3.3 at an arbitrary nonzero root vector, over `ĝ`.**
`realRootSpaceGhat N i j hij r` is the paper's real root space `ĝ_{ρ_ij(r)}` of
l. 279-280, and `sl2EGhat i j hij r` its spanning vector `E_ij t^m`.  The space
is nonzero (`realRootSpaceGhat_ne_bot`, from `LoopEl.el_ne_zero`), it is
one-dimensional in the sense of Part 2
(`eq_bot_or_eq_of_le_realRootSpaceGhat`), and every nonzero element of it is a
nonzero multiple of the spanning vector
(`eq_smul_sl2EGhat_of_mem_realRootSpaceGhat`).  Feeding those into Part 1 lifts
the paper's dichotomy from the basis vector to an **arbitrary** nonzero root
vector: `dichotomy_real_root_ghat_any`.  The hypothesis `I(V) = ∅` is likewise
read at an arbitrary nonzero root vector, and
`isRealRootLocNilGhat_any` derives pointwise local nilpotence of the basis
operators from it.  The two readings of `I(V) = ∅` are **equivalent**, not
merely related: the basis vector is one such nonzero element, and conversely
`not_injective_toEnd_smul_iff` carries the basis-vector condition back to
every nonzero multiple of it.  So the Corollary 5.3 statement
`weylAff_image_suppSetGhat_of_no_injective_any` is an **equivalent
restatement** of M42's flagship with the paper's own reading of `I(V) = ∅`
substituted for the basis-vector stand-in — it is not a strengthening of it.

**Part 4 — the ambient-model lifts.**  `realRootSpace N i j r` is the same line
inside `LoopEl N`; `realRootSpace_map` records that the two root spaces
correspond under the inclusion `ĝ ↪ LoopEl N`, so the two readings are the same
mathematics.  `dichotomy_real_root_ambient_any`, `isRealRootLocNil_any` and
`weylAff_image_suppSet_of_no_injective_any` are the ambient-model counterparts,
consuming the repository's `IsRealRootLocNil` / `suppSet` machinery.

**Honest boundary.**

* **The root space is *named*, not *derived*.**  l. 279-280 asserts two things:
  that `ĝ_{ρ_ij(m)}` is spanned by `E_ij t^m`, and that it is one-dimensional.
  This module takes the **spanning clause as the definition** of the root space
  (`realRootSpaceGhat` is `Submodule.span ℂ {E_ij t^m}`, exactly the space the
  paper names) and **derives from it** the nonvanishing of the root space
  (`LoopEl.el_ne_zero`, through `sl2EGhat_ne_zero`) together with the
  operational form of one-dimensionality (Part 2).  What is *not* formalized is
  the converse derivation —
  that the `ĥ`-weight space `{x ∈ ĝ : [h, x] = ρ_ij(m)(h) · x ∀ h ∈ ĥ}` of the
  adjoint action is no larger than `ℂ · E_ij t^m`, i.e. that `ĝ` carries no
  second, independent vector of weight `ρ_ij(m)`.  That is a computation on the
  `Finsupp`-valued matrix part of `LoopEl N` (the `d`-component forces the
  loop degree to be `m`, and the `h_0`-components force the matrix part to be a
  multiple of `E_ij`); it is not attempted here.  Consequently every statement
  below is about the line `ℂ · E_ij t^m` that the paper names, and
  "one-dimensional" is delivered in the operational form of Part 2, not as a
  `Module.rank` statement about a derived weight space.
* **Exclusivity is not delivered.**  The paper's proof also asserts that the two
  alternatives are *mutually exclusive*; that is
  `AffDich.dichotomy_exclusive` (M1's `AD-M1-025`), which needs `Nontrivial W`.  Nothing here
  assumes `Nontrivial W`, so the statements are the disjunctive ones — the same
  convention as M41's and M42's chains.
* **Lemma 5.1 is still not discharged**, and `W_aff` is still not identified
  with the Coxeter group of type `A_n^{(1)}`.  Both are unchanged from M38, M39,
  M41 and M42; the statements here are vacuous for `N ≤ 1` as before.
* **`ĥ`-semisimplicity is still not assumed**, and the Lean hypotheses remain
  strictly weaker than the paper's (`Nontrivial W` is not assumed, the modules
  are not required to be weight modules).  M42's F3 boundary stands.
* **The two simplicity hypotheses are not equivalent, and only one direction is
  formalized.**  M42's review F2 refuted the earlier "independent" wording; the
  false sentence survives in the review-bound `AffDich/GhatDichotomy` module
  (registered in `known_gaps` UPDATE 22, not edited).  This module uses the
  paper's `IsSimpleLieModule ↥ĝ W`.
-/

namespace AffDich

/-! ## Part 1 — rescaling invariance of the operator alternative -/

section Rescale

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- **The power of a rescaled endomorphism**: `(c • f)^n = c^n • f^n`.  This is
mathlib's `smul_pow` in the form used below; it is what makes a nonzero rescaling
harmless, since `c^n ≠ 0`. -/
theorem smul_pow_apply (c : ℂ) (f : Module.End ℂ M) (n : ℕ) :
    ((c • f) ^ n : Module.End ℂ M) = c ^ n • f ^ n :=
  smul_pow c f n

/-- **Injectivity is unchanged by nonzero rescaling** (paper l. 435-436: "both are
unchanged by nonzero rescaling in the one-dimensional real-root space"). -/
theorem injective_smul_iff (c : ℂ) (hc : c ≠ 0) (f : Module.End ℂ M) :
    Function.Injective (c • f) ↔ Function.Injective f := by
  constructor
  · intro h v w hvw
    apply h
    show c • f v = c • f w
    rw [hvw]
  · intro h v w hvw
    have h3 : f v = f w := smul_right_injective M hc (by simpa using hvw)
    exact h h3

/-- **Pointwise local nilpotence is unchanged by nonzero rescaling** (paper
l. 435-436).  Pointwise (not uniform) nilpotence is what the paper's
Theorem 3.3 asserts, so the rescaling argument is per-vector: the witness for
`c • f` at `v` is the witness for `f` at `v`, read through
`((c • f)^n) v = c^n • (f^n v)` and `c^n ≠ 0`. -/
theorem isLocallyNilpotent_smul_iff (c : ℂ) (hc : c ≠ 0) (f : Module.End ℂ M) :
    IsLocallyNilpotent (c • f) ↔ IsLocallyNilpotent f := by
  constructor
  · intro h v
    obtain ⟨n, hn⟩ := h v
    refine ⟨n, ?_⟩
    have hp : ((c • f) ^ n) v = c ^ n • (f ^ n) v := by
      rw [smul_pow_apply, LinearMap.smul_apply]
    rw [hp] at hn
    exact (smul_eq_zero_iff_right (pow_ne_zero n hc)).mp hn
  · intro h v
    obtain ⟨n, hn⟩ := h v
    refine ⟨n, ?_⟩
    rw [smul_pow_apply, LinearMap.smul_apply, hn, smul_zero]

/-- **The alternative itself is unchanged by nonzero rescaling** — the
disjunctive form of Theorem 3.3, invariant under `f ↦ c • f` for `c ≠ 0`. -/
theorem dichotomy_smul_iff (c : ℂ) (hc : c ≠ 0) (f : Module.End ℂ M) :
    (Function.Injective (c • f) ∨ IsLocallyNilpotent (c • f))
      ↔ (Function.Injective f ∨ IsLocallyNilpotent f) := by
  rw [injective_smul_iff c hc f, isLocallyNilpotent_smul_iff c hc f]

/-- The negation of injectivity is unchanged by nonzero rescaling — the form in
which the paper's `I(V) = ∅` (l. 444-453) is read. -/
theorem not_injective_smul_iff (c : ℂ) (hc : c ≠ 0) (f : Module.End ℂ M) :
    ¬ Function.Injective (c • f) ↔ ¬ Function.Injective f := by
  rw [injective_smul_iff c hc f]

end Rescale

section RescaleLie

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L]
variable {M : Type*} [AddCommGroup M] [Module ℂ M] [LieRingModule L M] [LieModule ℂ L M]

/-- **`LieModule.toEnd` is `ℂ`-linear in the algebra variable**: the endomorphism
attached to `c • x` is `c` times the endomorphism attached to `x`.  This is
`map_smul` for the `ℂ`-linear map `LieModule.toEnd ℂ L M`; it is the bridge
between a nonzero root vector and the basis root vector of the same line. -/
theorem toEnd_smul (c : ℂ) (x : L) :
    LieModule.toEnd ℂ L M (c • x) = c • LieModule.toEnd ℂ L M x :=
  map_smul (LieModule.toEnd ℂ L M) c x

/-- Injectivity of a root-vector operator is unchanged by nonzero rescaling. -/
theorem injective_toEnd_smul_iff (c : ℂ) (hc : c ≠ 0) (x : L) :
    Function.Injective (LieModule.toEnd ℂ L M (c • x))
      ↔ Function.Injective (LieModule.toEnd ℂ L M x) := by
  rw [toEnd_smul, injective_smul_iff c hc]

/-- Pointwise local nilpotence of a root-vector operator is unchanged by nonzero
rescaling. -/
theorem isLocallyNilpotent_toEnd_smul_iff (c : ℂ) (hc : c ≠ 0) (x : L) :
    IsLocallyNilpotent (LieModule.toEnd ℂ L M (c • x))
      ↔ IsLocallyNilpotent (LieModule.toEnd ℂ L M x) := by
  rw [toEnd_smul, isLocallyNilpotent_smul_iff c hc]

/-- **Theorem 3.3's alternative at a rescaled root vector** — the paper's
l. 429-430 clause, in operator form. -/
theorem dichotomy_toEnd_smul_iff (c : ℂ) (hc : c ≠ 0) (x : L) :
    (Function.Injective (LieModule.toEnd ℂ L M (c • x))
        ∨ IsLocallyNilpotent (LieModule.toEnd ℂ L M (c • x)))
      ↔ (Function.Injective (LieModule.toEnd ℂ L M x)
        ∨ IsLocallyNilpotent (LieModule.toEnd ℂ L M x)) := by
  rw [toEnd_smul, dichotomy_smul_iff c hc]

/-- **`I(V) = ∅` is unchanged by nonzero rescaling** — the paper's l. 454-455
clause for the injective colour. -/
theorem not_injective_toEnd_smul_iff (c : ℂ) (hc : c ≠ 0) (x : L) :
    ¬ Function.Injective (LieModule.toEnd ℂ L M (c • x))
      ↔ ¬ Function.Injective (LieModule.toEnd ℂ L M x) := by
  rw [toEnd_smul, not_injective_smul_iff c hc]

end RescaleLie

/-! ## Part 2 — one-dimensionality of a line -/

section OneDim

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {v : M}

/-- **A nonzero element of `ℂ · v` is a nonzero multiple of `v`.**  The
representation is `Submodule.mem_span_singleton`; the nonvanishing of the scalar
is forced by `x ≠ 0`.  This is the "only one direction to rescale" half of the
paper's l. 279-280. -/
theorem eq_smul_of_mem_span_singleton {x : M}
    (hx : x ∈ Submodule.span ℂ ({v} : Set M)) (hx0 : x ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ x = c • v := by
  rcases Submodule.mem_span_singleton.mp hx with ⟨c, hc⟩
  refine ⟨c, ?_, hc.symm⟩
  rintro rfl
  rw [zero_smul] at hc
  exact hx0 hc.symm

/-- **Every nonzero element of a line spans the same line.**  With
`eq_smul_of_mem_span_singleton`, `x = c • v` and `v = c⁻¹ • x`; the two
inclusions follow.  This is the statement the paper *uses* at l. 454-455: the
choice of nonzero vector in the root space does not change the space. -/
theorem span_singleton_eq_span_singleton_of_mem_of_ne_zero {x : M}
    (hx : x ∈ Submodule.span ℂ ({v} : Set M)) (hx0 : x ≠ 0) :
    Submodule.span ℂ ({x} : Set M) = Submodule.span ℂ ({v} : Set M) := by
  obtain ⟨c, hc, hcx⟩ := eq_smul_of_mem_span_singleton hx hx0
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_singleton_le_iff_mem]
    exact Submodule.mem_span_singleton.mpr ⟨c, hcx.symm⟩
  · rw [Submodule.span_singleton_le_iff_mem]
    have hvx : v = c⁻¹ • x := by rw [hcx, smul_smul, inv_mul_cancel₀ hc, one_smul]
    rw [hvx]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x)

/-- **One-dimensionality of a line, in lattice form**: a submodule of
`ℂ · v` is either zero or the whole line — there is no room for a second,
independent vector.  This is the form in which the paper's l. 279-280
("the real root space is one-dimensional") is consumed: a root space admitting
only multiples of its spanning vector admits no proper nonzero subspace. -/
theorem eq_bot_or_eq_of_le_span_singleton {S : Submodule ℂ M}
    (hS : S ≤ Submodule.span ℂ ({v} : Set M)) :
    S = ⊥ ∨ S = Submodule.span ℂ ({v} : Set M) := by
  by_cases h : S = ⊥
  · exact Or.inl h
  · right
    obtain ⟨x, hxS, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    have hx : x ∈ Submodule.span ℂ ({v} : Set M) := hS hxS
    have hspan := span_singleton_eq_span_singleton_of_mem_of_ne_zero hx hx0
    exact le_antisymm hS
      (by rw [← hspan]; exact (Submodule.span_singleton_le_iff_mem x S).mpr hxS)

end OneDim

/-! ## Part 3 — the real root space of `ĝ`, and Theorem 3.3 at any nonzero root
vector -/

section GhatRootSpace

variable {N : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
  [LieRingModule ↥(LoopEl.ghatLieSubalgebra (N := N)) W]
  [LieModule ℂ ↥(LoopEl.ghatLieSubalgebra (N := N)) W]

/-- **The basis root vector `x_ij(m) = E_ij t^m` as an element of `ĝ`** — the
paper's spanning vector of the real root space of `ρ_ij(m)` (l. 279-280).  It is
the `ĝ`-valued form of M23's `AffDich.sl2E`; membership in `ĝ` is M41's
`LoopEl.sl2E_mem_ghat`, and it is what makes the root space definable without an
ambient action. -/
noncomputable def sl2EGhat (i j : Fin N) (hij : i ≠ j) (r : ℤ) :
    ↥(LoopEl.ghatLieSubalgebra (N := N)) :=
  ⟨sl2E i j r, LoopEl.sl2E_mem_ghat i j hij r⟩

/-- The basis root vector of `ĝ` is the ambient `sl2E i j r` on the nose. -/
@[simp] theorem sl2EGhat_coe (i j : Fin N) (hij : i ≠ j) (r : ℤ) :
    ((sl2EGhat (N := N) i j hij r : ↥(LoopEl.ghatLieSubalgebra (N := N))) : LoopEl N)
      = sl2E i j r := rfl

/-- **The real root space of `ρ_ij(r)` inside `ĝ`** — the paper's `ĝ_{ρ_ij(r)}`,
spanned by `E_ij t^r` (l. 279-280).  It is the space Theorem 3.3 quantifies
over, and it is a `Submodule ℂ ↥ĝ`, so no ambient `LoopEl N`-action appears. -/
noncomputable def realRootSpaceGhat (i j : Fin N) (hij : i ≠ j) (r : ℤ) :
    Submodule ℂ ↥(LoopEl.ghatLieSubalgebra (N := N)) :=
  Submodule.span ℂ {sl2EGhat (N := N) i j hij r}

/-- Membership in the root space is being a scalar multiple of the basis root
vector. -/
theorem mem_realRootSpaceGhat_iff (i j : Fin N) (hij : i ≠ j) (r : ℤ)
    {x : ↥(LoopEl.ghatLieSubalgebra (N := N))} :
    x ∈ realRootSpaceGhat (N := N) i j hij r
      ↔ ∃ c : ℂ, c • sl2EGhat (N := N) i j hij r = x :=
  Submodule.mem_span_singleton

/-- The basis root vector lies in its own root space. -/
theorem sl2EGhat_mem_realRootSpaceGhat (i j : Fin N) (hij : i ≠ j) (r : ℤ) :
    sl2EGhat (N := N) i j hij r ∈ realRootSpaceGhat (N := N) i j hij r :=
  Submodule.mem_span_singleton_self _

/-- **The basis root vector of a real root is nonzero** — `E_ij t^m ≠ 0` for
`i ≠ j`, from M4's `LoopEl.el_ne_zero` (`AD-M4-008`, whose content is M4's
`LoopEl.eMat_ne_zero`, `AD-M4-007`).  This is what makes the real root space
nonzero. -/
theorem sl2EGhat_ne_zero (i j : Fin N) (hij : i ≠ j) (r : ℤ) :
    sl2EGhat (N := N) i j hij r ≠ 0 := by
  intro h
  have h2 : sl2E i j r = (0 : LoopEl N) := by
    have h3 := congrArg (fun y : ↥(LoopEl.ghatLieSubalgebra (N := N)) => (y : LoopEl N)) h
    simpa using h3
  exact LoopEl.el_ne_zero i j r (by simpa [sl2E] using h2)

/-- **The real root space is nonzero.**  The paper's l. 279-280 in its first,
non-vacuous consequence: `ĝ_{ρ_ij(m)} ≠ 0` for `i ≠ j`. -/
theorem realRootSpaceGhat_ne_bot (i j : Fin N) (hij : i ≠ j) (r : ℤ) :
    realRootSpaceGhat (N := N) i j hij r ≠ ⊥ := by
  intro h
  have hmem : sl2EGhat (N := N) i j hij r
      ∈ (⊥ : Submodule ℂ ↥(LoopEl.ghatLieSubalgebra (N := N))) := by
    rw [← h]
    exact sl2EGhat_mem_realRootSpaceGhat i j hij r
  exact sl2EGhat_ne_zero i j hij r ((Submodule.mem_bot ℂ).mp hmem)

/-- The root space is zero exactly when its spanning vector is. -/
theorem realRootSpaceGhat_eq_bot_iff (i j : Fin N) (hij : i ≠ j) (r : ℤ) :
    realRootSpaceGhat (N := N) i j hij r = ⊥ ↔ sl2EGhat (N := N) i j hij r = 0 :=
  Submodule.span_singleton_eq_bot

/-- **A nonzero element of the real root space is a nonzero multiple of the
basis root vector** — `eq_smul_of_mem_span_singleton` at `ĝ`.  This is the
normalization freedom of l. 279-280, made explicit. -/
theorem eq_smul_sl2EGhat_of_mem_realRootSpaceGhat (i j : Fin N) (hij : i ≠ j) (r : ℤ)
    {x : ↥(LoopEl.ghatLieSubalgebra (N := N))}
    (hx : x ∈ realRootSpaceGhat (N := N) i j hij r) (hx0 : x ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ x = c • sl2EGhat (N := N) i j hij r :=
  eq_smul_of_mem_span_singleton hx hx0

/-- **The real root space of `ĝ` is one-dimensional** (paper l. 279-280): it has
no proper nonzero submodule.  This is `eq_bot_or_eq_of_le_span_singleton` at the
root space, and it is the form in which "one-dimensional" is used — a root space
that admits only multiples of `E_ij t^m` admits no second, independent vector
**inside the line**.  (That `ĝ` carries no second vector of weight `ρ_ij(m)`
at all is the unformalized half of l. 279-280; see the honest boundary.) -/
theorem eq_bot_or_eq_of_le_realRootSpaceGhat (i j : Fin N) (hij : i ≠ j) (r : ℤ)
    {S : Submodule ℂ ↥(LoopEl.ghatLieSubalgebra (N := N))}
    (hS : S ≤ realRootSpaceGhat (N := N) i j hij r) :
    S = ⊥ ∨ S = realRootSpaceGhat (N := N) i j hij r :=
  eq_bot_or_eq_of_le_span_singleton hS

/-- **Every nonzero element of the root space spans the same space** — the
paper's l. 454-455 ("independent of the choice of nonzero root vector") in its
most literal form, at `ĝ`. -/
theorem span_sl2EGhat_eq_realRootSpaceGhat_of_mem_of_ne_zero (i j : Fin N) (hij : i ≠ j)
    (r : ℤ) {x : ↥(LoopEl.ghatLieSubalgebra (N := N))}
    (hx : x ∈ realRootSpaceGhat (N := N) i j hij r) (hx0 : x ≠ 0) :
    Submodule.span ℂ ({x} : Set ↥(LoopEl.ghatLieSubalgebra (N := N)))
      = realRootSpaceGhat (N := N) i j hij r :=
  span_singleton_eq_span_singleton_of_mem_of_ne_zero hx hx0

/-- **Theorem 3.3 at an arbitrary nonzero root vector, over `ĝ`** (paper
`lem:real-root-operator-dichotomy`, l. 419-431, and its l. 429-430 clause).

M41's `dichotomy_real_root_ghat` reads the dichotomy at the basis vector
`x_ij(r) = sl2E i j r`; this target reads it at an **arbitrary** nonzero
`x ∈ ĝ_{ρ_ij(r)}` — an arbitrary nonzero element of the one-dimensional real
root space — with the paper's own hypothesis `IsSimpleLieModule ↥ĝ W` and no
ambient `LoopEl N`-action in the typeclass context.

The proof is the paper's (l. 433-441): `x = c • x_ij(r)` with `c ≠ 0`
(`eq_smul_sl2EGhat_of_mem_realRootSpaceGhat`), and the alternative is unchanged
by nonzero rescaling (`dichotomy_toEnd_smul_iff`). -/
theorem dichotomy_real_root_ghat_any
    (hsimple : IsSimpleLieModule ↥(LoopEl.ghatLieSubalgebra (N := N)) W)
    (i j : Fin N) (hij : i ≠ j) (r : ℤ)
    (x : ↥(LoopEl.ghatLieSubalgebra (N := N)))
    (hx : x ∈ realRootSpaceGhat (N := N) i j hij r) (hx0 : x ≠ 0) :
    Function.Injective (LieModule.toEnd ℂ ↥(LoopEl.ghatLieSubalgebra (N := N)) W x)
      ∨ IsLocallyNilpotent (LieModule.toEnd ℂ ↥(LoopEl.ghatLieSubalgebra (N := N)) W x) := by
  obtain ⟨c, hc, hcx⟩ := eq_smul_sl2EGhat_of_mem_realRootSpaceGhat i j hij r hx hx0
  rw [hcx, dichotomy_toEnd_smul_iff c hc]
  exact dichotomy_real_root_ghat (N := N) (W := W) hsimple i j hij r

/-- **`I(V) = ∅` read at arbitrary nonzero root vectors, over `ĝ`.**  This is
M42's `hI` with its "basis vector" reading removed: the hypothesis now
quantifies every nonzero element of every real root space, as the paper's
`I(V) = ∅` (l. 444-453, with the independence of l. 454-455) does.

Its content is the *upward* closure: since the basis vector is one such element,
this hypothesis implies the basis-vector one, and conversely the basis-vector one
implies this one by `not_injective_toEnd_smul_iff`.  The two readings are
therefore equivalent, which is exactly the paper's assertion that `I(V)` is well
defined. -/
theorem isRealRootLocNilGhat_any
    (hsimple : IsSimpleLieModule ↥(LoopEl.ghatLieSubalgebra (N := N)) W)
    (hI : ∀ (i j : Fin N) (hij : i ≠ j) (r : ℤ)
      (x : ↥(LoopEl.ghatLieSubalgebra (N := N))),
      x ∈ realRootSpaceGhat (N := N) i j hij r → x ≠ 0 →
      ¬ Function.Injective
        (LieModule.toEnd ℂ ↥(LoopEl.ghatLieSubalgebra (N := N)) W x)) :
    IsRealRootLocNilGhat N W :=
  isRealRootLocNilGhat_of_no_injective hsimple
    (fun i j hij r => hI i j hij r (sl2EGhat (N := N) i j hij r)
      (sl2EGhat_mem_realRootSpaceGhat i j hij r) (sl2EGhat_ne_zero i j hij r))

/-- **The paper's Corollary 5.3 with `I(V) = ∅` read at arbitrary nonzero root
vectors, over `ĝ`.**  This is M42's `weylAff_image_suppSetGhat_of_no_injective`
with the last remaining "basis vector" caveat removed: `hI` quantifies every
nonzero element of every real root space, exactly as the paper's `I(V) = ∅` does
(l. 444-453 with l. 454-455), while the conclusion is unchanged.  The two
readings of `I(V) = ∅` are equivalent (`isRealRootLocNilGhat_any`), so this is
an **equivalent restatement** of M42's flagship with the paper's own reading
substituted for the basis-vector stand-in — not a strengthening of it. -/
theorem weylAff_image_suppSetGhat_of_no_injective_any
    (hsimple : IsSimpleLieModule ↥(LoopEl.ghatLieSubalgebra (N := N)) W)
    (hI : ∀ (i j : Fin N) (hij : i ≠ j) (r : ℤ)
      (x : ↥(LoopEl.ghatLieSubalgebra (N := N))),
      x ∈ realRootSpaceGhat (N := N) i j hij r → x ≠ 0 →
      ¬ Function.Injective
        (LieModule.toEnd ℂ ↥(LoopEl.ghatLieSubalgebra (N := N)) W x))
    (w : weylAff N) : (w : Equiv.Perm _) '' suppSetGhat N W = suppSetGhat N W :=
  weylAff_image_suppSetGhat_of_no_injective hsimple
    (fun i j hij r => hI i j hij r (sl2EGhat (N := N) i j hij r)
      (sl2EGhat_mem_realRootSpaceGhat i j hij r) (sl2EGhat_ne_zero i j hij r)) w

/-- The pointwise form of `weylAff_image_suppSetGhat_of_no_injective_any`: if
`μ ∈ Supp V` then `w · μ ∈ Supp V`. -/
theorem weylAff_mem_suppSetGhat_of_no_injective_any
    (hsimple : IsSimpleLieModule ↥(LoopEl.ghatLieSubalgebra (N := N)) W)
    (hI : ∀ (i j : Fin N) (hij : i ≠ j) (r : ℤ)
      (x : ↥(LoopEl.ghatLieSubalgebra (N := N))),
      x ∈ realRootSpaceGhat (N := N) i j hij r → x ≠ 0 →
      ¬ Function.Injective
        (LieModule.toEnd ℂ ↥(LoopEl.ghatLieSubalgebra (N := N)) W x))
    (w : weylAff N) {μ : LoopEl.cartan N →ₗ[ℂ] ℂ} (hμ : μ ∈ suppSetGhat N W) :
    (w : Equiv.Perm _) μ ∈ suppSetGhat N W :=
  weylAff_mem_suppSetGhat_of_no_injective hsimple
    (fun i j hij r => hI i j hij r (sl2EGhat (N := N) i j hij r)
      (sl2EGhat_mem_realRootSpaceGhat i j hij r) (sl2EGhat_ne_zero i j hij r)) w hμ

end GhatRootSpace

/-! ## Part 4 — the ambient real root space and the ambient-model lifts -/

section AmbientRootSpace

variable {N : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
  [LieRingModule (LoopEl N) W] [LieModule ℂ (LoopEl N) W]

/-- **The real root space of `ρ_ij(r)` in the ambient model** — the same line
`ℂ · E_ij t^r` as `realRootSpaceGhat`, but inside `LoopEl N`, where the
repository's `IsRealRootLocNil`, `suppSet` and `weylAff` live.  No distinctness
hypothesis is needed to *define* it (the line makes sense for `i = j` too); the
statements that use it carry `i ≠ j`, which is the paper's real-root condition. -/
noncomputable def realRootSpace (i j : Fin N) (r : ℤ) : Submodule ℂ (LoopEl N) :=
  Submodule.span ℂ ({sl2E i j r} : Set (LoopEl N))

/-- The ambient root space of a real root lies in `ĝ`. -/
theorem realRootSpace_le_ghat (i j : Fin N) (hij : i ≠ j) (r : ℤ) :
    realRootSpace (N := N) i j r ≤ LoopEl.ghat (N := N) :=
  Submodule.span_le.mpr (by
    rintro y (rfl : y = sl2E i j r)
    exact LoopEl.sl2E_mem_ghat i j hij r)

/-- **The two root spaces are the same line.**  Mapping the `ĝ`-root space along
the inclusion `ĥ → ĝ` gives the ambient root space — so reading Theorem 3.3 over
`ĝ` or over `LoopEl N` is the same mathematics on the same set. -/
theorem realRootSpace_map (i j : Fin N) (hij : i ≠ j) (r : ℤ) :
    (realRootSpaceGhat (N := N) i j hij r).map
        (LoopEl.ghatLieSubalgebra (N := N)).subtype
      = realRootSpace (N := N) i j r := by
  rw [realRootSpaceGhat, realRootSpace, Submodule.map_span, Set.image_singleton]
  rfl

/-- **Theorem 3.3 at an arbitrary nonzero root vector, at the ambient model.**
The `LoopEl N`-valued counterpart of `dichotomy_real_root_ghat_any`: the root
vector ranges over the whole one-dimensional line `ℂ · E_ij t^r` inside the
ambient model, and the conclusion is read at the ambient operator that
`AffDich.IsRealRootLocNil` is defined with. -/
theorem dichotomy_real_root_ambient_any
    (hsimple : IsSimpleLieModule ↥(LoopEl.ghatLieSubalgebra (N := N)) W)
    (i j : Fin N) (hij : i ≠ j) (r : ℤ) (x : LoopEl N)
    (hx : x ∈ realRootSpace (N := N) i j r) (hx0 : x ≠ 0) :
    Function.Injective (LieModule.toEnd ℂ (LoopEl N) W x)
      ∨ IsLocallyNilpotent (LieModule.toEnd ℂ (LoopEl N) W x) := by
  have hxghat : x ∈ LoopEl.ghat (N := N) := realRootSpace_le_ghat i j hij r hx
  have hmem : x ∈ (realRootSpaceGhat (N := N) i j hij r).map
      (LoopEl.ghatLieSubalgebra (N := N)).subtype := by
    rw [realRootSpace_map i j hij r]
    exact hx
  obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp hmem
  have hy0 : y ≠ 0 := by
    intro h
    have h2 : (y : LoopEl N) = 0 := by rw [h]; rfl
    exact hx0 (by rw [← hyx]; exact h2)
  have hmain := dichotomy_real_root_ghat_any (N := N) (W := W) hsimple i j hij r y hy hy0
  have hsub : (⟨x, hxghat⟩ : ↥(LoopEl.ghatLieSubalgebra (N := N))) = y := Subtype.ext hyx.symm
  rw [← hsub] at hmain
  rw [LoopEl.toEnd_ghat_coe] at hmain
  exact hmain

/-- **`I(V) = ∅` at arbitrary nonzero root vectors implies pointwise local
nilpotence of the real-root operators**, at the ambient model — the ambient
counterpart of `isRealRootLocNilGhat_any`, consuming M41's
`AffDich.isRealRootLocNil_of_no_injective_ghat` (`AD-M41-013`). -/
theorem isRealRootLocNil_any
    (hsimple : IsSimpleLieModule ↥(LoopEl.ghatLieSubalgebra (N := N)) W)
    (hI : ∀ (i j : Fin N), i ≠ j → ∀ (r : ℤ) (x : LoopEl N),
      x ∈ realRootSpace (N := N) i j r → x ≠ 0 →
      ¬ Function.Injective (LieModule.toEnd ℂ (LoopEl N) W x)) :
    IsRealRootLocNil N W :=
  isRealRootLocNil_of_no_injective_ghat hsimple
    (fun i j hij r => hI i j hij r (sl2E i j r)
      (Submodule.mem_span_singleton_self _) (LoopEl.el_ne_zero i j r))

/-- **The paper's Corollary 5.3 with `I(V) = ∅` read at arbitrary nonzero root
vectors, at the ambient model** — M41's
`AffDich.weylAff_image_suppSet_of_no_injective_ghat` (`AD-M41-014`) with the "basis vector"
reading of `hI` removed. -/
theorem weylAff_image_suppSet_of_no_injective_any
    (hsimple : IsSimpleLieModule ↥(LoopEl.ghatLieSubalgebra (N := N)) W)
    (hI : ∀ (i j : Fin N), i ≠ j → ∀ (r : ℤ) (x : LoopEl N),
      x ∈ realRootSpace (N := N) i j r → x ≠ 0 →
      ¬ Function.Injective (LieModule.toEnd ℂ (LoopEl N) W x))
    (w : weylAff N) : (w : Equiv.Perm _) '' suppSet N W = suppSet N W :=
  weylAff_image_suppSet_of_no_injective_ghat hsimple
    (fun i j hij r => hI i j hij r (sl2E i j r)
      (Submodule.mem_span_singleton_self _) (LoopEl.el_ne_zero i j r)) w

/-- The pointwise form of `weylAff_image_suppSet_of_no_injective_any`: if
`μ ∈ Supp V` then `w · μ ∈ Supp V`. -/
theorem weylAff_mem_suppSet_of_no_injective_any
    (hsimple : IsSimpleLieModule ↥(LoopEl.ghatLieSubalgebra (N := N)) W)
    (hI : ∀ (i j : Fin N), i ≠ j → ∀ (r : ℤ) (x : LoopEl N),
      x ∈ realRootSpace (N := N) i j r → x ≠ 0 →
      ¬ Function.Injective (LieModule.toEnd ℂ (LoopEl N) W x))
    (w : weylAff N) {μ : LoopEl.cartan N →ₗ[ℂ] ℂ} (hμ : μ ∈ suppSet N W) :
    (w : Equiv.Perm _) μ ∈ suppSet N W :=
  weylAff_mem_suppSet_of_no_injective_ghat hsimple
    (fun i j hij r => hI i j hij r (sl2E i j r)
      (Submodule.mem_span_singleton_self _) (LoopEl.el_ne_zero i j r)) w hμ

end AmbientRootSpace

end AffDich
