import AffDich.GhatSupport

/-!
# Eigen-independence over a Finset for the `ĝ`-model, and the weight-module hypothesis

The `ĝ`-model analogue of M21's `AffDich/EigenInd2.lean`.  M42
(`AffDich/GhatSupport.lean`) delivered the `ĝ`-model Cartan eigenspace
`cartanEigenGhat` (the paper's `V_μ`, l. 307-308) and the support `suppSetGhat`
(the paper's `Supp V`, l. 311-313) for a module carrying only the `ĝ`-action.
What was missing is the *separation* half of the paper's weight-module structure
`V = ⨁_μ V_μ` (l. 303-315) in that model, and the named hypothesis that makes
the weight spaces span.

Delivered here:

* `exists_separating_cartan'` — M18's separating Cartan fact, recorded here
  under a model-independent name.  Lean's section variables in the original
  declaration are unused, so AD-M18-001 itself has no ambient-action
  hypotheses; this alias makes that fact explicit in the `ĝ`-model context;
* `map_toEnd_le_ghat` — the `ĥ`-action preserves each `ĝ`-model eigenspace;
* `toEnd_mem_biSup_ghat` — hence it preserves the supremum over a `Finset`;
* `eq_zero_of_mem_biSup_ne_ghat` — **eigen-independence over a Finset**: a vector
  in the `μ`-eigenspace that also lies in the supremum over a `Finset S` with
  `μ ∉ S` must vanish;
* `disjoint_cartanEigenGhat_of_ne` — **the separation field, proved**: each
  `ĝ`-model eigenspace is disjoint from the supremum of all the others.  With
  this, the directness of `⨁_μ V_μ` is *automatic*, and the paper's weight-module
  hypothesis reduces to the single spanning condition;
* `eq_of_mem_cartanEigenGhat_of_ne_zero` — the weight of a nonzero vector is well
  defined (two eigenspaces containing the same nonzero vector coincide);
* `IsWeightModuleGhat` — **the paper's weight-module hypothesis** (l. 303:
  `V = ⨁_μ V_μ`) as a named predicate, namely `⨆_μ V_μ = ⊤`;
* `weightDecompositionGhatOfCartanEigenGhat` and `isWeightModuleGhat_iff` — the
  assembly of the abstract `WeightDecomposition` (M12) from that hypothesis, and
  the proof that the hypothesis is *equivalent* to the existence of a weight
  decomposition whose weight spaces are the eigenspaces;
* `mem_suppSetGhat_iff_exists_ne_zero` — the paper's `Supp V = {μ : V_μ ≠ 0}`
  in the equivalent "some nonzero `μ`-weight vector exists" form;
* `exists_finset_weight_decomposition` — the paper's finite-sum reading in
  submodule form: `v` lies in a finite supremum of weight spaces under the hypothesis;
* `IsWeightShiftGhat`, `single_coset_ghat` — the concrete instantiation of the
  abstract single-coset principle (Lemma 2.1, M12's `single_coset`) at the
  `ĝ`-model weight decomposition.

**Honest boundary**: `IsWeightModuleGhat` (the spanning of the weight spaces,
i.e. the `ĥ`-semisimplicity of the module) remains a hypothesis — nothing here
proves it for a concrete module, exactly as in the ambient model (M21).  The
paper's proof of Lemma 2.1 (l. 338-345) goes through the `Q`-grading of
`U(ĝ)`; the formalization replaces that step by the explicit shift hypothesis
`IsWeightShiftGhat`, which is *not* discharged here.  M42 already supplies
per-generator `ĝ`-side shifts; what remains is the `Q →+ ĥ*` homomorphism
and its coverage of all of `ĝ` (including sums, `cEl`, and `dEl`), the
whole-algebra step that M36's ambient `hshift_root_ambient` left open.
-/

namespace AffDich

/-! ## Part 0 — the separating Cartan element, without the ambient action -/

section Separating

variable {N : ℕ}

/-- There is a Cartan element separating two distinct weight functionals.  This is
M18's `AffDich.exists_separating_cartan`, whose ambient `LoopEl N`-action
hypotheses are not used by its proof; restating it here makes it available in the
`ĝ`-model, where only the `ĝ`-action on `W` is assumed. -/
theorem exists_separating_cartan' {μ₁ μ₂ : LoopEl.cartan N →ₗ[ℂ] ℂ} (hμ : μ₁ ≠ μ₂) :
    ∃ h : LoopEl.cartan N, μ₁ h ≠ μ₂ h := by
  by_contra hc
  push Not at hc
  exact hμ (LinearMap.ext fun h => hc h)

end Separating

/-! ## Part 1 — eigen-independence and the separation field, over `ĝ` -/

section GhatEigenInd

variable {N : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
  [LieRingModule ↥(LoopEl.ghatLieSubalgebra (N := N)) W]
  [LieModule ℂ ↥(LoopEl.ghatLieSubalgebra (N := N)) W]

/-- The `ĥ`-action preserves each `ĝ`-model eigenspace (per-factor stability). -/
theorem map_toEnd_le_ghat (h : LoopEl.cartan N) (ν : LoopEl.cartan N →ₗ[ℂ] ℂ) :
    Submodule.map (LieModule.toEnd ℂ ↥(LoopEl.ghatLieSubalgebra (N := N)) W
        (LoopEl.cartanIncl N h)) (cartanEigenGhat N W ν) ≤ cartanEigenGhat N W ν := by
  intro w hw
  obtain ⟨w', hw', rfl⟩ := Submodule.mem_map.mp hw
  have heig : LieModule.toEnd ℂ ↥(LoopEl.ghatLieSubalgebra (N := N)) W
      (LoopEl.cartanIncl N h) w' = ν h • w' :=
    (mem_cartanEigenGhat (N := N) (W := W) (μ := ν)).mp hw' h
  rw [heig]
  exact Submodule.smul_mem _ _ hw'

/-- The `ĥ`-action preserves the supremum of a `Finset` of eigenspaces.  The
bridge to the subtype-indexed supremum (`iSup_subtype'`) keeps every instance
concrete. -/
theorem toEnd_mem_biSup_ghat (h : LoopEl.cartan N)
    (S : Finset (LoopEl.cartan N →ₗ[ℂ] ℂ)) (w : W)
    (hw : w ∈ ⨆ ν ∈ S, cartanEigenGhat N W ν) :
    LieModule.toEnd ℂ ↥(LoopEl.ghatLieSubalgebra (N := N)) W (LoopEl.cartanIncl N h) w
      ∈ ⨆ ν ∈ S, cartanEigenGhat N W ν := by
  have heq : (⨆ ν ∈ S, cartanEigenGhat N W ν)
      = ⨆ (ν : {ν : LoopEl.cartan N →ₗ[ℂ] ℂ // ν ∈ S}), cartanEigenGhat N W ν :=
    iSup_subtype'
  rw [heq] at hw ⊢
  have h1 : LieModule.toEnd ℂ ↥(LoopEl.ghatLieSubalgebra (N := N)) W (LoopEl.cartanIncl N h) w
      ∈ Submodule.map (LieModule.toEnd ℂ ↥(LoopEl.ghatLieSubalgebra (N := N)) W
          (LoopEl.cartanIncl N h))
          (⨆ ν : {ν : LoopEl.cartan N →ₗ[ℂ] ℂ // ν ∈ S}, cartanEigenGhat N W ν) :=
    Submodule.mem_map_of_mem hw
  rw [Submodule.map_iSup] at h1
  have hmono : (⨆ (ν : {ν : LoopEl.cartan N →ₗ[ℂ] ℂ // ν ∈ S}),
      Submodule.map (LieModule.toEnd ℂ ↥(LoopEl.ghatLieSubalgebra (N := N)) W
          (LoopEl.cartanIncl N h)) (cartanEigenGhat N W ν.1))
      ≤ ⨆ (ν : {ν : LoopEl.cartan N →ₗ[ℂ] ℂ // ν ∈ S}), cartanEigenGhat N W ν.1 :=
    iSup_mono fun (ν : {ν : LoopEl.cartan N →ₗ[ℂ] ℂ // ν ∈ S}) =>
      map_toEnd_le_ghat (N := N) (W := W) h ν.1
  exact hmono h1

/-- **Eigen-independence over a Finset** (the `ĝ`-model analogue of M21's
`eq_zero_of_mem_biSup_ne`): a vector in the `μ`-eigenspace that also lies in the
supremum over a `Finset S` of weights with `μ ∉ S` must vanish. -/
theorem eq_zero_of_mem_biSup_ne_ghat
    (μ : LoopEl.cartan N →ₗ[ℂ] ℂ)
    (S : Finset (LoopEl.cartan N →ₗ[ℂ] ℂ)) (hμ : μ ∉ S)
    (v : W) (hvm : v ∈ cartanEigenGhat N W μ)
    (hsupr : v ∈ ⨆ ν ∈ S, cartanEigenGhat N W ν) : v = 0 := by
  classical
  induction S using Finset.induction with
  | empty =>
    simpa using hsupr
  | @insert a S haS ih =>
    by_cases hμa : μ = a
    · exact absurd (by rw [hμa]; exact Finset.mem_insert_self a S) hμ
    · obtain ⟨h, hne⟩ := exists_separating_cartan' hμa
      have hsplit : (⨆ ν ∈ insert a S, cartanEigenGhat N W ν)
          = cartanEigenGhat N W a ⊔ ⨆ ν ∈ S, cartanEigenGhat N W ν := by
        refine le_antisymm (iSup₂_le fun ν hν => ?_)
          (sup_le (le_iSup₂ (f := fun ν (_ : ν ∈ insert a S) => cartanEigenGhat N W ν) a
            (Finset.mem_insert_self a S))
            (iSup₂_le fun ν hν =>
              le_iSup₂ (f := fun ν (_ : ν ∈ insert a S) => cartanEigenGhat N W ν) ν
                (Finset.mem_insert_of_mem hν)))
        rcases Finset.mem_insert.mp hν with rfl | hν
        · exact le_sup_left
        · exact le_trans (le_iSup₂ (f := fun ν (_ : ν ∈ S) => cartanEigenGhat N W ν) ν hν)
            le_sup_right
      rw [hsplit] at hsupr
      obtain ⟨w_a, hw_a, w_S', hw_S', hsum⟩ := Submodule.mem_sup.mp hsupr
      have he_v : LieModule.toEnd ℂ ↥(LoopEl.ghatLieSubalgebra (N := N)) W
          (LoopEl.cartanIncl N h) v = μ h • v :=
        mem_cartanEigenGhat.mp hvm h
      have he_wa : LieModule.toEnd ℂ ↥(LoopEl.ghatLieSubalgebra (N := N)) W
          (LoopEl.cartanIncl N h) w_a = a h • w_a :=
        mem_cartanEigenGhat.mp hw_a h
      have heq : LieModule.toEnd ℂ ↥(LoopEl.ghatLieSubalgebra (N := N)) W
          (LoopEl.cartanIncl N h) v
          = a h • w_a + LieModule.toEnd ℂ ↥(LoopEl.ghatLieSubalgebra (N := N)) W
              (LoopEl.cartanIncl N h) w_S' := by
        rw [← hsum, map_add, he_wa]
      have hmerge : (μ h - a h) • v
          = LieModule.toEnd ℂ ↥(LoopEl.ghatLieSubalgebra (N := N)) W
              (LoopEl.cartanIncl N h) w_S' - a h • w_S' := by
        rw [sub_smul, ← he_v, heq, ← hsum, smul_add]
        abel
      have hmemS : (μ h - a h) • v ∈ ⨆ ν ∈ S, cartanEigenGhat N W ν := by
        rw [hmerge]
        exact Submodule.sub_mem _ (toEnd_mem_biSup_ghat h S w_S' hw_S')
          (Submodule.smul_mem _ _ hw_S')
      have hvin : v ∈ ⨆ ν ∈ S, cartanEigenGhat N W ν := by
        have h1 : ((μ h - a h)⁻¹) • ((μ h - a h) • v) = v :=
          inv_smul_smul₀ (sub_ne_zero.mpr hne) v
        rw [← h1]
        exact Submodule.smul_mem _ _ hmemS
      exact ih (fun hmem => hμ (Finset.mem_insert_of_mem hmem)) hvin

/-- The inclusion of the "other weights" subtype into the weight space. -/
def weightsEmbGhat (μ : LoopEl.cartan N →ₗ[ℂ] ℂ) :
    {ν : LoopEl.cartan N →ₗ[ℂ] ℂ // ν ≠ μ} ↪ (LoopEl.cartan N →ₗ[ℂ] ℂ) :=
  ⟨Subtype.val, Subtype.coe_injective⟩

/-- **The separation field, proved** (the `disj` field of the `ĝ`-model weight
decomposition): each `ĝ`-model Cartan eigenspace is disjoint from the supremum of
the eigenspaces of all the other weights. -/
theorem disjoint_cartanEigenGhat_of_ne (μ : LoopEl.cartan N →ₗ[ℂ] ℂ) :
    Disjoint (cartanEigenGhat N W μ)
      (⨆ (ν : {ν : LoopEl.cartan N →ₗ[ℂ] ℂ // ν ≠ μ}), cartanEigenGhat N W ν) := by
  rw [disjoint_iff, Submodule.eq_bot_iff]
  intro x hx
  rw [Submodule.mem_inf] at hx
  obtain ⟨hxμ, hxsup⟩ := hx
  obtain ⟨T, hxT⟩ := Submodule.mem_iSup_iff_exists_finset.mp hxsup
  rw [biSup_finset_map T Subtype.val Subtype.coe_injective] at hxT
  have hμT : μ ∉ T.map (weightsEmbGhat μ) := by
    intro hmem
    obtain ⟨σ, _hσ, hval⟩ := Finset.mem_map.mp hmem
    exact σ.2 hval
  exact eq_zero_of_mem_biSup_ne_ghat μ (T.map (weightsEmbGhat μ)) hμT x hxμ hxT

/-- **The weight of a nonzero vector is well defined**: two eigenspaces
containing the same nonzero vector coincide.  Equivalently, the assignment
`μ ↦ V_μ` is injective on the support, which is what makes the paper's
`Supp V = {μ : V_μ ≠ 0}` a set of genuine weights. -/
theorem eq_of_mem_cartanEigenGhat_of_ne_zero {μ ν : LoopEl.cartan N →ₗ[ℂ] ℂ} {v : W}
    (hv : v ≠ 0) (hμ : v ∈ cartanEigenGhat N W μ) (hν : v ∈ cartanEigenGhat N W ν) :
    μ = ν := by
  ext h
  have h1 := hμ h
  have h2 := hν h
  rw [h1] at h2
  have hz : (μ h - ν h) • v = 0 := by rw [sub_smul, h2, sub_self]
  rcases smul_eq_zero.mp hz with h0 | h0
  · exact sub_eq_zero.mp h0
  · exact absurd h0 hv

end GhatEigenInd

/-! ## Part 2 — the weight-module hypothesis, and Lemma 2.1 over `ĝ` -/

section GhatWeightModule

variable {N : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
  [LieRingModule ↥(LoopEl.ghatLieSubalgebra (N := N)) W]
  [LieModule ℂ ↥(LoopEl.ghatLieSubalgebra (N := N)) W]

/-- **The paper's weight-module hypothesis** (l. 303-315: `V = ⨁_μ V_μ`) for a
bare `ĝ`-module: the weight spaces span `W`.  Since
`disjoint_cartanEigenGhat_of_ne` proves the directness of the sum, this single
spanning condition is exactly the paper's `ĥ`-semisimplicity assumption; no
finite-dimensionality of the weight spaces is required, matching l. 315. -/
def IsWeightModuleGhat (N : ℕ) (W : Type*) [AddCommGroup W] [Module ℂ W]
    [LieRingModule ↥(LoopEl.ghatLieSubalgebra (N := N)) W]
    [LieModule ℂ ↥(LoopEl.ghatLieSubalgebra (N := N)) W] : Prop :=
  ⨆ μ, cartanEigenGhat N W μ = ⊤

/-- **The abstract weight decomposition of a weight module** (M12's
`AffDich.WeightDecomposition`): with the separation field supplied by
`disjoint_cartanEigenGhat_of_ne`, only the spanning hypothesis is needed. -/
noncomputable def weightDecompositionGhatOfCartanEigenGhat
    (hcover : IsWeightModuleGhat N W) :
    WeightDecomposition W (LoopEl.cartan N →ₗ[ℂ] ℂ) where
  weights := cartanEigenGhat N W
  cover := hcover
  disj := fun μ => disjoint_cartanEigenGhat_of_ne μ

/-- The weight-module hypothesis is *equivalent* to the existence of a weight
decomposition (M12) whose weight spaces are the eigenspaces: this is the formal
content of the paper's `V = ⨁_μ V_μ`. -/
theorem isWeightModuleGhat_iff :
    IsWeightModuleGhat N W ↔
      ∃ wd : WeightDecomposition W (LoopEl.cartan N →ₗ[ℂ] ℂ),
        wd.weights = cartanEigenGhat N W := by
  constructor
  · intro h
    exact ⟨weightDecompositionGhatOfCartanEigenGhat (N := N) (W := W) h, rfl⟩
  · rintro ⟨wd, hwd⟩
    unfold IsWeightModuleGhat
    rw [show (⨆ μ, cartanEigenGhat N W μ) = ⨆ μ, wd.weights μ from by rw [← hwd]]
    exact wd.cover

/-- Membership in the paper's `Supp V` is the existence of a nonzero weight
vector — the reading `Supp V = {μ : V_μ ≠ 0}` of l. 311-313 with the triviality
of the weight space unfolded. -/
theorem mem_suppSetGhat_iff_exists_ne_zero {μ : LoopEl.cartan N →ₗ[ℂ] ℂ} :
    μ ∈ suppSetGhat N W ↔ ∃ v : W, v ≠ 0 ∧ v ∈ cartanEigenGhat N W μ := by
  rw [mem_suppSetGhat, Submodule.ne_bot_iff]
  exact ⟨fun ⟨v, hv, hv0⟩ => ⟨v, hv0, hv⟩, fun ⟨v, hv0, hv⟩ => ⟨v, hv, hv0⟩⟩

/-- Under the weight-module hypothesis every vector has a *finite* weight
decomposition: it lies in the supremum of the weight spaces over some finite set
of weights — the paper's `v = Σ_{μ ∈ S} v_μ`. -/
theorem exists_finset_weight_decomposition (h : IsWeightModuleGhat N W) (v : W) :
    ∃ S : Finset (LoopEl.cartan N →ₗ[ℂ] ℂ), v ∈ ⨆ μ ∈ S, cartanEigenGhat N W μ := by
  have hv : v ∈ ⨆ μ, cartanEigenGhat N W μ := by
    rw [show (⨆ μ, cartanEigenGhat N W μ) = ⊤ from h]
    exact Submodule.mem_top
  exact Submodule.mem_iSup_iff_exists_finset.mp hv

end GhatWeightModule

/-! ## Part 3 — Lemma 2.1 (single-coset principle) over `ĝ` -/

section GhatSingleCoset

variable {N : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
  [LieRingModule ↥(LoopEl.ghatLieSubalgebra (N := N)) W]
  [LieModule ℂ ↥(LoopEl.ghatLieSubalgebra (N := N)) W]

/-- **The weight-shift hypothesis** of the single-coset principle, over `ĝ`: every
acting element shifts the weight spaces by a fixed element of a lattice `Q`.  In
the paper (Lemma 2.1, l. 338-345) this is produced by the `Q`-grading of `U(ĝ)`;
here it is an explicit hypothesis, not discharged. -/
def IsWeightShiftGhat (N : ℕ) (W : Type*) (Q : Type*)
    [AddCommGroup W] [Module ℂ W]
    [LieRingModule ↥(LoopEl.ghatLieSubalgebra (N := N)) W]
    [LieModule ℂ ↥(LoopEl.ghatLieSubalgebra (N := N)) W]
    [AddCommGroup Q] (shift : Q →+ (LoopEl.cartan N →ₗ[ℂ] ℂ)) : Prop :=
  ∀ x : ↥(LoopEl.ghatLieSubalgebra (N := N)), ∃ q : Q, ∀ μ : LoopEl.cartan N →ₗ[ℂ] ℂ,
    Submodule.map (LieModule.toEnd ℂ ↥(LoopEl.ghatLieSubalgebra (N := N)) W x)
      (cartanEigenGhat N W μ) ≤ cartanEigenGhat N W (shift q + μ)

/-- **Lemma 2.1 (`lem:single-root-lattice-coset`) over `ĝ`, concrete**: for a
nonzero simple weight `ĝ`-module `W` — the weight-module hypothesis
`IsWeightModuleGhat` together with the weight-shift hypothesis — the support is
contained in a single `Q`-coset: every support weight is a lattice translate of
any fixed one.  This is M12's abstract `AffDich.single_coset` instantiated at the
`ĝ`-model weight decomposition. -/
theorem single_coset_ghat (h : IsWeightModuleGhat N W)
    {Q : Type*} [AddCommGroup Q] (shift : Q →+ (LoopEl.cartan N →ₗ[ℂ] ℂ))
    (hshift : IsWeightShiftGhat N W Q shift)
    (hsimple : IsSimpleLieModule ↥(LoopEl.ghatLieSubalgebra (N := N)) W)
    (μ₀ : LoopEl.cartan N →ₗ[ℂ] ℂ) (hne : cartanEigenGhat N W μ₀ ≠ ⊥)
    (μ : LoopEl.cartan N →ₗ[ℂ] ℂ) (hμne : cartanEigenGhat N W μ ≠ ⊥) :
    ∃ q : Q, μ = shift q + μ₀ :=
  single_coset (weightDecompositionGhatOfCartanEigenGhat (N := N) (W := W) h)
    shift hshift hsimple μ₀ hne μ hμne

end GhatSingleCoset

end AffDich
