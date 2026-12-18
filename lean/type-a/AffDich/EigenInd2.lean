import AffDich.WeightInstance

/-!
# Eigen-independence over a Finset, and the separation axiom `disj`

The generalization of the two-vector core (M18) to a `Finset` of distinct
weights, and the derivation of the `disj` field of the ambient-model
`WeightDecomposition` instance from it.

Delivered here:

* `map_toEnd_le` — the Cartan action preserves each eigenspace;
* `toEnd_mem_biSup` — hence it preserves the supremum over a `Finset`
  (bridged through `iSup_subtype'` to the subtype-indexed supremum, which
  avoids the `LieModule` instance ambiguity of the raw `iSup_mono` route);
* `eq_zero_of_mem_biSup_ne` — **eigen-independence over a Finset**: a vector
  in the `μ`-eigenspace that also lies in the supremum over a `Finset S`
  with `μ ∉ S` must vanish (Finset induction; the insert step uses the
  separating Cartan element of M18 and inverts the nonzero coefficient);
* `biSup_finset_map` — transport of a `Finset`-indexed supremum of
  submodules along a map of index types (no `DecidableEq` needed);
* `disjoint_cartanEigen_of_ne` — **the `disj` field, proved**: each Cartan
  eigenspace is disjoint from the supremum of all the others; the proof
  reduces the infinite-index supremum membership to a finite one with
  `Submodule.mem_iSup_iff_exists_finset` and applies the Finset result;
* `weightDecompositionOfCartanEigen` — the call-side assembly: with only the
  cover hypothesis, `weightDecompositionOf` (M20) produces the ambient-model
  `WeightDecomposition` instance whose separation field is now *proved*
  rather than assumed.

**Honest boundary**: the cover axiom (the semisimplicity of `W` as a Cartan
module) remains a hypothesis. What this module removes is the separation
hypothesis of M20's `weightDecompositionOf`: the `disj` field is derived
from the eigen-independence of distinct weights.
-/

namespace AffDich

section Transport

variable {ι κ : Type*} {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- Transport of a `Finset`-indexed supremum of submodules along a map of
index types.  No `DecidableEq` on the index types is required. -/
theorem biSup_finset_map (S : Finset ι) (f : ι → κ) (hf : Function.Injective f)
    {g : κ → Submodule ℂ W} :
    (⨆ i ∈ S, g (f i)) = ⨆ j ∈ S.map (⟨f, hf⟩ : ι ↪ κ), g j := by
  refine le_antisymm (iSup₂_le fun i hi => ?_) (iSup₂_le fun j hj => ?_)
  · exact le_iSup₂ (f := fun j (_ : j ∈ S.map (⟨f, hf⟩ : ι ↪ κ)) => g j) (f i)
      (Finset.mem_map_of_mem _ hi)
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
    exact le_iSup₂ (f := fun i (_ : i ∈ S) => g (f i)) i hi

end Transport

section BiSup

variable {N : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
  [LieRingModule (LoopEl N) W] [LieModule ℂ (LoopEl N) W]

/-- The map `toEnd h` preserves each eigenspace (per-factor stability). -/
theorem map_toEnd_le (h : LoopEl.cartan N) (ν : LoopEl.cartan N →ₗ[ℂ] ℂ) :
    Submodule.map (LieModule.toEnd ℂ (LoopEl N) W h) (cartanEigen N W ν)
      ≤ cartanEigen N W ν := by
  intro w hw
  obtain ⟨w', hw', rfl⟩ := Submodule.mem_map.mp hw
  have heig : LieModule.toEnd ℂ (LoopEl N) W h.val w' = ν h • w' :=
    (mem_cartanEigen (N := N) (W := W) (μ := ν)).mp hw' h
  rw [heig]
  exact Submodule.smul_mem _ _ hw'

/-- The map `toEnd h` preserves the supremum of a `Finset` of eigenspaces.
The bridge to the subtype-indexed supremum (`iSup_subtype'`) keeps every
instance concrete. -/
theorem toEnd_mem_biSup (h : LoopEl.cartan N)
    (S : Finset (LoopEl.cartan N →ₗ[ℂ] ℂ)) (w : W)
    (hw : w ∈ ⨆ ν ∈ S, cartanEigen N W ν) :
    LieModule.toEnd ℂ (LoopEl N) W h w ∈ ⨆ ν ∈ S, cartanEigen N W ν := by
  have heq : (⨆ ν ∈ S, cartanEigen N W ν)
      = ⨆ (ν : {ν : LoopEl.cartan N →ₗ[ℂ] ℂ // ν ∈ S}), cartanEigen N W ν :=
    iSup_subtype'
  rw [heq] at hw ⊢
  have h1 : LieModule.toEnd ℂ (LoopEl N) W h w
      ∈ Submodule.map (LieModule.toEnd ℂ (LoopEl N) W h)
          (⨆ ν : {ν : LoopEl.cartan N →ₗ[ℂ] ℂ // ν ∈ S}, cartanEigen N W ν) :=
    Submodule.mem_map_of_mem hw
  rw [Submodule.map_iSup] at h1
  have hmono : (⨆ (ν : {ν : LoopEl.cartan N →ₗ[ℂ] ℂ // ν ∈ S}),
      Submodule.map (LieModule.toEnd ℂ (LoopEl N) W h) (cartanEigen N W ν.1))
      ≤ ⨆ (ν : {ν : LoopEl.cartan N →ₗ[ℂ] ℂ // ν ∈ S}), cartanEigen N W ν.1 :=
    iSup_mono fun (ν : {ν : LoopEl.cartan N →ₗ[ℂ] ℂ // ν ∈ S}) =>
      map_toEnd_le (N := N) (W := W) h ν.1
  exact hmono h1

/-- **Eigen-independence over a Finset** (the generalization of the
two-vector core, M18): a vector in the `μ`-eigenspace that also lies in the
supremum over a `Finset S` of weights with `μ ∉ S` must vanish. -/
theorem eq_zero_of_mem_biSup_ne
    (μ : LoopEl.cartan N →ₗ[ℂ] ℂ)
    (S : Finset (LoopEl.cartan N →ₗ[ℂ] ℂ)) (hμ : μ ∉ S)
    (v : W) (hvm : v ∈ cartanEigen N W μ)
    (hsupr : v ∈ ⨆ ν ∈ S, cartanEigen N W ν) : v = 0 := by
  classical
  induction S using Finset.induction with
  | empty =>
    simpa using hsupr
  | @insert a S haS ih =>
    by_cases hμa : μ = a
    · exact absurd (by rw [hμa]; exact Finset.mem_insert_self a S) hμ
    · obtain ⟨h, hne⟩ := exists_separating_cartan hμa
      -- the insert-split of the Finset supremum (proved by hand: the
      -- index type carries no DecidableEq for Finset.iSup_insert)
      have hsplit : (⨆ ν ∈ insert a S, cartanEigen N W ν)
          = cartanEigen N W a ⊔ ⨆ ν ∈ S, cartanEigen N W ν := by
        refine le_antisymm (iSup₂_le fun ν hν => ?_)
          (sup_le (le_iSup₂ (f := fun ν (_ : ν ∈ insert a S) => cartanEigen N W ν) a
            (Finset.mem_insert_self a S))
            (iSup₂_le fun ν hν =>
              le_iSup₂ (f := fun ν (_ : ν ∈ insert a S) => cartanEigen N W ν) ν
                (Finset.mem_insert_of_mem hν)))
        rcases Finset.mem_insert.mp hν with rfl | hν
        · exact le_sup_left
        · exact le_trans (le_iSup₂ (f := fun ν (_ : ν ∈ S) => cartanEigen N W ν) ν hν)
            le_sup_right
      rw [hsplit] at hsupr
      obtain ⟨w_a, hw_a, w_S', hw_S', hsum⟩ := Submodule.mem_sup.mp hsupr
      -- the eigen relations at the separating h
      have he_v : LieModule.toEnd ℂ (LoopEl N) W h.val v = μ h • v :=
        mem_cartanEigen.mp hvm h
      have he_wa : LieModule.toEnd ℂ (LoopEl N) W h.val w_a = a h • w_a :=
        mem_cartanEigen.mp hw_a h
      -- the h-equation on v = w_a + w_S'
      have heq : LieModule.toEnd ℂ (LoopEl N) W h.val v
          = a h • w_a + LieModule.toEnd ℂ (LoopEl N) W h.val w_S' := by
        rw [← hsum, map_add, he_wa]
      -- the merge: (μ h - a h) • v = toEnd h w_S' - a h • w_S' ∈ ⨆S
      have hmerge : (μ h - a h) • v
          = LieModule.toEnd ℂ (LoopEl N) W h.val w_S' - a h • w_S' := by
        rw [sub_smul, ← he_v, heq, ← hsum, smul_add]
        abel
      have hmemS : (μ h - a h) • v ∈ ⨆ ν ∈ S, cartanEigen N W ν := by
        rw [hmerge]
        exact Submodule.sub_mem _ (toEnd_mem_biSup h S w_S' hw_S')
          (Submodule.smul_mem _ _ hw_S')
      -- v ∈ ⨆S (the nonzero coefficient inverts)
      have hvin : v ∈ ⨆ ν ∈ S, cartanEigen N W ν := by
        have h1 : ((μ h - a h)⁻¹) • ((μ h - a h) • v) = v :=
          inv_smul_smul₀ (sub_ne_zero.mpr hne) v
        rw [← h1]
        exact Submodule.smul_mem _ _ hmemS
      exact ih (fun hmem => hμ (Finset.mem_insert_of_mem hmem)) hvin

/-- The inclusion of the "other weights" subtype into the weight space. -/
def weightsEmb (μ : LoopEl.cartan N →ₗ[ℂ] ℂ) :
    {ν : LoopEl.cartan N →ₗ[ℂ] ℂ // ν ≠ μ} ↪ (LoopEl.cartan N →ₗ[ℂ] ℂ) :=
  ⟨Subtype.val, Subtype.coe_injective⟩

/-- **The separation field, proved** (the `disj` axiom of the ambient-model
`WeightDecomposition` instance): each Cartan eigenspace is disjoint from the
supremum of the eigenspaces of all the other weights. -/
theorem disjoint_cartanEigen_of_ne (μ : LoopEl.cartan N →ₗ[ℂ] ℂ) :
    Disjoint (cartanEigen N W μ)
      (⨆ (ν : {ν : LoopEl.cartan N →ₗ[ℂ] ℂ // ν ≠ μ}), cartanEigen N W ν) := by
  rw [disjoint_iff, Submodule.eq_bot_iff]
  intro x hx
  rw [Submodule.mem_inf] at hx
  obtain ⟨hxμ, hxsup⟩ := hx
  -- reduce the infinite-index supremum membership to a finite one
  obtain ⟨T, hxT⟩ := Submodule.mem_iSup_iff_exists_finset.mp hxsup
  -- transport to a Finset of underlying functionals
  rw [biSup_finset_map T Subtype.val Subtype.coe_injective] at hxT
  have hμT : μ ∉ T.map (weightsEmb μ) := by
    intro hmem
    obtain ⟨σ, _hσ, hval⟩ := Finset.mem_map.mp hmem
    exact σ.2 hval
  exact eq_zero_of_mem_biSup_ne μ (T.map (weightsEmb μ)) hμT x hxμ hxT

/-- **The ambient-model `WeightDecomposition` instance with a proved
separation field**: the call side of M20's `weightDecompositionOf` with
`disj` supplied by `disjoint_cartanEigen_of_ne`; only the cover (the
weight-module semisimplicity) remains a hypothesis. -/
noncomputable def weightDecompositionOfCartanEigen
    (hcover : ⨆ μ, cartanEigen N W μ = ⊤) :
    WeightDecomposition W (LoopEl.cartan N →ₗ[ℂ] ℂ) :=
  weightDecompositionOf (fun μ => cartanEigen N W μ) hcover
    (fun μ => disjoint_cartanEigen_of_ne μ)

end BiSup

end AffDich
