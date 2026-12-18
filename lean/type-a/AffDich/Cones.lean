import Mathlib.Tactic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Cone separation (paper §4, Lemma 4.2)

Paper §4, Lemma 4.2 (`lem:proper-nonclosed-cone-separation`): if `C` is a
convex cone in a finite-dimensional real vector space `W` with `C ≠ W`, then
there is a nonzero `f ∈ W*` with `f(x) ≤ 0` for all `x ∈ C`.

We formalize this in finite-dimensional real inner product spaces, where every
functional is `⟪u, ·⟫`; the separating functional is produced by the paper's
own argument:

* a nearest point to a nonempty closed convex set exists (finite dimension),
  with the variational inequality `⟪y - p, k - p⟫ ≤ 0`
  (`exists_nearest_of_isClosed_convex`, `inner_le_zero_of_nearest`);
* the cross-polytope density step: a convex cone whose closure is everything
  is everything (`closedBall_subset_convHull`, `convex_cone_of_closure_eq_univ`)
  — perturbed vertices of an orthonormal cross-polytope, each within `ε` of
  the unperturbed one, still capture the ball of radius `1/√d - ε`;
* for the remaining proper closed convex cone `K = closure C`, the nearest
  point to an outside point `y` yields `u = y - p` with `⟪u, k⟫ < ⟪u, y⟫` on
  `K` (`exists_separating_of_not_mem`), and the cone property upgrades this to
  `⟪u, x⟫ ≤ 0` on `C` (`exists_nonneg_functional`).
-/

namespace AffDich

open Finset InnerProductSpace

open scoped RealInnerProductSpace

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W]

/-! ### Nearest points in closed convex sets -/

/-- A nearest point to a nonempty closed convex set exists in finite
dimension. -/
theorem exists_nearest_of_isClosed_convex {K : Set W} (hc : Convex ℝ K)
    (hcl : IsClosed K) (hne : K.Nonempty) (y : W) :
    ∃ p ∈ K, ∀ k ∈ K, ‖y - p‖ ≤ ‖y - k‖ := by
  obtain ⟨k₀, hk₀⟩ := hne
  have hmem₀ : k₀ ∈ Metric.closedBall y ‖y - k₀‖ := by
    rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]
  have hball : (K ∩ Metric.closedBall y ‖y - k₀‖).Nonempty := ⟨k₀, hk₀, hmem₀⟩
  have hcl' : IsClosed (K ∩ Metric.closedBall y ‖y - k₀‖) :=
    hcl.inter Metric.isClosed_closedBall
  have hbd : Bornology.IsBounded (K ∩ Metric.closedBall y ‖y - k₀‖) :=
    Bornology.IsBounded.subset (Metric.isBounded_closedBall) Set.inter_subset_right
  have hcomp : IsCompact (K ∩ Metric.closedBall y ‖y - k₀‖) := by
    have h := Bornology.IsBounded.isCompact_closure hbd
    rwa [hcl'.closure_eq] at h
  obtain ⟨p, hp, hmin⟩ := hcomp.exists_isMinOn (α := ℝ) (f := fun k : W => dist y k) hball
    (Continuous.continuousOn
      (Continuous.dist continuous_const continuous_id) :
      ContinuousOn (fun k : W => dist y k) (K ∩ Metric.closedBall y ‖y - k₀‖))
  have h1raw := hmin ⟨hk₀, hmem₀⟩
  simp only [Set.mem_ofPred_eq] at h1raw
  have h1 : dist y p ≤ dist y k₀ := h1raw
  refine ⟨p, hp.1, fun k hk => ?_⟩
  by_cases hkb : k ∈ Metric.closedBall y ‖y - k₀‖
  · have hraw := hmin ⟨hk, hkb⟩
    simp only [Set.mem_ofPred_eq] at hraw
    rw [dist_eq_norm, dist_eq_norm] at hraw
    exact hraw
  · rw [Metric.mem_closedBall, dist_comm, dist_eq_norm] at hkb
    calc ‖y - p‖ = dist y p := (dist_eq_norm _ _).symm
      _ ≤ dist y k₀ := h1
      _ = ‖y - k₀‖ := dist_eq_norm _ _
      _ ≤ ‖y - k‖ := le_of_lt (not_le.mp hkb)

/-- The variational inequality for a nearest point of a convex set: the paper's
"nearest-point inequality" `⟪u, k - p⟫ ≤ 0` for all `k ∈ K`. -/
theorem inner_le_zero_of_nearest {K : Set W} (hc : Convex ℝ K) {y p : W}
    (hp : p ∈ K) (hmin : ∀ k ∈ K, ‖y - p‖ ≤ ‖y - k‖) {k : W} (hk : k ∈ K) :
    ⟪y - p, k - p⟫_ℝ ≤ 0 := by
  by_cases hkq : k = p
  · subst hkq
    simp
  have hb : k - p ≠ 0 := sub_ne_zero.mpr hkq
  have hbn : 0 < ‖k - p‖ := norm_pos_iff.mpr hb
  -- the key quadratic estimate from convexity of K
  have key : ∀ t : ℝ, 0 < t → t ≤ 1 →
      2 * t * ⟪y - p, k - p⟫_ℝ ≤ t * t * (‖k - p‖ ^ 2) := by
    intro t ht0 ht1
    have hmem : (AffineMap.lineMap p k) t ∈ K := hc.lineMap_mem hp hk ⟨ht0.le, ht1⟩
    have hineq := hmin _ hmem
    rw [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub] at hineq
    have hpt : y - (t • (k - p) + p) = (y - p) - t • (k - p) := by
      rw [add_comm]
      abel
    rw [hpt] at hineq
    have hexp0 : ∀ a b : W, ⟪a - t • b, a - t • b⟫_ℝ
        = ⟪a, a⟫_ℝ - 2 * t * ⟪a, b⟫_ℝ + t * t * ⟪b, b⟫_ℝ := by
      intro a b
      rw [inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
        real_inner_smul_right, real_inner_comm b a]
      ring
    have hexp := hexp0 (y - p) (k - p)
    have hsq : ⟪y - p, y - p⟫_ℝ
        ≤ ⟪(y - p) - t • (k - p), (y - p) - t • (k - p)⟫_ℝ := by
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
      nlinarith [hineq, norm_nonneg (y - p), norm_nonneg (y - p - t • (k - p))]
    rw [hexp] at hsq
    have hnorm : ⟪k - p, k - p⟫_ℝ = ‖k - p‖ ^ 2 :=
      real_inner_self_eq_norm_sq _
    rw [hnorm] at hsq
    linarith
  -- now run `t` to 0 to conclude
  by_contra hpos
  push_neg at hpos
  set B := ‖k - p‖ ^ 2 with hBdef
  have hB0 : 0 < B := by
    rw [hBdef]
    exact sq_pos_of_pos hbn
  rcases le_total (⟪y - p, k - p⟫_ℝ / B) 1 with hcase | hcase
  · have hkey := key (⟪y - p, k - p⟫_ℝ / B) (by positivity) hcase
    field_simp at hkey
    nlinarith [hpos, hB0]
  · have hkey := key 1 one_pos le_rfl
    have hle : B ≤ ⟪y - p, k - p⟫_ℝ := by
      have h4 := mul_le_mul_of_nonneg_right hcase hB0.le
      rw [div_mul_cancel₀ _ hB0.ne'] at h4
      simpa using h4
    nlinarith [hpos, hB0]

/-- Strict separation of a point from a closed convex set by the nearest-point
functional. -/
theorem exists_separating_of_not_mem {K : Set W} (hc : Convex ℝ K)
    (hcl : IsClosed K) (hne : K.Nonempty) {y : W} (hy : y ∉ K) :
    ∃ u : W, u ≠ 0 ∧ ∀ k ∈ K, ⟪u, k⟫_ℝ < ⟪u, y⟫_ℝ := by
  obtain ⟨p, hpK, hmin⟩ := exists_nearest_of_isClosed_convex hc hcl hne y
  have hu : y - p ≠ 0 := fun h => hy (by rw [sub_eq_zero.mp h]; exact hpK)
  have hup : 0 < ‖y - p‖ := norm_pos_iff.mpr hu
  have hupp : 0 < ‖y - p‖ ^ 2 := sq_pos_of_pos hup
  refine ⟨y - p, hu, fun k hk => ?_⟩
  have h1 : ⟪y - p, k - p⟫_ℝ ≤ 0 := inner_le_zero_of_nearest hc hpK hmin hk
  have h2 : ⟪y - p, y - k⟫_ℝ = ‖y - p‖ ^ 2 - ⟪y - p, k - p⟫_ℝ := by
    have : y - k = (y - p) - (k - p) := by abel
    rw [this, inner_sub_right, real_inner_self_eq_norm_sq]
  have h3 : ⟪y - p, y⟫_ℝ - ⟪y - p, k⟫_ℝ = ⟪y - p, y - k⟫_ℝ := by
    rw [inner_sub_right]
  linarith

/-! ### The cross-polytope density step -/

/-- Parseval bound: some coordinate functional of an orthonormal basis is at
least `‖u‖ / √d` in modulus. -/
theorem exists_large_coordinate {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ W) (u : W) :
    ∃ i : ι, ‖u‖ * Real.sqrt ((Fintype.card ι : ℝ)⁻¹) ≤ |⟪b i, u⟫_ℝ| := by
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max (fun i => |⟪b i, u⟫_ℝ|)
  refine ⟨i₀, ?_⟩
  set M := |⟪b i₀, u⟫_ℝ| with hM
  have hMnn : 0 ≤ M := abs_nonneg _
  have hcp : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ‹Nonempty ι›
  have hd : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hcp)
  have hrr : (Real.sqrt ((Fintype.card ι : ℝ)⁻¹)) ^ 2 = (Fintype.card ι : ℝ)⁻¹ :=
    Real.sq_sqrt (inv_nonneg.mpr (Nat.cast_nonneg _))
  have hsqeq : ∀ i : ι, ⟪b i, u⟫_ℝ ^ 2 = |⟪b i, u⟫_ℝ| ^ 2 := by
    intro i
    rw [sq, sq, abs_mul_abs_self]
  have hmono : ∀ i ∈ (Finset.univ : Finset ι), |⟪b i, u⟫_ℝ| ^ 2 ≤ M ^ 2 := by
    intro i _
    have hi : |⟪b i, u⟫_ℝ| ≤ M := hi₀ i
    have h1 : (0:ℝ) ≤ |⟪b i, u⟫_ℝ| := abs_nonneg _
    have h2 : (0:ℝ) ≤ M := hMnn
    calc |⟪b i, u⟫_ℝ| ^ 2 = |⟪b i, u⟫_ℝ| * |⟪b i, u⟫_ℝ| := by ring
      _ ≤ M * M := mul_le_mul hi hi h1 h2
      _ = M ^ 2 := by ring
  have hsum : ∑ i, |⟪b i, u⟫_ℝ| ^ 2 ≤ (Fintype.card ι : ℝ) * M ^ 2 := by
    calc ∑ i, |⟪b i, u⟫_ℝ| ^ 2 ≤ ∑ _i : ι, M ^ 2 := Finset.sum_le_sum hmono
      _ = (Fintype.card ι : ℝ) * M ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ]
          norm_num
  have hparseval := b.sum_sq_inner_right u
  rw [Finset.sum_congr rfl (fun i _ => hsqeq i)] at hparseval
  have hu2 : ‖u‖ ^ 2 ≤ (Fintype.card ι : ℝ) * M ^ 2 := hparseval ▸ hsum
  have hd2 : (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ)⁻¹) = 1 := mul_inv_cancel₀ hd
  have hrrnn : 0 ≤ Real.sqrt ((Fintype.card ι : ℝ)⁻¹) :=
    Real.sqrt_nonneg _
  nlinarith [hrr, hd2, hMnn, norm_nonneg u, sq_nonneg ‖u‖, sq_nonneg M,
    sq_nonneg (‖u‖ * Real.sqrt ((Fintype.card ι : ℝ)⁻¹))]

/-- Cross-polytope lemma (paper Lemma 4.2, first part): if each `cp i` (resp.
`cm i`) lies within `ε` of `b i` (resp. `- b i`) for an orthonormal basis `b`
of dimension `d`, then the closed ball of radius `1/√d - ε` around the origin
lies in the convex hull of the `2d` perturbed vertices. -/
theorem closedBall_subset_convHull {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ W) {ε : ℝ} (hε : 0 < ε)
    (hεr : ε < Real.sqrt ((Fintype.card ι : ℝ)⁻¹))
    (cp cm : ι → W) (hcp : ∀ i, ‖cp i - b i‖ ≤ ε) (hcm : ∀ i, ‖cm i + b i‖ ≤ ε) :
    Metric.closedBall 0 (Real.sqrt ((Fintype.card ι : ℝ)⁻¹) - ε) ⊆
      convexHull ℝ (Set.range (fun j : ι ⊕ ι => Sum.elim cp cm j)) := by
  intro x hx
  by_contra hxP
  have hx'' : ‖x‖ ≤ Real.sqrt ((Fintype.card ι : ℝ)⁻¹) - ε := by
    rwa [Metric.mem_closedBall, dist_zero_right] at hx
  set vert : ι ⊕ ι → W := fun j => Sum.elim cp cm j with hvert
  obtain ⟨w₀, hw₀⟩ : (Set.range vert).Nonempty :=
    ⟨vert (Sum.inl ‹Nonempty ι›.some), ⟨_, rfl⟩⟩
  have hPcl : IsClosed (convexHull ℝ (Set.range vert)) :=
    (Set.Finite.isCompact_convexHull ℝ (Set.finite_range vert)).isClosed
  obtain ⟨u, hu0, husep⟩ :=
    exists_separating_of_not_mem (convex_convexHull ℝ (Set.range vert)) hPcl
      ⟨w₀, subset_convexHull ℝ (Set.range vert) hw₀⟩ hxP
  have hxu : ⟪u, x⟫_ℝ ≤ ‖u‖ * (Real.sqrt ((Fintype.card ι : ℝ)⁻¹) - ε) := by
    calc ⟪u, x⟫_ℝ ≤ |⟪u, x⟫_ℝ| := le_abs_self _
      _ ≤ ‖u‖ * ‖x‖ := abs_real_inner_le_norm u x
      _ ≤ ‖u‖ * (Real.sqrt ((Fintype.card ι : ℝ)⁻¹) - ε) := by
          nlinarith [norm_nonneg u, hx'']
  obtain ⟨i₁, hi₁⟩ := exists_large_coordinate b u
  have hcomm : ⟪u, b i₁⟫_ℝ = ⟪b i₁, u⟫_ℝ := real_inner_comm _ _
  obtain ⟨v, hvC, hvlow⟩ : ∃ v : W, v ∈ Set.range vert ∧
      ‖u‖ * (Real.sqrt ((Fintype.card ι : ℝ)⁻¹) - ε) ≤ ⟪u, v⟫_ℝ := by
    rcases le_total 0 ⟪b i₁, u⟫_ℝ with hsign | hsign
    · refine ⟨cp i₁, ⟨Sum.inl i₁, rfl⟩, ?_⟩
      have h2 := abs_real_inner_le_norm u (cp i₁ - b i₁)
      have h3 : ‖u‖ * ‖cp i₁ - b i₁‖ ≤ ‖u‖ * ε :=
        mul_le_mul_of_nonneg_left (hcp i₁) (norm_nonneg _)
      have h1 : |⟪u, cp i₁ - b i₁⟫_ℝ| ≤ ‖u‖ * ε := le_trans h2 h3
      rw [inner_sub_right] at h1
      have h1' := (abs_sub_le_iff.mp h1).2
      rw [hcomm] at h1'
      have habs : |⟪b i₁, u⟫_ℝ| = ⟪b i₁, u⟫_ℝ := abs_of_nonneg hsign
      rw [habs] at hi₁
      have hsplit : ‖u‖ * (Real.sqrt ((Fintype.card ι : ℝ)⁻¹) - ε)
          = ‖u‖ * Real.sqrt ((Fintype.card ι : ℝ)⁻¹) - ‖u‖ * ε := by ring
      rw [hsplit]
      linarith
    · refine ⟨cm i₁, ⟨Sum.inr i₁, rfl⟩, ?_⟩
      have h2 := abs_real_inner_le_norm u (cm i₁ + b i₁)
      have h3 : ‖u‖ * ‖cm i₁ + b i₁‖ ≤ ‖u‖ * ε :=
        mul_le_mul_of_nonneg_left (hcm i₁) (norm_nonneg _)
      have h1 : |⟪u, cm i₁ + b i₁⟫_ℝ| ≤ ‖u‖ * ε := le_trans h2 h3
      rw [inner_add_right] at h1
      have hlow' := (abs_le.mp h1).1
      rw [hcomm] at hlow'
      have habs : |⟪b i₁, u⟫_ℝ| = -⟪b i₁, u⟫_ℝ := abs_of_nonpos hsign
      rw [habs] at hi₁
      have hsplit : ‖u‖ * (Real.sqrt ((Fintype.card ι : ℝ)⁻¹) - ε)
          = ‖u‖ * Real.sqrt ((Fintype.card ι : ℝ)⁻¹) - ‖u‖ * ε := by ring
      rw [hsplit]
      have hsplit2 : ⟪u, cm i₁⟫_ℝ + ⟪b i₁, u⟫_ℝ = ⟪u, cm i₁ + b i₁⟫_ℝ := by
        rw [inner_add_right, hcomm]
      linarith
  exact absurd (husep v (subset_convexHull ℝ _ hvC)) (not_lt.mpr (le_trans hxu hvlow))

/-- A convex cone whose closure is everything is everything (paper Lemma 4.2,
first part of the proof: the cross-polytope density argument). -/
theorem convex_cone_of_closure_eq_univ {C : Set W} (hc : Convex ℝ C)
    (hcone : ∀ x ∈ C, ∀ r : ℝ, 0 ≤ r → r • x ∈ C) (hcl : closure C = Set.univ) :
    C = Set.univ := by
  by_cases hne : C.Nonempty
  · have h0C : (0 : W) ∈ C := by
      obtain ⟨z, hz⟩ := hne
      have := hcone z hz 0 le_rfl
      simpa using this
    by_cases hW : Subsingleton W
    · exact Set.eq_univ_of_forall fun x => by
        rw [Subsingleton.elim x 0]
        exact h0C
    have hnt : Nontrivial W := by
      obtain ⟨a, b, hab⟩ : ∃ a b : W, a ≠ b := by
        by_contra hcon
        push_neg at hcon
        exact hW ⟨hcon⟩
      exact ⟨a, b, hab⟩
    obtain ⟨b⟩ : Nonempty (OrthonormalBasis (Fin (Module.finrank ℝ W)) ℝ W) :=
      ⟨gramSchmidtOrthonormalBasis (by simp) (Module.finBasis ℝ W)⟩
    have hfr : 0 < Module.finrank ℝ W := Module.finrank_pos_iff.mpr hnt
    have hcard : (Fintype.card (Fin (Module.finrank ℝ W)) : ℝ)
        = (Module.finrank ℝ W : ℝ) := by rw [Fintype.card_fin]
    set r := Real.sqrt ((Module.finrank ℝ W : ℝ)⁻¹) with hrdef
    have hinv : 0 < (Module.finrank ℝ W : ℝ)⁻¹ :=
      inv_pos.mpr (Nat.cast_pos.mpr hfr)
    have hr : 0 < r := Real.sqrt_pos.mpr hinv
    set ε := r / 2 with hεdef
    have hε : 0 < ε := by rw [hεdef]; positivity
    have hdensP : ∀ i : Fin (Module.finrank ℝ W), ∃ z ∈ C, ‖z - b i‖ < ε := by
      intro i
      have hbi : b i ∈ closure C := by rw [hcl]; exact Set.mem_univ _
      obtain ⟨z, hzC, hdist⟩ := Metric.mem_closure_iff.mp hbi ε hε
      exact ⟨z, hzC, by rwa [show ‖z - b i‖ = dist z (b i) from (dist_eq_norm z (b i)).symm, dist_comm]⟩
    have hdensM : ∀ i : Fin (Module.finrank ℝ W), ∃ z ∈ C, ‖z + b i‖ < ε := by
      intro i
      have hbi : -b i ∈ closure C := by rw [hcl]; exact Set.mem_univ _
      obtain ⟨z, hzC, hdist⟩ := Metric.mem_closure_iff.mp hbi ε hε
      refine ⟨z, hzC, ?_⟩
      rw [show z + b i = z - (-(b i)) from by rw [sub_neg_eq_add]]
      rw [show ‖z - (-(b i))‖ = dist z (-(b i)) from (dist_eq_norm z (-(b i))).symm,
        dist_comm]
      exact hdist
    choose cp hcpC hcpd using hdensP
    choose cm hcmC hcmd using hdensM
    have hεr : ε < Real.sqrt ((Fintype.card (Fin (Module.finrank ℝ W)) : ℝ)⁻¹) := by
      rw [hcard, ← hrdef]
      linarith
    haveI : Nonempty (Fin (Module.finrank ℝ W)) := ⟨⟨0, by omega⟩⟩
    have hball := closedBall_subset_convHull b hε hεr cp cm
      (fun i => le_of_lt (hcpd i)) (fun i => le_of_lt (hcmd i))
    have hvertC : Set.range (fun j : Fin (Module.finrank ℝ W) ⊕
        Fin (Module.finrank ℝ W) => Sum.elim cp cm j) ⊆ C := by
      rintro _ ⟨j, rfl⟩
      cases j with
      | inl i => exact hcpC i
      | inr i => exact hcmC i
    have hconv := convexHull_min hvertC hc
    have hbc : Metric.closedBall 0 (r - ε) ⊆ C := by
      rw [hrdef, ← hcard]
      exact le_trans hball hconv
    apply Set.eq_univ_of_forall
    intro x
    by_cases hx0 : x = 0
    · rw [hx0]
      exact h0C
    · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hρ : 0 < r - ε := by rw [hεdef]; linarith
      set t := (r - ε) / (‖x‖ + 1) with htdef
      have ht0 : 0 < t := div_pos hρ (by positivity)
      have htx : t * ‖x‖ ≤ r - ε := by
        rw [htdef, div_mul_eq_mul_div, div_le_iff₀ (show (0:ℝ) < ‖x‖ + 1 by positivity)]
        nlinarith
      have hmem : t • x ∈ Metric.closedBall 0 (r - ε) := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0.le]
        exact htx
      have h1 : t • x ∈ C := hbc hmem
      have h2 : t⁻¹ • (t • x) ∈ C := hcone _ h1 _ (inv_nonneg.mpr ht0.le)
      rwa [inv_smul_smul₀ ht0.ne'] at h2
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, closure_empty] at hcl
    have hIE : IsEmpty W := ⟨fun w => absurd (hcl ▸ Set.mem_univ w) (by simp)⟩
    exact Set.eq_univ_of_forall fun w => isEmptyElim w

/-- Paper Lemma 4.2 (`lem:proper-nonclosed-cone-separation`): a proper convex
cone in a finite-dimensional real inner product space admits a nonzero
functional nonpositive on it.  (In an inner product space every functional is
`⟪u, ·⟫`.) -/
theorem exists_nonneg_functional {C : Set W} (hc : Convex ℝ C)
    (hcone : ∀ x ∈ C, ∀ r : ℝ, 0 ≤ r → r • x ∈ C) (hC : C ≠ Set.univ) [Nontrivial W] :
    ∃ u : W, u ≠ 0 ∧ ∀ x ∈ C, ⟪u, x⟫_ℝ ≤ 0 := by
  by_cases hne : C.Nonempty
  · have hK : closure C ≠ Set.univ :=
      fun hh => hC (convex_cone_of_closure_eq_univ hc hcone hh)
    obtain ⟨y, hy⟩ := Set.nonempty_compl.mpr hK
    obtain ⟨z, hz⟩ := hne
    obtain ⟨u, hu0, husep⟩ :=
      exists_separating_of_not_mem hc.closure isClosed_closure
        ⟨z, subset_closure hz⟩ hy
    refine ⟨u, hu0, fun x hx => le_of_not_gt (fun hpos => ?_)⟩
    set r := (|⟪u, y⟫_ℝ| + 1) / ⟪u, x⟫_ℝ with hrdef
    have hr : 0 ≤ r := div_nonneg (by positivity) hpos.le
    have hmem := hcone x hx r hr
    have hsep := husep (r • x) (subset_closure hmem)
    rw [real_inner_smul_right, hrdef] at hsep
    field_simp at hsep
    linarith [le_abs_self (⟪u, y⟫_ℝ)]
  · obtain ⟨u, hu0⟩ := exists_ne (0 : W)
    exact ⟨u, hu0, fun x hx => absurd hx (fun h => hne ⟨x, h⟩)⟩

end AffDich