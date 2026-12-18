import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Finite exact monoid generation (paper Lemma 4.4, main.tex l. 726–813)

Lemma 4.4 (`lem:finite-exact-monoid`): if `A` is a subset of the lattice
`Fin d → ℤ` whose nonnegative real cone is all of `Fin d → ℝ` and whose
`ℤ`-span is all of `Fin d → ℤ`, then some finite `S ⊆ A` generates the whole
lattice as an additive monoid (`ℕS = Q'`).

The proof follows the paper: finite conic and lattice generators (l. 744–760),
the perturbation argument for minimal supports (l. 769–774), rationality of
minimal-support conic expressions (l. 768–777), clearing denominators
(l. 779–788), the strictly positive zero relation (l. 790–797) and the final
`M c_u`-shift (l. 799–810).

**Honest boundary**: the development is carried out in the concrete model
`(Fin d → ℤ)` inside `(Fin d → ℝ)` rather than for an abstract finite-rank
lattice `Q' ⊗ ℤ ℝ`.  The rationality step (main.tex l. 768–777) replaces the
paper's Cramer's-rule argument by a minimal-support perturbation together
with a rational left inverse of the injective coefficient matrix; it yields
the same conclusion (`exists_rat_conic`).
-/

namespace AffDich

variable {d : ℕ}

/-- The inclusion `(Fin d → ℤ) → (Fin d → ℝ)`. -/
def toR (u : Fin d → ℤ) : Fin d → ℝ := fun i => (u i : ℝ)

@[simp] theorem toR_apply (u : Fin d → ℤ) (i : Fin d) : toR u i = (u i : ℝ) := rfl

theorem toR_zero : toR (0 : Fin d → ℤ) = 0 := by funext i; simp [toR]

namespace FiniteMonoid

/-! ### The perturbation lemma

From a nonneg solution supported on a finite set `B` and a nonzero dependence
on its support, produce a nonneg solution with strictly smaller support. -/

/-- The one-directional perturbation (case: some `δ > 0`): `c - t•δ`. -/
theorem exists_perturbation_pos (B : Finset (Fin d → ℤ)) (c δ : (Fin d → ℤ) → ℝ)
    (hc : ∀ u ∈ B, 0 ≤ c u) (hδsupp : ∀ u, c u = 0 → δ u = 0)
    (hδpos : ∃ u ∈ B, 0 < δ u) :
    ∃ t : ℝ, 0 < t ∧ (∀ u ∈ B, 0 ≤ c u - t * δ u) ∧
      (∀ u, c u = 0 → c u - t * δ u = 0) ∧
      ∃ u₁ ∈ B, c u₁ ≠ 0 ∧ c u₁ - t * δ u₁ = 0 := by
  classical
  obtain ⟨u₀, hu₀B, hδ₀⟩ := hδpos
  set P : Finset (Fin d → ℤ) := B.filter (fun u => 0 < δ u) with hPdef
  have hPne : P.Nonempty := ⟨u₀, Finset.mem_filter.mpr ⟨hu₀B, hδ₀⟩⟩
  have hcP : ∀ u ∈ P, 0 < c u := by
    intro u hu
    have hδu : δ u ≠ 0 := ne_of_gt (Finset.mem_filter.mp hu).2
    by_contra hcon
    exact hδu (hδsupp u (le_antisymm (le_of_not_gt hcon) (hc u (Finset.mem_filter.mp hu).1)))
  set t : ℝ := (P.image (fun u => c u / δ u)).min' (Finset.image_nonempty.mpr hPne) with htdef
  have htmem : t ∈ P.image (fun u => c u / δ u) := Finset.min'_mem _ _
  obtain ⟨u₁, hu₁P, hu₁t⟩ := Finset.mem_image.mp htmem
  have hδ₁ : 0 < δ u₁ := (Finset.mem_filter.mp hu₁P).2
  have ht_pos : 0 < t := by rw [← hu₁t]; exact div_pos (hcP u₁ hu₁P) hδ₁
  have htle : ∀ u ∈ P, t ≤ c u / δ u := fun u hu =>
    Finset.min'_le _ _ (Finset.mem_image.mpr ⟨u, hu, rfl⟩)
  refine ⟨t, ht_pos, fun u hu => ?_, fun u hu => ?_,
    ⟨u₁, (Finset.mem_filter.mp hu₁P).1, ne_of_gt (hcP u₁ hu₁P), ?_⟩⟩
  · by_cases huP : u ∈ P
    · have h5 : 0 < δ u := (Finset.mem_filter.mp huP).2
      have h6 : t * δ u ≤ (c u / δ u) * δ u := mul_le_mul_of_nonneg_right (htle u huP)
        (le_of_lt h5)
      rw [div_mul_cancel₀ (c u) (ne_of_gt h5)] at h6
      linarith
    · have hδu : δ u ≤ 0 := by
        by_contra hcon
        exact huP (Finset.mem_filter.mpr ⟨hu, not_le.mp hcon⟩)
      nlinarith [hc u hu, ht_pos, hδu]
  · rw [hδsupp u hu, mul_zero, sub_zero]; exact hu
  · rw [← hu₁t, div_mul_cancel₀ (c u₁) (ne_of_gt hδ₁), sub_self]

/-- **Perturbation**: from nonneg `c` on `B` and `δ` supported on supp(c)
with some `δ u₀ ≠ 0`, there is `ε ≠ 0` with `c - ε•δ` still nonneg on `B`,
still vanishing where `c` vanishes, and with at least one more zero. -/
theorem exists_perturbation (B : Finset (Fin d → ℤ)) (c δ : (Fin d → ℤ) → ℝ)
    (hc : ∀ u ∈ B, 0 ≤ c u) (hcoff : ∀ u ∉ B, c u = 0)
    (hδsupp : ∀ u, c u = 0 → δ u = 0) (hδne : ∃ u, δ u ≠ 0) :
    ∃ ε : ℝ, ε ≠ 0 ∧ (∀ u ∈ B, 0 ≤ c u - ε * δ u) ∧
      (∀ u, c u = 0 → c u - ε * δ u = 0) ∧
      ∃ u₁, c u₁ ≠ 0 ∧ c u₁ - ε * δ u₁ = 0 := by
  classical
  by_cases hpos : ∃ u ∈ B, 0 < δ u
  · obtain ⟨t, ht, h1, h2, h3⟩ := exists_perturbation_pos B c δ hc hδsupp hpos
    obtain ⟨u₁, -, hc₁, hz⟩ := h3
    exact ⟨t, ne_of_gt ht, h1, h2, u₁, hc₁, hz⟩
  · -- all δ ≤ 0 on B
    push Not at hpos
    obtain ⟨u₀, hδ₀⟩ := hδne
    have hu₀B : u₀ ∈ B := by
      by_contra huB
      exact hδ₀ (hδsupp u₀ (hcoff u₀ huB))
    have hneg : δ u₀ < 0 := lt_of_le_of_ne (hpos u₀ hu₀B) hδ₀
    obtain ⟨t, ht, h1, h2, h3⟩ := exists_perturbation_pos B c (fun u => -δ u) hc
      (fun u hu => by simp only [neg_eq_zero]; exact hδsupp u hu)
      ⟨u₀, hu₀B, by show 0 < -δ u₀; exact neg_pos.mpr hneg⟩
    refine ⟨-t, neg_ne_zero.mpr (ne_of_gt ht), fun u hu => ?_, fun u hu => ?_, ?_⟩
    · have := h1 u hu
      show 0 ≤ c u - (-t) * δ u
      linarith
    · have := h2 u hu
      show c u - (-t) * δ u = 0
      linarith
    · obtain ⟨u₁, -, hc₁, hz⟩ := h3
      refine ⟨u₁, hc₁, ?_⟩
      show c u₁ - (-t) * δ u₁ = 0
      linarith

/-! ### Conic solutions and minimal support -/

/-- Conic solutions: nonneg coefficients on `B`, zero off `B`, correct value. -/
def ConicSol (B : Finset (Fin d → ℤ)) (b : Fin d → ℤ)
    (c : (Fin d → ℤ) → ℝ) : Prop :=
  (∀ u ∈ B, 0 ≤ c u) ∧ (∀ u ∉ B, c u = 0) ∧ ∑ u ∈ B, c u • toR u = toR b

/-- **Minimal-support solutions have independent supports** (the paper's
perturbation argument, main.tex l. 769–774). -/
theorem exists_independent_support (B : Finset (Fin d → ℤ)) (b : Fin d → ℤ)
    (h : ∃ c, ConicSol B b c) :
    ∃ c, ConicSol B b c ∧
      ∀ δ : (Fin d → ℤ) → ℝ, (∀ u, c u = 0 → δ u = 0) →
        ∑ u ∈ B, δ u • toR u = 0 → ∀ u, c u ≠ 0 → δ u = 0 := by
  classical
  have key : ∀ n : ℕ, ∀ c : (Fin d → ℤ) → ℝ, ConicSol B b c →
      (B.filter (fun u => c u ≠ 0)).card ≤ n →
      ∃ c', ConicSol B b c' ∧
        ∀ δ : (Fin d → ℤ) → ℝ, (∀ u, c' u = 0 → δ u = 0) →
          ∑ u ∈ B, δ u • toR u = 0 → ∀ u, c' u ≠ 0 → δ u = 0 := by
    intro n
    induction n with
    | zero =>
      intro c hc hcard
      have hfilter : B.filter (fun u => c u ≠ 0) = ∅ :=
        Finset.card_eq_zero.mp (le_antisymm (by simpa using hcard) (Nat.zero_le _))
      have hc0 : ∀ u, c u = 0 := by
        intro u
        by_cases huB : u ∈ B
        · by_contra hne
          have : u ∈ B.filter (fun u => c u ≠ 0) := Finset.mem_filter.mpr ⟨huB, hne⟩
          rw [hfilter] at this
          exact absurd this (by simp)
        · exact hc.2.1 u huB
      exact ⟨c, hc, fun δ _ _ u hcu => absurd (hc0 u) hcu⟩
    | succ n ih =>
      intro c hc hcard
      by_cases hex : ∃ δ : (Fin d → ℤ) → ℝ, (∀ u, c u = 0 → δ u = 0) ∧
          ∑ u ∈ B, δ u • toR u = 0 ∧ ∃ u, c u ≠ 0 ∧ δ u ≠ 0
      · obtain ⟨δ, hδsupp, hδsum, u₀, hc₀, hδ₀⟩ := hex
        obtain ⟨ε, hε, h1, h2, u₁, hc₁, hz⟩ := exists_perturbation B c δ
          hc.1 hc.2.1 hδsupp ⟨u₀, hδ₀⟩
        have hnew : ConicSol B b (fun u => c u - ε * δ u) := by
          refine ⟨h1, fun u hu => ?_, ?_⟩
          · have h3 : c u = 0 := hc.2.1 u hu
            have h4 : δ u = 0 := hδsupp u h3
            show c u - ε * δ u = 0
            rw [h3, h4, mul_zero, sub_zero]
          · calc ∑ u ∈ B, (c u - ε * δ u) • toR u
                = ∑ u ∈ B, (c u • toR u - (ε * δ u) • toR u) :=
                  Finset.sum_congr rfl fun u _ => sub_smul (c u) (ε * δ u) (toR u)
              _ = (∑ u ∈ B, c u • toR u) - ∑ u ∈ B, (ε * δ u) • toR u :=
                  Finset.sum_sub_distrib (f := fun u => c u • toR u)
                    (g := fun u => (ε * δ u) • toR u)
              _ = (∑ u ∈ B, c u • toR u) - ∑ u ∈ B, ε • (δ u • toR u) :=
                  congrArg (fun x => (∑ u ∈ B, c u • toR u) - x)
                    (Finset.sum_congr rfl fun u _ => mul_smul ε (δ u) (toR u))
              _ = (∑ u ∈ B, c u • toR u) - ε • (∑ u ∈ B, δ u • toR u) := by
                  rw [Finset.smul_sum]
              _ = toR b := by rw [hc.2.2, hδsum, smul_zero, sub_zero]
        have hsub : B.filter (fun u => c u - ε * δ u ≠ 0) ⊆ B.filter (fun u => c u ≠ 0) := by
          intro u hu
          refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1, ?_⟩
          by_contra hcc
          exact (Finset.mem_filter.mp hu).2 (h2 u hcc)
        have hmem : u₁ ∈ B.filter (fun u => c u ≠ 0) := by
          refine Finset.mem_filter.mpr ⟨?_, hc₁⟩
          by_contra huB
          exact hc₁ (hc.2.1 u₁ huB)
        have hnotmem : u₁ ∉ B.filter (fun u => c u - ε * δ u ≠ 0) :=
          fun hmem' => (Finset.mem_filter.mp hmem').2 hz
        have hcardlt : (B.filter (fun u => c u - ε * δ u ≠ 0)).card
            < (B.filter (fun u => c u ≠ 0)).card :=
          Finset.card_lt_card
            ((Finset.ssubset_iff_of_subset hsub).mpr ⟨u₁, hmem, hnotmem⟩)
        exact ih (fun u => c u - ε * δ u) hnew (by omega)
      · push Not at hex
        exact ⟨c, hc, fun δ hδ hsum u hcu => hex δ hδ hsum u hcu⟩
  obtain ⟨c, hc⟩ := h
  exact key ((B.filter (fun u => c u ≠ 0)).card) c hc le_rfl


/-! ### The matrix of a linear map acts by matrix-vector multiplication -/

/-- For `f : (ι → ℚ) →ₗ[ℚ] (κ → ℚ)`, the matrix of `f` (in the standard
bases) acts on vectors by `f` itself. -/
theorem toMatrix_mulVec_eq {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (f : (ι → ℚ) →ₗ[ℚ] (κ → ℚ)) (x : ι → ℚ) :
    Matrix.mulVec (LinearMap.toMatrix (Pi.basisFun ℚ ι) (Pi.basisFun ℚ κ) f) x = f x := by
  classical
  ext i
  rw [Matrix.mulVec_apply_eq_sum]
  have hcoord : ∀ u : ι,
      (LinearMap.toMatrix (Pi.basisFun ℚ ι) (Pi.basisFun ℚ κ) f) i u
        = f (Pi.single u 1) i := by
    intro u
    rw [LinearMap.toMatrix_apply]
    simp
  rw [Finset.sum_congr rfl (fun u _ => by rw [hcoord u])]
  have hx : x = ∑ u, x u • Pi.single u 1 := by
    rw [← Finset.univ_sum_single x]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    funext v
    simp [Pi.single_apply]
  conv_rhs => rw [hx, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [map_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- Casting a rational matrix-vector product to `ℝ`. -/
theorem map_mulVec_cast {m n : Type*} [Fintype n] (M : Matrix m n ℚ) (v : n → ℚ) :
    Matrix.mulVec (M.map (algebraMap ℚ ℝ)) (fun i => (v i : ℝ))
      = fun k => ((Matrix.mulVec M v) k : ℝ) := by
  classical
  ext k
  rw [Matrix.mulVec_apply_eq_sum, Matrix.mulVec_apply_eq_sum]
  have hcast : ∀ j : n, (M.map (algebraMap ℚ ℝ)) k j * (v j : ℝ) = ((M k j * v j : ℚ) : ℝ) := by
    intro j
    simp [Matrix.map_apply]
  rw [Finset.sum_congr rfl (fun j _ => hcast j)]
  exact_mod_cast rfl

/-- **Rational conic expression**: if `b` has a nonneg real conic expression
over the integer vectors of a finite set `B`, it has a nonneg rational one.

Proof: pass to a minimal-support solution (whose support is linearly
independent), take a rational left inverse of the resulting injective
coefficient matrix, and read off the rational solution. -/
theorem exists_rat_conic {B : Finset (Fin d → ℤ)} {b : Fin d → ℤ}
    (h : ∃ c, ConicSol B b c) :
    ∃ f : (Fin d → ℤ) → ℚ, (∀ u ∈ B, 0 ≤ f u) ∧ (∀ u ∉ B, f u = 0) ∧
      ∑ u ∈ B, ((f u : ℝ)) • toR u = toR b := by
  classical
  obtain ⟨c, hc, hind⟩ := exists_independent_support B b h
  set J : Finset (Fin d → ℤ) := B.filter (fun u => c u ≠ 0) with hJ
  have hJB : J ⊆ B := Finset.filter_subset _ _
  set M : Matrix (Fin d) ↥J ℚ := fun i u => (((u : ↥J) : Fin d → ℤ) i : ℚ) with hM
  set Mℝ : Matrix (Fin d) ↥J ℝ := fun i u => (((u : ↥J) : Fin d → ℤ) i : ℝ) with hMℝ
  have hMℝ_eq : Mℝ = M.map (algebraMap ℚ ℝ) := by
    ext i u
    rw [Matrix.map_apply, hM, hMℝ]
    push_cast
    rfl
  set T : (↥J → ℚ) →ₗ[ℚ] (Fin d → ℚ) := Matrix.mulVecLin M with hT
  have hT_apply : ∀ x : ↥J → ℚ, T x = Matrix.mulVec M x := fun x => Matrix.mulVecLin_apply M x
  -- injectivity of T
  have hker : T.ker = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker, hT_apply] at hx
    set δ : (Fin d → ℤ) → ℝ := fun u => if hu : u ∈ J then (x ⟨u, hu⟩ : ℝ) else 0 with hδ
    have hδsupp : ∀ u, c u = 0 → δ u = 0 := by
      intro u hu
      have huJ : u ∉ J := by
        rw [hJ]
        simp only [Finset.mem_filter, not_and]
        exact fun _ hne => hne hu
      simp [hδ, huJ]
    have hδsum : ∑ u ∈ B, δ u • toR u = 0 := by
      have h1 : ∑ u ∈ B, δ u • toR u = ∑ u : ↥J, (x u : ℝ) • toR ((u : ↥J) : Fin d → ℤ) := by
        rw [← Finset.sum_subset hJB (fun u _ huJ => by simp [hδ, huJ])]
        rw [Finset.sum_subtype J (fun u => Iff.rfl)
          (fun u => δ u • toR u)]
        refine Finset.sum_congr rfl (fun u _ => ?_)
        simp only [hδ]
        rw [dite_eq_left u.2]
      rw [h1]
      have h2 : (∑ u : ↥J, (x u : ℝ) • toR ((u : ↥J) : Fin d → ℤ))
          = Mℝ.mulVec (fun u : ↥J => (x u : ℝ)) := by
        funext i
        rw [Matrix.mulVec_apply_eq_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl (fun u _ => ?_)
        simp [hMℝ, toR, mul_comm]
      rw [h2, hMℝ_eq, map_mulVec_cast, hx]
      funext k
      simp
    have hzero := hind δ hδsupp hδsum
    funext u
    have : δ ((u : ↥J) : Fin d → ℤ) = 0 :=
      hzero _ (Finset.mem_filter.mp u.2).2
    simpa [hδ] using this
  -- rational left inverse
  obtain ⟨S, hS⟩ := LinearMap.exists_leftInverse_of_injective T hker
  set SM : Matrix ↥J (Fin d) ℚ :=
    LinearMap.toMatrix (Pi.basisFun ℚ (Fin d)) (Pi.basisFun ℚ ↥J) S with hSM
  have hSM_act : ∀ x : Fin d → ℚ, Matrix.mulVec SM x = S x := fun x => toMatrix_mulVec_eq S x
  have hSMT : SM * M = 1 := by
    ext k u
    have h1 : Matrix.mulVec (SM * M) (Pi.single u 1) = Pi.single u 1 := by
      rw [← Matrix.mulVec_mulVec, hSM_act, ← hT_apply, ← LinearMap.comp_apply, hS]
      rfl
    have h2 := congrFun h1 k
    rw [Matrix.mulVec_apply_eq_sum, Finset.sum_eq_single u] at h2
    · rw [Matrix.one_apply]
      simpa [Pi.single_apply] using h2
    · intro j _ hj
      simp [hj]
    · intro hu
      exact absurd (Finset.mem_univ u) hu
  -- the rational candidate
  set y : ↥J → ℚ := Matrix.mulVec SM (fun i => (b i : ℚ)) with hy
  -- the real solution restricted to the support
  have hz : (∑ u : ↥J, c ((u : ↥J) : Fin d → ℤ) • toR ((u : ↥J) : Fin d → ℤ)) = toR b := by
    have h3 : (∑ u : ↥J, c ((u : ↥J) : Fin d → ℤ) • toR ((u : ↥J) : Fin d → ℤ))
        = ∑ u ∈ B, c u • toR u := by
      rw [← Finset.sum_subtype J (fun u => Iff.rfl) (fun u => c u • toR u)]
      exact Finset.sum_subset hJB (fun u _ huJ => by
        show c u • toR u = 0
        rw [show c u = 0 from by
          by_contra hne
          exact huJ (by rw [hJ, Finset.mem_filter]; exact ⟨‹u ∈ B›, hne⟩), zero_smul])
    rw [h3, hc.2.2]
  have hxℝ : Mℝ.mulVec (fun u : ↥J => c ((u : ↥J) : Fin d → ℤ)) = toR b := by
    rw [← hz]
    funext i
    rw [Matrix.mulVec_apply_eq_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl (fun u _ => by simp [hMℝ, toR, mul_comm])
  -- xℝ is the cast of y
  have hxℝ_eq : (fun u : ↥J => c ((u : ↥J) : Fin d → ℤ)) = fun u => (y u : ℝ) := by
    have hcast : (SM.map (algebraMap ℚ ℝ)) * Mℝ = 1 := by
      rw [hMℝ_eq, ← Matrix.map_mul, hSMT]
      simp
    calc (fun u : ↥J => c ((u : ↥J) : Fin d → ℤ))
        = Matrix.mulVec 1 (fun u : ↥J => c ((u : ↥J) : Fin d → ℤ)) := by rw [Matrix.one_mulVec]
      _ = Matrix.mulVec ((SM.map (algebraMap ℚ ℝ)) * Mℝ)
            (fun u : ↥J => c ((u : ↥J) : Fin d → ℤ)) := by rw [hcast]
      _ = Matrix.mulVec (SM.map (algebraMap ℚ ℝ))
            (Matrix.mulVec Mℝ (fun u : ↥J => c ((u : ↥J) : Fin d → ℤ))) := by
            rw [← Matrix.mulVec_mulVec]
      _ = Matrix.mulVec (SM.map (algebraMap ℚ ℝ)) (toR b) := by rw [hxℝ]
      _ = fun u => (y u : ℝ) := by
            rw [hy]
            exact map_mulVec_cast SM (fun i => b i)
  -- assembly
  refine ⟨fun u => if hu : u ∈ J then y ⟨u, hu⟩ else 0, ?_, ?_, ?_⟩
  · intro u huB
    by_cases huJ : u ∈ J
    · dsimp only
      rw [dite_eq_left huJ]
      have hcast_nonneg : (0 : ℝ) ≤ (y ⟨u, huJ⟩ : ℝ) := by
        rw [← congrFun hxℝ_eq ⟨u, huJ⟩]
        exact hc.1 u huB
      exact_mod_cast hcast_nonneg
    · dsimp only
      rw [dite_eq_right huJ]
  · intro u huB
    exact dite_eq_right (fun huJ => huB (hJB huJ))
  · have h1 : ∑ u ∈ B, (((if hu : u ∈ J then y ⟨u, hu⟩ else 0 : ℚ) : ℝ)) • toR u
        = ∑ u : ↥J, (y u : ℝ) • toR ((u : ↥J) : Fin d → ℤ) := by
      rw [← Finset.sum_subset hJB (fun u _ huJ => by simp [dite_eq_right huJ])]
      rw [Finset.sum_subtype J (fun u => Iff.rfl)
        (fun u => (((if hu : u ∈ J then y ⟨u, hu⟩ else 0 : ℚ) : ℝ)) • toR u)]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [dite_eq_left u.2]
    rw [h1]
    have h2 : ∑ u : ↥J, (y u : ℝ) • toR ((u : ↥J) : Fin d → ℤ) = toR b := by
      rw [← hz]
      exact Finset.sum_congr rfl (fun u _ => by rw [← congrFun hxℝ_eq u])
    rw [h2]

/-! ### Finite generation of the cone and of the lattice

Paper Lemma 4.4 proof, main.tex l. 744–760: from conic generation of the whole
space by `A` and integral generation of the whole lattice by `A`, extract
finite subsets with the same properties. -/

/-- A conic solution is nonnegative everywhere. -/
theorem ConicSol.nonneg {B : Finset (Fin d → ℤ)} {b : Fin d → ℤ} {c : (Fin d → ℤ) → ℝ}
    (h : ConicSol B b c) (u : Fin d → ℤ) : 0 ≤ c u := by
  by_cases hu : u ∈ B
  · exact h.1 u hu
  · rw [h.2.1 u hu]

/-- **Finite conic generation** (main.tex l. 744–750): if every integral vector
is a nonnegative real combination of elements of `A`, then there is a finite
`B ⊆ A` such that every integral vector is a nonnegative real combination of
elements of `B`. -/
theorem exists_fin_cone_generators (A : Set (Fin d → ℤ))
    (h : ∀ v : Fin d → ℤ, ∃ (B : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℝ),
      (↑B : Set (Fin d → ℤ)) ⊆ A ∧ ConicSol B v c) :
    ∃ B : Finset (Fin d → ℤ), (↑B : Set (Fin d → ℤ)) ⊆ A ∧
      ∀ v : Fin d → ℤ, ∃ c : (Fin d → ℤ) → ℝ, ConicSol B v c := by
  classical
  choose BB c hB hc using h
  set B : Finset (Fin d → ℤ) :=
    Finset.univ.biUnion (fun i : Fin d => BB (Pi.single i 1) ∪ BB (-(Pi.single i 1)))
    with hBdef
  have hBA : (↑B : Set (Fin d → ℤ)) ⊆ A := by
    intro u hu
    rw [hBdef, Finset.mem_coe, Finset.mem_biUnion] at hu
    obtain ⟨i, -, hu⟩ := hu
    rcases Finset.mem_union.mp hu with hu | hu
    · exact hB _ hu
    · exact hB _ hu
  have hsub : ∀ i : Fin d, BB (Pi.single i 1) ⊆ B ∧ BB (-(Pi.single i 1)) ⊆ B := by
    intro i
    constructor <;> intro u hu
    · rw [hBdef]
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_union_left _ hu⟩
    · rw [hBdef]
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_union_right _ hu⟩
  refine ⟨B, hBA, fun v => ⟨fun u => ∑ i : Fin d,
    (if hi : 0 ≤ v i then (v i : ℝ) * c (Pi.single i 1) u
     else (-(v i) : ℝ) * c (-(Pi.single i 1)) u), ?_, ?_, ?_⟩⟩
  · intro u _
    refine Finset.sum_nonneg (fun i _ => ?_)
    by_cases hi : 0 ≤ v i
    · rw [dite_eq_left hi]
      exact mul_nonneg (by exact_mod_cast hi) (ConicSol.nonneg (hc _) u)
    · rw [dite_eq_right hi]
      exact mul_nonneg (by exact_mod_cast (neg_nonneg.mpr (le_of_lt (not_le.mp hi))))
        (ConicSol.nonneg (hc _) u)
  · intro u hu
    refine Finset.sum_eq_zero (fun i _ => ?_)
    by_cases hi : 0 ≤ v i
    · rw [dite_eq_left hi,
        (hc (Pi.single i 1)).2.1 u (fun hmem => hu ((hsub i).1 hmem)), mul_zero]
    · rw [dite_eq_right hi,
        (hc (-(Pi.single i 1))).2.1 u (fun hmem => hu ((hsub i).2 hmem)), mul_zero]
  · calc ∑ u ∈ B, (∑ i : Fin d,
          (if hi : 0 ≤ v i then (v i : ℝ) * c (Pi.single i 1) u
           else (-(v i) : ℝ) * c (-(Pi.single i 1)) u)) • toR u
        = ∑ u ∈ B, ∑ i : Fin d,
            (if hi : 0 ≤ v i then (v i : ℝ) * c (Pi.single i 1) u
             else (-(v i) : ℝ) * c (-(Pi.single i 1)) u) • toR u := by
          refine Finset.sum_congr rfl (fun u _ => ?_)
          rw [Finset.sum_smul]
      _ = ∑ i : Fin d, ∑ u ∈ B,
            (if hi : 0 ≤ v i then (v i : ℝ) * c (Pi.single i 1) u
             else (-(v i) : ℝ) * c (-(Pi.single i 1)) u) • toR u := Finset.sum_comm
      _ = ∑ i : Fin d, (v i : ℝ) • toR (Pi.single i 1) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          by_cases hi : 0 ≤ v i
          · have hiff : (∑ u ∈ B, (if hi : 0 ≤ v i then (v i : ℝ) * c (Pi.single i 1) u
                  else (-(v i) : ℝ) * c (-(Pi.single i 1)) u) • toR u)
                = ∑ u ∈ B, ((v i : ℝ) * c (Pi.single i 1) u) • toR u :=
                Finset.sum_congr rfl (fun u _ => by rw [dite_eq_left hi])
            rw [hiff]
            calc ∑ u ∈ B, ((v i : ℝ) * c (Pi.single i 1) u) • toR u
                = ∑ u ∈ BB (Pi.single i 1), ((v i : ℝ) * c (Pi.single i 1) u) • toR u := by
                  refine (Finset.sum_subset (hsub i).1 (fun u _ hu => ?_)).symm
                  rw [(hc (Pi.single i 1)).2.1 u hu, mul_zero, zero_smul]
              _ = ∑ u ∈ BB (Pi.single i 1), (v i : ℝ) • (c (Pi.single i 1) u • toR u) :=
                  Finset.sum_congr rfl (fun u _ => by rw [mul_smul])
              _ = (v i : ℝ) • ∑ u ∈ BB (Pi.single i 1), c (Pi.single i 1) u • toR u :=
                  (Finset.smul_sum).symm
              _ = (v i : ℝ) • toR (Pi.single i 1) := by rw [(hc (Pi.single i 1)).2.2]
          · have hiff : (∑ u ∈ B, (if hi : 0 ≤ v i then (v i : ℝ) * c (Pi.single i 1) u
                  else (-(v i) : ℝ) * c (-(Pi.single i 1)) u) • toR u)
                = ∑ u ∈ B, ((-(v i) : ℝ) * c (-(Pi.single i 1)) u) • toR u :=
                Finset.sum_congr rfl (fun u _ => by rw [dite_eq_right hi])
            rw [hiff]
            calc ∑ u ∈ B, ((-(v i) : ℝ) * c (-(Pi.single i 1)) u) • toR u
                = ∑ u ∈ BB (-(Pi.single i 1)),
                    ((-(v i) : ℝ) * c (-(Pi.single i 1)) u) • toR u := by
                  refine (Finset.sum_subset (hsub i).2 (fun u _ hu => ?_)).symm
                  rw [(hc (-(Pi.single i 1))).2.1 u hu, mul_zero, zero_smul]
              _ = ∑ u ∈ BB (-(Pi.single i 1)),
                    (-(v i) : ℝ) • (c (-(Pi.single i 1)) u • toR u) :=
                  Finset.sum_congr rfl (fun u _ => by rw [mul_smul])
              _ = (-(v i) : ℝ) • ∑ u ∈ BB (-(Pi.single i 1)),
                    c (-(Pi.single i 1)) u • toR u := (Finset.smul_sum).symm
              _ = (-(v i) : ℝ) • toR (-(Pi.single i 1)) := by rw [(hc (-(Pi.single i 1))).2.2]
              _ = (v i : ℝ) • toR (Pi.single i 1) := by
                  rw [show toR (-(Pi.single i 1)) = -(toR (Pi.single i 1)) from by
                    funext j
                    simp [toR]]
                  rw [neg_smul, smul_neg, neg_neg]
      _ = toR v := by
          have hsingle : ∀ i : Fin d, toR (Pi.single i 1) = Pi.single i (1 : ℝ) := by
            intro i
            funext j
            by_cases h : j = i <;> simp [toR, Pi.single_eq_same, Pi.single_eq_of_ne, h]
          simp only [hsingle]
          change ∑ i : Fin d, (v i : ℝ) • Pi.single i (1 : ℝ) = fun i : Fin d => (v i : ℝ)
          rw [← Finset.univ_sum_single (fun i : Fin d => (v i : ℝ))]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          funext j
          by_cases h : j = i
          · subst h
            simp
          · simp [Pi.single_eq_of_ne h]

/-- **Finite lattice generation** (main.tex l. 751–754): if every integral
vector is an integral combination of elements of `A`, then there is a finite
`B ⊆ A` such that every integral vector is an integral combination of elements
of `B`. -/
theorem exists_fin_lat_generators (A : Set (Fin d → ℤ))
    (h : ∀ v : Fin d → ℤ, ∃ (B : Finset (Fin d → ℤ)) (m : (Fin d → ℤ) → ℤ),
      (↑B : Set (Fin d → ℤ)) ⊆ A ∧ (∀ u ∉ B, m u = 0) ∧ ∑ u ∈ B, m u • u = v) :
    ∃ B : Finset (Fin d → ℤ), (↑B : Set (Fin d → ℤ)) ⊆ A ∧
      ∀ v : Fin d → ℤ, ∃ m : (Fin d → ℤ) → ℤ, (∀ u ∉ B, m u = 0) ∧ ∑ u ∈ B, m u • u = v := by
  classical
  choose BB m hB hm hsum using h
  set B : Finset (Fin d → ℤ) := Finset.univ.biUnion (fun i : Fin d => BB (Pi.single i 1))
    with hBdef
  have hBA : (↑B : Set (Fin d → ℤ)) ⊆ A := by
    intro u hu
    rw [hBdef, Finset.mem_coe, Finset.mem_biUnion] at hu
    obtain ⟨i, -, hu⟩ := hu
    exact hB _ hu
  have hsub : ∀ i : Fin d, BB (Pi.single i 1) ⊆ B := by
    intro i u hu
    rw [hBdef]
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hu⟩
  refine ⟨B, hBA, fun v => ⟨fun u => ∑ i : Fin d, v i * m (Pi.single i 1) u, ?_, ?_⟩⟩
  · intro u hu
    refine Finset.sum_eq_zero (fun i _ => ?_)
    rw [hm (Pi.single i 1) u (fun hmem => hu ((hsub i) hmem)), mul_zero]
  · calc ∑ u ∈ B, (∑ i : Fin d, v i * m (Pi.single i 1) u) • u
        = ∑ u ∈ B, ∑ i : Fin d, (v i * m (Pi.single i 1) u) • u := by
          refine Finset.sum_congr rfl (fun u _ => ?_)
          rw [Finset.sum_smul]
      _ = ∑ i : Fin d, ∑ u ∈ B, (v i * m (Pi.single i 1) u) • u := Finset.sum_comm
      _ = ∑ i : Fin d, v i • Pi.single i 1 := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          calc ∑ u ∈ B, (v i * m (Pi.single i 1) u) • u
              = ∑ u ∈ BB (Pi.single i 1), (v i * m (Pi.single i 1) u) • u := by
                refine (Finset.sum_subset (hsub i) (fun u _ hu => ?_)).symm
                rw [hm (Pi.single i 1) u hu, mul_zero, zero_smul]
            _ = ∑ u ∈ BB (Pi.single i 1), v i • (m (Pi.single i 1) u • u) :=
                Finset.sum_congr rfl (fun u _ => by rw [mul_smul])
            _ = v i • ∑ u ∈ BB (Pi.single i 1), m (Pi.single i 1) u • u :=
                (Finset.smul_sum).symm
            _ = v i • Pi.single i 1 := by rw [hsum (Pi.single i 1)]
      _ = v := by
          rw [← Finset.univ_sum_single v]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          funext j
          by_cases h : j = i
          · subst h
            simp
          · simp [Pi.single_eq_of_ne h]

/-! ### Clearing denominators and the strictly positive zero relation

Paper Lemma 4.4 proof, main.tex l. 762–797. -/

/-- A conic solution over `B` is a conic solution over any larger finite set. -/
theorem ConicSol.mono {B B' : Finset (Fin d → ℤ)} {b : Fin d → ℤ} {c : (Fin d → ℤ) → ℝ}
    (h : ConicSol B b c) (hsub : B ⊆ B') : ConicSol B' b c := by
  refine ⟨fun u hu => ?_, fun u hu => h.2.1 u (fun hmem => hu (hsub hmem)), ?_⟩
  · by_cases huB : u ∈ B
    · exact h.1 u huB
    · rw [h.2.1 u huB]
  · exact ((Finset.sum_subset hsub (fun u _ huB => by
      show c u • toR u = 0
      rw [h.2.1 u huB, zero_smul])).symm).trans h.2.2

/-- **Clearing denominators** (main.tex l. 779–786): a rational conic expression
of `-b` over `B` yields an integral relation `D • b + ∑ a_u u = 0` with `D > 0`
and all coefficients `a_u ≥ 0`. -/
theorem exists_int_relation (B : Finset (Fin d → ℤ)) (b : Fin d → ℤ) (f : (Fin d → ℤ) → ℚ)
    (hf : (∀ u ∈ B, 0 ≤ f u) ∧ (∀ u ∉ B, f u = 0) ∧
      ∑ u ∈ B, ((f u : ℝ)) • toR u = toR (-b)) :
    ∃ (D : ℕ) (a : (Fin d → ℤ) → ℤ), 0 < D ∧ (∀ u ∈ B, 0 ≤ a u) ∧ (∀ u ∉ B, a u = 0) ∧
      (D : ℤ) • b + ∑ u ∈ B, a u • u = 0 := by
  classical
  set D : ℕ := ∏ u ∈ B, (f u).den with hD
  have hDpos : 0 < D := by
    rw [hD]
    exact Finset.prod_pos (fun u _ => (f u).den_pos)
  have hdvd : ∀ u ∈ B, (f u).den ∣ D := by
    intro u hu
    rw [hD]
    exact Finset.dvd_prod_of_mem _ hu
  have hint : ∀ u ∈ B, ∃ m : ℤ, 0 ≤ m ∧ ((m : ℚ) = (D : ℚ) * f u) := by
    intro u hu
    obtain ⟨k, hk⟩ := hdvd u hu
    refine ⟨(k : ℤ) * (f u).num,
      mul_nonneg (Int.natCast_nonneg k) (Rat.num_nonneg.mpr (hf.1 u hu)), ?_⟩
    have hkey : ((k : ℤ) * (f u).num : ℚ) = (D : ℚ) * f u := by
      conv_rhs => rw [show f u = ((f u).num : ℚ) / (f u).den from (Rat.num_div_den (f u)).symm]
      rw [hk, Nat.cast_mul]
      field_simp [Rat.den_pos]
      push_cast
      ring
    push_cast at hkey ⊢
    exact hkey
  let a : (Fin d → ℤ) → ℤ := fun u => if hu : u ∈ B then (hint u hu).choose else 0
  have ha : ∀ u ∈ B, ((a u : ℤ) : ℚ) = (D : ℚ) * f u ∧ 0 ≤ a u := by
    intro u hu
    have h1 : a u = (hint u hu).choose := by
      dsimp only [a]
      rw [dite_eq_left hu]
    rw [h1]
    exact ⟨(hint u hu).choose_spec.2, (hint u hu).choose_spec.1⟩
  refine ⟨D, a, hDpos, fun u hu => (ha u hu).2, ?_, ?_⟩
  · intro u hu
    dsimp only [a]
    rw [dite_eq_right hu]
  · funext i
    simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    have hreal : ∑ u ∈ B, (f u : ℝ) * (u i : ℝ) = -((b i : ℤ) : ℝ) := by
      have h := congrFun hf.2.2 i
      simpa [Finset.sum_apply, toR, smul_eq_mul] using h
    have hkey : ((((D : ℤ) * b i + ∑ u ∈ B, a u * u i : ℤ)) : ℝ) = 0 := by
      push_cast
      have hmul : (D : ℝ) * (∑ u ∈ B, (f u : ℝ) * (u i : ℝ))
          = (D : ℝ) * (-((b i : ℤ) : ℝ)) := by
        rw [hreal]
      rw [Finset.mul_sum] at hmul
      have hterm : ∀ u ∈ B,
          (D : ℝ) * ((f u : ℝ) * (u i : ℝ)) = ((a u : ℤ) : ℝ) * (u i : ℝ) := by
        intro u hu
        have h2 : ((a u : ℤ) : ℝ) = (D : ℝ) * (f u : ℝ) := by
          exact_mod_cast (ha u hu).1
        rw [h2]
        ring
      rw [Finset.sum_congr rfl hterm] at hmul
      rw [hmul]
      ring
    exact_mod_cast hkey

/-- **Integral relations for the generators** (main.tex l. 762–786): if every
nonzero `b ∈ B` has a conic expression of `-b` over `B`, then every `b ∈ B`
satisfies an integral relation `D_b b + ∑ a_{b,u} u = 0` with `D_b > 0` and all
coefficients nonnegative.  For `b = 0` this is the formal relation `1 • 0 = 0`
(main.tex l. 787–788). -/
theorem exists_int_relations (B : Finset (Fin d → ℤ))
    (h : ∀ b ∈ B, b ≠ 0 → ∃ c : (Fin d → ℤ) → ℝ, ConicSol B (-b) c) :
    ∃ (D : (Fin d → ℤ) → ℕ) (a : (Fin d → ℤ) → (Fin d → ℤ) → ℤ),
      (∀ b ∈ B, 0 < D b) ∧ (∀ b ∈ B, ∀ u ∈ B, 0 ≤ a b u) ∧
      (∀ b ∈ B, ∀ u ∉ B, a b u = 0) ∧
      ∀ b ∈ B, (D b : ℤ) • b + ∑ u ∈ B, a b u • u = 0 := by
  classical
  have key : ∀ b : Fin d → ℤ, b ∈ B → ∃ (D : ℕ) (a : (Fin d → ℤ) → ℤ),
      0 < D ∧ (∀ u ∈ B, 0 ≤ a u) ∧ (∀ u ∉ B, a u = 0) ∧
        (D : ℤ) • b + ∑ u ∈ B, a u • u = 0 := by
    intro b hb
    by_cases hb0 : b = 0
    · subst hb0
      exact ⟨1, fun _ => 0, one_pos, fun _ _ => le_refl 0, fun _ _ => rfl, by simp⟩
    · obtain ⟨c, hc⟩ := h b hb hb0
      obtain ⟨f, hf⟩ := exists_rat_conic (b := -b) ⟨c, hc⟩
      exact exists_int_relation B b f hf
  choose D₀ a₀ hD₀ ha₀ haz₀ hrel₀ using fun (b : {x // x ∈ B}) => key b.1 b.2
  refine ⟨fun b => if hb : b ∈ B then D₀ ⟨b, hb⟩ else 1,
    fun b u => if hb : b ∈ B then a₀ ⟨b, hb⟩ u else 0, ?_, ?_, ?_, ?_⟩
  · intro b hb
    dsimp only
    rw [dite_eq_left hb]
    exact hD₀ ⟨b, hb⟩
  · intro b hb u hu
    dsimp only
    rw [dite_eq_left hb]
    exact ha₀ ⟨b, hb⟩ u hu
  · intro b hb u hu
    dsimp only
    rw [dite_eq_left hb]
    exact haz₀ ⟨b, hb⟩ u hu
  · intro b hb
    dsimp only
    rw [dite_eq_left hb,
      Finset.sum_congr rfl (fun u _ => (by
        show (if hb' : b ∈ B then a₀ ⟨b, hb'⟩ u else 0) • u = a₀ ⟨b, hb⟩ u • u
        rw [dite_eq_left hb]))]
    exact hrel₀ ⟨b, hb⟩

/-- **Strictly positive zero relation** (main.tex l. 790–797): summing the
relations of all generators produces coefficients `c_u > 0` with
`∑ c_u u = 0`. -/
theorem exists_pos_zero_relation (B : Finset (Fin d → ℤ))
    (D : (Fin d → ℤ) → ℕ) (a : (Fin d → ℤ) → (Fin d → ℤ) → ℤ)
    (hD : ∀ b ∈ B, 0 < D b)
    (ha : ∀ b ∈ B, ∀ u ∈ B, 0 ≤ a b u)
    (ha0 : ∀ b ∈ B, ∀ u ∉ B, a b u = 0)
    (hrel : ∀ b ∈ B, (D b : ℤ) • b + ∑ u ∈ B, a b u • u = 0) :
    ∃ c : (Fin d → ℤ) → ℤ, (∀ u ∈ B, 0 < c u) ∧ (∀ u ∉ B, c u = 0) ∧
      ∑ u ∈ B, c u • u = 0 := by
  classical
  let c : (Fin d → ℤ) → ℤ := fun u =>
    (∑ b ∈ B, a b u)
      + (if hu : u ∈ B then (if hu0 : u = 0 then 1 else (D u : ℤ)) else 0)
  have hcpos : ∀ u ∈ B, 0 < c u := by
    intro u hu
    have h2 : 1 ≤ (if hu' : u ∈ B then (if hu0 : u = 0 then 1 else (D u : ℤ)) else 0) := by
      rw [dite_eq_left hu]
      by_cases hu0 : u = 0
      · rw [dite_eq_left hu0]
      · rw [dite_eq_right hu0]
        exact_mod_cast hD u hu
    have h1 : 0 ≤ ∑ b ∈ B, a b u := Finset.sum_nonneg (fun b hb => ha b hb u hu)
    dsimp only [c]
    linarith
  have hcoff : ∀ u ∉ B, c u = 0 := by
    intro u hu
    have h1 : (∑ b ∈ B, a b u) = 0 := Finset.sum_eq_zero (fun b hb => ha0 b hb u hu)
    dsimp only [c]
    rw [h1, dite_eq_right hu, add_zero]
  refine ⟨c, hcpos, hcoff, ?_⟩
  have hA : ∑ u ∈ B, (∑ b ∈ B, a b u) • u = -(∑ b ∈ B, (D b : ℤ) • b) := by
    calc ∑ u ∈ B, (∑ b ∈ B, a b u) • u
        = ∑ u ∈ B, ∑ b ∈ B, a b u • u := Finset.sum_congr rfl (fun u _ => Finset.sum_smul)
      _ = ∑ b ∈ B, ∑ u ∈ B, a b u • u := Finset.sum_comm
      _ = ∑ b ∈ B, -((D b : ℤ) • b) :=
          Finset.sum_congr rfl (fun b hb => eq_neg_of_add_eq_zero_right (hrel b hb))
      _ = -(∑ b ∈ B, (D b : ℤ) • b) := Finset.sum_neg_distrib _
  have hB : ∑ u ∈ B, (if hu : u ∈ B then (if hu0 : u = 0 then 1 else (D u : ℤ)) else 0) • u
      = ∑ u ∈ B, (D u : ℤ) • u := by
    refine Finset.sum_congr rfl (fun u hu => ?_)
    rw [dite_eq_left hu]
    by_cases hu0 : u = 0
    · rw [dite_eq_left hu0, hu0]
      simp
    · rw [dite_eq_right hu0]
  have hsum : ∑ u ∈ B, c u • u
      = ∑ u ∈ B, (∑ b ∈ B, a b u) • u
        + ∑ u ∈ B, (if hu : u ∈ B then (if hu0 : u = 0 then 1 else (D u : ℤ)) else 0) • u := by
    dsimp only [c]
    rw [Finset.sum_congr rfl (fun u _ => add_smul _ _ _)]
    exact Finset.sum_add_distrib
  rw [hsum, hA, hB]
  exact neg_add_cancel _

/-! ### The main statement: finite exact monoid generation

Paper Lemma 4.4, main.tex l. 726–741. -/

/-- **Finite exact monoid generation** (paper Lemma 4.4): if the cone of `A`
is all of `W` and the lattice generated by `A` is all of `Q'`, then a finite
`S ⊆ A` already generates `Q'` as an additive monoid. -/
theorem exists_nat_monoid_span (A : Set (Fin d → ℤ))
    (hcone : ∀ v : Fin d → ℤ, ∃ (B : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℝ),
      (↑B : Set (Fin d → ℤ)) ⊆ A ∧ ConicSol B v c)
    (hlat : ∀ v : Fin d → ℤ, ∃ (B : Finset (Fin d → ℤ)) (m : (Fin d → ℤ) → ℤ),
      (↑B : Set (Fin d → ℤ)) ⊆ A ∧ (∀ u ∉ B, m u = 0) ∧ ∑ u ∈ B, m u • u = v) :
    ∃ S : Finset (Fin d → ℤ), (↑S : Set (Fin d → ℤ)) ⊆ A ∧
      ∀ q : Fin d → ℤ, ∃ m : (Fin d → ℤ) → ℕ, (∀ u, m u ≠ 0 → u ∈ S) ∧
        ∑ u ∈ S, m u • u = q := by
  classical
  obtain ⟨Bc, hBcA, hBc⟩ := exists_fin_cone_generators A hcone
  obtain ⟨Bl, hBlA, hBl⟩ := exists_fin_lat_generators A hlat
  have hBcS : Bc ⊆ Bc ∪ Bl := Finset.subset_union_left
  have hBlS : Bl ⊆ Bc ∪ Bl := Finset.subset_union_right
  have hconeS : ∀ b ∈ Bc ∪ Bl, b ≠ 0 → ∃ c : (Fin d → ℤ) → ℝ,
      ConicSol (Bc ∪ Bl) (-b) c := by
    intro b _ _
    obtain ⟨c, hc⟩ := hBc (-b)
    exact ⟨c, hc.mono hBcS⟩
  obtain ⟨D, a, hD, hanonneg, hazero, hrel⟩ := exists_int_relations (Bc ∪ Bl) hconeS
  obtain ⟨c, hcpos, hcoff, hcsum⟩ :=
    exists_pos_zero_relation (Bc ∪ Bl) D a hD hanonneg hazero hrel
  refine ⟨Bc ∪ Bl, ?_, fun q => ?_⟩
  · intro u hu
    rw [Finset.mem_coe, Finset.mem_union] at hu
    rcases hu with hu | hu
    · exact hBcA hu
    · exact hBlA hu
  · obtain ⟨m, hmzero, hmsum⟩ := hBl q
    set M : ℕ := ∑ u ∈ Bc ∪ Bl, (-(m u)).toNat with hM
    have hMbound : ∀ u ∈ Bc ∪ Bl, -(m u) ≤ (M : ℤ) := by
      intro u hu
      calc -(m u) ≤ ((-(m u)).toNat : ℤ) := Int.self_le_toNat _
        _ ≤ (M : ℤ) := by
              rw [hM]
              push_cast
              exact Finset.single_le_sum (f := fun x => (((-m x).toNat : ℕ) : ℤ))
                (fun b _ => Int.natCast_nonneg _) hu
    have hnonneg : ∀ u ∈ Bc ∪ Bl, 0 ≤ m u + (M : ℤ) * c u := by
      intro u hu
      have hlt : (0:ℤ) < c u := hcpos u hu
      have hcu : (1:ℤ) ≤ c u := by omega
      have hMnn : (0:ℤ) ≤ (M : ℤ) := Int.natCast_nonneg M
      nlinarith [hMbound u hu, hcu, hMnn, mul_le_mul_of_nonneg_left hcu hMnn]
    have hsupp : ∀ u ∉ Bc ∪ Bl, (m u + (M : ℤ) * c u).toNat = 0 := by
      intro u huS
      have hm0 : m u = 0 := hmzero u (fun hmem => huS (hBlS hmem))
      have hc0 : c u = 0 := hcoff u huS
      rw [hm0, hc0, mul_zero, add_zero]
      simp
    refine ⟨fun u => (m u + (M : ℤ) * c u).toNat, ?_, ?_⟩
    · intro u hu0
      by_contra huS
      exact absurd (hsupp u huS) hu0
    · have hcoef : ∀ u ∈ Bc ∪ Bl,
          (((m u + (M : ℤ) * c u).toNat : ℕ) : ℤ) = m u + (M : ℤ) * c u :=
        fun u hu => Int.toNat_of_nonneg (hnonneg u hu)
      calc ∑ u ∈ Bc ∪ Bl, (m u + (M : ℤ) * c u).toNat • u
          = ∑ u ∈ Bc ∪ Bl, (((m u + (M : ℤ) * c u).toNat : ℕ) : ℤ) • u := by
              refine Finset.sum_congr rfl (fun u _ => ?_)
              exact (Nat.cast_smul_eq_nsmul ℤ _ _).symm
        _ = ∑ u ∈ Bc ∪ Bl, (m u + (M : ℤ) * c u) • u := by
              refine Finset.sum_congr rfl (fun u hu => ?_)
              rw [hcoef u hu]
        _ = ∑ u ∈ Bc ∪ Bl, m u • u
              + (M : ℤ) • ∑ u ∈ Bc ∪ Bl, c u • u := by
              simp only [add_smul, Finset.sum_add_distrib, Finset.smul_sum, mul_smul]
        _ = ∑ u ∈ Bc ∪ Bl, m u • u := by rw [hcsum, smul_zero, add_zero]
        _ = ∑ u ∈ Bl, m u • u := by
              refine (Finset.sum_subset hBlS (fun u _ hu => ?_)).symm
              show m u • u = 0
              rw [hmzero u hu, zero_smul]
        _ = q := hmsum

end FiniteMonoid

end AffDich
