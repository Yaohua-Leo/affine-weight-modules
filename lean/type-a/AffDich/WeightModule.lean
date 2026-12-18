import AffDich.GhatSubalgebra

/-!
# Weight modules and the single-coset lemma (paper §2, Lemma 2.1)

Paper Lemma 2.1 (`lem:single-root-lattice-coset`, main.tex l. 328–346): a
nonzero simple weight `ĝ`-module `V` has a support weight `λ₀ ∈ Supp V` with
`Supp V ⊆ λ₀ + Q`.

This module delivers two layers:

1. **Abstract layer**: the `WeightDecomposition` interface (the paper's
   `V = ⊕_μ V_μ` of l. 303–315, expressed as a family of weight spaces that
   covers and is pairwise separated) and the abstract single-coset principle
   `single_coset`: under a weight-shifting action and simplicity, every
   nonzero weight is a lattice translate of any fixed support weight.  This is
   the mathematical core of Lemma 2.1's proof (l. 338–345).

2. **Concrete layer**: the Cartan subalgebra `cartan = ĥ = h₀ ⊕ ℂc ⊕ ℂd`
   of the ambient model (spanned by the traceless diagonal loop elements
   `hEl i j = E_ii - E_jj` at degree zero together with `cEl` and `dEl`), the
   characteristic shift relations of the root vectors
   `[hEl i j, E_ab t^m] = (δ_ai - δ_aj - δ_bi + δ_bj) • E_ab t^m`
   (from the master computation AD-M3-016, i.e. `eq:matrix-unit-bracket`),
   and the Cartan subalgebra structure.

**Honest boundary**: the full `ĥ`-semisimplicity theory of §2 (the universal
enveloping algebra and its `Q`-grading) is not formalized; Lemma 2.1's proof
is captured abstractly by `single_coset` with the weight decomposition and the
shift property as explicit hypotheses, which is exactly how the paper uses it
(Theorem 4.5 l. 891–908 only needs nonzero weights inside `λ₀ + Q`).
-/

namespace AffDich

section Abstract

variable {L W Μ Q : Type*} [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup W] [Module ℂ W] [LieRingModule L W] [LieModule ℂ L W]
  [AddCommGroup Μ] [AddCommGroup Q]

/-- **Weight decomposition** (paper §2 l. 303–315): a family of weight spaces
`V_μ` that covers `V` and is separated (each weight space is disjoint from
the sum of the others — the direct-sum character of the semisimple
decomposition). -/
structure WeightDecomposition (W Μ : Type*) [AddCommGroup W] [Module ℂ W]
    [AddCommGroup Μ] where
  weights : Μ → Submodule ℂ W
  cover : ⨆ μ, weights μ = ⊤
  disj : ∀ μ, Disjoint (weights μ) (⨆ (ν : {ν : Μ // ν ≠ μ}), weights ν)

/-- **Simplicity** (paper: nonzero simple module; every Lie submodule is
trivial). -/
def IsSimpleLieModule (L W : Type*) [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup W] [Module ℂ W] [LieRingModule L W] [LieModule ℂ L W] :
    Prop :=
  ∀ p : LieSubmodule ℂ L W, (p : Submodule ℂ W) = ⊥ ∨ (p : Submodule ℂ W) = ⊤

/-- **Single-coset principle** (Lemma 2.1, `lem:single-root-lattice-coset`,
abstract core): if the weights cover `W` with separation, every acting element
shifts weight spaces by a fixed lattice element (its degree), and the module
is simple, then every nonzero weight is a lattice translate of any fixed
support weight `μ₀` — i.e. `Supp V ⊆ λ₀ + Q`. -/
theorem single_coset
    (wd : WeightDecomposition W Μ) (shift : Q →+ Μ)
    (hshift : ∀ x : L, ∃ q : Q, ∀ μ : Μ,
      Submodule.map (LieModule.toEnd ℂ L W x) (wd.weights μ)
        ≤ wd.weights (shift q + μ))
    (hsimple : IsSimpleLieModule L W)
    (μ₀ : Μ) (hne : wd.weights μ₀ ≠ ⊥)
    (μ : Μ) (hμne : wd.weights μ ≠ ⊥) :
    ∃ q : Q, μ = shift q + μ₀ := by
  classical
  -- the sum of the weight spaces in the λ₀-coset
  set S : Q → Submodule ℂ W := fun q => wd.weights (shift q + μ₀) with hS
  -- it is stable under the action of every element of L
  have hstab : ∀ x : L, Submodule.map (LieModule.toEnd ℂ L W x)
      (⨆ q : Q, S q) ≤ ⨆ q : Q, S q := by
    intro x
    obtain ⟨q₀, hq₀⟩ := hshift x
    rw [Submodule.map_iSup]
    refine iSup_le fun q => le_trans (hq₀ (shift q + μ₀)) ?_
    rw [← add_assoc, ← map_add]
    exact le_iSup (f := S) (q₀ + q)
  -- assembled into a Lie submodule
  have hstabmem : ∀ (x : L) (y : W), y ∈ (⨆ q : Q, S q) →
      ⁅x, y⁆ ∈ (⨆ q : Q, S q) := by
    intro x y hy
    have h1 : LieModule.toEnd ℂ L W x y
        ∈ Submodule.map (LieModule.toEnd ℂ L W x) (⨆ q : Q, S q) :=
      Submodule.mem_map_of_mem hy
    have h2 := hstab x h1
    rwa [LieModule.toEnd_apply_apply] at h2
  have hW₀ : ∃ p : LieSubmodule ℂ L W, (p : Submodule ℂ W) = ⨆ q : Q, S q :=
    ⟨{ toSubmodule := ⨆ q : Q, S q
       lie_mem := fun {x y} hy => hstabmem x y hy }, rfl⟩
  obtain ⟨W₀, hW₀eq⟩ := hW₀
  -- nonzero, because it contains the weight space of μ₀
  have hne0 : (W₀ : Submodule ℂ W) ≠ ⊥ := by
    intro hbot
    apply hne
    refine (Submodule.eq_bot_iff (wd.weights μ₀)).mpr fun x hx => ?_
    have h0 : shift 0 + μ₀ = μ₀ := by rw [map_zero, zero_add]
    have hxW : x ∈ (W₀ : Submodule ℂ W) := by
      have hx0 : x ∈ wd.weights (shift 0 + μ₀) := by rw [h0]; exact hx
      rw [hW₀eq]
      exact le_iSup (f := S) 0 hx0
    rw [hbot] at hxW
    exact hxW
  -- simplicity forces it to be everything
  have htop : (W₀ : Submodule ℂ W) = ⊤ :=
    (hsimple W₀).resolve_left hne0
  -- now take a nonzero vector of any nonzero weight space and derive
  -- that its weight lies in the coset
  obtain ⟨v, hvμ, hv0⟩ : ∃ v ∈ wd.weights μ, v ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hμne ((Submodule.eq_bot_iff (wd.weights μ)).mpr fun x hx => hc x hx)
  by_contra hcon
  push Not at hcon
  have hdisj' : Disjoint (wd.weights μ) (⨆ q : Q, S q) := by
    refine (wd.disj μ).mono_right ?_
    exact iSup_le fun q => le_iSup_of_le (⟨shift q + μ₀, (hcon q).symm⟩) le_rfl
  have hvin : v ∈ (W₀ : Submodule ℂ W) := by
    rw [htop]
    exact Submodule.mem_top
  have hmem : v ∈ ((wd.weights μ) ⊓ (W₀ : Submodule ℂ W) : Submodule ℂ W) :=
    Submodule.mem_inf.mpr ⟨hvμ, hvin⟩
  rw [hW₀eq, hdisj'.eq_bot] at hmem
  exact hv0 ((Submodule.mem_bot ℂ).mp hmem)

end Abstract

namespace LoopEl

variable {N : ℕ}

/-! ### The Cartan subalgebra `ĥ = h₀ ⊕ ℂc ⊕ ℂd` (paper §2, l. 217–222) -/

/-- A traceless diagonal generator `E_ii - E_jj` at degree zero.  The Cartan
subalgebra `ĥ` is spanned by these together with `cEl` and `dEl`. -/
noncomputable def hEl (i j : Fin N) : LoopEl N where
  mat := Finsupp.single 0 (eMat i i - eMat j j)
  cval := 0
  dval := 0

/-- `hEl i j` is the difference of two degree-zero matrix-unit loop elements. -/
theorem hEl_eq_el_sub (i j : Fin N) : hEl i j = el i i 0 - el j j 0 := by
  refine LoopEl.ext ?_ ?_ ?_
  · show Finsupp.single 0 (eMat i i - eMat j j)
        = Finsupp.single 0 (eMat i i) - Finsupp.single 0 (eMat j j)
    simp
  · rw [sub_cval]
    simp [hEl]
  · rw [sub_dval]
    simp [hEl]

/-- Bracket is additive in the left slot with subtraction. -/
theorem brk_sub_left (x y z : LoopEl N) : brk (x - y) z = brk x z - brk y z := by
  have h : x - y = x + (-1 : ℂ) • y := by rw [neg_one_smul]; abel
  rw [h, brk_add_left, brk_smul_left, neg_one_smul]
  abel

/-- Bracket is additive in the right slot with subtraction. -/
theorem brk_sub_right (x y z : LoopEl N) : brk z (x - y) = brk z x - brk z y := by
  have h : x - y = x + (-1 : ℂ) • y := by rw [neg_one_smul]; abel
  rw [h, brk_add_right, brk_smul_right, neg_one_smul]
  abel

/-- A diagonal generator acts trivially on another diagonal generator:
`[E_ii t⁰, E_kk t⁰] = 0` (consequence of `brkEl`). -/
theorem brk_el_diag_zero (s t : Fin N) : brk (el s s 0) (el t t 0) = 0 := by
  rw [brkEl s s t t 0 0]
  refine LoopEl.ext ?_ ?_ ?_
  · show Finsupp.single 0 ((if s = t then eMat s t else 0) - (if t = s then eMat t s else 0))
        = (0 : LoopEl N).mat
    by_cases h : s = t
    · subst h
      simp
    · rw [ite_eq_right h, ite_eq_right (fun hh => h hh.symm), sub_zero,
        Finsupp.single_zero]
      rfl
  · simp
  · rfl

/-- The Cartan generators commute: `[hEl i j, hEl k l] = 0` (`ĥ` is abelian). -/
theorem brk_hEl_hEl (i j k l : Fin N) : brk (hEl i j) (hEl k l) = 0 := by
  rw [hEl_eq_el_sub, hEl_eq_el_sub, brk_sub_left, brk_sub_right, brk_sub_right]
  rw [brk_el_diag_zero i k, brk_el_diag_zero i l, brk_el_diag_zero j k,
    brk_el_diag_zero j l]
  simp

/-- `c` killed from the left by a Cartan generator. -/
theorem brk_hEl_cEl (i j : Fin N) : brk (hEl i j) cEl = 0 := by
  rw [hEl_eq_el_sub, brk_sub_left, brk_el_cEl, brk_el_cEl]
  simp

/-- `d` is killed from the left by a Cartan generator (degree zero). -/
theorem brk_hEl_dEl (i j : Fin N) : brk (hEl i j) dEl = 0 := by
  rw [hEl_eq_el_sub, brk_sub_left]
  have h : ∀ s : Fin N, brk (el s s 0) dEl = 0 := by
    intro s
    refine LoopEl.ext ?_ ?_ ?_
    · show brkMat (el s s 0) dEl = (0 : LoopEl N).mat
      simp [brkMat]
    · show brkC (el s s 0) dEl = (0 : LoopEl N).cval
      simp [brkC]
    · rfl
  rw [h i, h j]
  simp

/-- **Characteristic shift relation** of the basis root vectors under the
Cartan generators: `[hEl i j, E_ab t^m]
= (δ_ai - δ_aj - δ_bi + δ_bj) • E_ab t^m` (from the master computation
`brkEl`, i.e. `eq:matrix-unit-bracket`).  This is the affine form of the
root-space character property `[h, x_γ] = γ(h) x_γ`. -/
theorem brk_hEl_el (i j a b : Fin N) (m : ℤ) :
    brk (hEl i j) (el a b m)
      = (((if a = i then (1:ℂ) else 0) - (if a = j then (1:ℂ) else 0))
          - ((if b = i then (1:ℂ) else 0) - (if b = j then (1:ℂ) else 0))) • el a b m := by
  have hterm : ∀ k : Fin N, brk (el k k 0) (el a b m)
      = (((if a = k then (1:ℂ) else 0) - (if b = k then (1:ℂ) else 0)) • el a b m) := by
    intro k
    rw [brkEl k k a b 0 m]
    have he1 : (if k = a then eMat k b else 0)
        = ((if a = k then (1:ℂ) else 0)) • eMat a b := by
      by_cases h : k = a
      · subst h
        simp
      · rw [ite_eq_right h, ite_eq_right (fun hh => h hh.symm), zero_smul]
    have he2 : (if b = k then eMat a k else 0)
        = ((if b = k then (1:ℂ) else 0)) • eMat a b := by
      by_cases h : b = k
      · subst h
        simp
      · rw [ite_eq_right h, ite_eq_right h, zero_smul]
    rw [he1, he2, ← sub_smul]
    set c : ℂ := ((if a = k then (1:ℂ) else 0) - (if b = k then (1:ℂ) else 0)) with hc
    refine LoopEl.ext ?_ ?_ ?_
    · show Finsupp.single (0 + m) (c • eMat a b) = c • Finsupp.single m (eMat a b)
      rw [zero_add, Finsupp.smul_single]
    · show (if 0 + m = 0 ∧ k = a ∧ k = b then ((0:ℤ):ℂ) else (0:ℂ)) = c * (el a b m).cval
      rw [zero_add]
      split_ifs
      · exact (Int.cast_zero.trans (mul_zero c).symm)
      · exact (mul_zero c).symm
    · show (0:ℂ) = c * (el a b m).dval
      exact (mul_zero c).symm
  rw [hEl_eq_el_sub, brk_sub_left, hterm i, hterm j, ← sub_smul]
  exact congrArg (fun c : ℂ => c • el a b m) (by
    show ((if a = i then (1:ℂ) else 0) - (if b = i then (1:ℂ) else 0))
        - ((if a = j then (1:ℂ) else 0) - (if b = j then (1:ℂ) else 0))
      = ((if a = i then (1:ℂ) else 0) - (if a = j then (1:ℂ) else 0))
          - ((if b = i then (1:ℂ) else 0) - (if b = j then (1:ℂ) else 0))
    ring)

/-! ### The Cartan subalgebra structure -/

/-- The Cartan subalgebra `ĥ = h₀ ⊕ ℂc ⊕ ℂd` (paper §2): the span of the
traceless diagonal degree-zero elements `hEl i j` together with `cEl` and
`dEl`. -/
noncomputable def cartan (N : ℕ) : Submodule ℂ (LoopEl N) :=
  Submodule.span ℂ (Set.range (fun p : Fin N × Fin N => hEl p.1 p.2) ∪ {cEl, dEl})

theorem hEl_mem_cartan (i j : Fin N) : hEl i j ∈ cartan N :=
  Submodule.subset_span (Or.inl ⟨(i, j), rfl⟩)

theorem cEl_mem_cartan : cEl ∈ cartan N :=
  Submodule.subset_span (Or.inr (Or.inl rfl))

theorem dEl_mem_cartan : dEl ∈ cartan N :=
  Submodule.subset_span (Or.inr (Or.inr rfl))

/-- `c` in the left slot kills everything (`cEl` is central). -/
theorem brk_cEl_left (x : LoopEl N) : brk cEl x = 0 := brk_cpart_left 1 x

/-- `c` in the right slot is killed (`cEl` is central). -/
theorem brk_cEl_right (x : LoopEl N) : brk x cEl = 0 := by
  rw [brk_eq_neg_brk_swap x cEl]
  rw [show brk cEl x = 0 from brk_cEl_left x]
  simp

theorem brk_dEl_dEl (N : ℕ) : brk (N := N) dEl dEl = 0 := by
  refine LoopEl.ext ?_ ?_ ?_
  · show brkMat dEl dEl = (0 : LoopEl N).mat
    simp [brkMat]
  · simp [brkC]
  · rfl

theorem brk_cEl_hEl (i j : Fin N) : brk cEl (hEl i j) = 0 := brk_cEl_left _

theorem brk_dEl_hEl (i j : Fin N) : brk dEl (hEl i j) = 0 := by
  rw [brk_eq_neg_brk_swap, brk_hEl_dEl]
  simp

/-- The zero element is killed from the right slot. -/
theorem brk_zero_right (x : LoopEl N) : brk x 0 = 0 := by
  rw [brk_eq_neg_brk_swap x 0, brk_zero_left]
  simp

theorem brk_cEl_dEl (N : ℕ) : brk (N := N) cEl dEl = 0 := brk_cEl_left dEl

theorem brk_dEl_cEl (N : ℕ) : brk (N := N) dEl cEl = 0 := by
  rw [brk_eq_neg_brk_swap dEl cEl, brk_cEl_left]
  simp

/-- If the bracket with a fixed element vanishes on every Cartan generator,
it vanishes on all of `ĥ` (linearity of the bracket in the left slot). -/
theorem brk_zero_of_gen_zero {g : LoopEl N}
    (hhEl : ∀ i j : Fin N, brk (hEl i j) g = 0)
    (hc : brk cEl g = 0) (hd : brk dEl g = 0)
    {x : LoopEl N} (hx : x ∈ cartan N) : brk x g = 0 := by
  have h' : ∀ y ∈ cartan N, brk y g = 0 := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem u hu =>
      rcases hu with ⟨p, rfl⟩ | rfl | rfl
      · exact hhEl p.1 p.2
      · exact hc
      · exact hd
    | zero => exact brk_zero_left g
    | add y₁ y₂ _ _ h1 h2 => rw [brk_add_left, h1, h2]; simp
    | smul a y _ h1 => rw [brk_smul_left, h1]; simp
  exact h' x hx

theorem brk_x_hEl {x : LoopEl N} (hx : x ∈ cartan N) (i j : Fin N) :
    brk x (hEl i j) = 0 :=
  brk_zero_of_gen_zero (fun i' j' => brk_hEl_hEl i' j' i j) (brk_cEl_hEl i j)
    (brk_dEl_hEl i j) hx

theorem brk_x_cEl {x : LoopEl N} (hx : x ∈ cartan N) : brk x cEl = 0 :=
  brk_zero_of_gen_zero brk_hEl_cEl (brk_cEl_left cEl) (brk_dEl_cEl N) hx

theorem brk_x_dEl {x : LoopEl N} (hx : x ∈ cartan N) : brk x dEl = 0 :=
  brk_zero_of_gen_zero brk_hEl_dEl (brk_cEl_dEl N) (brk_dEl_dEl N) hx

/-- `ĥ` is closed under the bracket (it is abelian). -/
theorem brk_mem_cartan {x y : LoopEl N} (hx : x ∈ cartan N) (hy : y ∈ cartan N) :
    brk x y ∈ cartan N := by
  induction hy using Submodule.span_induction with
  | mem g hg =>
    rcases hg with ⟨p, rfl⟩ | rfl | rfl
    · rw [brk_x_hEl hx]
      exact Submodule.zero_mem _
    · rw [brk_x_cEl hx]
      exact Submodule.zero_mem _
    · rw [brk_x_dEl hx]
      exact Submodule.zero_mem _
  | zero =>
    rw [brk_zero_right x]
    exact Submodule.zero_mem _
  | add g₁ g₂ _ _ h1 h2 =>
    rw [brk_add_right]
    exact (cartan N).add_mem h1 h2
  | smul a g _ h1 =>
    rw [brk_smul_right]
    exact (cartan N).smul_mem a h1

/-- **The Cartan subalgebra `ĥ`** as a Lie subalgebra of the ambient model
(paper §2: `ĥ = h₀ ⊕ ℂc ⊕ ℂd`, abelian). -/
noncomputable def cartanLieSubalgebra (N : ℕ) : LieSubalgebra ℂ (LoopEl N) where
  carrier := cartan N
  add_mem' := fun ha hb => (cartan N).add_mem ha hb
  zero_mem' := (cartan N).zero_mem
  smul_mem' := fun c _ ha => (cartan N).smul_mem c ha
  lie_mem' := fun hx hy => brk_mem_cartan hx hy

/-- Membership in `cartanLieSubalgebra` is membership in `cartan`. -/
@[simp] theorem mem_cartanLieSubalgebra {x : LoopEl N} :
    x ∈ cartanLieSubalgebra (N := N) ↔ x ∈ cartan N := Iff.rfl

end LoopEl

end AffDich
