import AffDich.Loop

/-!
# Linear structure on the ambient loop model (paper §2–§3)

`AffDich/Loop.lean` defines the ambient loop model
`LoopEl N = gl_N ⊗ ℂ[t,t⁻¹] ⊕ ℂc ⊕ ℂd` and the bracket `brk` of
`eq:loop-bracket`, but only as a bare structure: no addition, no scalar
multiplication and no bracket linearity are available there, so none of the
Lie-theoretic constructions of the paper can be stated yet.

This module adds the missing infrastructure, all of it transferred
componentwise along the injective projection
`x ↦ (x.mat, x.cval, x.dval)` into the product model
`(ℤ →₀ Matrix (Fin N) (Fin N) ℂ) × ℂ × ℂ`:

* `Add`, `SMul ℂ`, `AddCommMonoid` and `Module ℂ` instances on `LoopEl N`,
  together with the component lemmas `add_mat`, `smul_mat`, … ;
* `eMat_ne_zero` and `el_ne_zero`: the basis real-root vectors `x_ij(r)` are
  nonzero.  (The paper's stronger statement that the real root space of
  `ρ_ij(r)` is one-dimensional and *spanned* by `E_ij t^r` is not proved here:
  no root-space decomposition of the ambient model is formalized at all.)

None of this changes any statement of `AffDich/Loop.lean`; it only makes the
model usable.  Bilinearity of `brk`, its antisymmetry, the `LieAlgebra`
instance (Jacobi), the traceless `sl_N` subalgebra and paper Lemma 3.1
(`(ad x_γ)³ = 0`) are later milestones and are *not* proved here.
-/

namespace AffDich

namespace LoopEl

variable {N : ℕ}

/-! ### Componentwise additive and linear structure -/

/-- Componentwise addition of loop elements. -/
noncomputable instance : Add (LoopEl N) :=
  ⟨fun x y => ⟨x.mat + y.mat, x.cval + y.cval, x.dval + y.dval⟩⟩

/-- Componentwise `ℂ`-scalar multiplication of loop elements. -/
noncomputable instance : SMul ℂ (LoopEl N) :=
  ⟨fun c x => ⟨c • x.mat, c * x.cval, c * x.dval⟩⟩

/-- Componentwise natural-number scalar multiplication of loop elements. -/
noncomputable instance : SMul ℕ (LoopEl N) :=
  ⟨fun n x => ⟨n • x.mat, n • x.cval, n • x.dval⟩⟩

@[simp] theorem add_mat (x y : LoopEl N) : (x + y).mat = x.mat + y.mat := rfl
@[simp] theorem add_cval (x y : LoopEl N) : (x + y).cval = x.cval + y.cval := rfl
@[simp] theorem add_dval (x y : LoopEl N) : (x + y).dval = x.dval + y.dval := rfl
@[simp] theorem smul_mat (c : ℂ) (x : LoopEl N) : (c • x).mat = c • x.mat := rfl
@[simp] theorem smul_cval (c : ℂ) (x : LoopEl N) : (c • x).cval = c * x.cval := rfl
@[simp] theorem smul_dval (c : ℂ) (x : LoopEl N) : (c • x).dval = c * x.dval := rfl

/-- The projection of a loop element onto its three components.  All the
algebraic structure below is pulled back along this map. -/
def toProd (N : ℕ) (x : LoopEl N) : (ℤ →₀ Matrix (Fin N) (Fin N) ℂ) × ℂ × ℂ :=
  (x.mat, x.cval, x.dval)

theorem toProd_injective (N : ℕ) : Function.Injective (toProd N) := by
  intro x y h
  exact ext (congrArg Prod.fst h) (congrArg (fun p => p.2.1) h)
    (congrArg (fun p => p.2.2) h)

noncomputable instance : AddCommMonoid (LoopEl N) :=
  Function.Injective.addCommMonoid (toProd N) (toProd_injective N) rfl (fun _ _ => rfl)
    (fun _ _ => rfl)

/-- The projection of a loop element onto its three components, as an additive
monoid homomorphism into the product model. -/
def toProdAddHom (N : ℕ) : LoopEl N →+ (ℤ →₀ Matrix (Fin N) (Fin N) ℂ) × ℂ × ℂ where
  toFun := toProd N
  map_zero' := rfl
  map_add' _ _ := rfl

theorem toProdAddHom_injective (N : ℕ) : Function.Injective (toProdAddHom N) :=
  toProd_injective N

noncomputable instance : Module ℂ (LoopEl N) :=
  Function.Injective.module ℂ (toProdAddHom N) (toProdAddHom_injective N) (fun _ _ => rfl)

/-! ### Nonvanishing of the basis real-root vectors -/

theorem eMat_ne_zero (i j : Fin N) : eMat i j ≠ 0 := by
  intro h
  have h1 : eMat i j i j = (0 : Matrix (Fin N) (Fin N) ℂ) i j := by rw [h]
  rw [eMat_apply, Matrix.zero_apply] at h1
  simp at h1

/-- The basis loop element `x_ij(r) = E_ij t^r` is nonzero.  (The paper's stronger
statement, that the real root space of `ρ_ij(r)` is one-dimensional and spanned by
`E_ij t^r`, is not formalized here; only non-vanishing is proved.) -/
theorem el_ne_zero (i j : Fin N) (r : ℤ) : el i j r ≠ 0 := by
  intro h
  have h1 : Finsupp.single r (eMat i j) = 0 := by
    simpa [el_mat, zero_mat] using congrArg LoopEl.mat h
  exact Finsupp.single_ne_zero.mpr (eMat_ne_zero i j) h1

/-! ### Lemma 3.4 for the basis real-root vectors -/

/-- The basis real root vector brackets to zero with itself: for `i ≠ j`,
`[E_ij t^r, E_ij t^r] = 0`.  This is the case `α = β` which the `A₂` configuration
of Lemma 3.4 excludes, but which Lemma 3.1 needs.  It is proved here for the basis
vector only; `brk x x = 0` for arbitrary `x` (the alternating property of a Lie
bracket) is not formalized. -/
theorem brk_el_el_self (i j : Fin N) (r : ℤ) (hij : i ≠ j) :
    brk (el i j r) (el i j r) = 0 := by
  rw [brkEl]
  have hji : ¬(j = i) := fun h => hij h.symm
  rw [ite_eq_right hji, sub_zero]
  rw [ite_eq_right (fun h : r + r = 0 ∧ j = i ∧ i = j => hji h.2.1)]
  rw [Finsupp.single_zero]
  rfl

/-- **Paper Lemma 3.4** (`lem:actual-affine-a2-bracket`), in the shape in which
the paper states it: for the basis real-root vectors of an `A₂` configuration
with pairwise distinct `i, j, k` and arbitrary modes `r, s` there is a nonzero
scalar `κ` with
`[x_ij(r), x_jk(s)] = κ x_ik(r+s)`, `[x_ij(r), x_ik(r+s)] = 0` and
`[x_jk(s), x_ik(r+s)] = 0` — no central summand in any of the three brackets.

Here `κ = 1`.  The paper's statement for *arbitrary* nonzero vectors in the three
root spaces (which the paper knows to be one-dimensional) would follow by rescaling
once bilinearity of `brk` and the one-dimensionality of the root spaces are
available; neither is formalized, and this file proves the basis-vector case only.
The passage from the ambient model to `ĝ` is likewise a later milestone. -/
theorem exists_brk_el_el_a2 (i j k : Fin N) (r s : ℤ)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    ∃ κ : ℂ, κ ≠ 0 ∧ brk (el i j r) (el j k s) = κ • el i k (r + s) ∧
      brk (el i j r) (el i k (r + s)) = 0 ∧
      brk (el j k s) (el i k (r + s)) = 0 := by
  refine ⟨1, one_ne_zero, ?_, brk_el_el_of_pairwise_two i j k r s hij hjk hik,
    brk_el_el_of_pairwise_three i j k r s hij hjk hik⟩
  rw [brk_el_el_of_pairwise_one i j k r s hij hjk hik, one_smul]

end LoopEl

end AffDich
