import AffDich.Sl2CRdec

/-!
# M30: paper Lemma 5.2, integrality clause + two conditional injectivity clauses
# (abstract form)

M29 (`AffDich.Sl2CRdec`) proved the two injectivity halves of paper Lemma 5.2
(`lem:all-real-integral-root-strings`, l. 1020-1067) for an `h`-eigenvector of
**natural** weight.  This module closes the remaining gap recorded there as
honest boundary (i): it merges the integrality statement of M22
(`sl2_weight_integral`, AD-M22-007) with the injectivity halves into a single
statement for an **arbitrary complex** `h`-weight:

* `sl2_weight_integral_and_string_injective` — let `U` be a finite-dimensional
  `e f h`-stable submodule spanned by `h`-eigenvectors and let `0 ≠ v ∈ U` have
  `h`-weight `m : ℂ`.  Then `m` is an integer, and writing `m = z` with
  `z : ℤ`, the map `f^q` is injective on the weight-`m` part of `U` for
  `0 ≤ q ≤ z` and `e^q` is injective there for `0 ≤ q ≤ -z`.  This covers the
  paper's Lemma 5.2 *statement* (l. 1021-1034) apart from its final
  reflected-weight clause `s_γ μ = μ - m_γ γ ∈ Supp V` (l. 1036-1037), which is
  not captured here; see the scope limit below.

The proof is the strong induction on `Module.finrank ℂ U` of M29, extended so
that the *sign* of the weight is no longer known in advance:

1. the single-string layer arithmetic (`sl2_string_layer_eigen`, M27a) now
   *produces* the integrality: the `stringSpan f u` component of `v` is
   `c • f^[j] u` (`c ≠ 0`), and the weight-preserving split of `v` forces
   `m = a - 2j` with `a ∈ ℕ`, whence `m = ((a : ℤ) - 2j : ℂ)`;
2. the `f`-direction is proved first, as the auxiliary
   `sl2_weight_integral_and_f_injective_aux` (strong induction on the
   dimension), and the `e`-direction is obtained by re-running *that same
   theorem* on the swapped triple `(f, e, -h)` (`sl2_rels_swap`, M27a) with
   weight `-m`; the two integer representatives must agree because the
   canonical map `ℤ → ℂ` is injective (`ℂ` has characteristic zero), so no
   second induction is needed;
3. `sl2_f_pow_ne_zero_of_nat_weight` and `sl2_e_pow_ne_zero_of_nat_weight`
   recover AD-M29-016 and AD-M29-017 verbatim, exhibiting this module as a
   strict strengthening of M29.

Honest boundaries (see the registry `known_gaps`):

* the abstract statements still take the "spanned by `h`-eigenvectors"
  hypothesis `IsEigenSpanned` explicitly; in the paper it is *derived* from
  complete reducibility (l. 1043-1046), which is not formalized here (M29
  boundary (ii));
* **scope limit**: only the integrality clause (l. 1022-1023) and the two
  conditional injectivity clauses (l. 1024-1029, l. 1030-1034) of Lemma 5.2 are
  captured; the lemma's final reflected-weight clause (l. 1036-1037,
  `s_γ μ = μ - m_γ γ ∈ Supp V`) is *not* captured, nor is Corollary 5.3
  (affine Weyl invariance);
* the environment-model instantiation (standard triple `e_γ, f_γ, h_γ`,
  coroot value `m_γ = μ(h_γ) ∈ ℤ`, reflected weight `s_γ μ ∈ Supp V`, affine
  Weyl invariance) is not part of this module.
-/

namespace AffDich

section Sl2Lem52

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- **Workhorse: integrality plus `f`-injectivity for an arbitrary complex
`h`-weight** (strong induction on the dimension).  If `U` is a finite-dimensional
`e f h`-stable submodule spanned by `h`-eigenvectors and `0 ≠ v ∈ U` has
`h`-weight `m : ℂ`, then `m` is an integer and, when that integer `z` is
nonnegative, `f^q v ≠ 0` for every `q ≤ z`.

The induction measure is `Module.finrank ℂ U`: `sl2_string_decomposition_step`
(M29) splits off a string module and leaves a strictly smaller stable complement,
so either the string component of `v` survives — and then the layer arithmetic
gives both `m = a - 2j` and the nonvanishing — or it vanishes and one recurses on
the complement. -/
theorem sl2_weight_integral_and_f_injective_aux (e f h : Module.End ℂ W)
    (r : Sl2Rels e f h) :
    ∀ n : ℕ, ∀ U : Submodule ℂ W, IsEigenSpanned h U → Module.Finite ℂ U →
      (∀ x ∈ U, e x ∈ U) → (∀ x ∈ U, f x ∈ U) → Module.finrank ℂ U ≤ n →
      ∀ v ∈ U, v ≠ 0 → ∀ m : ℂ, h v = m • v →
        ∃ z : ℤ, m = (z : ℂ) ∧
          ((0 : ℤ) ≤ z → ∀ q : ℕ, (q : ℤ) ≤ z → (f^[q]) v ≠ 0) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro U hU hfdU hUe hUf hmeas v hvU hvne m hvm
    by_cases hUbot : U = ⊥
    · exact absurd hvU (by rw [hUbot]; exact fun hmem => hvne ((Submodule.mem_bot ℂ).mp hmem))
    · obtain ⟨W₁, u, a, hW₁U, hW₁e, hW₁f, hW₁h, hW₁sup, hW₁disj, _huU, _hune, _hue,
        hua, hterm, _hlt⟩ :=
        sl2_string_decomposition_step e f h r hU hfdU hUe hUf hUbot
      have hvsup : v ∈ W₁ ⊔ stringSpan f u := by rw [hW₁sup]; exact hvU
      obtain ⟨p, hpW, s, hsM, hps⟩ := Submodule.mem_sup.mp hvsup
      have hMh : ∀ x ∈ stringSpan f u, h x ∈ stringSpan f u :=
        sl2_stringSpan_stable_h e f h r hua
      obtain ⟨hph, hsh⟩ :=
        sl2_sum_eigen_split h hW₁h hMh hW₁disj hvm hps.symm hpW hsM
      by_cases hs0 : s = 0
      · -- the string component vanishes: recurse on the strictly smaller `W₁`
        have hvp : v = p := by rw [← hps, hs0, add_zero]
        have hpne : p ≠ 0 := fun hcon => hvne (by rw [hvp, hcon])
        have hW₁esp : IsEigenSpanned h W₁ :=
          hU.mono hW₁U hW₁h (Submodule.finiteDimensional_of_le hW₁U)
        rw [hvp]
        exact ih (Module.finrank ℂ W₁) (by omega) W₁ hW₁esp
          (Submodule.finiteDimensional_of_le hW₁U) hW₁e hW₁f (le_refl _)
          p hpW hpne m hph
      · -- the string component survives: the layer arithmetic yields integrality
        obtain ⟨j, _hja, hlam, c, hcne, hsc⟩ :=
          sl2_string_layer_eigen e f h r hua hterm hsh hs0 hsM
        refine ⟨(a : ℤ) - 2 * (j : ℤ), ?_, ?_⟩
        · -- `m = a - 2j`, read as an integer
          have h2 : ((((a : ℤ) - 2 * (j : ℤ)) : ℤ) : ℂ)
              = (a : ℂ) - (2 * (j : ℂ)) := by
            push_cast
            ring
          rw [hlam, h2]
        · intro _hz q hq
          have hq' : q + 2 * j ≤ a := by omega
          have hjq : j + q ≤ a := by omega
          have hfs : (f^[q]) s = c • (f^[j + q]) u := by
            rw [hsc, sl2_iterate_smul f c ((f^[j]) u) q, ← Function.iterate_add_apply,
              Nat.add_comm q j]
          have hfsne : (f^[q]) s ≠ 0 := by
            rw [hfs]
            exact smul_ne_zero hcne ((hterm (j + q)).mpr hjq)
          intro hcon
          have hsum : (f^[q]) p + (f^[q]) s = 0 := by
            have h1 : (f^[q]) p + (f^[q]) s = (f^[q]) v := by
              rw [← sl2_iterate_add, hps]
            rw [h1]
            exact hcon
          have hmemW₁ : (f^[q]) p ∈ W₁ := sl2_iterate_mem f W₁ hW₁f p hpW q
          have hmemM : (f^[q]) s ∈ stringSpan f u :=
            sl2_iterate_mem f (stringSpan f u) (sl2_stringSpan_stable_f f u) s hsM q
          have hneg : (f^[q]) s = -((f^[q]) p) := by
            rw [eq_neg_iff_add_eq_zero, add_comm]
            exact hsum
          have hboth : (f^[q]) s ∈ W₁ ⊓ stringSpan f u := by
            refine ⟨?_, hmemM⟩
            rw [hneg]
            exact Submodule.neg_mem _ hmemW₁
          exact hfsne ((Submodule.mem_bot ℂ).mp (hW₁disj.le_bot hboth))

/-- **Integrality plus `f`-injectivity, arbitrary complex weight**: the auxiliary
above instantiated at the ambient dimension. -/
theorem sl2_weight_integral_and_f_injective (e f h : Module.End ℂ W) (r : Sl2Rels e f h)
    {U : Submodule ℂ W} (hU : IsEigenSpanned h U) (hfdU : Module.Finite ℂ U)
    (hUe : ∀ x ∈ U, e x ∈ U) (hUf : ∀ x ∈ U, f x ∈ U)
    {v : W} (hvU : v ∈ U) (hvne : v ≠ 0) {m : ℂ} (hvm : h v = m • v) :
    ∃ z : ℤ, m = (z : ℂ) ∧
      ((0 : ℤ) ≤ z → ∀ q : ℕ, (q : ℤ) ≤ z → (f^[q]) v ≠ 0) :=
  sl2_weight_integral_and_f_injective_aux e f h r (Module.finrank ℂ U) U hU hfdU hUe hUf
    (le_refl _) v hvU hvne m hvm

/-- **Paper Lemma 5.2, integrality clause together with the two conditional
injectivity clauses** (`lem:all-real-integral-root-strings`, l. 1021-1034; the
lemma's final reflected-weight clause l. 1036-1037 is *not* captured here): let
`U` be a
finite-dimensional `e f h`-stable submodule spanned by `h`-eigenvectors and let
`0 ≠ v ∈ U` have `h`-weight `m : ℂ`.  Then `m` is an integer; writing `m = z`
with `z : ℤ`, the lowering operator satisfies `f^q v ≠ 0` for every `0 ≤ q ≤ z`
and the raising operator satisfies `e^q v ≠ 0` for every `0 ≤ q ≤ -z`
(equivalently: `f^q`, resp. `e^q`, is injective on the weight-`m` part of `U`).

The `e`-half is *not* a second induction: `sl2_weight_integral_and_f_injective`
is re-run on the swapped triple `(f, e, -h)` with weight `-m`, and the two
integer representatives coincide since the canonical map `ℤ → ℂ` is injective
(`ℂ` has characteristic zero). -/
theorem sl2_weight_integral_and_string_injective (e f h : Module.End ℂ W)
    (r : Sl2Rels e f h)
    {U : Submodule ℂ W} (hU : IsEigenSpanned h U) (hfdU : Module.Finite ℂ U)
    (hUe : ∀ x ∈ U, e x ∈ U) (hUf : ∀ x ∈ U, f x ∈ U)
    {v : W} (hvU : v ∈ U) (hvne : v ≠ 0) {m : ℂ} (hvm : h v = m • v) :
    ∃ z : ℤ, m = (z : ℂ) ∧
      ((0 : ℤ) ≤ z → ∀ q : ℕ, (q : ℤ) ≤ z → (f^[q]) v ≠ 0) ∧
      (z ≤ 0 → ∀ q : ℕ, (q : ℤ) ≤ -z → (e^[q]) v ≠ 0) := by
  obtain ⟨z, hz, hf⟩ :=
    sl2_weight_integral_and_f_injective e f h r hU hfdU hUe hUf hvU hvne hvm
  have hvm' : (-h) v = (-m) • v := by
    rw [LinearMap.neg_apply, hvm, neg_smul]
  obtain ⟨z₂, hz₂, he⟩ :=
    sl2_weight_integral_and_f_injective f e (-h) (sl2_rels_swap e f h r) hU.neg hfdU
      hUf hUe hvU hvne hvm'
  have hz₂eq : z₂ = -z := by
    have h1 : (z₂ : ℂ) = ((-z : ℤ) : ℂ) := by
      rw [← hz₂, hz]
      push_cast
      ring
    exact_mod_cast h1
  refine ⟨z, hz, hf, ?_⟩
  intro hzle q hq
  have h0 : (0 : ℤ) ≤ z₂ := by rw [hz₂eq]; omega
  have hq' : (q : ℤ) ≤ z₂ := by rw [hz₂eq]; exact hq
  exact he h0 q hq'

/-- **Integrality alone**: the conclusion of M22's `sl2_weight_integral`
(AD-M22-007) recovered in the `IsEigenSpanned` setting, now without any
finite-spanning data `S`. -/
theorem sl2_weight_integral_of_eigenSpanned (e f h : Module.End ℂ W) (r : Sl2Rels e f h)
    {U : Submodule ℂ W} (hU : IsEigenSpanned h U) (hfdU : Module.Finite ℂ U)
    (hUe : ∀ x ∈ U, e x ∈ U) (hUf : ∀ x ∈ U, f x ∈ U)
    {v : W} (hvU : v ∈ U) (hvne : v ≠ 0) {m : ℂ} (hvm : h v = m • v) :
    ∃ z : ℤ, m = (z : ℂ) := by
  obtain ⟨z, hz, _⟩ :=
    sl2_weight_integral_and_f_injective e f h r hU hfdU hUe hUf hvU hvne hvm
  exact ⟨z, hz⟩

/-- **Subsumption of AD-M29-016** (`sl2_f_pow_ne_zero_of_weight`): for a natural
weight the sign hypothesis is automatic and the conditional collapses to the
unconditional statement of M29. -/
theorem sl2_f_pow_ne_zero_of_nat_weight (e f h : Module.End ℂ W) (r : Sl2Rels e f h)
    {U : Submodule ℂ W} (hU : IsEigenSpanned h U) (hfdU : Module.Finite ℂ U)
    (hUe : ∀ x ∈ U, e x ∈ U) (hUf : ∀ x ∈ U, f x ∈ U)
    {v : W} (hvU : v ∈ U) (hvne : v ≠ 0) {m : ℕ} (hvm : h v = (m : ℂ) • v) :
    ∀ q : ℕ, q ≤ m → (f^[q]) v ≠ 0 := by
  obtain ⟨z, hz, hf⟩ :=
    sl2_weight_integral_and_f_injective e f h r hU hfdU hUe hUf hvU hvne hvm
  have hz_eq : z = (m : ℤ) := by
    have h1 : (z : ℂ) = (m : ℂ) := by rw [← hz]
    exact_mod_cast h1
  intro q hq
  exact hf (by rw [hz_eq]; omega) q (by rw [hz_eq]; exact_mod_cast hq)

/-- **Subsumption of AD-M29-017** (`sl2_e_pow_ne_zero_of_weight`): the mirror
statement for the raising operator and natural weight `-m`. -/
theorem sl2_e_pow_ne_zero_of_nat_weight (e f h : Module.End ℂ W) (r : Sl2Rels e f h)
    {U : Submodule ℂ W} (hU : IsEigenSpanned h U) (hfdU : Module.Finite ℂ U)
    (hUe : ∀ x ∈ U, e x ∈ U) (hUf : ∀ x ∈ U, f x ∈ U)
    {v : W} (hvU : v ∈ U) (hvne : v ≠ 0) {m : ℕ} (hvm : h v = -((m : ℂ)) • v) :
    ∀ q : ℕ, q ≤ m → (e^[q]) v ≠ 0 := by
  obtain ⟨z, hz, _, he⟩ :=
    sl2_weight_integral_and_string_injective e f h r hU hfdU hUe hUf hvU hvne hvm
  have hz_eq : z = -((m : ℤ)) := by
    have h1 : (z : ℂ) = -((m : ℂ)) := by rw [← hz]
    exact_mod_cast h1
  intro q hq
  exact he (by rw [hz_eq]; omega) q (by rw [hz_eq, neg_neg]; exact_mod_cast hq)

end Sl2Lem52

end AffDich
