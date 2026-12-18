import AffDich.Sl2Flag

/-!
# Complete reducibility groundwork for h-semisimple sl2-modules (M26)

Foundation for the elementary route to Lemma 5.2's injectivity halves
(l. 1020-1067): the h-polynomial layer lemma for h-stable submodules
(eigenvector sums decompose into h-stable layer sums), extraction of a
nonzero h-eigenvector from a nonzero stable submodule of an h-semisimple
module, and the identification of a minimal nonzero e f h-stable submodule
with the string module of a maximal vector (termination and integrality
data included).

Honest boundary: the stable-complement splitting of a string module (the
elementary replacement of complete reducibility) and the per-factor
assembly of Lemma 5.2 (1)(2) are the next milestones.
-/

namespace AffDich

section Sl2CR

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- The algebra map into endomorphisms acts by scalar multiplication. -/
theorem sl2_algebraMap_end_apply (a : ℂ) (x : W) :
    (algebraMap ℂ (Module.End ℂ W) a) x = a • x := rfl

/-- Powers of an endomorphism on an eigenvector of weight `μ`. -/
theorem sl2_pow_eigen (h : Module.End ℂ W) {y : W} {μ : ℂ} (hy : h y = μ • y)
    (n : ℕ) : (h ^ n) y = (μ ^ n) • y := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, Module.End.mul_apply, hy, map_smul, ih, smul_smul, mul_comm,
        ← pow_succ]

/-- Powers of an endomorphism preserve `h`-stable submodules. -/
theorem sl2_pow_mem (h : Module.End ℂ W) (K : Submodule ℂ W)
    (hK : ∀ x ∈ K, h x ∈ K) (n : ℕ) (x : W) (hx : x ∈ K) : (h ^ n) x ∈ K := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
      rw [pow_succ', Module.End.mul_apply]
      exact hK _ ih

/-- Applying a complex polynomial to an `h`-eigenvector of weight `μ`
multiplies by the polynomial evaluated at `μ`. -/
theorem sl2_aeval_eigen (h : Module.End ℂ W) {y : W} {μ : ℂ}
    (hy : h y = μ • y) (p : Polynomial ℂ) :
    (Polynomial.aeval h p) y = (Polynomial.eval μ p) • y := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      rw [map_add, LinearMap.add_apply, Polynomial.eval_add, add_smul, hp, hq]
  | monomial n a =>
      rw [Polynomial.aeval_monomial, Module.End.mul_apply, sl2_algebraMap_end_apply,
        sl2_pow_eigen h hy n, smul_smul, Polynomial.eval_monomial]

/-- Polynomials in `h` preserve `h`-stable submodules. -/
theorem sl2_aeval_mem (h : Module.End ℂ W) (K : Submodule ℂ W)
    (hK : ∀ x ∈ K, h x ∈ K) (p : Polynomial ℂ) (x : W) (hx : x ∈ K) :
    (Polynomial.aeval h p) x ∈ K := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
      rw [map_add]
      exact add_mem ihp ihq
  | monomial n a =>
      rw [Polynomial.aeval_monomial, Module.End.mul_apply, sl2_algebraMap_end_apply]
      exact Submodule.smul_mem _ _ (sl2_pow_mem h K hK n x hx)

/-- **h-polynomial layer lemma**: if a sum of `h`-eigenvectors (weights
`μ i`, not assumed distinct) lies in an `h`-stable submodule `K`, then each
individual weight layer of the sum lies in `K`. -/
theorem sl2_hstable_interpolation_filter {k : ℕ} (h : Module.End ℂ W)
    (K : Submodule ℂ W) (hK : ∀ x ∈ K, h x ∈ K) (y : Fin k → W) (μ : Fin k → ℂ)
    (hy : ∀ i, h (y i) = μ i • y i)
    {c : Fin k → ℂ} (hsum : ∑ i, c i • y i ∈ K) (δ : ℂ) :
    (∑ i ∈ Finset.univ.filter (fun i => μ i = δ), c i • y i) ∈ K := by
  classical
  set sδ : Finset ℂ := Finset.image μ Finset.univ with hsδ
  set p : Polynomial ℂ := ∏ d ∈ sδ.erase δ, (Polynomial.X - Polynomial.C d) with hpdef
  have hpδ : Polynomial.eval δ p ≠ 0 := by
    rw [hpdef, Polynomial.eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun d hd => ?_
    have hd1 : d ≠ δ := (Finset.mem_erase.mp hd).1
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact sub_ne_zero_of_ne (Ne.symm hd1)
  have hpval : ∀ i : Fin k, μ i ≠ δ → Polynomial.eval (μ i) p = 0 := by
    intro i hi
    have hiμ : μ i ∈ sδ := Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    rw [hpdef, Polynomial.eval_prod]
    refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hi, hiμ⟩) ?_
    simp
  have hterm : ∀ i : Fin k, (Polynomial.aeval h p) (c i • y i)
      = (c i * Polynomial.eval (μ i) p) • y i := fun i => by
    rw [map_smul, sl2_aeval_eigen h (hy i) p, smul_smul]
  have hsplit : (Polynomial.aeval h p) (∑ i, c i • y i)
      = ∑ i, (c i * Polynomial.eval (μ i) p) • y i := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => hterm i
  have hmemK : (Polynomial.aeval h p) (∑ i, c i • y i) ∈ K :=
    sl2_aeval_mem h K hK p _ hsum
  have hgreduc : ∀ i : Fin k, (c i * Polynomial.eval (μ i) p) • y i
      = if μ i = δ then (c i * Polynomial.eval δ p) • y i else 0 := by
    intro i
    by_cases hi : μ i = δ
    · rw [if_pos hi, hi]
    · rw [if_neg hi, hpval i hi, mul_zero, zero_smul]
  have hsplitδ : (Polynomial.aeval h p) (∑ i, c i • y i)
      = (Polynomial.eval δ p) •
        (∑ i ∈ Finset.univ.filter (fun i => μ i = δ), c i • y i) := by
    rw [hsplit]
    simp only [hgreduc, Finset.sum_ite (p := fun i => μ i = δ),
      Finset.sum_const_zero, add_zero, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [mul_smul, smul_comm]
  rw [hsplitδ] at hmemK
  have h1 : (Polynomial.eval δ p)⁻¹ •
      ((Polynomial.eval δ p) •
        (∑ i ∈ Finset.univ.filter (fun i => μ i = δ), c i • y i)) ∈ K :=
    Submodule.smul_mem _ _ hmemK
  rwa [inv_smul_smul₀ hpδ] at h1

/-- A nonzero `h`-stable submodule of an `h`-semisimple module contains a
nonzero `h`-eigenvector. -/
theorem sl2_stable_contains_eigenvector {k : ℕ} (h : Module.End ℂ W)
    (U : Submodule ℂ W) (R : Submodule ℂ W)
    (w : Fin k → W) (μ : Fin k → ℂ)
    (hw : ∀ i, h (w i) = μ i • w i) (hwU : ∀ i, w i ∈ U)
    (hspanU : U ≤ Submodule.span ℂ (Set.range w))
    (hR : R ≤ U) (hRh : ∀ x ∈ R, h x ∈ R) (hRne : R ≠ ⊥) :
    ∃ x : W, x ∈ R ∧ x ≠ 0 ∧ ∃ ν : ℂ, h x = ν • x := by
  classical
  have hmem : ∃ x₀ : W, x₀ ∈ R ∧ x₀ ≠ 0 := by
    by_contra hc
    apply hRne
    apply (Submodule.eq_bot_iff R).mpr
    intro y hy
    by_contra hne
    exact hc ⟨y, hy, hne⟩
  obtain ⟨x₀, hx₀R, hx₀ne⟩ := hmem
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (R := ℂ)).mp
    (hspanU (hR hx₀R))
  have hlayR : ∀ δ ∈ Finset.image μ Finset.univ,
      (∑ i ∈ Finset.univ.filter (fun i => μ i = δ), c i • w i) ∈ R :=
    fun δ hδ =>
      sl2_hstable_interpolation_filter h R hRh w μ hw
        (hc ▸ hx₀R : ∑ i, c i • w i ∈ R) δ
  have hlayeigen : ∀ δ ∈ Finset.image μ Finset.univ,
      h (∑ i ∈ Finset.univ.filter (fun i => μ i = δ), c i • w i)
        = δ • (∑ i ∈ Finset.univ.filter (fun i => μ i = δ), c i • w i) := by
    intro δ hδs
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi2 : μ i = δ := (Finset.mem_filter.mp hi).2
    rw [map_smul, hw i, hi2, smul_comm]
  have hgroup : ∑ δ ∈ Finset.image μ Finset.univ,
      ∑ i ∈ Finset.univ.filter (fun i => μ i = δ), c i • w i = x₀ := by
    rw [Finset.sum_fiberwise_of_maps_to (t := Finset.image μ Finset.univ)
      (fun i (_ : i ∈ Finset.univ) => Finset.mem_image_of_mem μ (Finset.mem_univ i))]
    exact hc
  have hex : ∃ δ ∈ Finset.image μ Finset.univ,
      (∑ i ∈ Finset.univ.filter (fun i => μ i = δ), c i • w i) ≠ 0 := by
    by_contra hcon
    refine hx₀ne ?_
    rw [← hgroup]
    exact Finset.sum_eq_zero fun δ hδ =>
      Classical.byContradiction fun hne => hcon ⟨δ, hδ, hne⟩
  obtain ⟨δ, hδs, hδne⟩ := hex
  have hlayeigen : h (∑ i ∈ Finset.univ.filter (fun i => μ i = δ), c i • w i)
      = δ • (∑ i ∈ Finset.univ.filter (fun i => μ i = δ), c i • w i) :=
    hlayeigen δ hδs
  exact ⟨∑ i ∈ Finset.univ.filter (fun i => μ i = δ), c i • w i,
    hlayR δ hδs, hδne, δ, hlayeigen⟩

/-- The `f`-string span is `f`-stable. -/
theorem sl2_stringSpan_stable_f (f : Module.End ℂ W) (u : W) :
    ∀ x ∈ stringSpan f u, f x ∈ stringSpan f u := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨m, rfl⟩ := hy
    rcases m with _ | m
    · exact Submodule.subset_span ⟨1, Function.iterate_succ_apply' f 0 u⟩
    · exact Submodule.subset_span ⟨m + 2, Function.iterate_succ_apply' f (m + 1) u⟩
  | zero => simp only [map_zero]; exact Submodule.zero_mem _
  | add x y hx hy ihx ihy => simp only [map_add]; exact Submodule.add_mem _ ihx ihy
  | smul c x hx ihx => simp only [map_smul]; exact Submodule.smul_mem _ c ihx

/-- The `f`-string span of a maximal vector is `e`-stable. -/
theorem sl2_stringSpan_stable_e (e f h : Module.End ℂ W) (r : Sl2Rels e f h)
    {u : W} {lam : ℂ} (hu : h u = lam • u) (hue : e u = 0) :
    ∀ x ∈ stringSpan f u, e x ∈ stringSpan f u := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨m, rfl⟩ := hy
    rcases m with _ | m
    · show e u ∈ stringSpan f u
      rw [hue]
      exact Submodule.zero_mem _
    · show e (f^[m + 1] u) ∈ stringSpan f u
      rw [sl2_master_max e f h r hu hue m]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)
  | zero => simp only [map_zero]; exact Submodule.zero_mem _
  | add x y hx hy ihx ihy => simp only [map_add]; exact Submodule.add_mem _ ihx ihy
  | smul c x hx ihx => simp only [map_smul]; exact Submodule.smul_mem _ c ihx

/-- The `f`-string span of a maximal vector is `h`-stable. -/
theorem sl2_stringSpan_stable_h (e f h : Module.End ℂ W) (r : Sl2Rels e f h)
    {u : W} {lam : ℂ} (hu : h u = lam • u) :
    ∀ x ∈ stringSpan f u, h x ∈ stringSpan f u := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨m, rfl⟩ := hy
    show h (f^[m] u) ∈ stringSpan f u
    rw [sl2_f_pow_weight e f h r hu m]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)
  | zero => simp only [map_zero]; exact Submodule.zero_mem _
  | add x y hx hy ihx ihy => simp only [map_add]; exact Submodule.add_mem _ ihx ihy
  | smul c x hx ihx => simp only [map_smul]; exact Submodule.smul_mem _ c ihx

/-- **Minimal stable submodule is a string module**: a minimal nonzero
`e f h`-stable submodule `R` of an `h`-semisimple `sl₂`-module equals the
string module of a maximal vector `u` with integral weight `a ∈ ℕ` and
termination data `f^[m] u ≠ 0 ⟺ m ≤ a`. -/
theorem sl2_min_stable_is_string (e f h : Module.End ℂ W) (r : Sl2Rels e f h)
    [FiniteDimensional ℂ W]
    {k : ℕ} {U : Submodule ℂ W} {R : Submodule ℂ W}
    (w : Fin k → W) (μ : Fin k → ℂ)
    (hw : ∀ i, h (w i) = μ i • w i) (hwU : ∀ i, w i ∈ U)
    (hspanU : U ≤ Submodule.span ℂ (Set.range w))
    (hR : R ≤ U) (hRe : ∀ x ∈ R, e x ∈ R) (hRf : ∀ x ∈ R, f x ∈ R)
    (hRh : ∀ x ∈ R, h x ∈ R) (hRne : R ≠ ⊥)
    (hRmin : ∀ Q : Submodule ℂ W, Q ≤ R → (∀ x ∈ Q, e x ∈ Q) → (∀ x ∈ Q, f x ∈ Q) →
      (∀ x ∈ Q, h x ∈ Q) → Q = ⊥ ∨ Q = R) :
    ∃ (u : W) (a : ℕ), u ∈ R ∧ u ≠ 0 ∧ e u = 0 ∧ h u = (a : ℂ) • u ∧
      (∀ m : ℕ, m ≤ a → (f^[m]) u ≠ 0) ∧ (∀ m : ℕ, a < m → (f^[m]) u = 0) ∧
      R = stringSpan f u := by
  classical
  have hRtop : R ≤ (⊤ : Submodule ℂ W) := le_trans hR le_top
  haveI hfinR : Module.Finite ℂ ↥R := Submodule.finiteDimensional_of_le hRtop
  let bR := Module.finBasis ℂ ↥R
  set S₀ : Finset W :=
    Finset.univ.image (fun i : Fin (Module.finrank ℂ ↥R) => ((bR i : W))) with hS₀def
  have hspanS₀ : ∀ x ∈ R, x ∈ Submodule.span ℂ (S₀ : Set W) := by
    intro x hx
    have hx' : (⟨x, hx⟩ : ↥R) ∈ Submodule.span ℂ (Set.range bR) := by
      rw [bR.span_eq]
      exact Submodule.mem_top
    obtain ⟨cc, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (R := ℂ)).mp hx'
    have hxE : x = ∑ i, cc i • ((bR i : W)) := by
      have h1 := congrArg R.subtype hc
      simpa [Submodule.subtype_apply] using h1.symm
    rw [hxE, hS₀def, Finset.coe_image, Finset.coe_univ, Set.image_univ]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact Set.mem_range.mpr ⟨i, rfl⟩
  have hS₀le : Submodule.span ℂ (S₀ : Set W) ≤ R := by
    rw [hS₀def, Finset.coe_image]
    refine Submodule.span_le.mpr ?_
    rintro y ⟨i, hi, rfl⟩
    exact Submodule.coe_mem (bR i)
  obtain ⟨x, hxR, hxne, ν, hxν⟩ :=
    sl2_stable_contains_eigenvector h U R w μ hw hwU hspanU hR hRh hRne
  have hiterE : ∀ q : ℕ, (e^[q]) x ∈ R := fun q => by
    induction q with
    | zero => simpa using hxR
    | succ q ih => rw [Function.iterate_succ_apply']; exact hRe _ ih
  have hiterF : ∀ y ∈ R, ∀ a : ℕ, (f^[a]) y ∈ R := by
    intro y hy a
    induction a with
    | zero => simpa using hy
    | succ a ih => rw [Function.iterate_succ_apply']; exact hRf _ ih
  obtain ⟨lam, cN, u, hu, hue, hune, hlam, huspan⟩ :=
    exists_sl2_maximal e f h r hxν hxne S₀
      (fun a q => hspanS₀ _ (hiterF _ (hiterE q) a))
  have huR : u ∈ R := hS₀le (huspan 0)
  have hLse : ∀ x ∈ stringSpan f u, e x ∈ stringSpan f u :=
    sl2_stringSpan_stable_e e f h r hu hue
  have hLsf : ∀ x ∈ stringSpan f u, f x ∈ stringSpan f u :=
    sl2_stringSpan_stable_f f u
  have hLsh : ∀ x ∈ stringSpan f u, h x ∈ stringSpan f u :=
    sl2_stringSpan_stable_h e f h r hu
  have hLne : stringSpan f u ≠ ⊥ := by
    intro hbot
    have hum : u ∈ stringSpan f u := by
      rw [stringSpan]
      exact Submodule.subset_span ⟨0, rfl⟩
    rw [hbot] at hum
    exact hune ((Submodule.mem_bot ℂ).mp hum)
  have hLR : R = stringSpan f u := by
    have hLle : stringSpan f u ≤ R := by
      rw [stringSpan]
      refine Submodule.span_le.mpr ?_
      rintro y ⟨m, rfl⟩
      show (f^[m]) u ∈ ↑R
      exact hiterF u huR m
    rcases hRmin (stringSpan f u) hLle hLse hLsf hLsh with h | h
    · exact absurd h hLne
    · exact h.symm
  obtain ⟨a, ha⟩ := sl2_maximal_weight_integral e f h r hu hue hune S₀ huspan
  obtain ⟨N, hN1, hNnonz, hNzer, hlamN⟩ :=
    sl2_maximal_least e f h r hu hue hune S₀ huspan
  have haN : a = N - 1 := by
    have hca : ((a : ℕ) : ℂ) = ((N - 1 : ℕ) : ℂ) := ha.symm.trans hlamN
    exact Nat.cast_injective hca
  refine ⟨u, a, huR, hune, hue, ?_, ?_, ?_, hLR⟩
  · rw [← ha]
    exact hu
  · intro m hm
    have hmN : m < N := by omega
    exact hNnonz m hmN
  · intro m hm
    have hmN : N ≤ m := by omega
    exact hNzer m hmN

end Sl2CR

end AffDich
