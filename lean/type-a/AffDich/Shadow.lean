import Mathlib.Tactic
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Lie.Submodule

/-!
# The real-root shadow: local nilpotence (paper §3, abstract part)

Paper Section 3 proves, before any Lie algebra of type `A_n^(1)` enters:

* Lemma 3.2 (`lem:locally-nilpotent-locus`): for a Lie algebra `𝔞`, a module
  `V`, and `x ∈ 𝔞` with `ad x` pointwise locally nilpotent on `𝔞`, the pointwise
  locally nilpotent locus `V_x^ln = {v | ∃ s ≥ 1, xˢ v = 0}` is a submodule.
* Theorem 3.3 (`lem:real-root-operator-dichotomy`): on a simple module, every
  such `x` acts either injectively or pointwise locally nilpotently, and the
  two alternatives are mutually exclusive.
* Lemma 3.5 (`lem:two-step-commutator-local-nilpotence`): endomorphisms with
  `[x, y] = κ z`, `[x, z] = [y, z] = 0`, `κ ≠ 0` and `x, y` pointwise locally
  nilpotent force `z` pointwise locally nilpotent.

These statements need only abstract Lie/module algebra, so they are formalized
at that level of generality; the type-`A` input (Lemma 3.1, `ad`-nilpotence of
real root vectors, and Lemma 3.4, the `A₂` bracket law) belongs to a later
milestone.

The two operator identities of the paper are developed here once:

* `AffDich.conjAd_pow_apply` expands `(ad x)^n T` by the (noncommutative)
  binomial theorem for the conjugation action;
* `AffDich.pow_mul_eq_sum` is the paper's displayed adjoint-binomial identity
  `eq:adjoint-binomial`, `x^L (y v) = Σ_a C(L,a) (ad x)^a(y) x^(L-a) v`.
-/

namespace AffDich

open Finset LinearMap

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

/-! ### Pointwise local nilpotence -/

/-- Pointwise (not uniform) local nilpotence, paper §2: "for every `v` there is
an exponent `r = r(v)` with `x^r v = 0`.  No exponent uniform in `v` is
intended." -/
def IsLocallyNilpotent (x : Module.End ℂ M) : Prop :=
  ∀ v : M, ∃ n : ℕ, (x ^ n) v = 0

theorem injective_pow {f : Module.End ℂ M} (hf : Function.Injective f) (n : ℕ) :
    Function.Injective (f ^ n) := by
  induction n with
  | zero => intro a b h; simpa using h
  | succ n ih =>
    rw [pow_succ]
    intro v w hvw
    apply hf
    apply ih
    simpa [Module.End.mul_apply] using hvw

theorem pow_apply_eq_zero_of_le {f : Module.End ℂ M} {v : M} {s : ℕ}
    (hv : (f ^ s) v = 0) (j : ℕ) (hsj : s ≤ j) : (f ^ j) v = 0 := by
  obtain ⟨m, hm⟩ : ∃ m, j = m + s := ⟨j - s, by omega⟩
  subst hm
  rw [pow_add, Module.End.mul_apply, hv, map_zero]

/-! ### The conjugation action -/

private theorem commute_mulLeft_mulRight (a b : Module.End ℂ M) :
    Commute (LinearMap.mulLeft ℂ a) (LinearMap.mulRight ℂ b) := by
  ext T
  simp [LinearMap.mulLeft_apply, LinearMap.mulRight_apply, mul_assoc]

private theorem mulLeft_pow_apply (x : Module.End ℂ M) (j : ℕ)
    (W : Module.End ℂ M) : (LinearMap.mulLeft ℂ x ^ j) W = x ^ j * W := by
  induction j generalizing W with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, Module.End.mul_apply, LinearMap.mulLeft_apply, ih, ← mul_assoc,
      ← pow_succ]

private theorem mulRight_pow_apply (x : Module.End ℂ M) (j : ℕ)
    (W : Module.End ℂ M) : (LinearMap.mulRight ℂ x ^ j) W = W * x ^ j := by
  induction j generalizing W with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, Module.End.mul_apply, ih, LinearMap.mulRight_apply, mul_assoc,
      ← pow_succ']

/-- The conjugation (adjoint) action of an endomorphism on `End`:
`conjAd x T = x * T - T * x`. -/
def conjAd (x : Module.End ℂ M) : Module.End ℂ (Module.End ℂ M) :=
  LinearMap.mulLeft ℂ x - LinearMap.mulRight ℂ x

theorem conjAd_apply (x T : Module.End ℂ M) : conjAd x T = x * T - T * x := by
  simp [conjAd, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]

theorem mul_eq_conjAd_add (x T : Module.End ℂ M) : x * T = conjAd x T + T * x := by
  rw [conjAd_apply]; abel

theorem conjAd_mul (x S T : Module.End ℂ M) :
    conjAd x (S * T) = conjAd x S * T + S * conjAd x T := by
  simp only [conjAd_apply, mul_sub, sub_mul, mul_assoc]
  abel

theorem conjAd_pow_apply (x T : Module.End ℂ M) (n : ℕ) :
    (conjAd x ^ n) T
      = ∑ j ∈ Finset.range (n + 1),
          (((-1 : ℂ) ^ (n - j) * (n.choose j : ℂ)) • (x ^ j * T * x ^ (n - j))) := by
  have hcomm : Commute (LinearMap.mulLeft ℂ x) (LinearMap.mulRight ℂ (-x)) :=
    commute_mulLeft_mulRight x (-x)
  have hdecomp : conjAd x = LinearMap.mulLeft ℂ x + LinearMap.mulRight ℂ (-x) := by
    ext W
    rw [LinearMap.add_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
      conjAd_apply, mul_neg, sub_eq_add_neg]
  have hnegpow : ∀ k : ℕ,
      ((-x : Module.End ℂ M) ^ k) = ((-1 : ℂ) ^ k) • (x ^ k) := by
    intro k
    rw [← neg_one_smul ℂ x, smul_pow]
  have hcast : ∀ (k : ℕ) (W : Module.End ℂ M),
      ((Nat.cast k : Module.End ℂ (Module.End ℂ M)) W) = (k : ℂ) • W := by
    intro k W
    induction k with
    | zero => simp
    | succ k ihk =>
      rw [Nat.cast_succ (R := Module.End ℂ (Module.End ℂ M)), LinearMap.add_apply,
        ihk, Module.End.one_apply, Nat.cast_succ (R := ℂ), add_smul, one_smul]
  have key : ∀ j ∈ Finset.range (n + 1),
      (((LinearMap.mulLeft ℂ x ^ j) * (LinearMap.mulRight ℂ (-x) ^ (n - j))
          * (Nat.cast (n.choose j))) : Module.End ℂ (Module.End ℂ M)) T
        = (((-1 : ℂ) ^ (n - j) * (n.choose j : ℂ)) • (x ^ j * T * x ^ (n - j))) := by
    intro j _
    calc ((LinearMap.mulLeft ℂ x ^ j) * (LinearMap.mulRight ℂ (-x) ^ (n - j))
          * (Nat.cast (n.choose j))) T
        = (LinearMap.mulLeft ℂ x ^ j * LinearMap.mulRight ℂ (-x) ^ (n - j))
            (((Nat.cast (n.choose j) : Module.End ℂ (Module.End ℂ M))) T) := by
          rw [Module.End.mul_apply]
      _ = (LinearMap.mulLeft ℂ x ^ j * LinearMap.mulRight ℂ (-x) ^ (n - j))
            ((n.choose j : ℂ) • T) := by rw [hcast]
      _ = (n.choose j : ℂ) • ((LinearMap.mulLeft ℂ x ^ j
            * LinearMap.mulRight ℂ (-x) ^ (n - j)) T) := map_smul _ _ _
      _ = (n.choose j : ℂ) • ((LinearMap.mulLeft ℂ x ^ j)
            ((LinearMap.mulRight ℂ (-x) ^ (n - j)) T)) := by
            rw [Module.End.mul_apply]
      _ = (n.choose j : ℂ) • (x ^ j * (T * ((-x : Module.End ℂ M) ^ (n - j)))) := by
            rw [mulLeft_pow_apply, mulRight_pow_apply]
      _ = (n.choose j : ℂ) • (x ^ j * (T * (((-1 : ℂ) ^ (n - j)) • (x ^ (n - j))))) := by
            rw [hnegpow]
      _ = (((-1 : ℂ) ^ (n - j) * (n.choose j : ℂ)) • (x ^ j * T * x ^ (n - j))) := by
            rw [Algebra.mul_smul_comm ((-1 : ℂ) ^ (n - j)) T (x ^ (n - j)),
              Algebra.mul_smul_comm ((-1 : ℂ) ^ (n - j)) (x ^ j) (T * x ^ (n - j)),
              ← mul_assoc,
              smul_smul (n.choose j : ℂ) ((-1 : ℂ) ^ (n - j)) (x ^ j * T * x ^ (n - j)),
              mul_comm ((n.choose j : ℂ))]
  calc (conjAd x ^ n) T
      = ((LinearMap.mulLeft ℂ x + LinearMap.mulRight ℂ (-x)) ^ n) T := by rw [hdecomp]
    _ = (∑ m ∈ Finset.range (n + 1),
          (LinearMap.mulLeft ℂ x ^ m * LinearMap.mulRight ℂ (-x) ^ (n - m)
            * (Nat.cast (n.choose m)))) T := by rw [Commute.add_pow hcomm n]
    _ = ∑ m ∈ Finset.range (n + 1),
          ((LinearMap.mulLeft ℂ x ^ m * LinearMap.mulRight ℂ (-x) ^ (n - m)
            * (Nat.cast (n.choose m))) T) :=
          map_sum (LinearMap.applyₗ T) _ (Finset.range (n + 1))
    _ = ∑ j ∈ Finset.range (n + 1),
          (((-1 : ℂ) ^ (n - j) * (n.choose j : ℂ)) • (x ^ j * T * x ^ (n - j))) :=
          Finset.sum_congr rfl (fun j hj => key j hj)

/-! ### The adjoint binomial identity (`eq:adjoint-binomial`) -/

private theorem choose_succ_split (n i : ℕ) :
    (n + 1).choose i = n.choose i + (if i = 0 then 0 else n.choose (i - 1)) := by
  by_cases hi : i = 0
  · subst hi; simp
  · rcases Nat.lt_trichotomy i (n + 1) with h | h | h
    · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
      rw [Nat.choose_succ_succ, if_neg (by omega), Nat.succ_sub_one]
      exact add_comm _ _
    · -- i = n + 1
      subst h
      have e1 : (n + 1).choose (n + 1) = 1 := Nat.choose_self _
      have e2 : n.choose (n + 1) = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n)
      have e3 : n.choose ((n + 1) - 1) = 1 := by
        rw [Nat.add_sub_cancel]; exact Nat.choose_self n
      rw [e1, e2, if_neg (by omega), e3]
    · have e1 : (n + 1).choose i = 0 := Nat.choose_eq_zero_of_lt h
      have e2 : n.choose i = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have e3 : n.choose (i - 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [e1, e2, if_neg hi, e3]

/-- The paper's adjoint binomial identity `eq:adjoint-binomial` at the
operator level: `X^n * Y = Σ_j C(n,j) • ((ad X)^j Y * X^(n-j))`.
Applied to a vector this is exactly the paper's displayed identity
`x^L (y v) = Σ_a C(L,a) (ad x)^a(y) x^(L-a) v`. -/
theorem pow_mul_eq_sum (X Y : Module.End ℂ M) (n : ℕ) :
    X ^ n * Y
      = ∑ j ∈ Finset.range (n + 1),
          ((n.choose j : ℂ) • ((conjAd X ^ j) Y * X ^ (n - j))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hdist : ∀ (F : ℕ → Module.End ℂ M) (s : Finset ℕ),
        X * (∑ j ∈ s, F j) = ∑ j ∈ s, X * F j := fun F s =>
      map_sum (LinearMap.mulLeft ℂ X) F s
    have hterm : ∀ j : ℕ, j ≤ n →
        X * (((n.choose j : ℂ) • ((conjAd X ^ j) Y * X ^ (n - j))))
          = ((n.choose j : ℂ) • ((conjAd X ^ j) Y * X ^ (n + 1 - j)))
            + ((n.choose j : ℂ) • ((conjAd X ^ (j + 1)) Y * X ^ (n - j))) := by
      intro j hj
      have h1 : X * (((n.choose j : ℂ) • ((conjAd X ^ j) Y * X ^ (n - j))))
          = ((n.choose j : ℂ) • (X * ((conjAd X ^ j) Y * X ^ (n - j)))) :=
        Algebra.mul_smul_comm _ _ _
      have hstep : ((conjAd X ^ j) Y * X) * X ^ (n - j)
          = (conjAd X ^ j) Y * X ^ (n + 1 - j) := by
        rw [mul_assoc, ← pow_succ' X (n - j)]
        congr 2
        omega
      have hstep2 : conjAd X ((conjAd X ^ j) Y) = (conjAd X ^ (j + 1)) Y := by
        rw [pow_succ']
        rfl
      rw [h1, ← mul_assoc, mul_eq_conjAd_add X ((conjAd X ^ j) Y), add_mul, hstep,
        hstep2, smul_add]
      abel
    have hsplit : X ^ (n + 1) * Y
        = (∑ j ∈ Finset.range (n + 1),
            ((n.choose j : ℂ) • ((conjAd X ^ j) Y * X ^ (n + 1 - j))))
          + (∑ j ∈ Finset.range (n + 1),
            ((n.choose j : ℂ) • ((conjAd X ^ (j + 1)) Y * X ^ (n - j)))) := by
      calc X ^ (n + 1) * Y = X * (X ^ n * Y) := by rw [pow_succ', mul_assoc]
        _ = X * (∑ j ∈ Finset.range (n + 1),
            ((n.choose j : ℂ) • ((conjAd X ^ j) Y * X ^ (n - j)))) := by rw [ih]
        _ = ∑ j ∈ Finset.range (n + 1),
            (X * (((n.choose j : ℂ) • ((conjAd X ^ j) Y * X ^ (n - j))))) :=
          hdist _ _
        _ = (∑ j ∈ Finset.range (n + 1),
            ((n.choose j : ℂ) • ((conjAd X ^ j) Y * X ^ (n + 1 - j))))
          + (∑ j ∈ Finset.range (n + 1),
            ((n.choose j : ℂ) • ((conjAd X ^ (j + 1)) Y * X ^ (n - j)))) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl (fun j hj =>
              hterm j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
    have hgoal : (∑ j ∈ Finset.range (n + 2),
        (((n + 1).choose j : ℂ) • ((conjAd X ^ j) Y * X ^ (n + 1 - j))))
        = (∑ j ∈ Finset.range (n + 1),
            ((n.choose j : ℂ) • ((conjAd X ^ j) Y * X ^ (n + 1 - j))))
          + (∑ j ∈ Finset.range (n + 1),
            ((n.choose j : ℂ) • ((conjAd X ^ (j + 1)) Y * X ^ (n - j)))) := by
      have hcoef : ∀ j ∈ Finset.range (n + 2),
          (((n + 1).choose j : ℂ) • ((conjAd X ^ j) Y * X ^ (n + 1 - j)))
          = ((n.choose j : ℂ) • ((conjAd X ^ j) Y * X ^ (n + 1 - j)))
            + ((if j = 0 then 0 else n.choose (j - 1) : ℕ) : ℂ)
              • ((conjAd X ^ j) Y * X ^ (n + 1 - j)) := by
        intro j _
        rw [choose_succ_split n j, Nat.cast_add, add_smul]
      have hfirst : (∑ j ∈ Finset.range (n + 2),
          ((n.choose j : ℂ) • ((conjAd X ^ j) Y * X ^ (n + 1 - j))))
          = (∑ j ∈ Finset.range (n + 1),
            ((n.choose j : ℂ) • ((conjAd X ^ j) Y * X ^ (n + 1 - j)))) := by
        rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (by omega),
          Nat.cast_zero, zero_smul, add_zero]
      have hsecond : (∑ j ∈ Finset.range (n + 2),
          (((if j = 0 then 0 else n.choose (j - 1) : ℕ) : ℂ)
            • ((conjAd X ^ j) Y * X ^ (n + 1 - j))))
          = (∑ j ∈ Finset.range (n + 1),
            ((n.choose j : ℂ) • ((conjAd X ^ (j + 1)) Y * X ^ (n - j)))) := by
        rw [Finset.sum_range_succ]
        have hR : (∑ j ∈ Finset.range (n + 1),
            ((n.choose j : ℂ) • ((conjAd X ^ (j + 1)) Y * X ^ (n - j))))
            = (∑ i ∈ Finset.range n,
                ((n.choose i : ℂ) • ((conjAd X ^ (i + 1)) Y * X ^ (n - i))))
              + ((n.choose n : ℂ) • ((conjAd X ^ (n + 1)) Y * X ^ (n - n))) :=
          Finset.sum_range_succ _ n
        rw [hR]
        have hb : (((if (n + 1) = 0 then 0 else n.choose (n + 1 - 1) : ℕ) : ℂ)
              • ((conjAd X ^ (n + 1)) Y * X ^ (n + 1 - (n + 1))))
            = ((n.choose n : ℂ) • ((conjAd X ^ (n + 1)) Y * X ^ (n - n))) := by
          rw [if_neg (by omega), Nat.add_sub_cancel, Nat.sub_self, Nat.sub_self]
        rw [hb, add_right_cancel_iff]
        rw [Finset.sum_range_succ', if_pos rfl]
        simp only [Nat.cast_zero, zero_smul, add_zero, zero_add]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [if_neg (Nat.succ_ne_zero i), Nat.succ_sub_one, Nat.succ_sub_succ]
      rw [Finset.sum_congr rfl (fun j hj => hcoef j hj), Finset.sum_add_distrib,
        hfirst, hsecond]
    rw [hsplit, hgoal]

/-! ### The two-step lemma (paper Lemma 3.5) -/

section TwoStep

variable {x y z : Module.End ℂ M} {κ : ℂ}

private theorem conjAd_twoStep_step (hxy : x * y - y * x = κ • z) (hyz : Commute y z)
    (k : ℕ) : conjAd x (y ^ (k + 1)) = (((k + 1 : ℕ) : ℂ) * κ) • (z * y ^ k) := by
  induction k with
  | zero =>
    rw [pow_one, conjAd_apply, hxy]
    simp
  | succ k ihk =>
    have hy2 : y ^ (k + 2) = y ^ (k + 1) * y := by rw [pow_succ]
    have hxy1 : conjAd x y = κ • z := by rw [conjAd_apply, hxy]
    have hyzpow : y ^ (k + 1) * z = z * y ^ (k + 1) := (hyz.pow_left (k + 1)).eq
    have t1 : conjAd x (y ^ (k + 1)) * y
        = (((k + 1 : ℕ) : ℂ) * κ) • (z * y ^ (k + 1)) := by
      rw [ihk, smul_mul_assoc, mul_assoc]
      have hyk : y ^ k * y = y ^ (k + 1) := (pow_succ y k).symm
      rw [hyk]
    have t2 : y ^ (k + 1) * (κ • z)
        = ((1 : ℂ) * κ) • (z * y ^ (k + 1)) := by
      rw [Algebra.mul_smul_comm, hyzpow, one_mul]
    rw [hy2, conjAd_mul x (y ^ (k + 1)) y, t1, hxy1, t2, ← add_smul]
    congr 1
    push_cast
    ring

private theorem conjAd_pow_twoStep (hxy : x * y - y * x = κ • z) (hxz : Commute x z)
    (hyz : Commute y z) (k : ℕ) :
    (conjAd x ^ k) (y ^ k) = ((Nat.factorial k : ℂ) * κ ^ k) • z ^ k := by
  have hzleft : ∀ (m : ℕ) (W : Module.End ℂ M),
      (conjAd x ^ m) (z * W) = z * (conjAd x ^ m) W := by
    intro m
    induction m with
    | zero => simp
    | succ m ihm =>
      intro W
      have hxz0 : conjAd x z = 0 := by rw [conjAd_apply, sub_eq_zero.mpr hxz.eq]
      rw [pow_succ', Module.End.mul_apply, ihm, conjAd_mul, hxz0, zero_mul, zero_add,
        ← Module.End.mul_apply, ← pow_succ']
  induction k with
  | zero => simp
  | succ k ihk =>
    have e1 : (conjAd x ^ (k + 1)) (y ^ (k + 1))
        = (conjAd x ^ k) ((conjAd x) (y ^ (k + 1))) := by
      rw [pow_succ, Module.End.mul_apply]
    have e2 : (conjAd x) (y ^ (k + 1))
        = (((k + 1 : ℕ) : ℂ) * κ) • (z * y ^ k) := conjAd_twoStep_step hxy hyz k
    have e3 : (conjAd x ^ k) ((((k + 1 : ℕ) : ℂ) * κ) • (z * y ^ k))
        = (((k + 1 : ℕ) : ℂ) * κ) • ((conjAd x ^ k) (z * y ^ k)) := map_smul _ _ _
    have e4 : (conjAd x ^ k) (z * y ^ k) = z * ((conjAd x ^ k) (y ^ k)) :=
      hzleft k (y ^ k)
    have e5 : z * (((Nat.factorial k : ℂ) * κ ^ k) • z ^ k)
        = ((Nat.factorial k : ℂ) * κ ^ k) • z ^ (k + 1) := by
      rw [Algebra.mul_smul_comm, ← pow_succ']
    have ecoef : (((k + 1 : ℕ) : ℂ) * κ) * ((Nat.factorial k : ℂ) * κ ^ k)
        = ((Nat.factorial (k + 1) : ℂ) * κ ^ (k + 1)) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
      push_cast
      ring
    have e6 : ((((k + 1 : ℕ) : ℂ) * κ)
          • (((Nat.factorial k : ℂ) * κ ^ k) • z ^ (k + 1)))
        = ((Nat.factorial (k + 1) : ℂ) * κ ^ (k + 1)) • z ^ (k + 1) := by
      rw [smul_smul, ecoef]
    rw [e1, e2, e3, e4, ihk, e5, e6]

/-- Paper Lemma 3.5 (`lem:two-step-commutator-local-nilpotence`): if
`[x, y] = κ z` with `κ ≠ 0`, `[x, z] = [y, z] = 0`, and `x`, `y` are pointwise
locally nilpotent, then `z` is pointwise locally nilpotent. -/
theorem twoStep_locallyNilpotent (hκ : κ ≠ 0)
    (hxy : x * y - y * x = κ • z) (hxz : Commute x z) (hyz : Commute y z)
    (hx : IsLocallyNilpotent x) (hy : IsLocallyNilpotent y) :
    IsLocallyNilpotent z := by
  intro v
  obtain ⟨R, hR⟩ := hx v
  choose g hg using fun (j : ℕ) => hy ((x ^ j) v)
  obtain ⟨N, hyN⟩ : ∃ N : ℕ, ∀ j : ℕ, (y ^ N) ((x ^ j) v) = 0 := by
    refine ⟨(Finset.range R).sup g, fun j => ?_⟩
    by_cases hj : j < R
    · have h1 : g j ≤ (Finset.range R).sup g := Finset.le_sup (Finset.mem_range.mpr hj)
      obtain ⟨m, hm⟩ : ∃ m : ℕ, (Finset.range R).sup g = m + g j :=
        ⟨(Finset.range R).sup g - g j, by omega⟩
      rw [hm, pow_add, Module.End.mul_apply, hg, map_zero]
    · rw [pow_apply_eq_zero_of_le hR j (by omega), map_zero]
  have hkey := conjAd_pow_twoStep hxy hxz hyz N
  have hbinom := conjAd_pow_apply x (y ^ N) N
  have hzero : ((conjAd x ^ N) (y ^ N)) v = 0 := by
    rw [hbinom]
    have happlied : (∑ j ∈ Finset.range (N + 1),
        (((-1 : ℂ) ^ (N - j) * (N.choose j : ℂ)) • (x ^ j * y ^ N * x ^ (N - j)))) v
        = ∑ j ∈ Finset.range (N + 1),
        ((((-1 : ℂ) ^ (N - j) * (N.choose j : ℂ)) • (x ^ j * y ^ N * x ^ (N - j))) v) :=
      map_sum (LinearMap.applyₗ v) _ (Finset.range (N + 1))
    rw [happlied]
    refine Finset.sum_eq_zero (fun j _ => ?_)
    rw [LinearMap.smul_apply, Module.End.mul_apply, Module.End.mul_apply,
      hyN (N - j), map_zero, smul_zero]
  have hv : ((Nat.factorial N : ℂ) * κ ^ N) • ((z ^ N) v) = 0 := by
    rw [← LinearMap.smul_apply, ← hkey]
    exact hzero
  rcases smul_eq_zero.mp hv with h | h
  · exact absurd h (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N))
      (pow_ne_zero N hκ))
  · exact ⟨N, h⟩

end TwoStep

/-! ### The locally nilpotent locus (paper Lemma 3.2) -/

section LieModuleSection

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g V : Type*} [LieRing g] [LieAlgebra ℂ g] [AddCommGroup V] [Module ℂ V]
  [LieRingModule g V] [LieModule ℂ g V]

/-- The pointwise locally nilpotent locus `V_x^ln = {v | ∃ s, xˢ v = 0}` of
the paper, as a `Submodule`; Lemma 3.2 promotes it to a `LieSubmodule`
(`exists_locNil_lieSubmodule`). -/
def locNil (x : g) : Submodule ℂ V where
  carrier := {v | ∃ n : ℕ, ((LieModule.toEnd ℂ g V x) ^ n) v = 0}
  add_mem' {a b} ha hb := by
    obtain ⟨n, hn⟩ := ha
    obtain ⟨m, hm⟩ := hb
    refine ⟨max n m, ?_⟩
    rw [map_add, pow_apply_eq_zero_of_le hn (max n m) (le_max_left n m),
      pow_apply_eq_zero_of_le hm (max n m) (le_max_right n m), add_zero]
  zero_mem' := ⟨0, by simp⟩
  smul_mem' c a ha := by
    obtain ⟨n, hn⟩ := ha
    refine ⟨n, ?_⟩
    rw [map_smul, hn, smul_zero]

theorem mem_locNil_iff {x : g} {v : V} :
    v ∈ locNil x ↔ ∃ n : ℕ, ((LieModule.toEnd ℂ g V x) ^ n) v = 0 := Iff.rfl

/-- Paper Lemma 3.2 (`lem:locally-nilpotent-locus`): the locally nilpotent
locus is stable under the action of `𝔞` whenever `ad x` is pointwise locally
nilpotent.  The proof is the paper's adjoint-binomial identity
`eq:adjoint-binomial` with `L = s + r - 1`: for `a ≥ r` the summand dies since
`(ad x)^a y = 0`, and for `a < r` it dies since `x^(L-a) v = 0`. -/
theorem locNil_stable (x : g)
    (hx : IsLocallyNilpotent ((LieAlgebra.ad ℂ g) x : Module.End ℂ g)) :
    ∀ (y : g) {v : V}, v ∈ locNil x → ((LieModule.toEnd ℂ g V y) v) ∈ locNil x := by
  intro y v ⟨s, hs⟩
  obtain ⟨r, hr⟩ := hx y
  have bridge : ∀ j : ℕ, (conjAd ((LieModule.toEnd ℂ g V x)) ^ j)
      (LieModule.toEnd ℂ g V y)
      = LieModule.toEnd ℂ g V (((LieAlgebra.ad ℂ g) x ^ j) y) := by
    intro j
    induction j with
    | zero => simp
    | succ j ihj =>
      rw [pow_succ', Module.End.mul_apply, ihj, conjAd_apply]
      rw [show ((LieAlgebra.ad ℂ g) x ^ (j + 1)) y
          = ⁅x, (((LieAlgebra.ad ℂ g) x ^ j) y)⁆ from by
          rw [pow_succ', Module.End.mul_apply, LieAlgebra.ad_apply],
        LieHom.map_lie (LieModule.toEnd ℂ g V) x (((LieAlgebra.ad ℂ g) x ^ j) y),
        LieRing.of_associative_ring_bracket]
  refine ⟨s + r - 1, ?_⟩
  have step1 : ((LieModule.toEnd ℂ g V x) ^ (s + r - 1))
      ((LieModule.toEnd ℂ g V y) v)
      = (((LieModule.toEnd ℂ g V x) ^ (s + r - 1)) * LieModule.toEnd ℂ g V y) v :=
    (Module.End.mul_apply _ _ v).symm
  rw [step1, pow_mul_eq_sum]
  have happlied : (∑ j ∈ Finset.range (s + r - 1 + 1),
      (((s + r - 1).choose j : ℂ)
        • ((conjAd (LieModule.toEnd ℂ g V x) ^ j)
          (LieModule.toEnd ℂ g V y) * LieModule.toEnd ℂ g V x ^ (s + r - 1 - j)))) v
      = ∑ j ∈ Finset.range (s + r - 1 + 1),
      ((((s + r - 1).choose j : ℂ)
        • ((conjAd (LieModule.toEnd ℂ g V x) ^ j)
          (LieModule.toEnd ℂ g V y) * LieModule.toEnd ℂ g V x ^ (s + r - 1 - j))) v) :=
    map_sum (LinearMap.applyₗ v) _ (Finset.range (s + r - 1 + 1))
  rw [happlied]
  refine Finset.sum_eq_zero (fun j _ => ?_)
  rw [LinearMap.smul_apply, Module.End.mul_apply, bridge j]
  by_cases hjr : r ≤ j
  · rw [pow_apply_eq_zero_of_le hr j hjr]
    simp
  · rw [pow_apply_eq_zero_of_le hs (s + r - 1 - j) (by omega)]
    simp

/-- Paper Lemma 3.2, packaged: the locus carries a `LieSubmodule` structure. -/
theorem exists_locNil_lieSubmodule (x : g)
    (hx : IsLocallyNilpotent ((LieAlgebra.ad ℂ g) x : Module.End ℂ g)) :
    ∃ S : LieSubmodule ℂ g V,
      ∀ v : V, v ∈ S ↔ ∃ n : ℕ, ((LieModule.toEnd ℂ g V x) ^ n) v = 0 := by
  refine ⟨{ toSubmodule := locNil x
            lie_mem := fun {y v} hv => by
              show ((LieModule.toEnd ℂ g V y) v) ∈ locNil x
              exact locNil_stable x hx y hv }, fun v => Iff.rfl⟩

/-- Paper Theorem 3.3 (`lem:real-root-operator-dichotomy`), first part: on a
simple module, `x` acts either injectively or pointwise locally nilpotently. -/
theorem dichotomy_exists (x : g)
    (hx : IsLocallyNilpotent ((LieAlgebra.ad ℂ g) x : Module.End ℂ g))
    (hsimple : ∀ S : LieSubmodule ℂ g V, S = ⊥ ∨ S = ⊤) :
    Function.Injective (LieModule.toEnd ℂ g V x)
      ∨ IsLocallyNilpotent (LieModule.toEnd ℂ g V x) := by
  by_cases hinj : Function.Injective (LieModule.toEnd ℂ g V x)
  · exact Or.inl hinj
  · right
    obtain ⟨S, hS⟩ := exists_locNil_lieSubmodule (V := V) x hx
    have hker : (LinearMap.ker (LieModule.toEnd ℂ g V x)) ≠ ⊥ := fun h =>
      hinj (LinearMap.ker_eq_bot.mp h)
    obtain ⟨v, hv, hv0⟩ :=
      (Submodule.ne_bot_iff (LinearMap.ker (LieModule.toEnd ℂ g V x))).mp hker
    have hv1 : v ∈ S := (hS v).mpr ⟨1, by rw [pow_one]; exact LinearMap.mem_ker.mp hv⟩
    have hSbot : S ≠ ⊥ := by
      intro h
      rw [h] at hv1
      exact hv0 ((LieSubmodule.mem_bot v).mp hv1)
    rcases hsimple S with h | h
    · exact absurd h hSbot
    · intro w
      have hwS : w ∈ S := by rw [h]; simp
      exact (hS w).mp hwS

/-- Paper Theorem 3.3, second part: on a nonzero module the two alternatives of
the dichotomy are mutually exclusive. -/
theorem dichotomy_exclusive (x : g) (hV : Nontrivial V)
    (hinj : Function.Injective (LieModule.toEnd ℂ g V x))
    (hloc : IsLocallyNilpotent (LieModule.toEnd ℂ g V x)) : False := by
  obtain ⟨a, b, hab⟩ := hV.exists_pair_ne
  have hne : (a ≠ 0 ∨ b ≠ 0) := by
    by_contra hcon
    push_neg at hcon
    exact hab (hcon.1.trans hcon.2.symm)
  rcases hne with hv | hv
  · obtain ⟨n, hn⟩ := hloc a
    exact hv ((injective_pow hinj n).eq_iff.mp (by rw [hn, map_zero]))
  · obtain ⟨n, hn⟩ := hloc b
    exact hv ((injective_pow hinj n).eq_iff.mp (by rw [hn, map_zero]))

end LieModuleSection

end AffDich
