import Std

/-!
# Uniform bounds for noncommuting families of operators

This file isolates the operator argument in Lemma 3.1 and the ordered-word
bound in Proposition 3.2 of the accompanying research note. A word is written
in application order. Its first letter acts first. The hypotheses are the
part of the Lie module laws used below, together with a height function for
one graded family and, in the transfer theorem, the submodule test for
simplicity. Neither the family nor its individual blocks need to be finite.
-/

namespace SupportCheck

universe u v w

/-- A minimal interface. In a Lie representation, br is the Lie bracket,
act is the action on vectors and scale is scalar multiplication. -/
structure Action (K : Type u) (X : Type v) (V : Type w)
    [Zero X] [Zero V] [Add V] where
  br : X → X → X
  act : X → V → V
  scale : K → V → V
  plusZero : (0 : V) + 0 = 0
  actZero : ∀ x, act x 0 = 0
  zeroAct : ∀ v, act 0 v = 0
  actAdd : ∀ x u v, act x (u + v) = act x u + act x v
  scaleZero : ∀ t, scale t 0 = 0
  actScale : ∀ x t v, act x (scale t v) = scale t (act x v)
  comm : ∀ x y v, act x (act y v) = act (br x y) v + act y (act x v)

namespace Action

variable {K : Type u} {X : Type v} {V : Type w}
variable [Zero X] [Zero V] [Add V] (A : Action K X V)

/-- A Lie-invariant linear subspace containing a nonzero vector is everything. -/
def Simple : Prop :=
  ∀ U : V → Prop, U 0 → (∀ v w, U v → U w → U (v + w)) →
  (∀ t v, U v → U (A.scale t v)) → (∀ x v, U v → U (A.act x v)) →
  (∃ u, u ≠ 0 ∧ U u) → ∀ v, U v

def run (xs : List X) (v : V) : V := xs.foldl (fun u x => A.act x u) v

theorem run_cons (x : X) (xs : List X) (v : V) :
    A.run (x :: xs) v = A.run xs (A.act x v) := rfl

theorem run_append (xs ys : List X) (v : V) :
    A.run (xs ++ ys) v = A.run ys (A.run xs v) := by
  simp only [run, List.foldl_append]

theorem run_zero (xs : List X) : A.run xs 0 = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [run_cons, A.actZero, ih]

theorem run_add (xs : List X) (v w : V) :
    A.run xs (v+w) = A.run xs v + A.run xs w := by
  induction xs generalizing v w with
  | nil => rfl
  | cons x xs ih => rw [run_cons, A.actAdd, ih, run_cons, run_cons]

theorem run_scale (xs : List X) (t : K) (v : V) :
    A.run xs (A.scale t v) = A.scale t (A.run xs v) := by
  induction xs generalizing v with
  | nil => rfl
  | cons x xs ih => rw [run_cons, A.actScale, ih, run_cons]

/-- Every word of at least b letters from P annihilates v. -/
def Kills (P : X → Prop) (b : Nat) (v : V) : Prop :=
  ∀ xs : List X, b ≤ xs.length → (∀ x ∈ xs, P x) → A.run xs v = 0

/-- Height of a nonzero iterated bracket strictly drops. For the projected
grading take the maximum remaining string length over the homogeneous
terms of the input. The sum of two different input degrees cannot be
confused here, since every letter of P adds the same projected degree. -/
def Height (P : X → Prop) (c : Nat) : Prop :=
  ∃ h : X → Nat, (∀ y, h y ≤ c) ∧
    ∀ x, P x → ∀ y, A.br x y ≠ 0 → h (A.br x y) < h y

variable {A} {P : X → Prop} {b c : Nat} {v w : V}

theorem kills_zero (A : Action K X V) (P : X → Prop) (b : Nat) :
    A.Kills P b 0 := fun xs _ _ => A.run_zero xs

theorem kills_nil (hv : A.Kills P 0 v) : v = 0 :=
  hv [] (Nat.zero_le _) (by simp)

theorem kills_next (hv : A.Kills P (b+1) v) (x : X) (hx : P x) :
    A.Kills P b (A.act x v) := by
  intro xs hxs hP
  exact hv (x :: xs) (by simpa using hxs) (by simpa using And.intro hx hP)

theorem kills_sum (hv : A.Kills P b v) (hw : A.Kills P b w) : A.Kills P b (v+w) := by
  intro xs hxs hP
  rw [run_add, hv xs hxs hP, hw xs hxs hP, A.plusZero]

/-- One extra operator costs at most c extra letters. -/
theorem push_one (hc : A.Height P c) (hv : A.Kills P b v) (y : X) :
    A.Kills P (b+c) (A.act y v) := by
  obtain ⟨h, top, drop⟩ := hc
  suffices ∀ n b c y v, b+c = n → h y ≤ c → A.Kills P b v →
      A.Kills P n (A.act y v) from this (b+c) b c y v rfl (top y) hv
  intro n
  induction n with
  | zero =>
    intro b c y v he _ hv
    have hb : b = 0 := by omega
    subst b
    rw [kills_nil hv, A.actZero]
    exact A.kills_zero _ _
  | succ n ih =>
    intro b c y v he hy hv
    cases b with
    | zero =>
      rw [kills_nil hv, A.actZero]
      exact A.kills_zero _ _
    | succ b =>
      intro xs hx hP
      cases xs with
      | nil => simp at hx
      | cons x xs =>
        have px : P x := hP x (by simp)
        have pxs : ∀ z ∈ xs, P z := fun z hz => hP z (List.mem_cons_of_mem _ hz)
        have first : A.Kills P n (A.act (A.br x y) v) := by
          by_cases hz : A.br x y = 0
          · rw [hz, A.zeroAct]
            exact A.kills_zero _ _
          · have hd := drop x px y hz
            exact ih (b+1) (c-1) _ _ (by omega) (by omega) hv
        have second : A.Kills P n (A.act y (A.act x v)) :=
          ih b c _ _ (by omega) hy (kills_next hv x px)
        rw [run_cons, A.comm]
        exact kills_sum first second xs (by simpa using hx) pxs

/-- The estimate applies to arbitrary words outside the selected family. -/
theorem push_word (hc : A.Height P c) (hv : A.Kills P b v) (ys : List X) :
    A.Kills P (b + c * ys.length) (A.run ys v) := by
  induction ys generalizing b v with
  | nil => simpa [run] using hv
  | cons y ys ih =>
    rw [run_cons, List.length_cons, Nat.mul_succ]
    have he : b + (c * ys.length + c) = b + c + c * ys.length := by omega
    rw [he]
    exact ih (push_one hc hv y)

/-- A witness from a missing projected neighbour. -/
def Missing (A : Action K X V) (P : X → Prop) : Prop :=
  ∃ u : V, u ≠ 0 ∧ ∀ x, P x → A.act x u = 0

theorem joint_bound (hs : A.Simple) (hc : A.Height P c) (hm : A.Missing P) (v : V) :
    ∃ b : Nat, 0 < b ∧ A.Kills P b v ∧
      ∀ ys : List X, A.Kills P (b + c * ys.length) (A.run ys v) := by
  let U : V → Prop := fun w => ∃ b : Nat, 0 < b ∧ A.Kills P b w
  have h0 : U 0 := ⟨1, Nat.zero_lt_succ _, A.kills_zero _ _⟩
  have hadd : ∀ u w, U u → U w → U (u+w) := by
    rintro u w ⟨a,ha,hu⟩ ⟨b,_,hw⟩
    refine ⟨a+b, by omega, ?_⟩
    intro xs hxs hP
    rw [run_add, hu xs (by omega) hP, hw xs (by omega) hP, A.plusZero]
  have hscale : ∀ t w, U w → U (A.scale t w) := by
    rintro t w ⟨b,hb,hw⟩
    refine ⟨b, hb, ?_⟩
    intro xs hxs hP
    rw [run_scale, hw xs hxs hP, A.scaleZero]
  have hact : ∀ x w, U w → U (A.act x w) := by
    rintro x w ⟨b,hb,hw⟩
    exact ⟨b+c, by omega, push_one hc hw x⟩
  obtain ⟨u, ne, kill⟩ := hm
  have hu : U u := by
    refine ⟨1, Nat.zero_lt_succ _, ?_⟩
    intro xs hxs hP
    cases xs with
    | nil => simp at hxs
    | cons x xs => rw [run_cons, kill x (hP x (by simp)), run_zero]
  obtain ⟨b,hb,hv⟩ := hs U h0 hadd hscale hact ⟨u, ne, hu⟩ v
  exact ⟨b, hb, hv, push_word hc hv⟩

/-- Blocks are listed from left to right in the PBW product. The word is
in application order, so the block for P is appended to the other blocks. -/
def Blocks : List (X → Prop) → List X → Prop
  | [], xs => xs = []
  | P :: ps, xs => ∃ ys zs, Blocks ps ys ∧ (∀ x ∈ zs, P x) ∧ xs = ys ++ zs

/-- The ordered-word estimate from the proof of Proposition 3.2.
No finiteness of any intermediate space of vectors is assumed. -/
theorem bounded_blocks (hs : A.Simple) (ps : List (X → Prop))
    (hyp : ∀ P ∈ ps, A.Missing P ∧ ∃ c, A.Height P c) (v : V) :
    ∃ N : Nat, ∀ xs : List X, Blocks ps xs → A.run xs v ≠ 0 → xs.length ≤ N := by
  induction ps with
  | nil =>
    refine ⟨0, ?_⟩
    intro xs he _
    change xs = [] at he
    simp [he]
  | cons P ps ih =>
    obtain ⟨hm,c,hc⟩ := hyp P (by simp)
    obtain ⟨b,_,_,hw⟩ := joint_bound hs hc hm v
    obtain ⟨m, hb⟩ := ih (fun Q hQ => hyp Q (List.mem_cons_of_mem _ hQ))
    refine ⟨m + (b + c*m - 1), ?_⟩
    intro xs he hne
    obtain ⟨ys,zs,hys,hzs,rfl⟩ := he
    rw [run_append] at hne
    have alive : A.run ys v ≠ 0 := by
      intro h
      exact hne (by rw [h, run_zero])
    have hlen := hb ys hys alive
    have hmul := Nat.mul_le_mul_left c hlen
    have hshort : zs.length < b + c * ys.length := by
      exact Nat.lt_of_not_ge (fun h => hne (hw ys zs h hzs))
    rw [List.length_append]
    omega

/-- A bounded integral grade which strictly increases on nonzero brackets
provides the required height. On inhomogeneous inputs use the least grade
of a component and assign any value in the interval to zero. -/
theorem height_of_grades (grade : X → Int) (R : Nat)
    (bounded : ∀ y, -(R : Int) ≤ grade y ∧ grade y ≤ R)
    (rises : ∀ x, P x → ∀ y, A.br x y ≠ 0 → grade y < grade (A.br x y)) :
    A.Height P (2*R) := by
  refine ⟨fun y => ((R : Int) - grade y).toNat, ?_, ?_⟩
  · intro y
    have := bounded y
    dsimp only
    omega
  · intro x hx y hy
    have := bounded (A.br x y)
    have := rises x hx y hy
    dsimp only
    omega

end Action

namespace Projection

variable {K : Type u} {X : Type v} {V : Type w}
variable [Zero X] [Zero V] [Add V] {A : Action K X V}
variable {W D : Type} {step : W → D → W} {deg : X → D} {atWt : V → W → Prop}

/-- Projected weights of nonzero vectors. Zero is allowed in all weight
spaces, as in the usual grading convention. -/
def Supported (atWt : V → W → Prop) (p : W) : Prop := ∃ u : V, u ≠ 0 ∧ atWt u p

def Graded (A : Action K X V) (step : W → D → W) (deg : X → D)
    (atWt : V → W → Prop) : Prop :=
  ∀ x v p, atWt v p → atWt (A.act x v) (step p (deg x))

/-- A finite list containing every endpoint of up to n allowed steps. -/
def ball (step : W → D → W) (letters : List D) : Nat → W → List W
  | 0, p => [p]
  | n+1, p => p :: letters.flatMap (fun a => ball step letters n (step p a))

theorem ball_mem {letters : List D} (as : List D) (p : W) (n : Nat)
    (small : as.length ≤ n) (alphabet : ∀ a ∈ as, a ∈ letters) :
    as.foldl step p ∈ ball step letters n p := by
  induction n generalizing as p with
  | zero =>
    have he := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero small)
    simp [he, ball]
  | succ n ih =>
    cases as with
    | nil => simp [ball]
    | cons a as =>
      rw [List.foldl_cons, ball]
      apply List.mem_cons_of_mem
      apply List.mem_flatMap.mpr
      exact ⟨a, alphabet a (by simp), ih as (step p a) (by simpa using small)
        (fun d hd => alphabet d (List.mem_cons_of_mem _ hd))⟩

theorem graded_word (hg : Graded A step deg atWt) {v : V} {p : W} (hv : atWt v p)
    (xs : List X) : atWt (A.run xs v) ((xs.map deg).foldl step p) := by
  induction xs generalizing v p with
  | nil => exact hv
  | cons x xs ih =>
    rw [Action.run_cons, List.map_cons, List.foldl_cons]
    exact ih (hg x v p hv)

theorem missing_family (hg : Graded A step deg atWt) {P : X → Prop}
    (hole : ∃ p, Supported atWt p ∧ ∀ x, P x → ¬ Supported atWt (step p (deg x))) :
    A.Missing P := by
  obtain ⟨p,⟨u,hu,wu⟩,empty⟩ := hole
  refine ⟨u, hu, ?_⟩
  intro x hx
  exact Classical.byContradiction (fun ne => empty x hx ⟨A.act x u, ne, hg x u p wu⟩)

/-- In this statement the letters X are *homogeneous* operators. Simplicity
and the action identities are required only for this generating family
(closed under the bracket, with zero included). The last argument 'pbw'
is the existence of a surviving ordered homogeneous word for each weight.
It is not a formalization of the PBW theorem itself. J may include the
zero direction. Iterated translations correspond to adding the monoid. -/
theorem finite_generators (hs : A.Simple) (hg : Graded A step deg atWt)
    {v : V} {p : W} (hv : atWt v p) (letters : List D) (letters_all : ∀ x, deg x ∈ letters)
    (J : D → Prop) (ps : List (X → Prop))
    (holes : ∀ P ∈ ps, ∃ q, Supported atWt q ∧
       ∀ x, P x → ¬ Supported atWt (step q (deg x)))
    (heights : ∀ P ∈ ps, ∃ c, A.Height P c)
    (preserve : ∀ q, Supported atWt q → ∀ d, J d → Supported atWt (step q d))
    (pbw : ∀ q, Supported atWt q → ∃ xs ys : List X,
      Action.Blocks ps xs ∧ (∀ y ∈ ys, J (deg y)) ∧ A.run (xs ++ ys) v ≠ 0 ∧
      q = ((xs ++ ys).map deg).foldl step p) :
    ∃ F : List W, (∀ a ∈ F, Supported atWt a) ∧
      ∀ q, Supported atWt q ↔ ∃ a ∈ F, ∃ ds : List D,
        (∀ d ∈ ds, J d) ∧ q = ds.foldl step a := by
  classical
  obtain ⟨N, hN⟩ := Action.bounded_blocks hs ps
    (fun P hP => ⟨missing_family hg (holes P hP), heights P hP⟩) v
  let F := (ball step letters N p).filter (fun w => decide (Supported atWt w))
  have good : ∀ a ∈ F, Supported atWt a := by
    intro a ha
    exact of_decide_eq_true (List.mem_filter.mp ha).2
  refine ⟨F, good, ?_⟩
  intro q
  constructor
  · intro hq
    obtain ⟨xs,ys,hxs,hys,ne,rfl⟩ := pbw q hq
    have alive : A.run xs v ≠ 0 := by
      intro he
      exact ne (by rw [Action.run_append, he, Action.run_zero])
    have short := hN xs hxs alive
    have start : Supported atWt ((xs.map deg).foldl step p) :=
      ⟨A.run xs v, alive, graded_word hg hv xs⟩
    refine ⟨(xs.map deg).foldl step p, List.mem_filter.mpr ⟨?_, decide_eq_true start⟩,
      ys.map deg, ?_, ?_⟩
    · apply ball_mem _ _ _ (by simpa using short)
      intro a ha
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
      exact letters_all x
    · intro d hd
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
      exact hys x hx
    · rw [List.map_append, List.foldl_append]
  · rintro ⟨a,ha,ds,hds,rfl⟩
    have h0 := good a ha
    clear ha
    induction ds generalizing a with
    | nil => exact h0
    | cons d ds ih =>
      rw [List.foldl_cons]
      exact ih (step a d) (fun z hz => hds z (List.mem_cons_of_mem _ hz))
        (preserve a h0 d (hds d (by simp)))
end Projection
end SupportCheck
