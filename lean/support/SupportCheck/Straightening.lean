import SupportCheck.JointPBW

/-!
# Surviving ordered words

We only need ordered spanning at one weight. Choose a shortest word whose
image has nonzero component there. Any adjacent swap preserves this component
up to the image of a shorter word, so every permutation still works. This is
a proof of the required consequence of PBW with no PBW hypothesis. The
letters are homogeneous Lie algebra elements, including zero.
-/

namespace SupportCheck

universe u v w

namespace Action

variable {K : Type u} {X : Type v} {V : Type w}
variable [Zero X] [Zero V] [Add V] {A : Action K X V}

omit [Zero X] in
/-- Reorder a word into a prescribed finite list of blocks. -/
theorem group_blocks (ps : List (X → Prop)) (xs : List X)
    (cover : ∀ x ∈ xs, ∃ P ∈ ps, P x) :
    ∃ ys, xs.Perm ys ∧ Blocks ps ys := by
  classical
  induction ps generalizing xs with
  | nil =>
    cases xs with
    | nil => exact ⟨[], List.Perm.nil, rfl⟩
    | cons x xs =>
      obtain ⟨P, hp, _⟩ := cover x (by simp)
      simp at hp
  | cons P ps ih =>
    let test : X → Bool := fun x => decide (¬ P x)
    let inner := xs.filter test
    let outer := xs.filter (fun x => !test x)
    have cin : ∀ x ∈ inner, ∃ Q ∈ ps, Q x := by
      intro x hx
      obtain ⟨mem,hn⟩ := List.mem_filter.mp hx
      have hnot : ¬ P x := of_decide_eq_true hn
      obtain ⟨Q,hQ,hxQ⟩ := cover x mem
      rcases List.mem_cons.mp hQ with rfl | h
      · exact False.elim (hnot hxQ)
      · exact ⟨Q,h,hxQ⟩
    have cout : ∀ x ∈ outer, P x := by
      intro x hx
      have hn := (List.mem_filter.mp hx).2
      simpa [test] using hn
    obtain ⟨ys,hperm,hb⟩ := ih inner cin
    exact ⟨ys ++ outer, (List.filter_append_perm test xs).symm.trans
      (hperm.append_right outer), ys, outer, hb, cout, rfl⟩

/-- A nonzero component can be detected by a predicate. We use precisely
the properties of a nonzero projection needed for the proof. -/
structure Detector (A : Action K X V) (D : V → Prop) : Prop where
  noZero : ¬ D 0
  add : ∀ a b, D (a + b) → D a ∨ D b
  scale : ∀ t a, D (A.scale t a) → D a

theorem detect_word {v : V} (hs : A.Simple) (ne : v ≠ 0)
    {D : V → Prop} (hd : A.Detector D) (occ : ∃ w, D w) :
    ∃ xs, D (A.run xs v) := by
  apply Classical.byContradiction
  intro no
  let U : V → Prop := fun w => ∀ xs : List X, ¬ D (A.run xs w)
  have hu : U v := fun xs h => no ⟨xs,h⟩
  have hz : U 0 := by
    intro xs
    rw [run_zero]
    exact hd.noZero
  have hplus : ∀ a b, U a → U b → U (a+b) := by
    intro a b ha hb xs hit
    rw [run_add] at hit
    exact (hd.add _ _ hit).elim (ha xs) (hb xs)
  have hscale : ∀ t w, U w → U (A.scale t w) := by
    intro t w hw xs hit
    rw [run_scale] at hit
    exact hw xs (hd.scale _ _ hit)
  have hact : ∀ x w, U w → U (A.act x w) := fun x w hw xs => hw (x::xs)
  obtain ⟨w,hw⟩ := occ
  exact hs U hz hplus hscale hact ⟨v, ne, hu⟩ w [] hw

omit [Zero X] in
theorem shortest {F : List X → Prop} (exists_word : ∃ xs, F xs) :
    ∃ xs, F xs ∧ ∀ ys, ys.length < xs.length → ¬ F ys := by
  obtain ⟨xs,hxs⟩ := exists_word
  suffices ∀ n, ∀ as : List X, as.length = n → F as →
      ∃ zs, F zs ∧ ∀ ys, ys.length < zs.length → ¬ F ys from this xs.length xs rfl hxs
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro as len h
    by_cases hp : ∃ ys : List X, ys.length < n ∧ F ys
    · obtain ⟨ys,lt,hy⟩ := hp
      exact ih ys.length lt ys rfl hy
    · exact ⟨as,h,fun ys hy hfy => hp ⟨ys,by omega,hfy⟩⟩

theorem reorder_shortest {D : V → Prop} (hd : A.Detector D) (v : V)
    {xs ys : List X} (hp : xs.Perm ys) (pre : List X)
    (hit : D (A.run (pre ++ xs) v))
    (short : ∀ zs : List X, zs.length < (pre ++ xs).length → ¬ D (A.run zs v)) :
    D (A.run (pre ++ ys) v) := by
  induction hp generalizing pre with
  | nil => exact hit
  | cons x _ ih =>
    rw [List.append_cons] at hit short ⊢
    exact ih _ hit short
  | swap x y xs =>
    have no := short (pre ++ A.br x y :: xs) (by simp)
    rw [run_append, run_cons] at no
    rw [run_append, run_cons, run_cons, A.comm, run_add] at hit
    rw [run_append, run_cons, run_cons]
    exact (hd.add _ _ hit).resolve_left no
  | trans h₁ _ ih₁ ih₂ =>
    exact ih₂ pre (ih₁ pre hit short) (fun zs lt => short zs (by
      simpa only [List.length_append, h₁.length_eq] using lt))

theorem detect_blocks {v : V} (hs : A.Simple) (ne : v ≠ 0)
    {D : V → Prop} (hd : A.Detector D) (occ : ∃ w, D w)
    (ps : List (X → Prop)) (cover : ∀ x, ∃ P ∈ ps, P x) :
    ∃ xs, Blocks ps xs ∧ D (A.run xs v) := by
  obtain ⟨xs,hxs,hmin⟩ := shortest (detect_word hs ne hd occ)
  obtain ⟨ys,hperm,hb⟩ := group_blocks ps xs (fun x _ => cover x)
  exact ⟨ys,hb,reorder_shortest hd v hperm [] hxs hmin⟩

end Action

namespace Projection

variable {K : Type u} {X : Type v} {V : Type w} [Zero X] [Zero V] [Add V]
variable {A : Action K X V} {W D : Type} {step : W → D → W} {deg : X → D}
variable {atWt : V → W → Prop}

/-- Abstract finite-generation theorem for the projected support. 'detect'
is nonvanishing of a weight component, whereas 'atWt' is membership in a
single weight space. 'J' includes the zero shift. The exceptional families
are given by any finite cover of the remaining letters with a missing
neighbour and a bounded strictly increasing grading on nonzero brackets. -/
theorem projected_support
    (hs : A.Simple) (hg : Graded A step deg atWt)
    {v : V} {p : W} (ne : v ≠ 0) (hv : atWt v p)
    (detect : W → V → Prop)
    (det : ∀ q, A.Detector (detect q))
    (existsAt : ∀ q, Supported atWt q → ∃ w, detect q w)
    (unique : ∀ q w a, detect q w → atWt w a → q = a)
    (letters : List D) (letters_all : ∀ x, deg x ∈ letters)
    (J : D → Prop) (ps : List (X → Prop))
    (cover : ∀ x, J (deg x) ∨ ∃ P ∈ ps, P x)
    (holes : ∀ P ∈ ps, ∃ q, Supported atWt q ∧
        ∀ x, P x → ¬ Supported atWt (step q (deg x)))
    (grades : ∀ P ∈ ps, ∃ (g : X → Int) (R : Nat),
        (∀ y, -(R : Int) ≤ g y ∧ g y ≤ R) ∧
        ∀ x, P x → ∀ y, A.br x y ≠ 0 → g y < g (A.br x y))
    (preserve : ∀ q, Supported atWt q → ∀ d, J d → Supported atWt (step q d)) :
    ∃ F : List W, F ≠ [] ∧ (∀ a ∈ F, Supported atWt a) ∧
      ∀ q, Supported atWt q ↔ ∃ a ∈ F, ∃ ds : List D,
        (∀ d ∈ ds, J d) ∧ q = ds.foldl step a := by
  have heights : ∀ P ∈ ps, ∃ c, A.Height P c := by
    intro P hP
    obtain ⟨g,R,bd,inc⟩ := grades P hP
    exact ⟨2*R, Action.height_of_grades g R bd inc⟩
  let JX := fun x => J (deg x)
  have covers : ∀ x, ∃ P ∈ JX :: ps, P x := by
    intro x
    rcases cover x with pos | ⟨P,hP,hx⟩
    · exact ⟨JX, List.mem_cons_self, pos⟩
    · exact ⟨P, List.mem_cons_of_mem _ hP, hx⟩
  have ordered : ∀ q, Supported atWt q → ∃ xs ys : List X,
      Action.Blocks ps xs ∧ (∀ y ∈ ys, J (deg y)) ∧ A.run (xs ++ ys) v ≠ 0 ∧
      q = ((xs ++ ys).map deg).foldl step p := by
    intro q hq
    obtain ⟨zs,hb,hit⟩ := Action.detect_blocks hs ne (det q) (existsAt q hq) _ covers
    obtain ⟨xs,ys,hxs,hys,rfl⟩ := hb
    refine ⟨xs,ys,hxs,hys,?_,unique _ _ _ hit (graded_word hg hv _)⟩
    intro h0
    rw [h0] at hit
    exact (det q).noZero hit
  obtain ⟨F,good,hF⟩ := finite_generators hs hg hv letters letters_all J ps
    holes heights preserve ordered
  refine ⟨F, ?_, good, hF⟩
  obtain ⟨a,ha,_⟩ := (hF p).mp ⟨v,ne,hv⟩
  intro empty
  simp [empty] at ha

end Projection

end SupportCheck
