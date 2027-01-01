module

public import Derivations.Opposite

@[expose] public section

/-! Entry 2 weighs patterns of yes and no. A list of yes/no questions (`Opposite.Question`) read at
a consistent inference has a pattern, and so it has a weight. `Given` says that a list has the same
weight at every consistent inference. In `twice S` each consistent inference of S occurs with two
marks, which the yes/no questions may read, and when S has a consistent inference `Given` in
`twice S` is equivalent to equal weights (`twice_iff`). The hypothesis `S.MU` supplies existence. The equal-weight conclusion uses
invariance of the weight under the choice of consistent inference. -/
namespace Physics.Weights
noncomputable section
open Foundation.Root Dynamics.OneStructure BinaryComparison Entailment
open Physics.Opposite (Question answers)
open scoped Matrix
universe u v
variable {L : Type u} {G : Type v} (S : Consequence L G) {n d : ℕ}

/-- The weight w of the answers is a function of the hypothesis `S.MU` and of the list of questions.
The inference a at which the answers are read enters this function only as a proof of `S.MU`. -/
def Given (w : (Fin n → Bool) → ℝ) : Prop :=
  ∃ W : S.MU → (Fin n → Question S) → ℝ, ∀ a (ha : S.CI a) T, W ⟨a,ha⟩ T = w (answers a T)

/-- Equivalently, every list of questions has the same weight at any two consistent inferences. -/
theorem given_iff (w : (Fin n → Bool) → ℝ) : Given S w ↔
    ∀ a b, S.CI a → S.CI b → ∀ T : Fin n → Question S, w (answers a T) = w (answers b T) :=
  ⟨fun ⟨_,h⟩ a b ha hb T => (h a ha T).symm.trans (h b hb T),
    fun h => ⟨fun m T => w (answers m.choose T),fun a ha T => h _ a (Exists.choose_spec _) ha T⟩⟩

/-- If the hypothesis gives the consistent inference as data, the same clause holds for all
weights. -/
theorem carried (w : (Fin n → Bool) → ℝ) : ∃ W : {a // S.CI a} → (Fin n → Question S) → ℝ,
    ∀ a (ha : S.CI a) T, W ⟨a,ha⟩ T = w (answers a T) :=
  ⟨fun a T => w (answers a.1 T),fun _ _ _ => rfl⟩

variable {S} in
/-- At two different consistent inferences one list of questions can have any two patterns of
answers. -/
theorem both {a b : G × L} (ha : S.CI a) (hb : S.CI b) (ne : a ≠ b) (f g : Fin n → Bool) :
    ∃ T : Fin n → Question S, answers a T = f ∧ answers b T = g :=
  ⟨fun i => ⟨fun x l => ((x,l) = a ∧ f i = true) ∨ ((x,l) = b ∧ g i = true),fun x l h =>
    h.elim (fun e => e.1 ▸ ha) (fun e => e.1 ▸ hb)⟩,
    funext fun i => by simp [answers, ne],funext fun i => by simp [answers, Ne.symm ne]⟩

variable {S} in
/-- Let W give the weight of a list from `S.MU` and the list. Suppose that at each of two consistent
inferences the weight can be read from the answers, by tables p and q that may differ. Then p and q
are one and the same constant. -/
theorem constant {a b : G × L} (ha : S.CI a) (hb : S.CI b) (ne : a ≠ b)
    (W : S.MU → (Fin n → Question S) → ℝ) {p q : (Fin n → Bool) → ℝ}
    (hp : ∀ T, W ⟨a,ha⟩ T = p (answers a T)) (hq : ∀ T, W ⟨b,hb⟩ T = q (answers b T)) (f g) :
    p f = q g := by
  obtain ⟨T,rfl,rfl⟩ := both ha hb ne f g
  exact (hp T).symm.trans (hq T)

/-- If S has at most one consistent inference, the clause on S holds for all weights. It is
therefore also stated for S with marks (`twice_complete`) and for every system (`every_complete`).
-/
theorem alone {a : G × L} (h : ∀ b, S.CI b → b = a) (w : (Fin n → Bool) → ℝ) : Given S w :=
  (given_iff S w).mpr fun x y hx hy T => by rw [h x hx, h y hy]

/-- S with one of two marks on each context. Neither predicate reads the mark, so every consistent
inference of S occurs twice. -/
def twice : Consequence L (G × Bool) := ⟨fun g => S.consistent g.1,fun g l => S.valid g.1 l⟩

/-- The six steps with the assembly equations have the same solutions for S with marks as for S. -/
theorem twice_run (y) : run (twice S) y ↔ run S y := by
  have e : source (twice S) = source S := by
    funext n f
    exact propext ⟨fun ⟨g,c,T,ok,bits⟩ =>
        ⟨g.1,c,fun i x l => T i (x,g.2) l,fun i x l h => ok i (x,g.2) l h,bits⟩,
      fun ⟨g,c,T,ok,bits⟩ => ⟨(g,true),c,fun i x l => T i x.1 l,fun i x l h => ok i x.1 l h,bits⟩⟩
  rw [run, run, e]

/-- A question about S, asked in `twice S`. It does not read the mark. -/
def plain (T : Question S) : Question (twice S) :=
  ⟨fun g l => T.val g.1 l,fun g l h => T.2 g.1 l h⟩

/-- If S has only one consistent inference and the questions do not read the marks, a list has the
same weight at all consistent inferences of `twice S`, for all weights. -/
theorem unmarked {a : G × L} (h : ∀ b, S.CI b → b = a) (w : (Fin n → Bool) → ℝ) (x y)
    (hx : (twice S).CI x) (hy : (twice S).CI y) (T : Fin n → Question S) :
    w (answers x fun i => plain S (T i)) = w (answers y fun i => plain S (T i)) :=
  congrArg (fun z : G × L => w (answers z T))
    ((h (x.1.1,x.2) hx).trans (h (y.1.1,y.2) hy).symm)

/-- With two different consistent inferences in S, the clause holds exactly for equal weights. -/
theorem two_iff {a b : G × L} (ha : S.CI a) (hb : S.CI b) (ne : a ≠ b) (w : (Fin n → Bool) → ℝ) :
    Given S w ↔ ∀ f g, w f = w g :=
  ⟨fun ⟨W,h⟩ => constant ha hb ne W (h a ha) (h b hb),
    fun h => (given_iff S w).mpr fun _ _ _ _ _ => h _ _⟩

/-- If S has a consistent inference, the clause on S with marks holds exactly for equal weights. -/
theorem twice_iff (m : S.MU) (w : (Fin n → Bool) → ℝ) : Given (twice S) w ↔ ∀ f g, w f = w g :=
  let ⟨⟨g,l⟩,h⟩ := m
  two_iff (twice S) (a := ((g,true),l)) (b := ((g,false),l)) h h (by simp) w

/-- The clause for every system at two given universe levels holds exactly for equal weights. No
system is assumed to have a consistent inference. -/
theorem every_iff (w : (Fin n → Bool) → ℝ) :
    (∀ (L : Type u) (G : Type v) (S : Consequence L G), Given S w) ↔ ∀ f g, w f = w g := by
  let one : Consequence PUnit.{u+1} PUnit.{v+1} := ⟨fun _ => True,fun _ _ => True⟩
  exact ⟨fun h => (twice_iff one ⟨(⟨⟩,⟨⟩),⟨⟩,⟨⟩⟩ w).mp (h _ _ _),
    fun h _ _ S => (given_iff S w).mpr fun _ _ _ _ _ => h _ _⟩

/-- With total one, equal weights are the weights invariant under reversed answers. -/
theorem balanced_iff (w : (Fin (d+3) → Bool) → ℝ) :
    (∑ f, w f) = 1 ∧ (∀ f g, w f = w g) ↔ Score.Balanced w := by
  refine and_congr_right fun _ => ⟨fun h _ _ => h _ _,fun h f g => ?_⟩
  rw [← h (fun i => xor (f i) (g i)) g]
  simp

/-! ### The six steps with this clause -/

/-- A condition on the weights at every width. -/
abbrev Test := ∀ d, ((Fin (d+3) → Bool) → ℝ) → Prop

/-- `Score.Matches` with the weights given by Q. The total one and the clauses on the loss, the
pairing and the scores are the same. -/
def matchesWith (Q : Test) (p : M d × M d) (w : (Fin (d+3) → Bool) → ℝ) (loss : ℝ → ℝ) (c : ℝ) :=
  ((∑ f, w f) = 1 ∧ Q d w) ∧ loss 1 + loss (-1) = 2 ∧
  (∃ B : (Fin (d+3) → ℝ) → (Fin (d+3) → ℝ) → ℝ, (∀ x y, B x y = B y x) ∧
    (∀ x y z, B (x+y) z = B x z + B y z) ∧ (∀ t : ℝ, ∀ x y, B (t • x) y = t * B x y) ∧
    (∀ x, B x x = Score.cost w loss x) ∧ ∀ i j, p.1 i j = B (label i) (label j)) ∧
  AtTheRecord.Complete (Score.shifted w loss c) (fun x => p.2 *ᵥ x)

/-- The six steps of `Entailment.step` with the weights in step 2 given by Q. -/
def stepWith (Q : Test) (h : ℝ) : Node → Trial → Prop
  | .scores, x => ∀ d, ∃ w loss c, (∀ f, w f ≠ 0 → f ∈ (x .words : Words) (d+3)) ∧
      matchesWith Q ((x .scores : Pairs) d) w loss c
  | i, x => step (source S) h i x

/-- `Entailment.run` with the weights in step 2 given by Q. -/
def runWith (Q : Test) (y : (ℝ → Trial) × AllScales) : Prop :=
  (∀ h i, stepWith S Q h i (y.1 h)) ∧ Assembles y.1 y.2

/-- Whatever the condition Q on the weights is, the six steps have a solution only if S has a
consistent inference. Otherwise entry 1 has only the pattern of all noes, and more than two inputs
have the same scores. -/
theorem live {Q : Test} {y} (q : runWith S Q y) : S.MU := by
  by_contra m
  obtain ⟨w,loss,c,mem,_,_,_,k⟩ := q.1 0 .scores 0
  have off (f) (z : w f ≠ 0) (i) : f i = false := by
    obtain ⟨g,l,T,ok,bits⟩ := (q.1 0 .words _ f).mp (mem f z)
    by_contra b
    exact m ⟨_,ok i g l ((bits i).mp (by simpa using b))⟩
  have same (k : Fin (0+3)) : Score.shifted w loss c (label k) = Score.shifted w loss c (label 0) := by
    funext i
    unfold Score.shifted Score.cost
    refine Finset.sum_congr rfl fun f _ => ?_
    by_cases z : w f = 0
    · simp [z]
    · simp [Dynamics.Opening.sign, off f z, label, Finset.sum_add_distrib]
  have ne {i j : Fin (0+3)} (e : i ≠ j) : label i ≠ label j :=
    fun k => by simpa [label, e] using congrFun k i
  have img (i : Fin (0+3)) (hi : i ≠ 0) := ((k _ _).mp ⟨_,same i,rfl⟩).resolve_left (ne hi)
  exact ne (i := 1) (j := 2) (by decide) ((img 1 (by decide)).trans (img 2 (by decide)).symm)

/-- Suppose that Q holds exactly for equal weights when S has a consistent inference. Then the
solutions with Q in step 2 are those of the main theorem. -/
theorem complete (Q : Test) (e : S.MU → ∀ d w, Q d w ↔ ∀ f g, w f = w g) (y) :
    runWith S Q y ↔ S.MU ∧ y = (values, determinedLaw) := by
  have same (m : S.MU) : runWith S Q y ↔ run S y := and_congr_left' <| forall₂_congr fun h i => by
    cases i with
    | scores => exact forall_congr' fun d => exists₃_congr fun w loss c => and_congr_right' <|
        and_congr_left' <| (and_congr_right' (e m d w)).trans (balanced_iff w)
    | _ => exact Iff.rfl
  rw [← (Physics.determination.entailment S).complete y]
  exact ⟨fun q => (same (live S q)).mp q,
    fun q => (same (((Physics.determination.entailment S).complete y).mp q).1).mpr q⟩

/-- In step 2 let the weight of a list of yes/no questions about S with marks be a function of the
hypothesis and the list, and keep the other clauses. Then for every system S the solutions are those
of the main theorem. -/
theorem twice_complete (y) : runWith S (fun _ => Given (twice S)) y ↔
    S.MU ∧ y = (values, determinedLaw) :=
  complete S _ (fun m _ => twice_iff S m) y

/-- The marks are not needed if S has two different consistent inferences whenever it has one. -/
theorem own_complete (two : S.MU → ∃ a b, S.CI a ∧ S.CI b ∧ a ≠ b) (y) :
    runWith S (fun _ => Given S) y ↔ S.MU ∧ y = (values, determinedLaw) :=
  complete S _ (fun m _ => let ⟨_,_,ha,hb,ne⟩ := two m; two_iff S ha hb ne) y

/-- The marks are not needed either if the clause is asked in every system at the universe levels
of S. -/
theorem every_complete (y) :
    runWith S (fun _ w => ∀ (L : Type u) (G : Type v) (S : Consequence L G), Given S w) y ↔
      S.MU ∧ y = (values, determinedLaw) :=
  complete S _ (fun _ _ => every_iff) y

end
end Physics.Weights
