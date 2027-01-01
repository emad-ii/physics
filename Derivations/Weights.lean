module

public import Derivations.Opposite

@[expose] public section

namespace Physics.Weights
noncomputable section
open Foundation.Root Dynamics.OneStructure BinaryComparison Entailment
open Physics.Opposite (Question answers)
open scoped Matrix
universe u v
variable {L : Type u} {G : Type v} (S : Consequence L G) {n d : ℕ}

def Given (w : (Fin n → Bool) → ℝ) : Prop :=
  ∃ W : S.MU → (Fin n → Question S) → ℝ, ∀ a (ha : S.CI a) T, W ⟨a,ha⟩ T = w (answers a T)

theorem given_iff (w : (Fin n → Bool) → ℝ) : Given S w ↔
    ∀ a b, S.CI a → S.CI b → ∀ T : Fin n → Question S, w (answers a T) = w (answers b T) :=
  ⟨fun ⟨_,h⟩ a b ha hb T => (h a ha T).symm.trans (h b hb T),
    fun h => ⟨fun m T => w (answers m.choose T),fun a ha T => h _ a (Exists.choose_spec _) ha T⟩⟩

theorem carried (w : (Fin n → Bool) → ℝ) : ∃ W : {a // S.CI a} → (Fin n → Question S) → ℝ,
    ∀ a (ha : S.CI a) T, W ⟨a,ha⟩ T = w (answers a T) :=
  ⟨fun a T => w (answers a.1 T),fun _ _ _ => rfl⟩

variable {S} in
theorem both {a b : G × L} (ha : S.CI a) (hb : S.CI b) (ne : a ≠ b) (f g : Fin n → Bool) :
    ∃ T : Fin n → Question S, answers a T = f ∧ answers b T = g :=
  ⟨fun i => ⟨fun x l => ((x,l) = a ∧ f i = true) ∨ ((x,l) = b ∧ g i = true),fun x l h =>
    h.elim (fun e => e.1 ▸ ha) (fun e => e.1 ▸ hb)⟩,
    funext fun i => by simp [answers, ne],funext fun i => by simp [answers, Ne.symm ne]⟩

variable {S} in
theorem constant {a b : G × L} (ha : S.CI a) (hb : S.CI b) (ne : a ≠ b)
    (W : S.MU → (Fin n → Question S) → ℝ) {p q : (Fin n → Bool) → ℝ}
    (hp : ∀ T, W ⟨a,ha⟩ T = p (answers a T)) (hq : ∀ T, W ⟨b,hb⟩ T = q (answers b T)) (f g) :
    p f = q g := by
  obtain ⟨T,rfl,rfl⟩ := both ha hb ne f g
  exact (hp T).symm.trans (hq T)

theorem alone {a : G × L} (h : ∀ b, S.CI b → b = a) (w : (Fin n → Bool) → ℝ) : Given S w :=
  (given_iff S w).mpr fun x y hx hy T => by rw [h x hx, h y hy]

def twice : Consequence L (G × Bool) := ⟨fun g => S.consistent g.1,fun g l => S.valid g.1 l⟩

theorem twice_run (y) : run (twice S) y ↔ run S y := by
  have e : source (twice S) = source S := by
    funext n f
    exact propext ⟨fun ⟨g,c,T,ok,bits⟩ =>
        ⟨g.1,c,fun i x l => T i (x,g.2) l,fun i x l h => ok i (x,g.2) l h,bits⟩,
      fun ⟨g,c,T,ok,bits⟩ => ⟨(g,true),c,fun i x l => T i x.1 l,fun i x l h => ok i x.1 l h,bits⟩⟩
  rw [run, run, e]

def plain (T : Question S) : Question (twice S) :=
  ⟨fun g l => T.val g.1 l,fun g l h => T.2 g.1 l h⟩

theorem unmarked {a : G × L} (h : ∀ b, S.CI b → b = a) (w : (Fin n → Bool) → ℝ) (x y)
    (hx : (twice S).CI x) (hy : (twice S).CI y) (T : Fin n → Question S) :
    w (answers x fun i => plain S (T i)) = w (answers y fun i => plain S (T i)) :=
  congrArg (fun z : G × L => w (answers z T))
    ((h (x.1.1,x.2) hx).trans (h (y.1.1,y.2) hy).symm)

theorem two_iff {a b : G × L} (ha : S.CI a) (hb : S.CI b) (ne : a ≠ b) (w : (Fin n → Bool) → ℝ) :
    Given S w ↔ ∀ f g, w f = w g :=
  ⟨fun ⟨W,h⟩ => constant ha hb ne W (h a ha) (h b hb),
    fun h => (given_iff S w).mpr fun _ _ _ _ _ => h _ _⟩

theorem twice_iff (m : S.MU) (w : (Fin n → Bool) → ℝ) : Given (twice S) w ↔ ∀ f g, w f = w g :=
  let ⟨⟨g,l⟩,h⟩ := m
  two_iff (twice S) (a := ((g,true),l)) (b := ((g,false),l)) h h (by simp) w

theorem every_iff (w : (Fin n → Bool) → ℝ) :
    (∀ (L : Type u) (G : Type v) (S : Consequence L G), Given S w) ↔ ∀ f g, w f = w g := by
  let one : Consequence PUnit.{u+1} PUnit.{v+1} := ⟨fun _ => True,fun _ _ => True⟩
  exact ⟨fun h => (twice_iff one ⟨(⟨⟩,⟨⟩),⟨⟩,⟨⟩⟩ w).mp (h _ _ _),
    fun h _ _ S => (given_iff S w).mpr fun _ _ _ _ _ => h _ _⟩

theorem balanced_iff (w : (Fin (d+3) → Bool) → ℝ) :
    (∑ f, w f) = 1 ∧ (∀ f g, w f = w g) ↔ Score.Balanced w := by
  refine and_congr_right fun _ => ⟨fun h _ _ => h _ _,fun h f g => ?_⟩
  rw [← h (fun i => xor (f i) (g i)) g]
  simp


abbrev Test := ∀ d, ((Fin (d+3) → Bool) → ℝ) → Prop

def matchesWith (Q : Test) (p : M d × M d) (w : (Fin (d+3) → Bool) → ℝ) (loss : ℝ → ℝ) (c : ℝ) :=
  ((∑ f, w f) = 1 ∧ Q d w) ∧ loss 1 + loss (-1) = 2 ∧
  (∃ B : (Fin (d+3) → ℝ) → (Fin (d+3) → ℝ) → ℝ, (∀ x y, B x y = B y x) ∧
    (∀ x y z, B (x+y) z = B x z + B y z) ∧ (∀ t : ℝ, ∀ x y, B (t • x) y = t * B x y) ∧
    (∀ x, B x x = Score.cost w loss x) ∧ ∀ i j, p.1 i j = B (label i) (label j)) ∧
  AtTheRecord.Complete (Score.shifted w loss c) (fun x => p.2 *ᵥ x)

def stepWith (Q : Test) (h : ℝ) : Node → Trial → Prop
  | .scores, x => ∀ d, ∃ w loss c, (∀ f, w f ≠ 0 → f ∈ (x .words : Words) (d+3)) ∧
      matchesWith Q ((x .scores : Pairs) d) w loss c
  | i, x => step (source S) h i x

def runWith (Q : Test) (y : (ℝ → Trial) × AllScales) : Prop :=
  (∀ h i, stepWith S Q h i (y.1 h)) ∧ Assembles y.1 y.2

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

theorem twice_complete (y) : runWith S (fun _ => Given (twice S)) y ↔
    S.MU ∧ y = (values, determinedLaw) :=
  complete S _ (fun m _ => twice_iff S m) y

theorem own_complete (two : S.MU → ∃ a b, S.CI a ∧ S.CI b ∧ a ≠ b) (y) :
    runWith S (fun _ => Given S) y ↔ S.MU ∧ y = (values, determinedLaw) :=
  complete S _ (fun m _ => let ⟨_,_,ha,hb,ne⟩ := two m; two_iff S ha hb ne) y

theorem every_complete (y) :
    runWith S (fun _ w => ∀ (L : Type u) (G : Type v) (S : Consequence L G), Given S w) y ↔
      S.MU ∧ y = (values, determinedLaw) :=
  complete S _ (fun _ _ => every_iff) y

end
end Physics.Weights
