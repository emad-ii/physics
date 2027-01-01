module

public import Derivations.Comparison
public import Physics.Cascade.Opening

@[expose] public section

namespace Physics.ScoreComparison
open FieldTheory.Foundation BinaryComparison AtTheRecord Physics.Comparison
open scoped Matrix
noncomputable section
variable {n : ℕ}
abbrev Word (n : ℕ) := Fin n → Bool
open Dynamics.Opening (toggle)

def closedWords (A : Finset (Word n)) : Prop :=
  A.Nonempty ∧ ∀ w ∈ A, ∀ i, toggle i w ∈ A

theorem closed_iff (A : Finset (Word n)) : closedWords A ↔ ∀ w, w ∈ A := by
  constructor
  · rintro ⟨live,move⟩ w
    have reach (s : Finset (Fin n)) : ∃ v ∈ A, ∀ j ∈ s, v j = w j := by
      induction s using Finset.induction_on with
      | empty =>
        obtain ⟨v,hv⟩ := live
        exact ⟨v,hv,by simp⟩
      | @insert i s hi ih =>
        obtain ⟨v,hv,agree⟩ := ih
        by_cases e : v i = w i
        · exact ⟨v,hv,(Finset.forall_mem_insert _ _ _).mpr ⟨e,agree⟩⟩
        refine ⟨toggle i v,move v hv i,(Finset.forall_mem_insert _ _ _).mpr ⟨?_,?_⟩⟩
        · cases h : v i <;> cases t : w i <;> simp_all [toggle]
        · intro j hj
          have ne : j ≠ i := fun eq => hi (eq ▸ hj)
          simp only [toggle,ite_eq_right ne,agree j hj]
    obtain ⟨v,hv,agree⟩ := reach Finset.univ
    exact (show v = w from funext fun j => agree j (Finset.mem_univ j)) ▸ hv
  · exact fun all => ⟨⟨fun _ => false,all _⟩,fun _ _ _ => all _⟩

def point (w : Word n) (v : Word n) : ℝ := if v = w then 1 else 0

theorem back (w : Word n) (i j : Fin n) :
    toggle j (toggle i w) = w ↔ j = i := by
  constructor
  · intro h
    by_contra ne
    have t := congrFun h i
    cases e : w i <;> simp [toggle, Ne.symm ne, e] at t
  · rintro rfl
    funext k
    by_cases h : k = j <;> simp [toggle,h]

variable {d : ℕ}
local notation "I" => Fin (d+3)
local notation "V" => (I → ℝ)
local notation "W" => Word (d+3)

structure Lift (n : ℕ) where
  s : Word n → Fin n → ℝ
  rev : ∀ w i, s w i = s (toggle i w) i
  unit : ∀ w i, s w i * s w i = 1

variable (A : Lift (d+3))

def path (w : W) (i j : I) := A.s w i * A.s (toggle i w) j
def term (x : V) (w v : W) (i j : I) :=
  if toggle j (toggle i w) = v then x i * x j * path A w i j else 0
def amp (x : V) (w v : W) := ∑ i, ∑ j, term A x w v i j
def fourth (x : V) (w : W) := ∑ v, amp A x w v ^ 2
def anti := ∀ (w : W) (i j : I), i ≠ j → path A w i j + path A w j i = 0

theorem diagonal (x : V) (w : W) : amp A x w w = euclidean x x := by
  have self (i : I) : path A w i i = 1 := by
    rw [path,← A.rev,A.unit]
  simp [amp,term,back,self,euclidean]

private theorem commute (w : W) (i j : I) : toggle j (toggle i w) = toggle i (toggle j w) := by
  funext k
  simp only [toggle]
  split_ifs <;> rfl

private theorem inPair (w : W) {i j a b : I} (ne : i ≠ j)
    (h : toggle b (toggle a w) = toggle j (toggle i w)) : i = a ∨ i = b := by
  by_contra! miss
  have e := congrFun h i
  cases k : w i <;> simp [toggle,ne,miss.1,miss.2,k] at e

theorem face (x : V) (w : W) (i j : I) (ne : i ≠ j) :
    amp A x w (toggle j (toggle i w)) =
    x i * x j * (path A w i j + path A w j i) := by
  have piece (a b : I) : term A x w (toggle j (toggle i w)) a b =
      (if a = i then if b = j then x i * x j * path A w i j else 0 else 0) +
      (if a = j then if b = i then x j * x i * path A w j i else 0 else 0) := by
    unfold term
    split
    next h =>
      have k := inPair w ne h
      rw [commute w i j] at h
      have l := inPair w ne.symm h
      have rev := ne.symm
      rcases k with rfl|rfl <;> rcases l with rfl|rfl <;> simp_all
    next h =>
      split
      next ha =>
        subst a
        have nb : b ≠ j := by rintro rfl; exact h rfl
        simp [ne,nb]
      next _ =>
        split
        next ha =>
          subst a
          have nb : b ≠ i := by rintro rfl; exact h (commute _ _ _)
          simp [nb]
        next _ => simp
  simp only [amp,piece,Finset.sum_add_distrib]
  simp
  ring

theorem noLeak (h : anti A) (x : V) (w v : W) (ne : v ≠ w) :
    amp A x w v = 0 := by
  have opp (i j : I) : term A x w v i j = -term A x w v j i := by
    by_cases ij : i = j
    · subst j
      simp [term,(back w i i).mpr rfl,ne.symm]
    rw [term,term,commute w i j,eq_neg_of_add_eq_zero_left (h w i j ij)]
    split <;> ring
  have e : amp A x w v = -amp A x w v := by
    unfold amp
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => opp j i
  linarith

theorem sharp (x : V) (w : W) :
    fourth A x w = euclidean x x ^ 2 ↔ ∀ v, v ≠ w → amp A x w v = 0 := by
  rw [fourth,← Finset.add_sum_erase _ _ (Finset.mem_univ w),diagonal,
    add_eq_left,Finset.sum_eq_zero_iff_of_nonneg (fun v _ => sq_nonneg _)]
  simp

theorem axisValue (k : I) (w : W) :
    fourth A (label k) w = euclidean (label k) (label k) ^ 2 := by
  rw [sharp]
  intro v ne
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  by_cases hi : i = k
  · subst i
    by_cases hj : j = k
    · subst j
      rw [term,(back w k k).mpr rfl,ite_eq_right ne.symm]
    · simp [term,label,hj]
  · simp [term,label,hi]

theorem dense (k i : I) : theta (label k) i ≠ 0 := by
  by_cases h : i = k
  · simp [theta,mean,label,h]
    field_simp
    linarith [(Nat.cast_nonneg (α := ℝ) d)]
  · simp [theta,mean,label,h]
    positivity

theorem reflectionTest (k : I) :
    (∀ w, fourth A (theta (label k)) w = fourth A (label k) w) ↔ anti A := by
  constructor
  · intro test w i j ne
    have t := test w
    rw [axisValue, ← theta_isometry,sharp] at t
    have f := t (toggle j (toggle i w)) (mt (back w i j).mp ne.symm)
    rw [face A _ _ _ _ ne] at f
    exact (mul_eq_zero.mp f).resolve_left (mul_ne_zero (dense k i) (dense k j))
  · intro h w
    rw [axisValue,← theta_isometry,sharp]
    exact noLeak A h _ _

theorem reflectionAll (k : I) :
    (∀ w, fourth A (theta (label k)) w = fourth A (label k) w) ↔
    (∀ (x : V) w, fourth A (theta x) w = fourth A x w) := by
  refine ⟨fun t x w => ?_,fun h w => h (label k) w⟩
  have h := (reflectionTest A k).mp t
  have eq (y : V) := (sharp A y w).mpr (noLeak A h y w)
  rw [eq,eq x,theta_isometry]

theorem reversible (k : I) :
    (∀ w v, amp A (theta (label k)) w v = point w v) ↔ anti A := by
  refine ⟨fun t => (reflectionTest A k).mp fun w => ?_,fun h w v => ?_⟩
  · rw [axisValue,← theta_isometry,sharp]
    intro v ne
    rw [t,point,ite_eq_right ne]
  · by_cases hv : v = w
    · subst v
      rw [diagonal,theta_isometry]
      simp [euclidean,label,point]
    · rw [noLeak A h _ _ _ hv,point,ite_eq_right hv]

def plain (n : ℕ) : Lift n := ⟨fun _ _ => 1,fun _ _ => rfl,fun _ _ => one_mul _⟩

theorem failure (k : I) :
    ¬∀ w, fourth (plain (d+3)) (theta (label k)) w = fourth (plain (d+3)) (label k) w := by
  rw [reflectionTest]
  intro h
  have t := h (fun _ => false) 0 1 (by simp)
  norm_num [path,plain] at t

def bit (w : Word n) (i j : Fin n) : ℝ := if j < i ∧ w j then -1 else 1
def signed (w : Word n) (i : Fin n) := ∏ j, bit w i j

theorem changeSign (w : Word n) (i j : Fin n) :
    signed (toggle j w) i = (if j < i then -1 else 1) * signed w i := by
  have away : ∏ k ∈ Finset.univ.erase j, bit (toggle j w) i k =
      ∏ k ∈ Finset.univ.erase j, bit w i k := by
    refine Finset.prod_congr rfl fun k hk => ?_
    simp [bit,toggle,(Finset.mem_erase.mp hk).1]
  unfold signed
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase _ (bit w i) (Finset.mem_univ j),away,← mul_assoc]
  have e : bit (toggle j w) i j = (if j < i then -1 else 1) * bit w i j := by
    by_cases h : j < i <;> cases v : w j <;> simp [bit,toggle,h,v]
  rw [e]

def ordered (n : ℕ) : Lift n where
  s := signed
  rev := by
    intro w i
    rw [changeSign]
    simp
  unit := by
    intro w i
    rw [signed,← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun j _ => by unfold bit;split <;> norm_num

theorem existsSigning (d : ℕ) : anti (ordered (d+3)) := by
  intro w i j ne
  change signed w i * signed (toggle i w) j +
    signed w j * signed (toggle j w) i = 0
  rw [changeSign,changeSign]
  rcases ne.lt_or_gt with h|h
  · rw [ite_eq_left h,ite_eq_right (not_lt.mpr h.le)]
    ring
  · rw [ite_eq_right (not_lt.mpr h.le),ite_eq_left h]
    ring

def total (x : V) := ∑ w, fourth A x w

theorem weightedNumber (weight : W → ℝ) (pos : ∀ w, 0 < weight w) (k : I) :
    (∑ w, weight w * fourth A (theta (label k)) w) =
      (∑ w, weight w * fourth A (label k) w) ↔ anti A := by
  rw [← reflectionTest A k]
  refine ⟨fun h => ?_,fun h => Finset.sum_congr rfl fun w _ => by rw [h w]⟩
  have nonneg (w) (_ : w ∈ Finset.univ) :
      0 ≤ weight w * fourth A (theta (label k)) w - weight w * fourth A (label k) w := by
    rw [← mul_sub]
    apply mul_nonneg (pos w).le
    rw [axisValue,← theta_isometry,sub_nonneg,← diagonal A _ w,fourth]
    exact Finset.single_le_sum (fun i _ => sq_nonneg _) (Finset.mem_univ w)
  have t := (Finset.sum_eq_zero_iff_of_nonneg nonneg).mp
    (by rw [Finset.sum_sub_distrib];exact sub_eq_zero.mpr h)
  exact fun w => mul_left_cancel₀ (pos w).ne' (sub_eq_zero.mp (t w (Finset.mem_univ _)))

theorem oneNumber (k : I) :
    total A (theta (label k)) = total A (label k) ↔ anti A := by
  simpa only [total,one_mul] using weightedNumber A (fun _ => 1) (fun _ => one_pos) k

def repeats (z : V) (i : I) := total A (z - label i)
def record (z : V) :=
  (fun i => amp A (z - label i) (fun _ => false) (fun _ => false), repeats A z)

theorem record_eq (z : V) : record A z = (score z, repeats A z) := by
  refine Prod.ext (funext fun i => ?_) rfl
  exact (diagonal A _ _).trans (score_eq z i).symm

private theorem reflected (k i : I) :
    score (theta (label k) + label i) =
    score (label k + label i) := by
  let c : V := fun _ => 1 / ((d+3:ℕ) : ℝ)
  let x := label k + label i - c
  have eq1 : x + c = label k + label i := sub_add_cancel _ _
  have eq2 : theta x + c = theta (label k) + label i := by
    have e : mean x = mean (label k) := by
      have n : (d:ℝ)+3 ≠ 0 := by positivity
      simp only [x,mean,Pi.sub_apply,Pi.add_apply,Finset.sum_sub_distrib,
        Finset.sum_add_distrib]
      have g : ∑ j, label i j = ∑ j, c j := by
        simp [label,c,n]
      rw [g,add_sub_cancel_right]
    funext j
    rw [Pi.add_apply,theta,e,Pi.add_apply,theta]
    simp only [x,Pi.sub_apply,Pi.add_apply]
    ring
  have e := (BinaryComparison.determination (d := d)).2.2.1 x (theta x)
  have h := e.mpr ((Compatibility.record_iff x (theta x)).mpr (.inr rfl))
  rw [← eq1,← eq2]
  exact h

theorem descends :
    (∀ z t : V, score z = score t → repeats A z = repeats A t) ↔ anti A := by
  constructor
  · intro h
    have t := congrFun (h _ _ (reflected 0 0)) 0
    rw [repeats,repeats,add_sub_cancel_right,add_sub_cancel_right] at t
    exact (oneNumber A 0).mp t
  · intro h z t eq
    funext i
    have e := congrFun eq i
    rw [score_eq,score_eq] at e
    apply Finset.sum_congr rfl
    intro w _
    rw [(sharp A _ _).mpr (noLeak A h _ _),(sharp A _ _).mpr (noLeak A h _ _),e]

theorem exact_anti : Exact (fun _ => True) record A ↔ anti A := by
  have e : @record d = fun B z => (score z, repeats B z) :=
    funext fun B => funext (record_eq B)
  rw [e]
  exact (Comparison.extension score repeats
    ⟨ordered (d+3),(descends _).mpr (existsSigning d)⟩ A).trans (descends A)

theorem attained (d : ℕ) :
    ∃ B : Lift (d+3), Exact (fun _ => True) record B ∧ Informative (record B) := by
  refine ⟨ordered (d+3),(exact_anti _).mpr (existsSigning d),label 0,label 1,fun e => ?_⟩
  rw [record_eq,record_eq] at e
  have t := congrFun (Prod.mk.inj e).1 1
  rw [score_eq,score_eq,sub_self] at t
  have ne : label (d:=d) 0 ≠ label 1 := fun h => by
    have := congrFun h 0
    simp [label] at this
  have pos := (BinaryComparison.determination (d:=d)).2.1 _ (sub_ne_zero.mpr ne)
  rw [t] at pos
  simp [euclidean] at pos

theorem operator : Exact (fun _ => True) record A ↔
    ∀ (z : V) (i : I) w v,
      amp A (z - label i) w v = score z i * point w v := by
  rw [exact_anti]
  constructor
  · intro h z i w v
    by_cases hv : v = w
    · subst v
      rw [diagonal,score_eq,point,ite_eq_left rfl,mul_one]
    · rw [noLeak A h _ _ _ hv,point,ite_eq_right hv,mul_zero]
  · intro h
    apply (reversible A 0).mp
    intro w v
    have e := h (theta (label 0) + label 0) 0 w v
    rw [score_eq,add_sub_cancel_right,theta_isometry] at e
    simpa only [show euclidean (label (d:=d) 0) (label 0) = 1 by simp [euclidean,label],
      one_mul] using e

def shifted (c : ℝ) (x : V) := record A (fun j => x j + c)

def presents (p : Matrix I I ℝ × Matrix I I ℝ) : Prop :=
  (∀ i j w, p.1 i j = 1 - amp A (label i - label j) w w / 2) ∧
    ∃ c : ℝ, Complete (shifted A c) (fun x => p.2 *ᵥ x)

def returns (B : Lift (d+3)) (z : V) (i : I) (w : W) := fourth B (z - label i) w

variable {Y : Type}

def recordWith (f : (I → W → ℝ) → Y) (B : Lift (d+3)) (z : V) :=
  (fun i => amp B (z - label i) (fun _ => false) (fun _ => false), f (returns B z))

def presentsWith (f : (I → W → ℝ) → Y) (B : Lift (d+3))
    (p : Matrix I I ℝ × Matrix I I ℝ) : Prop :=
  (∀ i j w, p.1 i j = 1 - amp B (label i - label j) w w / 2) ∧
    ∃ c : ℝ, Complete (fun x : V => recordWith f B (fun j => x j + c)) (fun x => p.2 *ᵥ x)

private theorem recordWith_eq (f : (I → W → ℝ) → Y) (B : Lift (d+3)) (z : V) :
    recordWith f B z = (score z,f (returns B z)) :=
  Prod.ext (Prod.mk.inj (record_eq B z)).1 rfl

private theorem returns_eq (B : Lift (d+3)) (h : anti B) (z t : V) (e : score z = score t) :
    returns B z = returns B t := by
  funext i w
  have hi := congrFun e i
  rw [score_eq,score_eq] at hi
  rw [returns,returns,(sharp B _ _).mpr (noLeak B h _ _),(sharp B _ _).mpr (noLeak B h _ _),hi]

theorem exactWith_iff (f : (I → W → ℝ) → Y) (B : Lift (d+3)) :
    Exact (fun _ => True) (recordWith f) B ↔
      ∀ z t, score z = score t → f (returns B z) = f (returns B t) := by
  have e : recordWith f = fun C z => (score z,f (returns C z)) :=
    funext fun C => funext (recordWith_eq f C)
  rw [e]
  exact Comparison.extension score (fun C z => f (returns C z))
    ⟨ordered (d+3),fun z t h => congrArg f (returns_eq _ (existsSigning d) z t h)⟩ B

theorem allReturns (B : Lift (d+3)) :
    Exact (fun _ => True) (recordWith id) B ↔ anti B := by
  rw [exactWith_iff]
  refine ⟨fun h => (reflectionTest B 0).mp fun w => ?_,fun h => returns_eq B h⟩
  have eq := congrFun (congrFun (h _ _ (reflected 0 0)) 0) w
  simpa only [id,returns,add_sub_cancel_right] using eq


theorem weightedExact (weight : W → ℝ) (pos : ∀ w, 0 < weight w) :
    Exact (fun _ => True) (recordWith (fun r i => ∑ w, weight w * r i w)) A ↔ anti A := by
  rw [exactWith_iff]
  refine ⟨fun h => (weightedNumber A weight pos 0).mp ?_,fun h z t e => ?_⟩
  · simpa only [returns,add_sub_cancel_right] using congrFun (h _ _ (reflected 0 0)) 0
  · rw [returns_eq A h z t e]

theorem firstWith (f : (I → W → ℝ) → Y) (p : Matrix I I ℝ × Matrix I I ℝ) :
    (∃ B : Lift (d+3), Exact (fun _ => True) (recordWith f) B ∧ presentsWith f B p) ↔
      InferenceOpening.matchesScores Finset.univ p := by
  change _ ↔ matchesTable p
  rw [(BinaryComparison.determination (d:=d)).2.2.2]
  have same (B : Lift (d+3)) (ok : Exact (fun _ => True) (recordWith f) B) :
      presentsWith f B p ↔ Compatibility.first p := by
    have table (i j : I) (w : W) :
        1 - amp B (label i - label j) w w / 2 = Dynamics.Opening.reading i j := by
      rw [diagonal,Dynamics.Opening.reading_delta]
      by_cases e : i = j
      · simp [e,euclidean]
      · have term (k : I) : (label i - label j) k * (label i - label j) k =
            (if k = i then (1:ℝ) else 0) + (if k = j then 1 else 0) := by
          by_cases hi : k = i
          · simp [hi,label,e]
          · simp only [Pi.sub_apply,label,ite_eq_right hi]
            split <;> norm_num
        simp only [euclidean,term,Finset.sum_add_distrib,ite_eq_right e]
        norm_num
    have fibre (c : ℝ) (y x : V) :
        recordWith f B (fun j => y j + c) = recordWith f B (fun j => x j + c) ↔
        score (fun j => y j + c) = score (fun j => x j + c) := by
      rw [recordWith_eq,recordWith_eq]
      exact ⟨fun e => (Prod.mk.inj e).1,fun e =>
        Prod.ext e ((exactWith_iff f B).mp ok _ _ e)⟩
    have full (c : ℝ) :
        Complete (fun x : V => recordWith f B (fun j => x j + c)) (fun x => p.2 *ᵥ x) ↔
        Complete (fun x : V => score (fun j => x j + c)) (fun x => p.2 *ᵥ x) := by
      simp only [Complete,fibre]
    simp only [presentsWith,Compatibility.first,table,full,forall_const]
    apply and_congr_right'
    have eq : Complete profile (fun x => p.2 *ᵥ x) ↔
        Complete Compatibility.observe (fun x => p.2 *ᵥ x) := by
      simp only [Complete,(BinaryComparison.determination (d:=d)).2.2.1]
    rw [← eq]
    constructor
    · rintro ⟨c,h⟩
      rw [Score.centered h] at h
      exact h
    · exact fun h => ⟨1/((d+3:ℕ):ℝ),h⟩
  refine ⟨fun ⟨B,h,t⟩ => (same B h).mp t,fun p => ?_⟩
  have ok := (exactWith_iff f (ordered (d+3))).mpr
    (fun z t h => congrArg f (returns_eq _ (existsSigning d) z t h))
  exact ⟨_,ok,(same _ ok).mpr p⟩

theorem first (p : Matrix I I ℝ × Matrix I I ℝ) :
    (∃ B : Lift (d+3), Exact (fun _ => True) record B ∧ presents B p) ↔
      InferenceOpening.matchesScores Finset.univ p :=
  firstWith (fun r i => ∑ w, r i w) p

end
end Physics.ScoreComparison
