module

public import Limits.Reflection.Return
public import Limits.Reflection.Forms

@[expose] public section

/-!
# Two directions determine the grading
Everything here uses the doubled lattice and the dot product divided
by four. The two directions themselves are specified in this comparison.
-/
namespace Return.Grading
open Physics.TwoClocks SignedWords
set_option maxHeartbeats 2200000
set_option maxRecDepth 4000

def lattice : AddSubgroup Weight where
  carrier := {x | Physics.TwoClocks.Lattice x}
  zero_mem' := by simp [Physics.TwoClocks.Lattice]
  add_mem' := by
    intro a b ha hb
    obtain ⟨s,t⟩ := (show Physics.TwoClocks.Lattice a from ha)
    obtain ⟨u,v⟩ := (show Physics.TwoClocks.Lattice b from hb)
    change Physics.TwoClocks.Lattice (a+b)
    constructor
    · intro i
      have r := s i
      have m := u i
      simp only [Pi.add_apply]
      omega
    · simp only [Pi.add_apply,Finset.sum_add_distrib]
      omega
  neg_mem' := by
    intro a ha
    obtain ⟨s,t⟩ := (show Physics.TwoClocks.Lattice a from ha)
    change Physics.TwoClocks.Lattice (-a)
    constructor
    · intro i
      have v := s i
      simp only [Pi.neg_apply]
      omega
    · simp only [Pi.neg_apply,Finset.sum_neg_distrib]
      omega

abbrev D := ↥lattice
theorem data (x : D) : Physics.TwoClocks.Lattice x.val := x.property

def F : D := ⟨![1,1,1,1,1,1,1,1],by
  change Physics.TwoClocks.Lattice _
  unfold Physics.TwoClocks.Lattice
  decide +kernel⟩
def L : D := ⟨![0,0,0,2,2,0,0,0],by
  change Physics.TwoClocks.Lattice _
  unfold Physics.TwoClocks.Lattice
  decide +kernel⟩
def E : D := ⟨![2,0,0,-2,0,0,0,0],by
  change Physics.TwoClocks.Lattice _
  unfold Physics.TwoClocks.Lattice
  decide +kernel⟩

def P : D →+ ℤ where
  toFun x := p x.val
  map_zero' := by simp [p]
  map_add' x y := by
    have a := (data x).2
    have b := (data y).2
    change p (x.val + y.val) = p x.val + p y.val
    simp only [p,Pi.add_apply,Finset.sum_add_distrib]
    omega

def Q : D →+ ℤ where
  toFun x := q x.val
  map_zero' := by simp [q]
  map_add' x y := by
    have a := (data x).1 3
    have b := (data x).1 4
    have c := (data y).1 3
    have d := (data y).1 4
    change q (x.val + y.val) = q x.val + q y.val
    simp only [q,Pi.add_apply]
    omega

def level : D →+ ℤ := (5:ℤ) • P - Q
theorem reading (x : D) : level x = K x.val := by
  rw [clock_formula _ (data x)]
  change (5:ℤ) • p x.val - q x.val = _
  simp

theorem heights : P F = 2 ∧ Q F = 1 ∧ P L = 1 ∧ Q L = 2 ∧
    P E = 0 ∧ Q E = -1 ∧ level E = 1 ∧ level F = 9 ∧ level L = 3 := by
  decide +kernel

theorem two_roots : F.val ∈ shell ∧ L.val ∈ shell ∧
    inner F.val F.val = 2 ∧ inner F.val L.val = 1 ∧
    inner L.val F.val = 1 ∧ inner L.val L.val = 2 := by
  decide +kernel

theorem detected : ∀ a ∈ shell, ∃ b ∈ shell, inner a b = 1 := by
  decide +kernel

def complement := shell.filter fun r => decide (p r = 0 ∧ q r = 0)
def clockGrade := shell.filter fun r => decide (K r%3 = 1)

theorem census : complement.length = 72 ∧ clockGrade.length = 81 ∧
    (shell.filter fun r => decide (K r%3 = 2)).length = 81 ∧
    ((shell.filter fun r => decide (K r%3 = 0)).filter fun r =>
      decide (p r ≠ 0 ∨ q r ≠ 0)).length = 6 ∧
    ∀ c ∈ ([(-1,0),(0,-1),(1,1)] : List (ℤ × ℤ)),
      (clockGrade.filter fun r => decide ((p r,q r) = c)).length = 27 := by
  decide +kernel

/-- The occupation pattern from which `one_step` obtains a quadratic root r by one reflection. Its
entry is 1 where r is 2 and, if the entries of r sum to zero, also at the first of the indices 0, 1,
2 where r vanishes. All other entries are −1. -/
def starter (r : Weight) : Weight := fun i =>
  if r i = 2 ∨ ((∑ j, r j) = 0 ∧ i = if r 0 = 0 then 0 else if r 1 = 0 then 1 else 2) then 1 else -1

theorem one_step : ∀ r ∈ quadratic,
    starter r ∈ occupation ∧ starter r - r ∈ occupation ∧
    mirror (starter r - r) (starter r) = r := by
  decide +kernel

theorem generated (r : Weight) (h : r ∈ shell) :
    r ∈ occupation ∨ ∃ x ∈ occupation, ∃ y ∈ occupation, mirror x y = r := by
  rcases List.mem_append.mp h with p|o
  · have t := one_step r p
    exact .inr ⟨_,t.2.1,_,t.1,t.2.2⟩
  exact .inl o
end Return.Grading
