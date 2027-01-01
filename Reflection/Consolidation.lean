module

public import Reflection.Grading
public import Reflection.Reflection
public import Reflection.Trade
public import Reflection.Signal
public import Reflection.Coordinates
public import Reflection.FiniteOrbit

@[expose] public section

/-! # Consolidation on the 81 coordinates

The equivalence concerns the 3-by-27 family presentation. The forward
implication uses symmetry and nonvanishing of the table. -/
namespace SignedWords.Packets
open Physics.Family Exchange

/-- The table T on weights read on the 81 family labels through `wordOf`. -/
def onFamily (T : Cochain) : Tensor := fun i j k => T (wordOf i) (wordOf j) (wordOf k)

/-- At least one triple of the 81 weights gives a nonzero entry of T. -/
def Nonvanishing (T : Cochain) : Prop :=
  ∃ x ∈ wordList, ∃ y ∈ wordList, ∃ z ∈ wordList, T x y z ≠ 0

/-- For every complex vector x, contracting the first argument of T with x gives a matrix whose
entries have squared norms adding up to 20‖c‖² times the sum of the squared norms of the entries of
x. -/
def responses (T : Tensor) (c : ℂ) : Prop :=
  ∀ x : V → ℂ, (∑ j, ∑ k, ‖∑ i, x i * T i j k‖ ^ 2) =
    20 * ‖c‖^2 * ∑ i, ‖x i‖^2

/-- If T is c times `Cartan` on the list of 81 weights, its family table is c times `signed` at
every triple of labels. -/
theorem on_family {T : Cochain} {c : ℂ} (s : agrees T c) (i j k : V) :
    onFamily T i j k = c * signed i j k :=
  s _ (exact_key i).1 _ (exact_key j).1 _ (exact_key k).1

/-- If T is c times `Cartan` on the list of 81 weights, its family table satisfies the norm identity
`responses` with constant c for every complex vector. Here c may be zero. -/
theorem all_responses {T : Cochain} {c : ℂ} (s : agrees T c) :
    responses (onFamily T) c := by
  intro x
  have y (j k : V) : ∑ i, x i * onFamily T i j k = c * ∑ i, x i * signed i j k := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [on_family s]
    ring
  simp only [y,norm_mul,mul_pow,← Finset.mul_sum,contraction]
  ring

/-- If T is c times `Cartan` on the list of 81 weights and c ≠ 0, its family table satisfies
`Physics.Family.Comparison` with three moving and five fixed slots and is skew in its first two
arguments. -/
theorem family_forced {T : Cochain} {c : ℂ} (s : agrees T c) (nz : c ≠ 0) :
    Comparison 3 5 (onFamily T) ∧ ∀ i j k, onFamily T i j k = -onFamily T j i k := by
  constructor
  · refine ⟨comparison.connected,?_,?_,?_,?_⟩
    · obtain ⟨i,j,k,h⟩ := comparison.operators
      exact ⟨i,j,k,by rw [on_family s]; exact mul_ne_zero nz h⟩
    · intro i j k h
      apply comparison.conserved
      intro z
      rw [on_family s,z,mul_zero] at h
      exact h rfl
    · intro i j k
      rw [on_family s,on_family s,comparison.cyclic]
    · refine ⟨‖c‖^2 * 20,by positivity,?_⟩
      intro i
      simp only [on_family s,norm_mul,mul_pow,← Finset.mul_sum,row]
  · intro i j k
    rw [on_family s,on_family s,skew_signed i j k,mul_neg]

/-- T is compatible with the 46 quadratic turns, respects the signed exchange and is nonzero
somewhere on the list of 81 weights exactly when the following three things hold. There is a unique
nonzero c for which T is c times `Cartan` on the list of 81 weights and the family table of T
satisfies the norm identity `responses`. That family table satisfies `Physics.Family.Comparison`
with three moving and five fixed slots and is skew in its first two arguments. -/
theorem determination_of_table (T : Cochain) :
    ((∀ r ∈ operators, compatible T r) ∧ respects T) ∧ Nonvanishing T ↔
    (∃! c : ℂ, c ≠ 0 ∧ agrees T c ∧ responses (onFamily T) c) ∧
      Comparison 3 5 (onFamily T) ∧ ∀ i j k, onFamily T i j k = -onFamily T j i k := by
  constructor
  · rintro ⟨h,x,a,y,b,z,d,ne⟩
    obtain ⟨c,s,u⟩ := (classification T).mp h
    have p : c ≠ 0 := by
      intro e
      apply ne
      rw [s x a y b z d,e,zero_mul]
    exact ⟨⟨c,⟨p,s,all_responses s⟩,fun t g => u t g.2.1⟩,family_forced s p⟩
  · rintro ⟨⟨c,⟨p,s,_⟩,_⟩,comp,_⟩
    obtain ⟨i,j,k,v⟩ := comp.operators
    refine ⟨?_,_,(exact_key (.inl i)).1,_,(exact_key (.inl j)).1,_,(exact_key (.inl k)).1,v⟩
    apply (all_equivalent T).mpr
    exact compatible_of_agrees s

#print axioms determination_of_table
end SignedWords.Packets
