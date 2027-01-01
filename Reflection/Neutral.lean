module

public import Reflection.Stable

@[expose] public section

namespace SignedWords
open Physics.TwoClocks Physics.Rotation
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000

def bit (n : ℤ) := decide (n%2 = 1)
theorem bit_add (a b : ℤ) : bit (a+b) = (bit a ^^ bit b) := by
  unfold bit
  by_cases h : a%2 = 1 <;> by_cases k : b%2 = 1 <;> by_cases m : (a+b)%2 = 1 <;>
    first | omega | simp [h,k,m]

theorem bit_even (a b : ℤ) : bit (a+2*b) = bit a := by
  unfold bit
  rw [show (a+2*b)%2=a%2 by omega]

theorem change_bit {r x : Weight} (hr : r ∈ neutral) (hx : x ∈ wordList) :
    change r x = bit (inner r x * sign r x) := by
  unfold change bit
  rcases short hr hx with e|e|e
  · rw [e,neg_one_mul,show (-sign r x)%2=sign r x%2 by omega]
    simp
  · simp [e]
  · simp [e]

/-- For a neutral root r and weights with x + y + z = 0, the Cartan sign after the reflection in r
is the sign before it times the three signs given by `change r x`, `change r y` and `change r z`. -/
theorem cocycle_phase {r x y z : Weight} (hr : r ∈ neutral) (hx : x ∈ wordList)
    (hy : y ∈ wordList) (hz : z ∈ wordList) (h : x+y+z = 0) :
    bit (sign (mirror r x) (mirror r y)) =
    (triple (change r x) (change r y) (change r z) ^^ bit (sign x y)) := by
  have a := inner_zero hr hx hy hz h
  have b := linear_sign (r:=r) hx hy h
  have d : inner r x * sign r x + inner r y * sign r y + inner r z * sign r z + sign x y =
      sign (mirror r x) (mirror r y) +
        2 * (inner r x * sign r x + inner r y * sign r y + inner r x * sign r y) := by
    rw [transformed hr hx,show inner r z = -(inner r x + inner r y) by omega,
      show sign r z = -(sign r x + sign r y) by omega]
    ring
  unfold triple
  rw [change_bit hr hx,change_bit hr hy,change_bit hr hz,← bit_add,← bit_add,← bit_add,d,bit_even]

def compatible (T : Cochain) (r : Weight) : Prop :=
  ∀ x ∈ wordList, ∀ y ∈ wordList, ∀ z ∈ wordList,
    T (mirror r x) (mirror r y) (mirror r z) =
      turn (triple (change r x) (change r y) (change r z)) (T x y z)

theorem cartan_invariant (r : Weight) (hr : r ∈ neutral) : compatible Cartan r := by
  intro x a y b z c
  by_cases h : x+y+z=0
  · simp only [Cartan,zero_iff hr a b c,h,ite_true,compose]
    exact congrArg (fun t => turn t 1) (cocycle_phase hr a b c h)
  · simp [Cartan,zero_iff hr a b c,h,turn]

theorem compatible_of_agrees {T : Cochain} {s : ℂ} (e : agrees T s)
    (r : Weight) (hr : r ∈ neutral) : compatible T r := by
  intro x a y b z c
  rw [e _ (stable hr a) _ (stable hr b) _ (stable hr c),e x a y b z c,
    cartan_invariant r hr x a y b z c,scalar]

theorem includes (i : ℕ) (hi : i ∈ directions) : root i ∈ neutral := by
  have w := source_directions.1 i hi
  exact List.mem_filter.mpr ⟨w.2.1,decide_eq_true w.1⟩

/-- All 78 neutral signed turns give the same answer as seven neutral quadratic turns together with
the reflection in the root of the empty state. -/
theorem all_turns (T : Cochain) :
    (∀ r ∈ neutral, compatible T r) ↔ preserves T := by
  constructor
  · exact fun h i hi => h (root i) (includes i hi)
  · intro h
    obtain ⟨s,e,_⟩ := (rigidity T).mp h
    exact compatible_of_agrees e

theorem all_rigidity (T : Cochain) :
    (∀ r ∈ neutral, compatible T r) ↔ ∃! s : ℂ, agrees T s :=
  (all_turns T).trans (rigidity T)

#print axioms all_rigidity
end SignedWords
