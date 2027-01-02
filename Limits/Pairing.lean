module

public import Physics.Cascade.Gauge

@[expose] public section

/-! Hypercharge selection for a neutral Yukawa insertion.
The problem being solved is charge reversal by a *single* translation of the
five-bit occupation cube. No matching, scalar weight or Yukawa matrix is an
input. We use integer weights q=3Q and y=6Y as in Gauge. -/
namespace Physics.Yukawa
open Family Gauge
noncomputable section
set_option maxHeartbeats 2800000

abbrev Bits := Fin 5 → Bool
def flip (m x : Bits) : Bits := fun i => xor (x i) (m i)
def even (x : Bits) := (Finset.univ.filter (fun i => x i)).card % 2 = 0
instance (x : Bits) : Decidable (even x) := by unfold even; infer_instance

def mask : Bits := ![true,true,true,true,false]

theorem preserves : ∀ x : EvenFive, even (flip mask x.val) := by decide +kernel

def partner (x : EvenFive) : EvenFive := ⟨flip mask x.val, preserves x⟩

def reverses (m : Bits) : Prop :=
  ∀ x : EvenFive, even (flip m x.val) ∧
    (∑ i, if flip m x.val i then charge i else 0) = -total charge x

/-- The neutral slot is fixed. All four charged slots must flip. -/
theorem unique_mask : ∀ m, reverses m ↔ m = mask := by
  unfold reverses
  decide +kernel

theorem pairing : ∀ x : EvenFive, partner (partner x) = x ∧ partner x ≠ x ∧
    total charge x + total charge (partner x) = 0 ∧
    total hypercharge x + total hypercharge (partner x) =
      (if x.val 4 then (3 : ℤ) else -3) := by
  decide +kernel

/-- List the two y-weights in ascending order. -/
def channel (x : EvenFive) : ℤ × ℤ :=
  let a := total hypercharge x
  let b := total hypercharge (partner x)
  (min a b, max a b)

/-- The hypercharges of an even state and its partner, in ascending order, are (−4,1), (1,2), (−3,6)
and (−3,0) for 6, 6, 2 and 2 of the sixteen even states. A state and its partner give the same pair,
so each pair of partners is counted twice. -/
theorem channels :
    ([(-4,1),(1,2),(-3,6),(-3,0)] : List (ℤ × ℤ)).map
      (fun c => (Finset.univ.filter (fun x => channel x = c)).card) = [6,6,2,2] := by
  decide +kernel

/-- The unique neutral fundamental slot supplies precisely the missing
hypercharge up to conjugation. -/
theorem insertion (g : Gauge.Facts) (i : Fin 5)
    (neutral : Commute (lifted charge) (Word.M i)) (x : EvenFive) (y : ℤ) :
    total hypercharge x + total hypercharge (partner x) + y = 0 ↔
      y = if x.val i then -hypercharge i else hypercharge i := by
  obtain rfl := ((g.normalCharge i).1).mp neutral
  rw [(pairing x).2.2.2, show hypercharge 4 = 3 by decide]
  split <;> omega

/-- Every nonzero entry of the family matrix must conserve both weights, and these weights do not
depend on the family indices. At the hypercharge y that balances x and its partner every family
matrix is allowed, including zero and the identity. At any other y only the zero matrix is allowed,
see `family_freedom`. -/
def allowed (Y : Matrix (Fin 3) (Fin 3) ℂ) (x : EvenFive) (y : ℤ) : Prop :=
  ∀ i j, Y i j ≠ 0 → total charge x + total charge (partner x) = 0 ∧
    total hypercharge x + total hypercharge (partner x) + y = 0

theorem family_freedom (Y : Matrix (Fin 3) (Fin 3) ℂ) (x : EvenFive) (y : ℤ) :
    allowed Y x y ↔ Y = 0 ∨ y = if x.val 4 then -3 else 3 := by
  have sum := (pairing x).2.2
  constructor
  · intro h
    by_cases b : y = if x.val 4 then (-3 : ℤ) else 3
    · exact Or.inr b
    left
    ext i j
    change Y i j = 0
    by_contra n
    have e := (h i j n).2
    rw [sum.2] at e
    split at e <;> split at b <;> first | contradiction | omega
  · rintro (rfl | rfl) i j h
    · exact (h rfl).elim
    exact ⟨sum.1, by rw [sum.2]; split <;> norm_num⟩

end
end Physics.Yukawa
