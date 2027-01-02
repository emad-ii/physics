module

public import Limits.Reflection.Certificate

@[expose] public section

namespace SignedWords
open Physics.TwoClocks
set_option maxHeartbeats 6500000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 2048

theorem key_small : ∀ x ∈ keys, x < 2^8 := by decide +kernel

theorem membership : ∀ x ∈ keys, marked x = true := by decide +kernel

theorem lookup : ∀ i ∈ List.range 256, marked i = true → i ∈ keys := by decide +kernel

theorem seed : startX ∈ keys ∧ startY ∈ keys ∧ (startX ^^^ startY) ∈ keys := by
  decide +kernel

theorem action : ∀ i ∈ directions, ∀ x ∈ keys,
    move i x ∈ keys ∧ move i (move i x) = x ∧
    (flip i x ^^ flip i (move i x)) = x.testBit i := by
  decide +kernel

/-- The decoded coordinates give all 81 weights of the specified occupation grade in source order. -/
theorem source_keys : keys.map word = wordList := by
  decide +kernel

/-- The first seven directions are neutral quadratics. The eighth is the root of the empty state. -/
theorem source_directions :
    (∀ i ∈ directions, joint (root i) % 3 = 0 ∧ root i ∈ shell ∧
      (i < 7 → root i ∈ quadratic)) ∧ root 7 = fun _ => -1 := by
  decide +kernel

def inner (r x : Weight) : ℤ := (∑ i, r i * x i) / 4
def mirror (r x : Weight) : Weight := fun i => x i - inner r x * r i
def change (r x : Weight) : Bool :=
  decide (inner r x ≠ 0 ∧ Physics.Rotation.sign r x % 2 = 1)

theorem source_actions : ∀ i ∈ directions, ∀ x ∈ keys,
    word (move i x) = mirror (root i) (word x) ∧
    flip i x = change (root i) (word x) ∧
    x.testBit i = decide (inner (root i) (word x) % 2 = 1) := by
  decide +kernel

def pairs : List (ℕ × ℕ) :=
  keys.flatMap fun x => (keys.filter fun y => marked (x ^^^ y)).map fun y => (x,y)

theorem size : keys.length = 81 ∧ pairs.length = 1620 := by decide +kernel

def edge (x y : ℕ) : Prop :=
  (x = startX ∧ y = startY) ∨
  (step x y ∈ directions ∧ rank (move (step x y) x) (move (step x y) y) < rank x y)

instance (x y : ℕ) : Decidable (edge x y) := by unfold edge; infer_instance

theorem connected : ∀ e ∈ pairs, edge e.1 e.2 := by
  decide +kernel

def valid (i x y : ℕ) : Prop :=
  move i (x ^^^ y) = move i x ^^^ move i y ∧
  (phase x y ^^ phase (move i x) (move i y)) = parity i x y (x ^^^ y)
instance (i x y : ℕ) : Decidable (valid i x y) := by unfold valid; infer_instance

theorem angles : ∀ e ∈ pairs, ∀ i ∈ directions, valid i e.1 e.2 := by
  decide +kernel

/-- On every supported ordered pair (x, y) the phase changes when x and y are exchanged and is the
same at (y, x ^^^ y). The next theorem `response` counts 20 partners for every key. -/
theorem alternate : ∀ e ∈ pairs, phase e.1 e.2 ≠ phase e.2 e.1 ∧
    phase e.1 e.2 = phase e.2 (e.1 ^^^ e.2) := by decide +kernel
theorem response : ∀ x ∈ keys, (keys.filter fun y => marked (x ^^^ y)).length = 20 := by
  decide +kernel
end SignedWords
