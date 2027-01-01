module

public import Reflection.Weights
public import Reflection.Rigidity

@[expose] public section

/-!
# Removing the integer labels from the theorem
The only hypothesis on the 81³ coefficients is invariance under the eight simultaneous signed
reflections. The answer `Cartan` is built from the root cocycle `Physics.Rotation.sign`.
-/
namespace SignedWords
open Physics.TwoClocks
set_option maxHeartbeats 1700000
set_option maxRecDepth 4000

private theorem parity_zero (a b c : ℤ) (h : a + b + c = 0) :
    (decide (a%2 = 1) ^^ decide (b%2 = 1)) = decide (c%2 = 1) := by
  by_cases f : a%2 = 1 <;> by_cases g : b%2 = 1 <;>
    by_cases k : c%2 = 1 <;> first | omega | simp [f,g,k]

theorem zero_sum {x y z : ℕ} (a : x ∈ keys) (b : y ∈ keys) (c : z ∈ keys) :
    word x + word y + word z = 0 ↔ x ^^^ y = z := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < 8
    · have u := (bounds i).mpr hi
      rw [Nat.testBit_xor,(source_actions i u x a).2.2,(source_actions i u y b).2.2,
        (source_actions i u z c).2.2]
      apply parity_zero
      have e : 4 * (inner (root i) (word x) + inner (root i) (word y) +
          inner (root i) (word z)) = 0 := by
        rw [mul_add,mul_add,exact_inner i u x a,exact_inner i u y b,exact_inner i u z c,
          ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
        apply Finset.sum_eq_zero
        intro j _
        have q : word x j + word y j + word z j = 0 := congrFun h j
        rw [← mul_add,← mul_add,q,mul_zero]
      omega
    · have n := Nat.pow_le_pow_right (n:=2) (by decide) (Nat.le_of_not_lt hi)
      rw [Nat.testBit_lt_two_pow ((Nat.xor_lt_two_pow (key_small x a) (key_small y b)).trans_le n),
        Nat.testBit_lt_two_pow ((key_small z c).trans_le n)]
  · rintro rfl
    exact (on_support _ (is_pair.mpr ⟨a,b,c⟩)).1

abbrev Cochain := Weight → Weight → Weight → ℂ

def preserves (T : Cochain) : Prop :=
  ∀ i ∈ directions, ∀ a ∈ wordList, ∀ b ∈ wordList, ∀ c ∈ wordList,
    let r := root i
    T (mirror r a) (mirror r b) (mirror r c) =
      turn (triple (change r a) (change r b) (change r c)) (T a b c)

def Cartan (a b c : Weight) : ℂ :=
  if a+b+c = 0 then turn (decide (Physics.Rotation.sign a b % 2 = 1)) 1 else 0

theorem on_words {x y z : ℕ} (a : x ∈ keys) (b : y ∈ keys) (c : z ∈ keys) :
    Cartan (word x) (word y) (word z) = cubic x y z := by
  simp only [Cartan,cubic,zero_sum a b c]
  split
  · next e =>
      subst z
      have r : phase x y = decide (Physics.Rotation.sign (word x) (word y) % 2 = 1) :=
        (on_support _ (is_pair.mpr ⟨a,b,c⟩)).2
      rw [r]
  · rfl

def indexed (T : Cochain) : Table := fun x y z => T (word x) (word y) (word z)

theorem actual_turns (T : Cochain) : preserves T ↔ Invariant (indexed T) := by
  unfold preserves Invariant indexed parity
  rw [← source_keys]
  simp only [List.forall_mem_map]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  apply forall_congr'
  intro x
  apply forall_congr'
  intro a
  apply forall_congr'
  intro y
  apply forall_congr'
  intro b
  apply forall_congr'
  intro z
  apply forall_congr'
  intro c
  simp only [(source_actions i hi x a).1,(source_actions i hi y b).1,
    (source_actions i hi z c).1,(source_actions i hi x a).2.1,
    (source_actions i hi y b).2.1,(source_actions i hi z c).2.1]

def agrees (T : Cochain) (s : ℂ) : Prop :=
  ∀ a ∈ wordList, ∀ b ∈ wordList, ∀ c ∈ wordList, T a b c = s * Cartan a b c

theorem indexed_agrees (T : Cochain) (s : ℂ) :
    agrees T s ↔ Coefficients (indexed T) s := by
  unfold agrees Coefficients indexed
  rw [← source_keys]
  simp only [List.forall_mem_map]
  constructor
  · intro h x a y b z c
    rw [h x a y b z c,on_words a b c]
  · intro h x a y b z c
    rw [h x a y b z c,on_words a b c]

/-- T is preserved by the eight signed reflections on the list of 81 weights exactly when it is s
times `Cartan` there for a unique complex s. No support, alternation, equal response, normalization
or nonvanishing of T is assumed. -/
theorem rigidity (T : Cochain) : preserves T ↔ ∃! s : ℂ, agrees T s := by
  rw [actual_turns, unique]
  simp only [indexed_agrees]

#print axioms rigidity
end SignedWords
