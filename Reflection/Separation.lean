module

public import Reflection.Neutral

@[expose] public section

/-! # Separating the comparison with the empty state

In the given basis, changing the sign of the purely quadratic part preserves
every entry norm and distinguishes the two fixed coefficient tables. -/
namespace SignedWords
open Physics.TwoClocks
set_option maxHeartbeats 1300000
set_option maxRecDepth 4000

def pureOp (x y z : Weight) : Bool := decide (x 0 % 2 = 0 ∧ y 0 % 2 = 0 ∧ z 0 % 2 = 0)
def alternateSign (x y z : Weight) : ℂ := turn (pureOp x y z) (Cartan x y z)

theorem op_even : ∀ r ∈ operators, r ∈ neutral ∧ r 0 % 2 = 0 := by
  decide +kernel

theorem op_labels {r : Weight} (a : r ∈ operators) (x : Weight) :
    mirror r x 0 % 2 = x 0 % 2 := by
  unfold mirror
  rw [Int.sub_emod,Int.mul_emod,(op_even r a).2]
  simp

theorem op_invariant : ∀ r ∈ operators, compatible alternateSign r := by
  intro r a x b y c z d
  unfold alternateSign pureOp
  rw [op_labels a,op_labels a,op_labels a,cartan_invariant r (op_even r a).1 x b y c z d,
    compose,compose,Bool.xor_comm]

theorem same_norm (x y z : Weight) : ‖alternateSign x y z‖ = ‖Cartan x y z‖ := by
  unfold alternateSign
  cases pureOp x y z <;> simp [turn]

theorem same_support (x y z : Weight) : alternateSign x y z = 0 ↔ Cartan x y z = 0 := by
  unfold alternateSign
  cases pureOp x y z <;> simp [turn]

theorem same_response (x : Weight) (a : x ∈ wordList) :
    amount alternateSign x = 20 ∧ amount Cartan x = 20 := by
  have e : agrees Cartan 1 := fun _ _ _ _ _ _ => by rw [one_mul]
  have g := uniform e x a
  norm_num at g
  exact ⟨by simpa only [amount,same_norm] using g,g⟩

theorem same_symmetry : Alternating alternateSign := by
  intro x a y b z c
  obtain ⟨m,n⟩ := alternating x a y b z c
  have swap : pureOp y x z = pureOp x y z := by
    simp only [pureOp,and_left_comm]
  have cycle : pureOp y z x = pureOp x y z := by
    simp only [pureOp,and_left_comm,and_comm]
  unfold alternateSign
  rw [swap,cycle,← n,m]
  cases pureOp x y z <;> simp [turn]

theorem separates : ¬ compatible alternateSign (root 7) := by
  have p : 13 ∈ keys ∧ 130 ∈ keys ∧ 143 ∈ keys := by decide +kernel
  have mem (x : ℕ) (a : x ∈ keys) : word x ∈ wordList := by
    rw [← source_keys]
    exact List.mem_map.mpr ⟨x,a,rfl⟩
  have x := mem _ p.1
  have y := mem _ p.2.1
  have z := mem _ p.2.2
  have u : pureOp (word 13) (word 130) (word 143) = true ∧
      pureOp (mirror (root 7) (word 13)) (mirror (root 7) (word 130))
        (mirror (root 7) (word 143)) = false ∧
      (13:ℕ) ^^^ 130 = 143 ∧ phase 13 130 = false := by decide +kernel
  intro h
  have eq := h _ x _ y _ z
  unfold alternateSign at eq
  rw [u.1,u.2.1,cartan_invariant (root 7) (includes 7 (by decide)) _ x _ y _ z,
    on_words p.1 p.2.1 p.2.2,cubic,u.2.2.1,u.2.2.2] at eq
  cases k : triple (change (root 7) (word 13)) (change (root 7) (word 130))
      (change (root 7) (word 143)) <;> norm_num [turn,k] at eq

theorem not_multiple : ¬ ∃ s : ℂ, agrees alternateSign s := by
  rintro ⟨s,e⟩
  exact separates (compatible_of_agrees e _ (includes 7 (by decide)))

/-- The 46 signed quadratic turns, full alternation, exact entry norms and
equal response still permit another table in these coordinates. -/
theorem counterexample : ∃ T : Cochain,
    (∀ r ∈ operators, compatible T r) ∧ Alternating T ∧
    (∀ x y z, ‖T x y z‖ = ‖Cartan x y z‖) ∧
    (∀ x ∈ wordList, amount T x = 20) ∧
    (¬ compatible T (root 7)) ∧ (¬ ∃ s : ℂ, agrees T s) :=
  ⟨alternateSign,op_invariant,same_symmetry,same_norm,fun x a => (same_response x a).1,
    separates,not_multiple⟩

#print axioms counterexample
end SignedWords
