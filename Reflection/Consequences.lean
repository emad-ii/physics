module

public import Reflection.Identifications

@[expose] public section

namespace SignedWords
open Physics.TwoClocks
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

/-- On the list of 81 weights, T changes sign when its first two arguments are exchanged and is
unchanged under cyclic permutation of all three. -/
def Alternating (T : Cochain) : Prop :=
  ∀ x ∈ wordList, ∀ y ∈ wordList, ∀ z ∈ wordList,
    T x y z = -T y x z ∧ T x y z = T y z x

/-- The table `Cartan` is alternating on the list of 81 weights. -/
theorem alternating : Alternating Cartan := by
  unfold Alternating
  rw [← source_keys]
  simp only [List.forall_mem_map]
  intro x a y b z c
  rw [on_words a b c, on_words b a c, on_words b c a]
  by_cases e : x ^^^ y = z
  · subst z
    have p := is_pair.mpr ⟨a,b,c⟩
    have q : phase x y ≠ phase y x ∧ phase x y = phase y (x ^^^ y) := alternate _ p
    have f : y ^^^ (x ^^^ y) = x := by
      rw [Nat.xor_comm x y,← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
    simp only [cubic,Nat.xor_comm y x,f,ite_true]
    constructor
    · have k := q.1
      revert k
      cases phase x y <;> cases phase y x <;> simp [turn]
    · rw [q.2]
  · have f : y ^^^ z ≠ x := by
      intro h
      apply e
      rw [← h,Nat.xor_comm y z,Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]
    simp [cubic,f,Nat.xor_comm y x,e]

/-- Every table preserved by the eight signed reflections on the list of 81 weights is alternating
there, with no alternation assumed. -/
theorem automatic {T : Cochain} (h : preserves T) : Alternating T := by
  obtain ⟨c,a,_⟩ := (rigidity T).mp h
  intro x hx y hy z hz
  obtain ⟨p,q⟩ := alternating x hx y hy z hz
  rw [a x hx y hy z hz,a y hy x hx z hz,a y hy z hz x hx,p,← q, p,mul_neg]
  exact ⟨rfl,rfl⟩

/-- Sum the squared norms of T x y z over all ordered pairs of weights y, z on the list. -/
noncomputable def amount (T : Cochain) (x : Weight) : ℝ :=
  ∑ y ∈ wordList.toFinset, ∑ z ∈ wordList.toFinset, ‖T x y z‖^2

/-- The sum of a real function f over the 81 weights equals the sum of `f (word a)` over the 81
integer keys a. -/
theorem relabel (f : Weight → ℝ) :
    ∑ x ∈ wordList.toFinset, f x = ∑ a ∈ keys.toFinset, f (word a) := by
  rw [List.sum_toFinset _ independent,List.sum_toFinset _ distinct,← source_keys,List.map_map]
  rfl

private theorem one_partner (s : ℂ) (x y : ℕ) :
    ∑ z ∈ keys.toFinset, ‖s * cubic x y z‖^2 =
      if x ^^^ y ∈ keys then ‖s‖^2 else 0 := by
  have f (z : ℕ) : ‖s * cubic x y z‖^2 = if z = x ^^^ y then ‖s‖^2 else 0 := by
    by_cases h : x ^^^ y = z
    · subst z
      cases e : phase x y <;> simp [cubic,e,turn]
    · simp [cubic,h,Ne.symm h]
  simp only [f]
  rw [Finset.sum_ite_eq' _ _ (fun _ => ‖s‖^2)]
  simp only [List.mem_toFinset]

/-- If T equals s times `Cartan` on the 81 weights, then for every listed weight u the squared norms
of T u y z, summed over all ordered pairs y, z on the list, add up to 20 * ‖s‖^2. -/
theorem uniform {T : Cochain} {s : ℂ} (a : agrees T s) (u : Weight) (hu : u ∈ wordList) :
    amount T u = 20 * ‖s‖^2 := by
  rw [← source_keys] at hu
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hu
  unfold amount
  rw [relabel]
  have innerSum (y : ℕ) (hy : y ∈ keys.toFinset) :
      ∑ z ∈ wordList.toFinset, ‖T (word x) (word y) z‖^2 =
        if marked (x ^^^ y) then ‖s‖^2 else 0 := by
    have he := List.mem_toFinset.mp hy
    simp only [is_key hx he]
    rw [relabel,← one_partner]
    apply Finset.sum_congr rfl
    intro z hz
    have g := (indexed_agrees T s).mp a x hx y he z (List.mem_toFinset.mp hz)
    unfold indexed at g
    rw [g]
  rw [Finset.sum_congr rfl innerSum,← Finset.sum_filter,Finset.sum_const]
  have d := List.toFinset_filter keys (fun y => marked (x ^^^ y))
  rw [← d,List.toFinset_card_of_nodup (distinct.filter _),response x hx,nsmul_eq_mul]
  norm_num

/-- If the eight signed reflections preserve T on the 81 weights, then T is alternating and equals s
times `Cartan` there for a unique complex s. For this s every listed weight w has `amount T w` equal
to 20‖s‖². -/
theorem consequences {T : Cochain} (h : preserves T) :
    Alternating T ∧ ∃! s : ℂ, agrees T s ∧ ∀ w ∈ wordList, amount T w = 20*‖s‖^2 := by
  obtain ⟨s,a,v⟩ := (rigidity T).mp h
  exact ⟨automatic h,s,⟨a,uniform a⟩,fun t q => v t q.1⟩
#print axioms consequences
end SignedWords
