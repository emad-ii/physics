module

public import Reflection.FamilyBridge

@[expose] public section

/-!
# An invariant of six triples
The two products use exactly the same vertices in each argument.
Every separable rescaling multiplies them by the same factor.
-/
namespace SignedWords.Packets
open Physics.TwoClocks Physics.Family
set_option maxHeartbeats 1400000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 2048

/-- Every table with the entry norms of `incidence` that is unchanged under cyclic permutation of
its three arguments satisfies `Physics.Family.Comparison` with three moving and five fixed slots. -/
theorem comparison_of_norm (T : V → V → V → ℂ)
    (m : ∀ i j k, ‖T i j k‖ = ‖incidence i j k‖)
    (c : ∀ i j k, T i j k = T j k i) : Comparison 3 5 T := by
  have u := Physics.Family.witness
  have nz (i j k) : T i j k ≠ 0 ↔ incidence i j k ≠ 0 := by
    rw [← norm_ne_zero_iff,m,norm_ne_zero_iff]
  refine ⟨u.connected,?_,fun i j k h => u.conserved i j k ((nz _ _ _).mp h),c,?_⟩
  · obtain ⟨i,j,k,v⟩ := u.operators
    exact ⟨i,j,k,(nz _ _ _).mpr v⟩
  · obtain ⟨r,p,h⟩ := u.score
    refine ⟨r,p,fun i => ?_⟩
    simp only [m]
    exact h i

theorem comparison : Comparison 3 5 signed :=
  comparison_of_norm signed same_size (fun i j k =>
    (alternating _ (exact_key i).1 _ (exact_key j).1 _ (exact_key k).1).2)

theorem skew_signed (i j k : V) : signed i j k = -signed j i k :=
  (alternating _ (exact_key i).1 _ (exact_key j).1 _ (exact_key k).1).1

noncomputable def v (f : Fin 3) (a : Fin 27) : V :=
  (Equiv.ofBijective slot Physics.Family.slot_bijective).symm (f,a)

theorem address_v (f : Fin 3) (a : Fin 27) : slot (v f a) = (f,a) :=
  (Equiv.ofBijective slot Physics.Family.slot_bijective).apply_symm_apply (f,a)

def sample (a b c : Fin 27) (d : Bool) : Prop :=
  (tag 0,Physics.Family.code a) + (tag 1,Physics.Family.code b) + (tag 2,Physics.Family.code c) = (0,0) ∧
  address 0 a + address 1 b + address 2 c = 0 ∧
  decide (Physics.Rotation.sign (address 0 a) (address 1 b) % 2 = 1) = d
instance (a b c : Fin 27) (d : Bool) : Decidable (sample a b c d) := by
  unfold sample
  infer_instance

theorem entry_sample {a b c : Fin 27} {d : Bool} (h : sample a b c d) :
    incidence (v 0 a) (v 1 b) (v 2 c) = 1 ∧
    signed (v 0 a) (v 1 b) (v 2 c) = turn d 1 := by
  constructor
  · unfold incidence key
    simp only [address_v,h.1,Prod.mk_zero_zero,ite_true]
    norm_num
  · simp only [signed,wordOf,Cartan,address_v,h.2.1,h.2.2,ite_true]

theorem six : sample 0 1 2 true ∧ sample 12 3 23 true ∧ sample 13 26 4 false ∧
    sample 0 3 4 false ∧ sample 13 1 23 false ∧ sample 12 26 2 true := by decide +kernel

abbrev Tensor := V → V → V → ℂ
noncomputable def entryAt (T : Tensor) (a b c : Fin 27) := T (v 0 a) (v 1 b) (v 2 c)
noncomputable def left (T : Tensor) :=
  entryAt T 0 1 2 * entryAt T 12 3 23 * entryAt T 13 26 4
noncomputable def right (T : Tensor) :=
  entryAt T 0 3 4 * entryAt T 13 1 23 * entryAt T 12 26 2

theorem products :
    left incidence = 1 ∧ right incidence = 1 ∧ left signed = 1 ∧ right signed = -1 := by
  obtain ⟨a,b,c,d,e,f⟩ := six
  obtain ⟨a₁,a₂⟩ := entry_sample a
  obtain ⟨b₁,b₂⟩ := entry_sample b
  obtain ⟨c₁,c₂⟩ := entry_sample c
  obtain ⟨d₁,d₂⟩ := entry_sample d
  obtain ⟨e₁,e₂⟩ := entry_sample e
  obtain ⟨f₁,f₂⟩ := entry_sample f
  simp only [left,right,entryAt,a₁,a₂,b₁,b₂,c₁,c₂,d₁,d₂,e₁,e₂,f₁,f₂]
  norm_num [turn]

def diagonal (T U : Tensor) : Prop :=
  ∃ a b c : V → ℂ, ∀ i j k, U i j k = a i * b j * c k * T i j k

theorem balanced {T U : Tensor} (h : diagonal T U) :
    left U * right T = right U * left T := by
  obtain ⟨a,b,c,t⟩ := h
  unfold left right entryAt
  simp only [t]
  ring

/-- Even separate complex factors for every label of each of the three
arguments cannot account for the discrepancy. No nonzero assumption needed. -/
theorem obstruction : ¬ diagonal incidence signed ∧ ¬ diagonal signed incidence := by
  obtain ⟨a,b,c,d⟩ := products
  constructor <;> intro h <;> have e := balanced h <;> norm_num [a,b,c,d] at e

/-- Both tables satisfy the family comparison and skew condition. -/
theorem two_witnesses :
    Comparison 3 5 incidence ∧ Comparison 3 5 signed ∧
    (∀ i j k, incidence i j k = -incidence j i k) ∧
    (∀ i j k, signed i j k = -signed j i k) ∧
    (∀ i j k, ‖signed i j k‖ = ‖incidence i j k‖) ∧
    ¬ diagonal incidence signed :=
  ⟨Physics.Family.witness,comparison,Physics.Family.skew,skew_signed,same_size,obstruction.1⟩

/-- In the fixed coordinates, no extension to roots invariant under the signed reflections can have
exactly `incidence` as its coefficient table. -/
theorem incidence_fails (T : Cochain)
    (e : ∀ i j k, T (wordOf i) (wordOf j) (wordOf k) = incidence i j k) :
    ¬ preserves T := by
  intro h
  obtain ⟨s,hs,_⟩ := (rigidity T).mp h
  refine obstruction.2 ⟨fun _ => s,fun _ => 1,fun _ => 1,?_⟩
  intro i j k
  rw [← e,hs _ (exact_key i).1 _ (exact_key j).1 _ (exact_key k).1,mul_one,mul_one]
  rfl

#print axioms two_witnesses
#print axioms incidence_fails
end SignedWords.Packets
