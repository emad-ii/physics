module

public import Derivations.SignedMass

@[expose] public section

/-! The six contractions are compared in the common coordinates of the three complementary modes. A
matrix that commutes with the six matrices `gramLine i j`, i ≠ j, is diagonal, and one that also
commutes with the six maps `order i j` is a scalar. -/
namespace Physics.SlotOrbit
noncomputable section
open EightBridge BeforeProjection SignedMass
open EightCurrent (Three)
open scoped Matrix

def order (i j : Fin 3) : Three := fun f k => if f = slot i j k then 1 else 0

def gramLine (i j : Fin 3) : Three :=
  order i j * excess i j * (order i j)ᵀ

theorem transported (b : EightBridge.Facts) {i j : Fin 3} (h : i ≠ j) :
    gramLine i j = axis (slot i j 1) := by
  rw [gramLine,(line b i j h).1]
  ext a c
  simp [Matrix.mul_apply,Fin.sum_univ_three,Pairing.P,order,axis,
    Matrix.single_apply,eq_comm]
  split_ifs <;> simp_all

theorem total (b : EightBridge.Facts) :
    gramLine 0 1 + gramLine 0 2 + gramLine 1 0 +
    gramLine 1 2 + gramLine 2 0 + gramLine 2 1 = (2:ℂ) • (1:Three) := by
  rw [transported b (by decide : (0:Fin 3) ≠ 1), transported b (by decide : (0:Fin 3) ≠ 2),
    transported b (by decide : (1:Fin 3) ≠ 0), transported b (by decide : (1:Fin 3) ≠ 2),
    transported b (by decide : (2:Fin 3) ≠ 0), transported b (by decide : (2:Fin 3) ≠ 1)]
  change axis 0 + axis 1 + axis 0 + axis 2 + axis 1 + axis 2 = _
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [axis,Matrix.single_apply]

def KeepsLines (X : Three) : Prop :=
  ∀ i j, i ≠ j → Commute X (gramLine i j)

def KeepsOrders (X : Three) : Prop :=
  ∀ i j, i ≠ j → Commute X (order i j)

theorem diagonal (b : EightBridge.Facts) (X : Three) :
    KeepsLines X ↔ X = Matrix.diagonal X.diag := by
  constructor
  · intro h
    ext f g
    by_cases fg : f = g
    · simp [fg]
    obtain ⟨i,j,ne,e⟩ := (show ∀ a : Fin 3, ∃ i j, i ≠ j ∧ slot i j 1 = a by decide) g
    have c := h i j ne
    rw [transported b ne,e,axis] at c
    have v := congrArg (fun M : Three => M f g) c.eq
    simpa [fg] using v
  · intro e i j ne
    rw [transported b ne]
    nth_rw 1 [e]
    show _ * _ = _ * _
    ext f g
    simp [Matrix.diagonal_mul,Matrix.mul_diagonal,axis,Matrix.single_apply]
    split_ifs with h
    · rw [← h.1,← h.2]
    simp

/-- Every matrix unit, diagonal or off-diagonal, is a product of one matrix `gramLine i j`, one map
`order k l` and one matrix `gramLine m n`, each at a pair of distinct indices. -/
theorem units (b : EightBridge.Facts) (f g : Fin 3) :
    ∃ i j k l m n, i ≠ j ∧ k ≠ l ∧ m ≠ n ∧
      gramLine i j * order k l * gramLine m n = Matrix.single f g 1 := by
  have all : ∀ a : Fin 3, ∃ i j, i ≠ j ∧ slot i j 1 = a := by decide
  obtain ⟨i,j,h,u⟩ := all f
  obtain ⟨m,n,t,v⟩ := all g
  obtain ⟨k,l,p,w⟩ := (show ∀ a c : Fin 3, ∃ k l, k ≠ l ∧ slot k l c = a by decide) f g
  refine ⟨i,j,k,l,m,n,h,p,t,?_⟩
  rw [transported b h,transported b t,u,v,axis,axis]
  ext a c
  by_cases x : c = g
  · subst c
    by_cases y : a = f
    · subst a
      simp [order,w]
    simp [y,Ne.symm y]
  simp [x,Ne.symm x]

theorem scalar (b : EightBridge.Facts) (X : Three) :
    KeepsLines X ∧ KeepsOrders X ↔ ∃! c : ℂ, X = c • (1:Three) := by
  constructor
  · rintro ⟨p,q⟩
    have h (f g : Fin 3) : Commute X (Matrix.single f g 1) := by
      obtain ⟨i,j,k,l,m,n,u,v,w,t⟩ := units b f g
      rw [← t]
      exact ((p i j u).mul_right (q k l v)).mul_right (p m n w)
    refine ⟨X 0 0,?_,?_⟩
    · ext f g
      by_cases e : f = g
      · subst g
        simpa using congrArg (fun M : Three => M f 0) (h f 0).eq
      simpa [e] using congrArg (fun M : Three => M f g) (h g g).eq
    · intro c e
      simp [e]
  · rintro ⟨c,rfl,_⟩
    have h (Y : Three) : Commute (c • (1:Three)) Y := by
      show _ * _ = _ * _
      simp
    exact ⟨fun _ _ _ => h _,fun _ _ _ => h _⟩

end
end Physics.SlotOrbit
