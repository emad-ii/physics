module

public import Reflection.Sectors

@[expose] public section

namespace Return.Operators
open FieldTheory.Vacuum.Finite Matrix
open Physics.Closure (form)
set_option maxHeartbeats 1800000
noncomputable section

theorem commute_mode (n : ℕ) (i j : Fin n) (b : Bool) :
    E n i i * mode n j b - mode n j b * E n i i =
    if i = j then (if b then mode n j b else -mode n j b) else 0 := by
  have m := exchange n i j false b
  have l := exchange n i j true b
  have h (A B C : Mat n) : (A*B)*C - C*(A*B) = A*(B*C+C*B) - (A*C+C*A)*B := by
    rw [mul_add,add_mul,mul_assoc,mul_assoc,mul_assoc]
    abel
  unfold E
  rw [h,m,l]
  by_cases e : i = j
  · subst i
    cases b <;> simp
  · cases b <;> simp [e]

theorem number_mode (n : ℕ) (j : Fin n) (b : Bool) :
    gamma n 1 * mode n j b - mode n j b * gamma n 1 =
      if b then mode n j b else -mode n j b := by
  rw [central,Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
  simp only [commute_mode]
  simp

theorem commutes (n : ℕ) (A : Algebra n) :
    gamma n 1 * gamma n A = gamma n A * gamma n 1 := by
  have h (i j : Fin n) : gamma n 1 * E n i j = E n i j * gamma n 1 := by
    have a := number_mode n i true
    have b := number_mode n j false
    simp only [Bool.false_eq_true,ite_false,ite_true] at a b
    change _ * (_ * _) = _ * _ * _
    rw [← mul_assoc,sub_eq_iff_eq_add.mp a,add_mul,mul_assoc,
      sub_eq_iff_eq_add.mp b,mul_add,mul_neg,← mul_assoc]
    abel
  change _ * (∑ i, ∑ j, A i j • E n i j) = (∑ i, ∑ j, A i j • E n i j) * _
  simp only [Finset.mul_sum,Finset.sum_mul,Matrix.mul_smul,Matrix.smul_mul,h]

/-- No matrix element between different number sectors survives. -/
theorem no_leakage {n : ℕ} (A : Algebra n) (v w : Bits n)
    (ne : gamma n 1 v v ≠ gamma n 1 w w) : gamma n A v w = 0 := by
  have d : gamma n 1 = Matrix.diagonal (fun i => gamma n 1 i i) := by
    ext i j
    rw [diagonal_action n i j]
    by_cases e : i = j <;> simp [Matrix.one_apply,Matrix.diagonal,e]
  have q := commutes n A
  have r : (Matrix.diagonal (fun i => gamma n 1 i i)) * gamma n A =
      gamma n A * (Matrix.diagonal (fun i => gamma n 1 i i)) := by
    rw [← d,q]
  have e := congrFun (congrFun r v) w
  rw [Matrix.diagonal_mul,Matrix.mul_diagonal] at e
  exact (mul_eq_zero.mp (show (gamma n 1 v v - gamma n 1 w w)*gamma n A v w = 0 by
    rw [sub_mul,e,mul_comm,sub_self])).resolve_left (sub_ne_zero.mpr ne)

/-- Let 0 < n and k ≤ n. Then n = 4k exactly when every matrix A has a scalar c for which `gamma n A
- c • 1` infinitesimally preserves the signed complement form and agrees with `gamma n (reflect A)`
on the columns of sector k. By `unique_shift` this c is half the trace of A. -/
theorem simultaneous (n k : ℕ) (hn : 0 < n) (hk : k ≤ n) :
    (∀ A : Algebra n, ∃ c : ℂ,
      (gamma n A - c • (1 : Mat n))ᵀ * form n + form n * (gamma n A - c • (1 : Mat n)) = 0 ∧
      cols n k (gamma n (reflect A)) = cols n k (gamma n A - c • (1 : Mat n))) ↔ n = 4*k := by
  rw [← actual n k hn hk]
  constructor
  · intro h A
    obtain ⟨c,s,t⟩ := h A
    rw [(unique_shift _ _ _).mp s] at t
    exact t
  · intro h A
    exact ⟨_,(unique_shift _ _ _).mpr rfl,h A⟩

#print axioms simultaneous
#print axioms no_leakage
end
end Return.Operators
