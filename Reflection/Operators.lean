module

public import Reflection.Return
public import Physics.Cascade.Occupation

@[expose] public section

/-!
# The central correction from the creation and annihilation matrices
The matrices are `mode` from Physics/Quantum/Occupation.lean. No central action or complement
equivariance is supplied as an axiom.
-/
namespace Return.Operators
open FieldTheory.Vacuum.Finite Matrix
open Physics.Closure (form)
noncomputable section
set_option maxHeartbeats 1800000

abbrev Algebra (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
def E (n : ℕ) (i j : Fin n) := mode n i true * mode n j false

def gamma (n : ℕ) : Algebra n →ₗ[ℂ] Mat n where
  toFun A := ∑ i, ∑ j, A i j • E n i j
  map_add' A B := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' a A := by simp [smul_smul,Finset.smul_sum]

theorem contracted (n : ℕ) (i j : Fin n) :
    (E n i j)ᵀ * form n + form n * E n i j =
      if i = j then form n else 0 := by
  have sq : -((-1:ℂ)^n) * -((-1:ℂ)^n) = 1 := by rw [neg_mul_neg,← mul_pow]; simp
  have t := exchange n i j true false
  simp at t
  have r : (E n i j)ᵀ * form n = form n * (mode n j false * mode n i true) := by
    rw [E,transpose_mul,mul_assoc,Physics.Closure.dual,Matrix.mul_smul,
      ← mul_assoc,Physics.Closure.dual,Matrix.smul_mul,smul_smul,sq,one_smul,mul_assoc]
  rw [r,E,add_comm,← mul_add,t]
  split <;> simp

theorem trace_action (n : ℕ) (A : Algebra n) :
    (gamma n A)ᵀ * form n + form n * gamma n A = A.trace • form n := by
  change (∑ i, ∑ j, A i j • E n i j)ᵀ * form n +
    form n * (∑ i, ∑ j, A i j • E n i j) = _
  simp only [Matrix.transpose_sum,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib,
    transpose_smul,Matrix.smul_mul,Matrix.mul_smul,← smul_add,contracted]
  simp [smul_ite,trace,Finset.sum_smul]

theorem live (n : ℕ) : form n ≠ 0 := by
  intro h
  have q := (Physics.Closure.metric n).1
  rw [h,transpose_zero,zero_mul] at q
  let i := occupation n (fun _ => true)
  have a := congrFun (congrFun q i) i
  simp at a

/-- The half-trace shift is the unique scalar correction that makes the
infinitesimal action preserve the signed complement. -/
theorem unique_shift (n : ℕ) (A : Algebra n) (c : ℂ) :
    (gamma n A - c • (1 : Mat n))ᵀ * form n + form n * (gamma n A - c • (1 : Mat n)) = 0 ↔
      c = A.trace / 2 := by
  rw [transpose_sub,transpose_smul,transpose_one,sub_mul,mul_sub,Matrix.smul_mul,
    Matrix.mul_smul,one_mul,mul_one,sub_add_sub_comm,trace_action,← add_smul,sub_eq_zero]
  constructor
  · intro h
    have v := smul_left_injective ℂ (live n) h
    linear_combination -v/2
  · intro h
    rw [h]
    congr 1
    ring

theorem central (n : ℕ) : gamma n 1 = ∑ i, E n i i := by
  change (∑ i, ∑ j, (1 : Algebra n) i j • E n i j) = _
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp
  intro j _ h
  simp [one_apply,Ne.symm h]

theorem diagonal_unit (n : ℕ) (i : Fin n) (v w : Bits n) :
    E n i i v w = E n i i w w * (1 : Mat n) v w := by
  unfold E
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun i => ?_) i
    · cases v <;> cases w <;> simp [head,fromBlocks_multiply,Matrix.one_apply]
    · cases v <;> cases w <;> simp [tail,fromBlocks_multiply,Matrix.one_apply]
      all_goals
        rename_i a b
        simpa [Matrix.one_apply] using ih i a b

theorem diagonal_action (n : ℕ) (v w : Bits n) :
    gamma n 1 v w = gamma n 1 w w * (1 : Mat n) v w := by
  rw [central,Matrix.sum_apply,Matrix.sum_apply,Finset.sum_mul]
  exact Finset.sum_congr rfl (fun i _ => diagonal_unit _ i v w)

theorem word_count (n : ℕ) (p : Fin n → Bool) (i : Fin n) :
    expectation n p (E n i i) = if p i then 0 else 1 := by
  have m := exchange n i i true false
  simp at m
  have t := congrArg (expectation n p) m
  rw [expectation_one] at t
  have e := expectation_reading n p i
  rw [star_mode] at e
  change expectation n p (mode n i false * mode n i true) = _ at e
  change expectation n p (E n i i) + expectation n p (mode n i false * mode n i true) = 1 at t
  rw [e] at t
  cases h : p i <;> simp [h] at t ⊢ <;> exact t

#print axioms unique_shift
end
end Return.Operators
