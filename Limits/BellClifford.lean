module

public import Limits.VacuumBell

@[expose] public section

namespace Physics.ModeBell
open FieldTheory.Vacuum FieldTheory.Vacuum.WeylOccupation FieldTheory.Vacuum.WeylBasis
open Equilibrium.Heat
open VacuumBell (binary chsh)
open scoped ComplexOrder Topology
noncomputable section
local notation "A" => FieldAlgebra
local notation "St" => State FieldAlgebra
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 140000

/-! A choice of two commuting even algebras of Majorana quadratures of the
same signed modes. The two settings on each side are quadratic. The
quadratures themselves are odd. The split is algebraic, in mode space. -/

def P (i : Mode) : A := lower i + star (lower i)
def Q (i : Mode) : A := Complex.I • (star (lower i) - lower i)
def signOp (i : Mode) : A := 1 - (Equilibrium.Heat.number i + Equilibrium.Heat.number i)
def blade (x y : A) : A := Complex.I • (x * y)
def left (i j : Mode) : A := blade (P i) (P j)
def right (i j : Mode) : A := -blade (Q i) (Q j)
def turn (x y : A) : A := VacuumBell.t • (x+y)
def rPlus (i j k : Mode) := turn (right i j) (right i k)
def rMinus (i j k : Mode) := turn (right i j) (-(right i k))
def Flip (x y : A) : Prop := x * y = -(y * x)

variable {x y z w : A} {i j k : Mode}

theorem Flip.rev (h : Flip x y) : Flip y x :=
  (neg_eq_iff_eq_neg.mpr h).symm

theorem Flip.join (h : Flip x y) (g : Flip x z) : Flip x (y+z) := by
  unfold Flip at *
  rw [mul_add,add_mul,h,g,neg_add]

theorem Flip.diff (h : Flip x y) (g : Flip x z) : Flip x (y-z) := by
  unfold Flip at *
  rw [mul_sub,sub_mul,h,g]
  abel

theorem Flip.scale (h : Flip x y) (c : ℂ) : Flip x (c • y) := by
  unfold Flip at *
  rw [mul_smul_comm,smul_mul_assoc,h,smul_neg]

theorem Flip.pair (h : Flip x y) (g : Flip x z) : Commute x (blade y z) := by
  unfold Commute SemiconjBy blade Flip at *
  rw [mul_smul_comm,smul_mul_assoc,←mul_assoc,h,neg_mul,mul_assoc,g,mul_neg,neg_neg,mul_assoc]

private theorem ss (i : Mode) : star (lower i) * star (lower i) = 0 := by
  simpa only [star_mul,star_zero] using congrArg star (square i)

private theorem si : star Complex.I = -Complex.I := by simp

theorem p_binary (i : Mode) : binary (P i) := by
  constructor
  · simp [P,add_comm]
  · simp only [P,add_mul,mul_add,square,ss,zero_add,add_zero]
    rw [add_comm]; exact mixed i

theorem q_binary (i : Mode) : binary (Q i) := by
  constructor
  · simp only [Q,star_smul,si,star_sub,star_star,neg_smul,← smul_neg,neg_sub]
  · have e := mixed i
    unfold Equilibrium.Heat.number at e
    rw [Q,smul_mul_assoc,mul_smul_comm,smul_smul,Complex.I_mul_I,neg_smul,one_smul,
      sub_mul,mul_sub,mul_sub,ss,square,zero_sub,sub_zero,neg_sub,sub_neg_eq_add,e]

theorem pq_sign (i : Mode) : P i * Q i = Complex.I • signOp i := by
  have h := eq_sub_of_add_eq (mixed i)
  rw [P,Q,mul_smul_comm,add_mul,mul_sub,mul_sub,square,ss,sub_zero,zero_sub,h,signOp]
  change Complex.I • (1 - Equilibrium.Heat.number i + -Equilibrium.Heat.number i) = _
  congr 1
  abel

private theorem adj_flip (_ne : i ≠ j) : Flip (star (lower i)) (star (lower j)) := by
  simpa only [Flip,star_mul,star_neg] using congrArg star (anticomm j i)

private theorem lowerP (ne : i ≠ j) : Flip (lower i) (P j) :=
  Flip.join (anticomm i j) (anticomm' ne)
private theorem upperP (ne : i ≠ j) : Flip (star (lower i)) (P j) :=
  (Flip.rev (anticomm' ne.symm)).join (adj_flip ne)

theorem pp (ne : i ≠ j) : Flip (P i) (P j) :=
  ((lowerP ne).rev.join (upperP ne).rev).rev

theorem pq (i j : Mode) : Flip (P i) (Q j) := by
  by_cases h : i = j
  · subst j
    unfold Flip P Q
    rw [mul_smul_comm,smul_mul_assoc,← smul_neg]
    simp only [add_mul,sub_mul,mul_add,mul_sub,ss,square,sub_zero,zero_add,add_zero,zero_sub]
    congr 1
    abel
  · exact ((upperP (Ne.symm h)).rev.diff (lowerP (Ne.symm h)).rev).scale _

theorem qq (ne : i ≠ j) : Flip (Q i) (Q j) := by
  have a : Flip (lower i) (Q j) := (Flip.diff (anticomm' ne) (anticomm i j)).scale _
  have b : Flip (star (lower i)) (Q j) :=
    ((adj_flip ne).diff (Flip.rev (anticomm' ne.symm))).scale _
  exact ((b.rev.diff a.rev).scale _).rev

end
end Physics.ModeBell
