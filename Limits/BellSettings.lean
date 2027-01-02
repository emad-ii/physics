module

public import Limits.BellClifford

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

variable {x y z w : A} {i j k l : Mode}

structure Settings (a b c d : A) : Prop where
  binary_a : binary a
  binary_b : binary b
  binary_c : binary c
  binary_d : binary d
  ac : Commute a c
  ad : Commute a d
  bc : Commute b c
  bd : Commute b d

theorem blade_binary (u : binary x) (v : binary y) (h : Flip x y) :
    binary (blade x y) := by
  have si : star Complex.I = -Complex.I := by simp
  constructor
  · rw [blade,star_smul,si,star_mul,u.1,v.1,h.rev,smul_neg,neg_smul,neg_neg]
  · rw [blade,smul_mul_assoc,mul_smul_comm,smul_smul,Complex.I_mul_I,neg_smul,one_smul,
      mul_assoc,←mul_assoc y,h.rev,neg_mul,mul_assoc x y y,v.2,mul_one,mul_neg,u.2,neg_neg]

theorem neg_binary (u : binary x) : binary (-x) := by
  simp only [binary,star_neg,u.1,neg_mul,mul_neg,neg_neg,u.2,and_self]

theorem blade_flip (u : binary x) (h : Flip x y) (g : Flip x z) (f : Flip y z) :
    Flip (blade x y) (blade x z) := by
  have eq (v w : A) (e : Flip x v) : blade x v * blade x w = v*w := by
    rw [blade,blade,smul_mul_assoc,mul_smul_comm,smul_smul,Complex.I_mul_I,neg_smul,one_smul,
      mul_assoc,←mul_assoc v,e.rev,neg_mul,mul_neg,neg_neg,←mul_assoc x,←mul_assoc,u.2,one_mul]
  rw [Flip,eq y z h,eq z y g,f]

theorem turn_binary (u : binary x) (v : binary y) (h : Flip x y) :
    binary (turn x y) := by
  have eq : VacuumBell.t * VacuumBell.t = (1/2 : ℂ) := by
    unfold VacuumBell.t
    rw [← Complex.ofReal_mul]
    have b : Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) = (1/2 : ℝ) := by
      nlinarith [Real.sq_sqrt (show (2:ℝ) ≥ 0 by norm_num)]
    rw [b];norm_num
  have e : star VacuumBell.t = VacuumBell.t := by simp [VacuumBell.t]
  constructor
  · rw [turn,star_smul,e,star_add,u.1,v.1]
  · have f : (x+y)*(x+y) = (2:ℂ) • (1:A) := by
      rw [add_mul,mul_add,mul_add,u.2,v.2,h,two_smul];abel
    rw [turn,smul_mul_assoc,mul_smul_comm,f,smul_smul,← mul_smul,eq]
    norm_num

theorem separated (i j k l : Mode) : Commute (left i j) (right k l) := by
  have a := (pq i k).pair (pq i l)
  have b := (pq j k).pair (pq j l)
  exact ((a.symm.mul_right b.symm).symm.smul_left Complex.I).neg_right

theorem settings (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    Settings (left i j) (left i k) (rPlus i j k) (rMinus i j k) := by
  have r : binary (right i j) := neg_binary (blade_binary (q_binary i) (q_binary j) (qq ij))
  have s : binary (right i k) := neg_binary (blade_binary (q_binary i) (q_binary k) (qq ik))
  have f : Flip (right i j) (right i k) := by
    simpa only [Flip,right,neg_mul,mul_neg,neg_neg] using
      blade_flip (q_binary i) (qq ij) (qq ik) (qq jk)
  have g : Flip (right i j) (-(right i k)) := by
    rw [Flip,mul_neg,neg_mul,f]
  refine ⟨blade_binary (p_binary i) (p_binary j) (pp ij),
    blade_binary (p_binary i) (p_binary k) (pp ik),turn_binary r s f,turn_binary r (neg_binary s) g,
    ?_,?_,?_,?_⟩
  · exact ((separated i j i j).add_right (separated i j i k)).smul_right _
  · exact ((separated i j i j).add_right (separated i j i k).neg_right).smul_right _
  · exact ((separated i k i j).add_right (separated i k i k)).smul_right _
  · exact ((separated i k i j).add_right (separated i k i k).neg_right).smul_right _

theorem pairing (i j : Mode) : left i j * right i j = signOp i * signOp j := by
  have e : (P i * P j) * (Q i * Q j) = -((P i * Q i) * (P j * Q j)) := by
    rw [mul_assoc,←mul_assoc (P j),pq j i,neg_mul,mul_neg,mul_assoc,mul_assoc]
  rw [left,right,mul_neg,blade,blade,smul_mul_assoc,mul_smul_comm,smul_smul,
    Complex.I_mul_I,neg_smul,one_smul,neg_neg,e,pq_sign,pq_sign,smul_mul_assoc,
    mul_smul_comm,smul_smul,Complex.I_mul_I,neg_smul,one_smul,neg_neg]

def experiment (i j k : Mode) := chsh (left i j) (left i k) (rPlus i j k) (rMinus i j k)

/-- The Bell observable is a linear combination of two commuting occupation parities. -/
theorem operator (i j k : Mode) :
    experiment i j k = (↑(Real.sqrt 2) : ℂ) •
      (signOp i * signOp j + signOp i * signOp k) := by
  have e : VacuumBell.t * 2 = (↑(Real.sqrt 2) : ℂ) := by
    simp only [VacuumBell.t,Complex.ofReal_div,Complex.ofReal_ofNat]
    ring
  have s : rPlus i j k + rMinus i j k = (↑(Real.sqrt 2) : ℂ) • right i j := by
    unfold rPlus rMinus turn
    rw [←smul_add,←e,mul_smul,two_smul];congr 1;abel
  have d : rPlus i j k - rMinus i j k = (↑(Real.sqrt 2) : ℂ) • right i k := by
    unfold rPlus rMinus turn
    rw [←smul_sub,←e,mul_smul,two_smul];congr 1;abel
  rw [experiment,chsh,s,d,mul_smul_comm,mul_smul_comm,←smul_add,pairing,pairing]

end
end Physics.ModeBell
