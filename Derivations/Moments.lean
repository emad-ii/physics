module

public import Physics.Cascade.EightCurrent
import Batteries.Tactic.OpenPrivate
import all Physics.Cascade.Affine
import all Physics.Cascade.Maxwell
import all Physics.Cascade.EightCurrent

@[expose] public section

/-! # First moments before the current projection

The current differentiates both arguments of the equal-point kernel
together. Retain one derivative of just the first argument instead. Its
three traces and six symmetric Clifford moments recover exactly the nine
coordinates erased by the entire current history. All matrices are complex.
The energy convention here is the signed eigenvalue of the Weyl generator.
-/
open private Physics.Affine.derivative Physics.Affine.otherD from Physics.Cascade.Affine
open private Physics.MaxCurrent.axes from Physics.Cascade.Maxwell
open private Physics.EightCurrent.chart_onto from Physics.Cascade.EightCurrent

namespace Physics.Moments
noncomputable section
open FieldTheory.Vacuum FieldTheory.Vacuum.ConcreteWeyl FieldTheory.Vacuum.Geometry
open EightCurrent
open scoped Matrix
open Complex (I)
set_option maxHeartbeats 3000000

def pole : Gauge.Pair := ![1,0]
def value : Columns := T 1 pole
def frame (i : Fin 3) : Columns := T 1 (-(clifford i *ᵥ pole)) - T 0 pole

/-- Both matrices come from evaluation of the polynomial spinors and
their frame derivatives at one event. -/
theorem event (facts : EightCurrent.Facts) :
    ∃ x : FrameBoost.S, value = waves 0 x ∧
      ∀ i a j, frame i a j = Affine.atPoint x (ConcreteWeyl.deriv i (Affine.eight j)) a := by
  obtain ⟨x,h⟩ := Physics.EightCurrent.chart_onto pole (by
    simp [Gauge.unitPoint,pole,Fin.sum_univ_two])
  refine ⟨x,by simp [facts.waves,h,Evolution.phase_zero,value],?_⟩
  intro i a j
  cases j using Fin.addCases (m:=5) (n:=3) with
  | left k =>
    rw [Affine.eight,Fin.addCases_left]
    cases k using Fin.addCases (m:=3) (n:=2) with
    | left j =>
      rw [Affine.mode,Fin.addCases_left,Physics.Affine.derivative,Physics.MaxCurrent.axes,h]
      fin_cases j <;> simp [frame,T]
    | right j =>
      rw [Affine.mode,Fin.addCases_right,Physics.Affine.derivative]
      fin_cases j <;> simp [frame,T]
  | right j =>
    rw [Affine.eight,Fin.addCases_right,Physics.Affine.otherD,Physics.MaxCurrent.axes,h]
    fin_cases j <;> simp [frame,T]

def moment (M : Eight) (i : Fin 3) := frame i * M * valueᴴ
def momentum (M : Eight) (i : Fin 3) := (moment M i).trace
def stress (M : Eight) : Three := fun i j => (clifford j * moment M i).trace
def energy (M : Eight) : ℂ := ∑ j, (frequency j : ℂ) * M j j

theorem lost_energy (D : Three) : energy (K D) = -2*D.trace := by
  norm_num [energy,K,low,frequency,Matrix.trace,Fin.sum_univ_succ]
  ring

theorem lost_momentum (D : Three) (i : Fin 3) :
    momentum (K D) i = 2*(D (i+1) (i+2) - D (i+2) (i+1)) := by
  fin_cases i <;>
    norm_num [momentum,moment,frame,value,pole,T,Affine.mate,clifford,spinA,spinB,spinC,
      K,Matrix.mulVec,dotProduct,Matrix.trace_fin_two,Matrix.mul_apply,Fin.sum_univ_succ,
      show (1:Fin 3)+2=0 from rfl,show (2:Fin 3)+1=0 from rfl,show (2:Fin 3)+2=1 from rfl] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

theorem lost_stress (D : Three) (i j : Fin 3) :
    stress (K D) i j = 2*(D i j + D j i - if i = j then D.trace else 0) := by
  simp only [stress,Matrix.trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    norm_num [moment,frame,value,pole,T,Affine.mate,clifford,spinA,spinB,spinC,
      K,Matrix.mulVec,dotProduct,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_succ] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

/-- Weight one argument of the two-point matrix by the signed
generator, retaining the first time derivative before identifying points. -/
def weighted : Columns := fun a j => (frequency j : ℂ) * value a j

def temporal (M : Eight) : Gauge.Two := weighted * M * valueᴴ

theorem jets (facts : EightCurrent.Facts) :
    ∃ x : FrameBoost.S, value = waves 0 x ∧
      (∀ i a j, frame i a j = Affine.atPoint x (ConcreteWeyl.deriv i (Affine.eight j)) a) ∧
      ∀ a j, HasDerivAt (fun t => waves t x a j) (-I * weighted a j) 0 := by
  obtain ⟨x,h,k⟩ := event facts
  refine ⟨x,h,k,?_⟩
  intro a j
  unfold weighted
  rw [h]
  unfold waves
  rw [show -I * ((frequency j:ℂ) * (Evolution.phase (frequency j) 0 * Affine.atPoint x (Affine.eight j) a)) =
    (-(frequency j:ℂ) * I) * (Evolution.phase (frequency j) 0 * Affine.atPoint x (Affine.eight j) a)
    by ring]
  exact Evolution.mode_derivative ..

theorem lost_temporal (D : Three) : temporal (K D) = low D := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [temporal,weighted,value,pole,T,Affine.mate,clifford,spinA,spinB,spinC,frequency,
      K,low,Matrix.mulVec,dotProduct,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_succ] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

/-- On the space of coefficients hidden from the currents these first moments have the symmetry and
trace relation of a massless stress tensor. The time-space entry computed from the time derivative
equals −i times the trace of the spatial derivative. -/
theorem balance (facts : EightCurrent.Facts) (M : Eight) (h : silent M) :
    (temporal M).trace = energy M ∧ (stress M).trace = energy M ∧
    (∀ i j, stress M i j = stress M j i) ∧
    ∀ i, I * (clifford i * temporal M).trace = -I * momentum M i := by
  obtain ⟨D,rfl,_⟩ := (facts.reduction.kernel M).mp ((facts.physical M).mp h)
  rw [lost_temporal,lost_energy]
  refine ⟨?_,?_,?_,?_⟩
  · simp [low,Matrix.trace_fin_two]
    ring
  · simp [Matrix.trace,Fin.sum_univ_three,lost_stress]
    ring
  · intro i j
    simp only [lost_stress,eq_comm (a := i),add_comm (D i j)]
  · intro i
    rw [lost_momentum]
    simp only [Matrix.trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two]
    fin_cases i <;>
      norm_num [clifford,spinA,spinB,spinC,low, show (1:Fin 3)+2=0 from rfl,
        show (2:Fin 3)+1=0 from rfl,show (2:Fin 3)+2=1 from rfl] <;>
      ring_nf <;> rw [show I^3 = -I by rw [pow_succ,Complex.I_sq]; ring] <;> ring

private theorem kill (D : Three) (p : ∀ i, momentum (K D) i = 0)
    (s : ∀ i j, stress (K D) i j = 0) : D = 0 := by
  have t : D.trace = 0 := by
    have a := s 0 0
    have b := s 1 1
    have c := s 2 2
    simp only [lost_stress,ite_true,Matrix.trace,Matrix.diag_apply,Fin.sum_univ_three] at a b c ⊢
    linear_combination -(a+b+c)/2
  have a := p 0
  have b := p 1
  have c := p 2
  norm_num [lost_momentum, show (1:Fin 3)+2=0 from rfl,
    show (2:Fin 3)+1=0 from rfl,show (2:Fin 3)+2=1 from rfl] at a b c
  ext i j
  have x := s i j
  simp [lost_stress,t] at x
  have eq : D i j = D j i := by
    have va := sub_eq_zero.mp a
    have vb := sub_eq_zero.mp b
    have vc := sub_eq_zero.mp c
    fin_cases i <;> fin_cases j <;>
      first | rfl | exact va | exact vb | exact vc | exact va.symm | exact vb.symm | exact vc.symm
  rw [← eq] at x
  change D i j = 0
  linear_combination x/2

/-- Restore the unprojected matrix from the full current and one event's
first moments. The difference is tested against the wave solutions. -/
theorem complete (facts : EightCurrent.Facts) (M N : Eight) :
    silent (M - N) ∧ momentum M = momentum N ∧ stress M = stress N ↔ M = N := by
  constructor
  · rintro ⟨h,p,s⟩
    obtain ⟨D,d,_⟩ := (facts.reduction.kernel _).mp ((facts.physical _).mp h)
    have z : D = 0 := by
      apply kill
      · intro i
        rw [← d]
        simpa only [momentum,moment,Matrix.mul_sub,Matrix.sub_mul,Matrix.trace_sub,
          sub_eq_zero] using congrFun p i
      · intro i j
        rw [← d]
        simpa only [stress,moment,Matrix.mul_sub,Matrix.sub_mul,Matrix.trace_sub,
          sub_eq_zero] using congrFun (congrFun s i) j
    rw [z,show K 0 = 0 from map_zero invisibleMap] at d
    exact sub_eq_zero.mp d
  · rintro rfl
    simp [silent]

/-- The failure of energy to factor through the current already occurs
between two Hermitian projections of the same trace. -/
theorem distinct (facts : EightCurrent.Facts) :
    ∃ A B : Eight, Aᴴ = A ∧ A*A = A ∧ A.trace = 2 ∧ Bᴴ = B ∧ B*B = B ∧ B.trace = 2 ∧
      silent (A - B) ∧ energy A = -5 ∧ energy B = -3 := by
  let A : Eight := Matrix.diagonal ![1,0,0,0,0,1,0,0]
  let B : Eight := Matrix.diagonal ![0,0,0,1,1,0,0,0]
  let D : Three := Matrix.diagonal ![1,0,0]
  have eq : A - B = K D := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A,B,K,D,low,Matrix.trace,Matrix.diagonal,Fin.sum_univ_succ]
  have h : silent (A-B) := by
    rw [facts.physical,facts.reduction.kernel,eq]
    exact ⟨D,rfl,fun E e => facts.injectiveK e.symm⟩
  refine ⟨A,B,?_,?_,?_,?_,?_,?_,h,?_,?_⟩
  · simp [A]
    intro i
    fin_cases i <;> simp
  · rw [show A*A = _ from Matrix.diagonal_mul_diagonal _ _]
    congr 1
    funext i
    fin_cases i <;> simp
  · norm_num [A,Matrix.trace,Fin.sum_univ_succ]
  · simp [B]
    intro i
    fin_cases i <;> simp
  · rw [show B*B = _ from Matrix.diagonal_mul_diagonal _ _]
    congr 1
    funext i
    fin_cases i <;> simp
  · norm_num [B,Matrix.trace,Fin.sum_univ_succ]
  · norm_num [A,energy,frequency,Fin.sum_univ_succ]
  · norm_num [B,energy,frequency,Fin.sum_univ_succ]

end
end Physics.Moments
