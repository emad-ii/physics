module

public import Derivations.ObserverMetric

@[expose] public section

/-! Vary the observer at a fixed metric and differentiate the timelike measurement. Rapidity is
independent of both time arguments of the field. -/
namespace Physics.ObserverData
noncomputable section
open ObserverMetric TraceResponse MatterDuality
open FieldTheory.Cartan FieldTheory.Cartan.Contractions FieldTheory.Cartan.FieldVacuum
open NullData (Space direction flux)
open Real (cosh sinh)
open scoped Matrix
set_option maxHeartbeats 1800000

def contract (T : Tensor) (v : Point) := ∑ i, ∑ j, v i * v j * T i j
def read (T : Tensor) (n : Space) (s : ℝ) := contract T (observer n s)

/-- Express the fixed tensor in coordinates using E, then evaluate
it on the time axis of the transformed frame. -/
theorem observer_change (T : Tensor) (E : Frame) (p : Point)
    (n : Space) (hn : n ⬝ᵥ n = 1) (s : ℝ) :
    metric E = metric (reframe E n hn s) ∧
    contract T ((E p).symm (axis (reframe E n hn s) 0 p)) = read T n s := by
  exact ⟨same_metric E n hn s,by rw [time_axis,ContinuousLinearEquiv.symm_apply_apply]; rfl⟩

def oddPart (T : Tensor) (n : Space) :=
  ∑ i : Fin 3, n i * (T 0 i.succ + T i.succ 0)

def evenPart (T : Tensor) (n : Space) :=
  T 0 0 + ∑ i : Fin 3, ∑ j : Fin 3, n i * n j * T i.succ j.succ

theorem shape (T : Tensor) (n : Space) (s : ℝ) :
    read T n s = T 0 0 + sinh s*cosh s*oddPart T n + sinh s^2*evenPart T n := by
  simp only [read,contract,Fin.sum_univ_succ,observer,Fin.cases_zero,Fin.cases_succ,
    Pi.smul_apply,smul_eq_mul,oddPart,evenPart]
  linear_combination T 0 0 * Real.cosh_sq_sub_sinh_sq s

theorem rest (T : Tensor) (n : Space) : read T n 0 = T 0 0 := by simp [shape]

theorem first (T : Tensor) (n : Space) (s : ℝ) :
    HasDerivAt (read T n) ((cosh s^2+sinh s^2)*oddPart T n +
      2*sinh s*cosh s*evenPart T n) s := by
  have d := Real.hasDerivAt_sinh s
  rw [show read T n = _ from funext (shape T n)]
  convert ((((d.mul (Real.hasDerivAt_cosh s)).mul_const (oddPart T n)).const_add
    (T 0 0)).add ((d.pow 2).mul_const (evenPart T n))) using 1
  ring

theorem second (T : Tensor) (n : Space) (s : ℝ) :
    HasDerivAt (deriv (read T n)) (4*sinh s*cosh s*oddPart T n +
      2*(cosh s^2+sinh s^2)*evenPart T n) s := by
  have d := Real.hasDerivAt_sinh s
  have c := Real.hasDerivAt_cosh s
  rw [show deriv (read T n) = _ from funext (fun t => (first T n t).deriv)]
  convert ((((c.pow 2).add (d.pow 2)).mul_const (oddPart T n)).add
    (((d.const_mul 2).mul c).mul_const (evenPart T n))) using 1
  ring

theorem equation (T : Tensor) (n : Space) (s : ℝ) :
    HasDerivAt (deriv (deriv (read T n))) (4 * deriv (read T n) s) s := by
  have d := Real.hasDerivAt_sinh s
  have c := Real.hasDerivAt_cosh s
  rw [show deriv (deriv (read T n)) = _ from funext (fun t => (second T n t).deriv),
    (first T n s).deriv]
  convert ((((d.const_mul 4).mul c).mul_const (oddPart T n)).add
    ((((c.pow 2).add (d.pow 2)).const_mul 2).mul_const (evenPart T n))) using 1
  ring

def slope (T : Tensor) (n : Space) := deriv (read T n) 0
def bend (T : Tensor) (n : Space) := deriv (deriv (read T n)) 0

theorem derivatives (T : Tensor) (n : Space) :
    slope T n = oddPart T n ∧ bend T n = 2*evenPart T n := by
  simp [slope,bend,(first T n 0).deriv,(second T n 0).deriv]

/-- The single combination measured by a null ray. No symmetry
assumption on the tensor is needed. -/
theorem light (T : Tensor) (n : Space) :
    slope T n + bend T n/2 = flux T n := by
  rw [(derivatives T n).1,(derivatives T n).2]
  norm_num [oddPart,evenPart,flux,NullData.ray,Fin.sum_univ_succ]
  ring

def samples (T : Tensor) : NullData.Data :=
  fun a => ((slope T (direction a) + bend T (direction a)/2 : ℝ) : ℂ)

theorem measured (R : Curvature) : samples (curvatureRicci R) = data R := by
  funext i
  rw [samples,light]
  rfl

def traceHessian (T : Tensor) :=
  bend T (direction 0) + bend T (direction 2) + bend T (direction 4)

theorem hessian (T : Tensor) : traceHessian T = 2*(tr T + 4*T 0 0) := by
  simp only [traceHessian,fun n => (derivatives T n).2]
  norm_num [evenPart,direction,Fin.sum_univ_succ,tr,sign]
  ring

theorem energy (R : Curvature) :
    traceHessian (curvatureRicci R) = 8 * (Moments.energy (recover R)).re := by
  rw [hessian,TraceReading.block,TraceReading.scalar]
  ring

end
end Physics.ObserverData
