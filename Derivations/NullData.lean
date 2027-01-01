module

public import Derivations.Stress

@[expose] public section

/-! Pair two distinct null-separated event planes and use the scalar on the line where their
five-mode evaluations agree. The nine directions in Derivations/NullInverse.lean recover all nine
coordinates hidden from the currents. -/
namespace Physics.NullData
noncomputable section
open EightCurrent EightEvent
open Gauge (Two)
open FieldTheory.Vacuum.Geometry FieldTheory.Vacuum.ConcreteWeyl
open scoped Matrix
open Complex (I)
set_option maxHeartbeats 3200000
abbrev Space := Fin 3 → ℝ
def turn (n : Space) : Two :=
  !![-(n 0:ℂ), I*n 1-n 2; -I*n 1-n 2, (n 0:ℂ)]

def sample (M : Eight) (n : Space) : ℂ :=
  ((1 + turn n) * ((graph 1)ᴴ * M * graph (turn n))).trace

theorem geometry (e : EightEvent.Facts) {n : Space} (h : n ⬝ᵥ n = 1) :
    let V := turn n
    Null (graph 1) ∧ Null (graph V) ∧ V ≠ 1 ∧
    (∃ v : Gauge.Pair, v ≠ 0 ∧ visible 1 v = visible V v) ∧
    Module.finrank ℂ (LinearMap.ker (1-V).mulVecLin) = 1 ∧
    (1+V)ᴴ = 1+V ∧ V * (1+V) = 1+V ∧ (1+V).trace = 2 ∧
    (tangent 1 (n 0) (n 1) (n 2)).det = 0 := by
  intro V
  have sum : (n 0:ℂ)^2 + (n 1:ℂ)^2 + (n 2:ℂ)^2 = 1 := by
    simpa [dotProduct,Fin.sum_univ_three,sq] using congrArg Complex.ofReal h
  have self : Vᴴ = V := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [V,turn]
  have sqr : V * V = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [V,turn,Matrix.mul_apply,Fin.sum_univ_two] <;> ring_nf <;>
      simp [Complex.I_sq] <;> linear_combination sum
  have ne : (1:Two) ≠ V := by
    intro eq
    have tr := congrArg Matrix.trace eq
    norm_num [V,turn,Matrix.trace_fin_two] at tr
  have det : (1-V).det = 0 := by
    norm_num [Matrix.det_fin_two,V,turn]
    ring_nf
    simp [Complex.I_sq]
    linear_combination -sum
  refine ⟨(e.planes (by simp : (1:Two)ᴴ * 1 = 1)).1,
    (e.planes (show Vᴴ * V = 1 by rw [self,sqr])).1,ne.symm,(e.separation _ _).mpr det,
    e.uniqueLine _ _ ne det,by simp [self],by rw [Matrix.mul_add,sqr,mul_one,add_comm],
    ?_,?_⟩
  · norm_num [Matrix.trace_add,Matrix.trace_fin_two,V,turn]
  rw [e.signature]
  push_cast
  linear_combination sum

def p (D : Three) (i : Fin 3) := -I * Moments.momentum (K D) i
def s (D : Three) (i j : Fin 3) := Moments.stress (K D) i j

/-- The full two-event expression agrees with the first moments.
Even away from the unit sphere this is an identity of polynomials. -/
theorem polynomial (D : Three) (n : Space) :
    sample (K D) n =
      Moments.energy (K D) + 2 * (∑ i, (n i:ℂ)*p D i) +
        ∑ i, ∑ j, (n i:ℂ)*n j*s D i j := by
  simp only [p,s,Moments.lost_energy,Moments.lost_momentum,Moments.lost_stress]
  norm_num [sample,graph,turn,K,low,Matrix.trace,Matrix.mul_apply,Matrix.one_apply,
    Fin.sum_univ_succ,clifford,spinA,spinB,spinC,Complex.star_def,
    show (1:Fin 3)+2=0 from rfl,show (2:Fin 3)+1=0 from rfl,show (2:Fin 3)+2=1 from rfl]
  ring_nf
  simp [Complex.I_sq]
  ring

def ray (n : Space) : Fin 4 → ℝ := Fin.cases 1 n
def flux (T : Stress.Form) (n : Space) := ∑ i, ∑ j, ray n i * ray n j * T i j

theorem light (d : EightCurrent.Facts) {M : Eight} {T : Stress.Form}
    (r : Stress.Reads M T) (n : Space) : sample M n = (flux T n:ℂ) := by
  obtain ⟨D,rfl,_⟩ := (d.reduction.kernel _).mp ((d.physical _).mp r.1)
  have v (i) : p D i = (T 0 i.succ:ℂ) := by
    rw [p,(r.2.2.1 i).1,Stress.flow,← mul_assoc,neg_mul,Complex.I_mul_I,neg_neg,one_mul]
  have sym := (Stress.necessary d r).1
  rw [polynomial,r.2.1]
  simp only [v,s,r.2.2.2,Stress.spatial,flux,
    Fin.sum_univ_succ,ray,Fin.cases_zero,Fin.cases_succ]
  norm_num [sym 1 0,sym 2 0,sym 3 0]
  ring

end
end Physics.NullData
