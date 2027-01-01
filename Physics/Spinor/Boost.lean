module

public import Physics.Spinor.Weyl

@[expose] public section

section

noncomputable section
namespace FrameBoost
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 125000
set_option maxRecDepth 4500

open FieldTheory.Vacuum FieldTheory.Vacuum.PolynomialDensity FieldTheory.Vacuum.PolynomialSymmetry
open FieldTheory.Vacuum.ConcreteWeyl FieldTheory.Vacuum.Geometry
open MeasureTheory
open scoped ComplexConjugate
abbrev S := Round 4 1
abbrev Op := Module.End ℂ Spinor
abbrev F4 := Fin 4
abbrev F3 := Fin 3
abbrev valP := eval (roundCoord ℂ 4 1)
abbrev toL := evalL2 μ (roundCoord ℂ 4 1)
abbrev ev := toL.rangeRestrict
abbrev coord (i : F4) : P := MvPolynomial.X i

theorem lift_eq {p q : P} (h : valP p = valP q) : ev p = ev q := by
  apply Subtype.ext
  exact congrArg (ContinuousMap.toLp 2 μ ℂ) h

theorem scalar_covered (x : Scalar) : ∃ p, x=ev p := by
  obtain ⟨p,h⟩ := x.property
  exact ⟨p,Subtype.ext h.symm⟩

def pair (p q : P) := unpack.symm (ev p,ev q)

theorem value_X (i : F4) (x : S) : valP (coord i) x = (x.val i : ℂ) := by
  rw [eval_apply,coord,MvPolynomial.eval_X]
  rfl

def fp (a : F3) (i : F4) : P := linearField (ambientCoeffs (axis a)) (coord i)
theorem value_axis (a : F3) (i : F4) (x : S) :
    valP (fp a i) x = ((axis a x.val) i : ℂ) := by
  rw [eval_apply,fp,linearField_eval]
  rw [Finset.sum_eq_single i]
  · rw [coord,MvPolynomial.pderiv_X_self,map_one,mul_one]
    exact ambientCoeffs_apply (axis a) x.val i
  · intro j _ h
    rw [coord,MvPolynomial.pderiv_X_of_ne (Ne.symm h),map_zero,mul_zero]
  · simp

theorem sphere_coord (x : S) : dot (fun i => x.val i) (fun i => x.val i) = 1 := by
  have u := mem_sphere_zero_iff_norm.mp x.property
  have e := EuclideanSpace.real_norm_sq_eq x.val
  rw [u,one_pow] at e
  simpa only [dot,pow_two] using e.symm

theorem doubled : Dbl = dirac + dirac := by
  apply LinearMap.ext
  intro x
  rw [doubled_eq,LinearMap.add_apply]
  exact two_smul ℂ (dirac x)

namespace Transport

def strip : Set ℝ := Set.Ioo (-(Real.pi/2)) (Real.pi/2)

end Transport

end FrameBoost
end
end
