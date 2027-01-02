module

public import Limits.OneThird

@[expose] public section

/- The middle spinor determines the only possible direction of a
positive displacement of a pure state. -/
namespace Physics.CurrentPurity
noncomputable section
open EightCurrent Matrix
open scoped ComplexOrder
open EventPairs (Signal)
open Complex (I)
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 140000
variable {a c : V} {b : B} {D : Three}


def left (b : B) : V := ![I*star (b 1),-star (b 0),-I*star (b 0)]
def right (b : B) : V := ![I*star (b 0),-star (b 1),I*star (b 1)]
def direction (b : B) : V :=
  ![2*I*b 0*b 1,(b 0)^2+(b 1)^2,-I*(b 0)^2+I*(b 1)^2]
def normal (f g : V) : V :=
  ![f 1*g 2-f 2*g 1,f 2*g 0-f 0*g 2,f 0*g 1-f 1*g 0]

theorem dual (b : B) : star (direction b) = normal (left b) (right b) := by
  funext i
  fin_cases i <;> simp [direction,normal,left,right] <;> ring_nf
  simp [Complex.I_sq]

theorem length (b : B) : size (direction b) = 2*(size b)^2 := by
  apply Complex.ofReal_injective
  push_cast
  rw [←size_cast,←size_cast]
  norm_num [amp,direction,dotProduct,Fin.sum_univ_succ]
  ring_nf
  simp [Complex.I_sq,show starRingEnd ℂ (2:ℂ) = 2 by rw [← one_add_one_eq_two,map_add,map_one]]
  ring

theorem projection (b : B) :
    low (outer (direction b)) = ((-4 * size b : ℝ) : ℂ) • outer b := by
  push_cast
  rw [←size_cast]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [low,Matrix.trace,Matrix.diag_apply,Fin.sum_univ_succ,outer,Matrix.vecMulVec_apply,
      Matrix.smul_apply,Pi.star_apply,smul_eq_mul] <;>
    norm_num [direction,amp,dotProduct,Fin.sum_univ_succ] <;> ring_nf <;>
    norm_num [Complex.I_sq,show I^3 = -I by rw [pow_succ,Complex.I_sq];ring] <;> ring

theorem transverse (D : Three) (b : B) :
    form (low D) (Affine.mate b) + form D (left b) + form D (right b) = 0 := by
  simp [form,amp,Matrix.mulVec,dotProduct,low,Matrix.trace,left,right,Affine.mate,Fin.sum_univ_succ]
  ring_nf
  simp [Complex.I_sq]

theorem annihilates (p : (outer (assemble8 a b c) + K D).PosSemidef) :
    D *ᵥ left b = 0 ∧ D *ᵥ right b = 0 := by
  let q := repeated p
  have a0 : 0 ≤ form D (left b) := q.dotProduct_mulVec_nonneg _
  have a1 : 0 ≤ form D (right b) := q.dotProduct_mulVec_nonneg _
  have a2 : 0 ≤ form (low D) (Affine.mate b) := by
    have h : 0 ≤ form (outer (assemble8 a b c) + K D) (assemble8 0 (Affine.mate b) 0) :=
      p.dotProduct_mulVec_nonneg _
    simpa only [perturbed,amp_zero,orthogonal,zero_add,add_zero,map_zero,
      Complex.ofReal_zero,form_zero] using h
  obtain ⟨u,v⟩ := (add_eq_zero_iff_of_nonneg (add_nonneg a2 a0) a1).mp (transverse D b)
  exact ⟨q.dotProduct_mulVec_zero_iff.mp ((add_eq_zero_iff_of_nonneg a2 a0).mp u).2,
    q.dotProduct_mulVec_zero_iff.mp v⟩

theorem minors {f g r : V} (a : r ⬝ᵥ f = 0) (b : r ⬝ᵥ g = 0) (i j : Fin 3) :
    r i * normal f g j = r j * normal f g i := by
  simp [dotProduct,Fin.sum_univ_three] at a b
  fin_cases i <;> fin_cases j <;> simp [normal]
  · linear_combination f 2*b - g 2*a
  · linear_combination g 1*a - f 1*b
  · linear_combination g 2*a - f 2*b
  · linear_combination f 0*b - g 0*a
  · linear_combination f 1*b - g 1*a
  · linear_combination g 0*a - f 0*b

end
end Physics.CurrentPurity
