module

public import Limits.PureLine

@[expose] public section

namespace Physics.CurrentPurity
noncomputable section
open EightCurrent Matrix
open scoped ComplexOrder
open EventPairs (Signal)
open Complex (I)
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 140000
variable {a c : V} {b : B} {D : Three}


theorem columns (p : (outer (assemble8 a b c) + K D).PosSemidef) (i j k : Fin 3) :
    D i j * star (direction b k) = D i k * star (direction b j) := by
  obtain ⟨f,g⟩ := annihilates p
  have m := minors (r:=D i) (f:=left b) (g:=right b) (congrFun f i) (congrFun g i) j k
  rw [←dual] at m
  exact m

theorem direction_unique (p : (outer (assemble8 a b c) + K D).PosSemidef) :
    (D.trace.re:ℂ) • outer (direction b) = (size (direction b):ℂ) • D := by
  have h := repeated p
  rw [re_of_nonneg h.trace_nonneg, ←size_cast]
  ext i j
  rw [Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul,outer,vecMulVec_apply,
    Pi.star_apply,amp,Matrix.trace,dotProduct,Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  have e := congrArg star (columns p k k i)
  have hh (s t) : star (D s t) = D t s := h.1.apply t s
  simp only [star_mul,star_star,hh] at e
  rw [Matrix.diag_apply,Pi.star_apply]
  calc
    _ = (direction b i * D k k) * star (direction b j) := by ring
    _ = direction b k * (D i k * star (direction b j)) := by rw [e,mul_assoc]
    _ = _ := by rw [columns p i k j]; ring

theorem ray (p : (outer (assemble8 a b c) + K D).PosSemidef) (h : D ≠ 0) :
    D = ((D.trace.re / (2 * size b^2) : ℝ):ℂ) • outer (direction b) := by
  have m := middle_nonzero p h
  have e := direction_unique p
  rw [length] at e
  rw [Complex.ofReal_div,div_eq_inv_mul,mul_smul,e,inv_smul_smul₀]
  exact Complex.ofReal_ne_zero.mpr (by positivity)

theorem low_ray (p : (outer (assemble8 a b c) + K D).PosSemidef) (h : D ≠ 0) :
    low D = ((-2 * D.trace.re / size b : ℝ):ℂ) • outer b := by
  have m := middle_nonzero p h
  have e (u : ℂ) (A : Three) : low (u • A) = u • low A := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [low,Matrix.trace_smul] <;> ring
  calc
    low D = low (((D.trace.re / (2*size b^2) : ℝ):ℂ) • outer (direction b)) :=
      congrArg low (ray p h)
    _ = _ := by
      rw [e,projection,smul_smul,←Complex.ofReal_mul]
      congr 2
      field_simp
      ring

end
end Physics.CurrentPurity
