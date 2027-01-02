module

public import Limits.PureAlignment

@[expose] public section

namespace Physics.CurrentPurity
noncomputable section
open EightCurrent Matrix
open scoped ComplexOrder
open EventPairs (Signal)
open Complex (I)
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 140000


theorem cauchy (u v x y z : ℂ) (t : ℝ) (ht : 0 ≤ t) :
    t * Complex.normSq y ≤ (t + Complex.normSq u + Complex.normSq v) *
      (Complex.normSq (star u*x + y + star v*z) + t*(Complex.normSq x + Complex.normSq z)) := by
  let W := star u*x + y + star v*z
  have e : (t + Complex.normSq u + Complex.normSq v) *
      (Complex.normSq W + t*(Complex.normSq x + Complex.normSq z)) - t*Complex.normSq y =
      Complex.normSq (u*W + (t:ℂ)*x) + Complex.normSq (v*W + (t:ℂ)*z) +
      t * Complex.normSq (v*x-u*z) := by
    apply Complex.ofReal_injective
    simp only [W,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_sub,
      Complex.normSq_eq_conj_mul_self,Complex.star_def,map_sub,map_add,map_mul,
      Complex.conj_ofReal,starRingEnd_self_apply]
    ring
  apply sub_nonneg.mp
  rw [e]
  exact add_nonneg (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)) (mul_nonneg ht (Complex.normSq_nonneg _))

theorem completed (u v x y z : ℂ) {t B : ℝ} (ht : 0 < t)
    (cap : 4*B*(t + Complex.normSq u + Complex.normSq v) ≤ 1) :
    0 ≤ Complex.normSq (star u*x + y + star v*z) +
      t*(Complex.normSq x + -4*B*Complex.normSq y + Complex.normSq z) := by
  have a := cauchy u v x y z t ht.le
  have p : 0 < t + Complex.normSq u + Complex.normSq v := add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg ht (Complex.normSq_nonneg _)) (Complex.normSq_nonneg _)
  apply nonneg_of_mul_nonneg_right _ p
  linarith only [a,mul_le_mul_of_nonneg_right cap (mul_nonneg ht.le (Complex.normSq_nonneg y))]

theorem amp_left {n} (x y : Fin n → ℂ) (u : ℂ) : amp (u • x) y = star u * amp x y := by
  rw [amp,star_smul,smul_dotProduct];rfl

theorem size_scale {n} (x : Fin n → ℂ) (u : ℂ) :
    size (u • x) = Complex.normSq u * size x := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,←size_cast,amp_left,amp_smul,←mul_assoc,size_cast,Complex.star_def,
    Complex.normSq_eq_conj_mul_self]

theorem possible (u v : ℂ) {b : B} {t : ℝ} (hb : 0 < size b)
    (h : 2*(high (u • direction b) (v • direction b) + t * (2*size b^2)) ≤ size b) :
    4*size b*(t + Complex.normSq u + Complex.normSq v) ≤ 1 := by
  rw [high,size_scale,size_scale,length] at h
  apply le_of_mul_le_mul_left _ hb
  linarith only [h]

theorem herm (b : B) : (K (outer (direction b))).IsHermitian := by
  have h := (posSemidef_vecMulVec_self_star (direction b)).1
  change (outer (direction b)).IsHermitian at h
  have e : (low (outer (direction b))).IsHermitian := by
    rw [projection]
    unfold IsHermitian
    rw [conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
      show (outer b)ᴴ = outer b from (posSemidef_vecMulVec_self_star b).1]
  ext i j
  rw [conjTranspose_apply]
  fin_cases i <;> fin_cases j
  · exact h.apply 0 0
  · exact h.apply 0 1
  · exact h.apply 0 2
  · exact star_zero ℂ
  · exact star_zero ℂ
  · exact star_zero ℂ
  · exact star_zero ℂ
  · exact star_zero ℂ
  · exact h.apply 1 0
  · exact h.apply 1 1
  · exact h.apply 1 2
  · exact star_zero ℂ
  · exact star_zero ℂ
  · exact star_zero ℂ
  · exact star_zero ℂ
  · exact star_zero ℂ
  · exact h.apply 2 0
  · exact h.apply 2 1
  · exact h.apply 2 2
  · exact star_zero ℂ
  · exact star_zero ℂ
  · exact star_zero ℂ
  · exact star_zero ℂ
  · exact star_zero ℂ
  · exact star_zero ℂ
  · exact star_zero ℂ
  · exact star_zero ℂ
  · exact e.apply 0 0
  · exact e.apply 0 1
  · exact star_zero ℂ
  · exact star_zero ℂ
  · exact star_zero ℂ
  · exact star_zero ℂ
  · exact star_zero ℂ
  · exact star_zero ℂ
  · exact e.apply 1 0
  · exact e.apply 1 1
  · exact star_zero ℂ
  · exact star_zero ℂ
  · exact star_zero ℂ
  · exact star_zero ℂ
  · exact star_zero ℂ
  · exact star_zero ℂ
  · exact star_zero ℂ
  · exact star_zero ℂ
  · exact h.apply 0 0
  · exact h.apply 0 1
  · exact h.apply 0 2
  · exact star_zero ℂ
  · exact star_zero ℂ
  · exact star_zero ℂ
  · exact star_zero ℂ
  · exact star_zero ℂ
  · exact h.apply 1 0
  · exact h.apply 1 1
  · exact h.apply 1 2
  · exact star_zero ℂ
  · exact star_zero ℂ
  · exact star_zero ℂ
  · exact star_zero ℂ
  · exact star_zero ℂ
  · exact h.apply 2 0
  · exact h.apply 2 1
  · exact h.apply 2 2

end
end Physics.CurrentPurity
