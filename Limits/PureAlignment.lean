module

public import Limits.PureDirection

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


def parallelTo (a d : V) := ∃ u : ℂ, a = u • d

theorem ann (p : (outer (assemble8 a b c) + K D).PosSemidef) (nz : D ≠ 0)
    (x z : V) (hx : D *ᵥ x = 0) (hz : D *ᵥ z = 0) :
    amp a x + amp c z = 0 := by
  let l := amp a x + amp c z
  let y := (-l / (size b : ℂ)) • b
  have b0 := middle_nonzero p nz
  have t := trace_positive (repeated p) nz
  have eq : amp b y = -l := by
    unfold y
    rw [amp_smul,size_cast,div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr b0.ne')]
  have kill : amp a x + amp b y + amp c z = 0 := by
    rw [eq]
    unfold l
    ring
  have ix : expectation D x = 0 := by simp [expectation,form,hx]
  have iz : expectation D z = 0 := by simp [expectation,form,hz]
  have h := test p x y z
  rw [kill,map_zero,ix,iz,zero_add,zero_add,add_zero] at h
  have q : 0 ≤ (-2*D.trace.re / size b) * Complex.normSq l := by
    rw [low_ray p nz] at h
    unfold expectation form at h
    rw [Matrix.smul_mulVec,amp_smul,←form,outer_form,eq,Complex.normSq_neg,← Complex.ofReal_mul,
      Complex.ofReal_re] at h
    exact h
  have neg : -2*D.trace.re / size b < 0 := div_neg_of_neg_of_pos (by linarith) b0
  by_contra ne
  exact (not_lt.mpr q) (mul_neg_of_neg_of_pos neg (Complex.normSq_pos.mpr ne))

theorem ortho {d a : V} (p : 0 < size d)
    (h : ∀ x, amp d x = 0 → amp a x = 0) : parallelTo a d := by
  let l := amp d a / (size d : ℂ)
  let x := a - l • d
  have dx : amp d x = 0 := by
    change star d ⬝ᵥ (a-l • d) = 0
    rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,←amp,←amp,size_cast d]
    unfold l
    rw [div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr p.ne'),sub_self]
  have ax := h x dx
  have z : amp x x = 0 := by
    change star (a - l • d) ⬝ᵥ x = 0
    rw [star_sub,star_smul,sub_dotProduct,smul_dotProduct,←amp,←amp,ax,dx,smul_zero,sub_self]
  exact ⟨l,sub_eq_zero.mp (dotProduct_star_self_eq_zero.mp z)⟩

theorem alignment (p : (outer (assemble8 a b c) + K D).PosSemidef) (nz : D ≠ 0) :
    parallelTo a (direction b) ∧ parallelTo c (direction b) := by
  have b0 := middle_nonzero p nz
  have u : 0 < size (direction b) := by rw [length]; positivity
  have v (x : V) (eq : amp (direction b) x = 0) : D *ᵥ x = 0 := by
    conv_lhs => rw [ray p nz]
    rw [Matrix.smul_mulVec,outer_mul,eq,zero_smul,smul_zero]
  constructor
  · apply ortho u
    intro x eq
    simpa only [amp_zero,add_zero] using (ann p nz x 0 (v x eq) (Matrix.mulVec_zero _))
  · apply ortho u
    intro x eq
    simpa only [amp_zero,zero_add] using (ann p nz 0 x (Matrix.mulVec_zero _) (v x eq))

end
end Physics.CurrentPurity
