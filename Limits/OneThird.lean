module

public import Limits.PurePositive

@[expose] public section

/- The two repeated positive blocks bound the probability in the
middle doublet. The alternative may be any positive matrix. -/
namespace Physics.CurrentPurity
noncomputable section
open EightCurrent Matrix
open scoped ComplexOrder
open EventPairs (Signal)
open Complex (I)
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 140000
variable {a c : V} {b : B} {D : Three}

def high (a c : V) := size a + size c

theorem middle_nonzero (p : (outer (assemble8 a b c) + K D).PosSemidef) (h : D ≠ 0) :
    0 < size b := by
  by_contra! z
  have bz : b = 0 := by
    apply dotProduct_star_self_eq_zero.mp
    change amp b b = _
    rw [size_cast,le_antisymm z (size_nn b),Complex.ofReal_zero]
  have q := p.submatrix (fun i : Fin 2 => (i.natAdd 3).castAdd 3)
  have e : (outer (assemble8 a b c) + K D).submatrix (fun i : Fin 2 => (i.natAdd 3).castAdd 3)
      (fun i : Fin 2 => (i.natAdd 3).castAdd 3) = low D := by
    ext i j
    subst b
    simp only [submatrix_apply, Matrix.add_apply, outer, vecMulVec_apply, Pi.star_apply]
    fin_cases i <;> fin_cases j <;> simp [assemble8,K]
  rw [e] at q
  have m := q.trace_nonneg
  rw [middle_trace] at m
  have r := (Complex.nonneg_iff.mp m).1
  norm_num [Complex.mul_re] at r
  apply h
  have d := repeated p
  apply d.trace_eq_zero_iff.mp
  rw [←re_of_nonneg d.trace_nonneg]
  exact_mod_cast (le_antisymm (by linarith : D.trace.re ≤ 0) (Complex.nonneg_iff.mp d.trace_nonneg).1)

theorem trace_positive (p : D.PosSemidef) (h : D ≠ 0) : 0 < D.trace.re := by
  refine ((Complex.nonneg_iff.mp p.trace_nonneg).1).lt_of_ne ?_
  intro e
  apply h
  rw [←p.trace_eq_zero_iff,←re_of_nonneg p.trace_nonneg,←e,Complex.ofReal_zero]

theorem witness (p : (outer (assemble8 a b c) + K D).PosSemidef) (u v : ℝ) :
    0 ≤ (u*high a c + v*size b)^2 +
      (u^2*expectation D a + v^2*expectation (low D) b + u^2*expectation D c) := by
  have h := test p ((u:ℂ) • a) ((v:ℂ) • b) ((u:ℂ) • c)
  have e : amp a ((u:ℂ) • a) + amp b ((v:ℂ) • b) + amp c ((u:ℂ) • c) =
      ((u*high a c + v*size b : ℝ):ℂ) := by
    rw [amp_smul,amp_smul,amp_smul,size_cast a,size_cast b,size_cast c,high]
    push_cast
    ring
  rw [e,Complex.normSq_ofReal,←sq,form_real,form_real,form_real] at h
  exact h

/-- A nonzero displacement of the pure state's current fibre has strictly
positive trace t in each triplet, with 2t + 2X ≤ B. -/
theorem displacement (p : (outer (assemble8 a b c) + K D).PosSemidef) (h : D ≠ 0) :
    0 < D.trace.re ∧ 2*(high a c + D.trace.re) ≤ size b := by
  have d := repeated p
  have t := trace_positive d h
  have m := middle_nonzero p h
  have x : 0 ≤ high a c := add_nonneg (size_nn a) (size_nn c)
  have u := witness p (size b) (-(high a c + D.trace.re))
  have v := mul_le_mul_of_nonneg_left (parallel_bound p)
    (sq_nonneg (-(high a c+D.trace.re)))
  have w : expectation D a + expectation D c ≤ D.trace.re * high a c := by
    rw [high,mul_add]
    exact add_le_add (square_bounds d a) (square_bounds d c)
  have q := mul_le_mul_of_nonneg_left w (sq_nonneg (size b))
  have bound : 0 ≤ size b*D.trace.re*(high a c+D.trace.re)*
      (size b-2*(high a c+D.trace.re)) := by
    linarith only [u,v,q]
  exact ⟨t,sub_nonneg.mp (nonneg_of_mul_nonneg_right bound (by positivity))⟩

/-- Every positive alternative with identical density and current is
the original rank-one matrix if at least one third is in the six modes. -/
theorem unique {M : Eight} (norm : high a c + size b = 1) (threshold : 1/3 ≤ high a c)
    (p : M.PosSemidef) (eq : silent (M - outer (assemble8 a b c))) :
    M = outer (assemble8 a b c) := by
  obtain ⟨D,e,_⟩ := (silent_iff _).mp eq
  by_cases h : D = 0
  · rw [h,show K 0 = 0 from map_zero invisibleMap] at e
    exact sub_eq_zero.mp e
  have w := sub_eq_iff_eq_add'.mp e
  rw [w] at p
  obtain ⟨pos,lim⟩ := displacement p h
  linarith

end
end Physics.CurrentPurity
