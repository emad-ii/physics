module

public import Limits.EventMinimum

@[expose] public section

namespace Physics.EventPairs
noncomputable section
open EightCurrent Matrix
open FieldTheory.Vacuum FieldTheory.Vacuum.ConcreteWeyl FieldTheory.Vacuum.Geometry
open Complex (I)
open scoped ComplexOrder
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 140000


/-- A unit two-spinor and its mate determine both columns of any matrix. -/
theorem frame {B : Gauge.Two} {z : Gauge.Pair} (hz : Gauge.unitPoint z)
    (p : B *ᵥ z = 0) (q : B *ᵥ Affine.mate z = 0) : B = 0 := by
  simp only [Gauge.unitPoint, Fin.sum_univ_two] at hz
  ext i j
  have f := congrFun p i
  have g := congrFun q i
  simp only [mulVec,dotProduct,Fin.sum_univ_two,Pi.zero_apply] at f g
  change B i 0 * (-star (z 1)) + B i 1 * star (z 0) = 0 at g
  simp only [Matrix.zero_apply]
  fin_cases j
  · change B i 0 = 0
    linear_combination star (z 0)*f - z 1*g - B i 0*hz
  · change B i 1 = 0
    linear_combination star (z 1)*f + z 0*g - B i 1*hz

private theorem block (u : Fin 3 → ℂ) (z : Gauge.Pair) (r : ℂ) (i : Fin 2) :
    ((r • Affine.triplet u) *ᵥ z) i =
    ∑ j : Fin 3, (r*(clifford j *ᵥ z) i) * u j := by
  simp [Affine.triplet,Fin.sum_univ_succ,Matrix.add_mulVec,Matrix.smul_mulVec]
  ring

theorem anchor {r : ℂ} {z : Gauge.Pair} {D : Three} (hr : r ≠ 0) (hz : Gauge.unitPoint z)
    (zero : T r z * K D = 0) : D = 0 := by
  have eq (j : Fin 3) : r • Affine.triplet (D.col j) = 0 := by
    apply frame hz
    · funext i
      rw [block]
      have e := congrArg (fun B => B i (j.castAdd 5)) zero
      fin_cases j <;>
        simpa [Matrix.mul_apply,Fin.sum_univ_succ,T,K,Matrix.col] using e
    · funext i
      rw [block]
      have e := congrArg (fun B => B i (j.natAdd 5)) zero
      fin_cases j <;>
        simpa [Matrix.mul_apply,Fin.sum_univ_succ,T,K,Matrix.col] using e
  have col_zero (j : Fin 3) : D.col j = 0 := by
    have z' := (smul_eq_zero.mp (eq j)).resolve_left hr
    have un := (Affine.traceless 0).mp (trace_zero _ _)
    exact un.unique z' (by simp [Affine.triplet])
  exact Matrix.ext fun i j => congrFun (col_zero j) i

theorem link_zero {t : ℝ} {x : Site} {D : Three}
    (h : waves t x * K D = 0) : D = 0 := by
  rw [determination.{0,0}.eightCurrent.waves, Matrix.smul_mul] at h
  exact anchor (Complex.exp_ne_zero _) (Affine.facts.unit x)
    ((smul_eq_zero.mp h).resolve_left (Complex.exp_ne_zero _))

theorem diagonal_zero {M : Eight} (h : silent M) (t : ℝ) (x : Site) :
    waves t x * M * (waves t x)ᴴ = 0 := by
  let d := determination.{0,0}.eightCurrent
  have p : Complex.exp (t*I) * star (Complex.exp (t*I)) = 1 := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,
      Complex.norm_exp_ofReal_mul_I,one_pow,Complex.ofReal_one]
  have q := (d.physical M).mp h _ p _ (Affine.facts.unit x)
  unfold observe at q
  rw [d.waves,Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.smul_mul,
    Matrix.mul_smul,q,smul_zero,smul_zero]

end
end Physics.EventPairs
