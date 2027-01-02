module

public import Derivations.EightThermal

@[expose] public section

/- The entire thermal family, evaluated on any time slice and at any
site. The coefficient of K(1) is invisible in the local matrix. -/
namespace Physics.ThermalEight
noncomputable section
open FieldTheory.Vacuum FieldTheory.Vacuum.WeylOccupation FieldTheory.Vacuum.WeylBasis
open FieldTheory.Vacuum.ModeReadings FieldTheory.Vacuum.ConcreteWeyl
open FieldTheory.Vacuum.FieldEvolution FieldTheory.Vacuum.GlobalOccupation
open Equilibrium.Heat EightCurrent
open scoped Matrix Topology
universe u v
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000

open Complex (I)
def value (b : ℝ) := 3*Response.occ b (5/2) + Response.occ b (3/2)
def shift (b : ℝ) := (Response.occ b (5/2) - Response.occ b (3/2))/4

theorem decomposition (b : Temp) :
    correlation resolved b = ((value b.val / 4 : ℝ):ℂ) • (1 : Eight) +
      (shift b.val : ℂ) • K 1 := by
  ext i j
  rw [entry]
  fin_cases i <;> fin_cases j <;>
    norm_num [gap,EightCurrent.frequency,K,low,Matrix.trace,Fin.sum_univ_succ,
      shift,value,Matrix.one_apply] <;> ring

theorem hidden (b : Temp) : shift b.val < 0 := by
  exact div_neg_of_neg_of_pos (sub_neg.mpr (sub_pos.mp (ThermalGauge.gap_pos b))) (by norm_num)

theorem general (a d r : ℂ) (hr : r * star r = 1) (z : Gauge.Pair) (hz : Gauge.unitPoint z) :
    observe (a • (1 : Eight) + d • K 1) r z = (a * 4) • (1 : Gauge.Two) := by
  have h : silent (K 1) := (silent_iff _).mpr
    ⟨1,rfl,fun _ e => determination.{0,0}.eightCurrent.injectiveK e.symm⟩
  let e := determination.{0,0}.eightCurrent
  have q := (e.physical _).mp h _ hr _ hz
  unfold observe at q ⊢
  rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.smul_mul,q,smul_zero,add_zero,Matrix.mul_one,e.gram _ hr _ hz,smul_smul]

def localMatrix (p : Profile) (b : Temp) (t : ℝ) (x : FrameBoost.S) :=
  waves t x * correlation p b * (waves t x)ᴴ

def scalar (p : Profile) (b : Temp) (t : ℝ) (x : FrameBoost.S) :=
  (localMatrix p b t x).trace.re/2

theorem matrix_value (b : Temp) (t : ℝ) (x : FrameBoost.S) :
    localMatrix resolved b t x = (value b.val : ℂ) • (1 : Gauge.Two) := by
  have p : Complex.exp (t*I) * star (Complex.exp (t*I)) = 1 := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,
      Complex.norm_exp_ofReal_mul_I,one_pow,Complex.ofReal_one]
  have u : Evolution.phase (-3/2) t * star (Evolution.phase (-3/2) t) = 1 := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,Evolution.norm_phase]
    norm_num
  have h := general ((value b.val/4:ℝ):ℂ) (shift b.val:ℂ) _ p _ (Affine.facts.unit x)
  unfold observe at h
  rw [localMatrix,decomposition,determination.{0,0}.eightCurrent.waves,Matrix.conjTranspose_smul,
    Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,u,one_smul,h]
  congr 1
  push_cast
  ring

theorem scalar_value (b : Temp) (t : ℝ) (x : FrameBoost.S) :
    scalar resolved b t x = value b.val := by
  rw [scalar,matrix_value,Matrix.trace_smul]
  simp [Matrix.trace]

end
end Physics.ThermalEight
