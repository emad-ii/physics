module

public import Derivations.EightThermometer

@[expose] public section

/- The five modes below are exactly the original normalized modes, in
the order of Affine.eight. Centering cancels the scalar part. -/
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

open Matrix

def five (M : Eight) : Gauge.Five := M.submatrix (Fin.castAdd 3) (Fin.castAdd 3)

theorem restriction (p : Profile) (b : Temp) :
    five (correlation p b) = ThermalGauge.correlation p b := by
  ext i j
  simp [five,correlation,ThermalGauge.correlation,Response.pair,
    Affine.allModes,Affine.eight,Affine.normalized]

theorem center_scalar (M : Gauge.Five) (a : ℂ) :
    ThermalGauge.centered (M - a • (1 : Gauge.Five)) = ThermalGauge.centered M := by
  have t : (1 : Gauge.Five).trace = 5 := by simp
  rw [ThermalGauge.centered,ThermalGauge.centered,Matrix.trace_sub,Matrix.trace_smul,t,
    smul_eq_mul,show (M.trace - a*5)/5 = M.trace/5 - a by ring,sub_smul]
  abel_nf

def hiddenPart (p : Profile) (b : Temp) (t : ℝ) (x : FrameBoost.S) : Eight :=
  correlation p b - ((scalar p b t x / 4:ℝ):ℂ) • (1 : Eight)

theorem five_charge (p : Profile) (b : Temp) (t : ℝ) (x : FrameBoost.S) :
    ThermalGauge.chargeMatrix (five (hiddenPart p b t x)) =
    ThermalGauge.chargeMatrix (ThermalGauge.correlation p b) := by
  have one : five 1 = 1 := by
    ext i j
    simp [five,Matrix.one_apply,Fin.ext_iff]
  have e : five (hiddenPart p b t x) =
      five (correlation p b) - ((scalar p b t x / 4:ℝ):ℂ) • five 1 := rfl
  rw [e,one,restriction,ThermalGauge.chargeMatrix,center_scalar]
  rfl

def spectral : Gauge.Five :=
  diagonal (fun i => (EightCurrent.frequency (i.castAdd 3):ℂ))

theorem centered_frequency :
    ThermalGauge.centered spectral = diagonal (fun i => (Gauge.hypercharge i:ℂ)) := by
  have f : spectral = diagonal ![(-5/2:ℂ),-5/2,-5/2,-3/2,-3/2] := by
    unfold spectral
    congr 1
    funext i
    fin_cases i <;> norm_num [EightCurrent.frequency,Fin.castAdd,Fin.castLE]
  rw [f]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [ThermalGauge.centered,Matrix.trace,Matrix.diagonal_apply,Matrix.one_apply,
      Gauge.hypercharge,Fin.sum_univ_succ]

theorem difference (b : Temp) (t : ℝ) (x : FrameBoost.S) :
    hiddenPart resolved b t x = (shift b.val:ℂ) • K 1 := by
  rw [hiddenPart,decomposition,scalar_value,add_sub_cancel_left]

theorem present (b : Temp) (t : ℝ) (x : FrameBoost.S) :
    hiddenPart resolved b t x ≠ 0 := by
  have k : K 1 ≠ 0 := by
    intro h
    apply one_ne_zero (α:=Three)
    exact determination.{0,0}.eightCurrent.injectiveK (h.trans (map_zero invisibleMap).symm)
  rw [difference]
  exact smul_ne_zero (Complex.ofReal_ne_zero.mpr (hidden b).ne) k

theorem unseen (b : Temp) (t : ℝ) (x : FrameBoost.S) :
    silent (hiddenPart resolved b t x) := by
  rw [difference,show (shift b.val:ℂ) • K 1 = K ((shift b.val:ℂ) • (1:Three)) from
    (map_smul invisibleMap _ _).symm]
  exact (silent_iff _).mpr ⟨_,rfl,fun _ e => determination.{0,0}.eightCurrent.injectiveK e.symm⟩

end
end Physics.ThermalEight
