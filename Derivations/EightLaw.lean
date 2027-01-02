module

public import Derivations.EightOdds
public import Derivations.InferenceLink

@[expose] public section

/- All scales and every positive inverse temperature are quantified. No
measurement, state, extension or chosen solution enters the law equation. -/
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

open Matrix Foundation.Root
local notation "St" => State FieldAlgebra

def recovers (z : AllScales) (r : ℝ) (Y : Temp × St × Eight) :=
  value Y.1.val = r ∧
    ∀ h, (z.2 h).family Y.1 = Y.2.1 ∧ correlation (z.2 h) Y.1 = Y.2.2

structure Result (z : AllScales) : Prop where
  thermometer : Thermometer z
  state_and_matrix : ∀ h b t x, ∃! Y, recovers z (scalar (z.2 h) b t x) Y
  hidden_component : ∀ h b t x, let D := hiddenPart (z.2 h) b t x
    D ≠ 0 ∧ silent D ∧ D = (shift b.val:ℂ) • K 1
  marked_modes : ∀ h b, five (correlation (z.2 h) b) = ThermalGauge.correlation (z.2 h) b
  charge : ∀ h b t x,
    ThermalGauge.chargeMatrix (five (hiddenPart (z.2 h) b t x)) =
      diagonal (fun i => (Gauge.hypercharge i:ℂ)) ∧
    ThermalGauge.chargeMatrix (five (hiddenPart (z.2 h) b t x)) = ThermalGauge.centered spectral
  log_odds : ∀ h b,
    odds (correlation (z.2 h) b) = 18*b.val ∧
    odds (ThermalGauge.correlation (z.2 h) b) = 21*b.val/2 ∧
    odds (correlation (z.2 h) b) / odds (ThermalGauge.correlation (z.2 h) b) = 12/7

theorem unique_state (b : Temp) (t : ℝ) (x : FrameBoost.S) :
    ∃! Y, recovers determinedLaw (scalar resolved b t x) Y := by
  refine ⟨(b,resolved.family b,correlation resolved b),
    ⟨(scalar_value b t x).symm,fun _ => ⟨rfl,rfl⟩⟩,?_⟩
  rintro ⟨c,φ,M⟩ ⟨a,k⟩
  have e : c = b := Subtype.ext (falling.injective (a.trans (scalar_value b t x)))
  subst c
  exact Prod.ext rfl (Prod.ext (k 0).1.symm (k 0).2.symm)

theorem result {L : Type u} {G : Type v} {S : Consequence L G}
    {y : (ℝ → Trial) × AllScales} (r : Comparison.run S y) : Result y.2 := by
  have a := from_solution r
  have g := ThermalGauge.fromSolution r
  obtain ⟨_,rfl⟩ := (Comparison.complete S y).mp r
  refine ⟨a,fun _ => unique_state,fun _ b t x => ⟨present b t x,unseen b t x,difference b t x⟩,
    fun _ => restriction resolved,?_,fun _ b => ⟨(eight b).2,(marked b).2,ratio b⟩⟩
  intro h b t x
  rw [five_charge,(g h b).charge,centered_frequency]
  exact ⟨rfl,rfl⟩

end
end Physics.ThermalEight
