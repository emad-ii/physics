module

public import Limits.Applications
public import Limits.ThreeLevels
public import Limits.ThermalReadings
public import Limits.Periods

@[expose] public section

namespace Physics
noncomputable section
open Foundation.Root Single Equilibrium.Heat
open FieldTheory.Vacuum FieldTheory.Vacuum.ConcreteWeyl
open EightMaxwell
universe u v

open scoped Matrix

/-- The five-mode measurement sets the time scale of the flow reconstructed
from all finite occupation tables. -/
theorem clockFromCorrelation {L : Type u} {G : Type v} {S : Consequence L G}
    {y : (ℝ → Trial) × AllScales} (r : Comparison.run S y)
    (H : ℝ) (b : Temp) (U : ThermalGauge.U 5) :
    let p := y.2.2 H
    let t := ThermalGauge.logOdds (U.val * ThermalGauge.correlation p b * U.valᴴ)
    (∀ σ, HorizonFlow.FromTables (p.family b) σ ↔ σ = HorizonFlow.scaled p.flow (2*t/21)) ∧
    (FreeFall.Temperature H b.val⁻¹ ↔ H*t = 21*Real.pi) := by
  have run := (Comparison.run_iff S y).mp r
  dsimp only
  rw [ThermalGauge.logOdds_from_solution r,show 2*(21*b.val/2)/21 = b.val by ring]
  refine ⟨fun _ => HorizonFlow.unique_extension run H b,?_⟩
  rw [HorizonFlow.temperature_iff_period run, HorizonFlow.table_period run]
  have hb : 0 < b.val := b.property
  rw [eq_div_iff hb.ne']
  constructor <;> intro e <;> linarith

section
variable {L : Type u} {G : Type v} {S : Consequence L G} {y : (ℝ → Trial) × AllScales}

def freeFallMeasurement (p : Profile) (H : ℝ) (C : Gauge.Five) : Prop :=
  ∃ (b : Temp) (U : ThermalGauge.U 5),
    C = U.val * ThermalGauge.correlation p b * U.valᴴ ∧ FreeFall.Temperature H b.val⁻¹

theorem freeFallMeasurement_iff (r : Comparison.run S y) (H : ℝ) (C : Gauge.Five) :
    freeFallMeasurement (y.2.2 H) H C ↔
      0 < H ∧ ThermalGauge.measured (y.2.2 H) C ∧
      ThermalGauge.logOdds C = 21 * Real.pi / H := by
  constructor
  · rintro ⟨b,U,rfl,f⟩
    refine ⟨f.1,⟨b,U,rfl⟩,?_⟩
    rw [eq_div_iff f.1.ne',mul_comm]
    exact (clockFromCorrelation r H b U).2.mp f
  · rintro ⟨h,⟨b,U,rfl⟩,t⟩
    refine ⟨b,U,rfl,(clockFromCorrelation r H b U).2.mpr ?_⟩
    rw [t,mul_div_cancel₀ _ h.ne']

theorem freeFall_pair (r : Comparison.run S y) (H : ℝ) (Y C : Gauge.Five) :
    (freeFallMeasurement (y.2.2 H) H C ∧ ThermalGauge.chargeMatrix C = Y) ↔
      0 < H ∧ ThermalGauge.ChargeShape Y ∧
        C = ThermalGauge.combineReadings (21*Real.pi/H) Y := by
  rw [freeFallMeasurement_iff r,and_assoc,and_assoc,ThermalGauge.readings_iff r]
  exact and_congr_right fun h => and_iff_right (by positivity)

/-- At fixed curvature scale, each charge matrix in the orbit has a unique
thermal correlation with the free-fall temperature exactly when the scale
is positive. -/
theorem freeFall_matrix (r : Comparison.run S y) (H : ℝ) (Y : Gauge.Five) :
    (∃! C, freeFallMeasurement (y.2.2 H) H C ∧ ThermalGauge.chargeMatrix C = Y) ↔
      0 < H ∧ ThermalGauge.ChargeShape Y := by
  rw [existsUnique_congr fun C => and_congr_left' (freeFallMeasurement_iff r H C)]
  by_cases h : 0 < H
  · simp only [h,true_and,and_assoc]
    exact (ThermalGauge.coordinates r H (21 * Real.pi / H) Y).trans
      (and_iff_right (by positivity))
  · simp [h]

end

structure Extended (z : AllScales) : Prop where
  branch : Derived z
  thermalCoordinates : ∀ H t Y,
    (∃! C, ThermalGauge.measured (z.2 H) C ∧ ThermalGauge.logOdds C = t ∧
      ThermalGauge.chargeMatrix C = Y) ↔
    0 < t ∧ ThermalGauge.ChargeShape Y
  measuredClock : ∀ H (b : Temp) (U : ThermalGauge.U 5),
    let t := ThermalGauge.logOdds (U.val * ThermalGauge.correlation (z.2 H) b * U.valᴴ)
    (∀ σ, HorizonFlow.FromTables ((z.2 H).family b) σ ↔ σ = HorizonFlow.scaled (z.2 H).flow (2*t/21)) ∧
    (FreeFall.Temperature H b.val⁻¹ ↔ H*t = 21*Real.pi)
  freeFallReading : ∀ H Y C,
    (freeFallMeasurement (z.2 H) H C ∧ ThermalGauge.chargeMatrix C = Y) ↔
      0 < H ∧ ThermalGauge.ChargeShape Y ∧ C = ThermalGauge.combineReadings (21*Real.pi/H) Y
  freeFallMatrix : ∀ H Y,
    (∃! C, freeFallMeasurement (z.2 H) H C ∧ ThermalGauge.chargeMatrix C = Y) ↔
      0 < H ∧ ThermalGauge.ChargeShape Y
  freeFallClock : ∀ H (b : Temp), FreeFall.Temperature H b.val⁻¹ ↔
    ∃! σ, HorizonFlow.FromTables ((z.2 H).family b) σ ∧ HorizonFlow.FirstReturn σ (2*H)
  scalarMixture : ∀ H {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (m : Ω → ℝ),
    (∀ᵐ ω ∂μ, 0 < m ω) → 0 < ScalarMixture.response μ m 0 →
      ((∃! C, C ∈ (z.1 H).scalars ∧ ScalarMixture.Matches μ m C) ↔
        ∃ a : ℝ, 0 < a ∧ ∀ᵐ ω ∂μ, m ω = a)
  scalarChord : ∀ H {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (m : Ω → ℝ),
    (∀ᵐ ω ∂μ, 0 < m ω) → ∀ {u v w : ℝ}, 0 ≤ u → u < v → v < w →
      let R := ScalarMixture.response μ m
      0 < R u → ((w-v)/R u + (v-u)/R w = (w-u)/R v ↔
        ∃! C, C ∈ (z.1 H).scalars ∧
          ScalarRecovery.inverseOnModes C (RadialComparison.moments (ScalarMixture.levels μ m)))

theorem extendedFromRun {L : Type u} {G : Type v} {S : Consequence L G}
    {y : (ℝ → Trial) × AllScales} (r : Entailment.run S y) : Extended y.2 := by
  have run := (Comparison.run_iff S y).mpr r
  exact {
    branch := derivedFromRun r
    thermalCoordinates := ThermalGauge.coordinates run
    measuredClock := clockFromCorrelation run
    freeFallReading := freeFall_pair run
    freeFallMatrix := freeFall_matrix run
    freeFallClock := HorizonFlow.temperature_iff_period r
    scalarMixture := fun H {_} [_] μ m => ScalarMixture.unique_in_solution μ m run H
    scalarChord := fun H {_} [_] μ m => ScalarMixture.chord_iff_operator μ m run H
  }

theorem extendedFromModel :
    ∃ e : Equilibrium.Heat.Candidate ↪ Palomar.Candidate,
      ∀ (L : Type u) (G : Type v) (S : Palomar.Consequence L G) (z : Palomar.Candidate),
        z ∈ Palomar.physicalModels S ↔ ∃! y, Comparison.run S.stock y ∧
          z = e (Comparison.positive y.2) ∧ Extended y.2 := by
  obtain ⟨e,models⟩ := Cascade.models_iff.{u,v}
  refine ⟨e,fun L G S z => ?_⟩
  rw [models L G S z]
  exact existsUnique_congr fun y => and_congr_right fun r =>
    (and_iff_left (extendedFromRun ((Comparison.run_iff S.stock y).mp r))).symm

theorem extendedFromInference {L : Type u} {G : Type v} (S : Consequence L G) :
    S.MU ↔ ∃! y, Entailment.run S y ∧ Extended y.2 := by
  exact ((determination.entailment S).determined).trans
    (existsUnique_congr fun _ => ⟨fun r => ⟨r,extendedFromRun r⟩,And.left⟩)

end
end Physics
