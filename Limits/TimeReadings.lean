module

public import Limits.ThermalReadings
public import Limits.Periods

@[expose] public section

/-! # The thermal tables in two time coordinates

The table parameter is a real label on the law's thermal family. At radius r
the free-fall inverse temperature in proper time is 2πr. The time conversion
at the symmetric slice sends that value to 2π. The following theorems compare
the two uses of the family and state the common invariant of the readings. -/

namespace Physics.TimeReadings
noncomputable section
open Foundation.Root Single Equilibrium.Heat HorizonFlow Horizons ThermalGauge
open FieldTheory.Cartan FieldTheory.Cartan.Contractions Gravity
open FieldTheory.Vacuum.WeylBasis
open scoped Matrix Real
universe u v
variable {L : Type u} {G : Type v} {S : Consequence L G}
  {y : (ℝ → Trial) × AllScales}

def returnsAt (p : Profile) (b : Temp) (P : ℝ) : Prop :=
  ∃! σ, FromTables (p.family b) σ ∧ FirstReturn σ P

def reading (p : Profile) (b : Temp) (U : ThermalGauge.U 5) : ℝ :=
  logOdds (U.val * correlation p b * U.valᴴ)

/-- For every inverse temperature the first return and the measured determinant
ratio determine each other. The period here is on the full field algebra. -/
theorem period_iff (run : Entailment.run S y) (H : ℝ) (b : Temp)
    (U : ThermalGauge.U 5) (P : ℝ) :
    returnsAt (y.2.2 H) b P ↔ P * reading (y.2.2 H) b U = 42 * π := by
  have pos : 0 < b.val := b.property
  rw [returnsAt,table_period run,reading,logOdds_from_solution
    ((Comparison.run_iff S y).mpr run),eq_div_iff pos.ne']
  constructor <;> intro h <;> linarith

/-- The orbit-invariant reading distinguishes all table labels across
all scales of the same solution. The frames of the two readings may differ. -/
theorem reading_eq_iff (run : Entailment.run S y) (H K : ℝ) (b c : Temp)
    (U V : ThermalGauge.U 5) :
    reading (y.2.2 H) b U = reading (y.2.2 K) c V ↔ b = c := by
  have cr := (Comparison.run_iff S y).mpr run
  rw [reading,reading,logOdds_from_solution cr,logOdds_from_solution cr,Subtype.ext_iff]
  constructor <;> intro h <;> linarith

theorem labels_eq_iff {r : ℝ} (hr : 0 < r) : beta r hr = turn ↔ r = 1 := by
  rw [Subtype.ext_iff]
  change 2 * π * r = 2 * π ↔ r = 1
  exact mul_eq_left₀ (by positivity : (2:ℝ)*π ≠ 0)

/-- At H = 1/r, the first table uses the numerical value of the proper-time
inverse temperature. The second uses the value converted into the flow's
time at the symmetric slice. The two readings agree exactly at unit radius. -/
theorem compare (run : Entailment.run S y) {r : ℝ} (hr : 0 < r)
    (U V : ThermalGauge.U 5) :
    let p := y.2.2 r⁻¹
    FreeFall.Temperature r⁻¹ (beta r hr).val⁻¹ ∧
    (∃ m : (0:ℝ) ∈ FrameBoost.Transport.strip,
        (beta r hr).val / conformal r⁻¹ ⟨0,m⟩ = turn.val) ∧
    returnsAt p (beta r hr) (2/r) ∧ returnsAt p turn 2 ∧
    reading p (beta r hr) U = 21*π*r ∧ reading p turn V = 21*π ∧
    (reading p (beta r hr) U = reading p turn V ↔ r = 1) ∧
    ((∃ P, returnsAt p (beta r hr) P ∧ returnsAt p turn P) ↔ r = 1) := by
  have cr := (Comparison.run_iff S y).mpr run
  have raw := (clock hr _).mpr (rfl : beta r hr = beta r hr)
  have fire : returnsAt (y.2.2 r⁻¹) turn 2 := by
    rw [returnsAt,table_period run]
    change (2:ℝ) = 4*π/(2*π)
    field_simp
    norm_num
  refine ⟨raw,onFlow hr,(temperature_iff_return run r _).mp raw,fire,?_,?_,
    (reading_eq_iff run _ _ _ _ U V).trans (labels_eq_iff hr),?_⟩
  · rw [reading,logOdds_from_solution cr]
    change 21 * (2*π*r) / 2 = 21*π*r
    ring
  · rw [reading,logOdds_from_solution cr]
    change 21 * (2*π) / 2 = 21*π
    ring
  · constructor
    · rintro ⟨P,h,k⟩
      have hp := (table_period run _ _ _).mp h
      have kp := (table_period run _ _ _).mp k
      apply (labels_eq_iff hr).mp
      apply Subtype.ext
      have e := (div_eq_div_iff (beta r hr).property.ne' turn.property.ne').mp
        (hp.symm.trans kp)
      exact mul_left_cancel₀ (by positivity : (4:ℝ)*π ≠ 0) e.symm
    · intro e
      rw [(labels_eq_iff hr).mpr e]
      exact ⟨2,fire,fire⟩

end
end Physics.TimeReadings
