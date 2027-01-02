module

public import Limits.BellRun
public import Limits.FromElectrovac
public import Limits.TimeReadings
public import Limits.JointReadings

@[expose] public section

/-! The comparison below inserts the geometric reading in the same unit of time
at both ends. It is an identity for the determined thermal family. An actual
KMS state of an electrovac spacetime would require a further construction. -/

namespace Physics.HorizonPair
noncomputable section
open Gravity Limits.Spherical
open scoped Real Topology
open Filter
set_option maxHeartbeats 1500000
variable {H M q a b r : ℝ}

open FieldTheory.Vacuum.WeylBasis Equilibrium.Heat
open TimeReadings (returnsAt)

universe u v
variable {L : Type u} {G : Type v} {S : Foundation.Root.Consequence L G}
  {y : (ℝ → Trial) × AllScales}

def label (p : 0 < reading H q r) : Temp := ⟨(reading H q r)⁻¹,inv_pos.mpr p⟩

/-- The first return on the full field algebra equals the absolute
slope precisely for the inserted temperature. -/
theorem period_link (run : Entailment.run S y) (h : ℝ) (t : Temp) :
    returnsAt (y.2.2 h) t |slope H q r| ↔ t.val⁻¹ = reading H q r := by
  have p : 0 < t.val := t.property
  rw [returnsAt,HorizonFlow.table_period run,reading,eq_div_iff p.ne',
    eq_div_iff (by positivity : (4:ℝ)*π ≠ 0)]
  field_simp
  constructor <;> intro e <;> linarith

theorem terminal_period (run : Entailment.run S y) (h : ℝ) (p : 0 < reading H q r) :
    returnsAt (y.2.2 h) (label p) |slope H q r| :=
  (period_link run h _).mpr (inv_inv _)

/-- One return for the two labels, one five-mode log-odds value in
independent bases, one fixed three-mode Bell reading, and the same
geometric equality. Each is an exact two-way comparison. -/
theorem Region.synchronize (z : Region H M q a b)
    (pa : 0 < reading H q a) (pb : 0 < reading H q b)
    (run : Entailment.run S y) (h : ℝ) (U V : ThermalGauge.U 5)
    {i j k : Mode} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    let p := y.2.2 h
    ((∃ period, returnsAt p (label pa) period ∧ returnsAt p (label pb) period) ↔ M = |q|) ∧
    (TimeReadings.reading p (label pa) U = TimeReadings.reading p (label pb) V ↔ M = |q|) ∧
    (p.family (label pa) (ModeBell.experiment i j k) =
      p.family (label pb) (ModeBell.experiment i j k) ↔ M = |q|) ∧
    (M = |q| ↔ |H| * (a+b) = 1) := by
  intro p
  have e : label pa = label pb ↔ M = |q| := by
    rw [Subtype.ext_iff]
    exact inv_inj.trans z.order.2.1
  have f := ((ModeBell.predictions run).fixed h i j k ij ik jk).2.2.2.1
  refine ⟨?_,(TimeReadings.reading_eq_iff run h h _ _ U V).trans e,f.eq_iff.trans e,
    z.order.2.1.symm.trans z.balance⟩
  constructor
  · rintro ⟨P,l,r⟩
    have x := (HorizonFlow.table_period run h _ P).mp l
    have y' := (HorizonFlow.table_period run h _ P).mp r
    have w := x.symm.trans y'
    rw [div_eq_mul_inv,div_eq_mul_inv] at w
    exact e.mp (Subtype.ext (inv_inj.mp
      (mul_left_cancel₀ (by positivity : (4:ℝ)*π ≠ 0) w)))
  · intro g
    rw [e.mpr g]
    exact ⟨_,terminal_period run h pb,terminal_period run h pb⟩

/-- Keeping only the range of attainable Bell scores loses the
entire temperature distinction, also for an unequal pair. -/
theorem ranges (pa : 0 < reading H q a) (pb : 0 < reading H q b)
    (run : Entailment.run S y) (h : ℝ) :
    ModeBell.scores ((y.2.2 h).family (label pa)) = ModeBell.scores ((y.2.2 h).family (label pb)) :=
  ((ModeBell.predictions run).thermal h _).trans ((ModeBell.predictions run).thermal h _).symm

end
end Physics.HorizonPair
