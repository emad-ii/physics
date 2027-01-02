module

public import Limits.BellSweep
public import Limits.Applications

@[expose] public section

namespace Physics.ModeBell
open FieldTheory.Vacuum FieldTheory.Vacuum.WeylOccupation FieldTheory.Vacuum.WeylBasis
open Equilibrium.Heat
open VacuumBell (binary chsh)
open scoped ComplexOrder Topology
noncomputable section
local notation "A" => FieldAlgebra
local notation "St" => State FieldAlgebra
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 140000

open MeasureTheory Filter
universe u v

/-- Fixed settings have a strictly monotone temperature curve. Settings
chosen above any finite shell cutoff can still exclude all bounded local
responses sharing one probability measure. -/
structure Predictions (z : AllScales) : Prop where
  vacuum : ∀ h, scores ((z.1 h).report.2.1) =
    Set.Icc (-(2*Real.sqrt 2)) (2*Real.sqrt 2)
  thermal : ∀ h (b : Temp), scores ((z.2 h).family b) =
    Set.Ioo (-(2*Real.sqrt 2)) (2*Real.sqrt 2)
  trace : ∀ h (φ : St), (∀ x, Tendsto (fun b => (z.2 h).family b x) atBot (𝓝 (φ x))) →
    IsGreatest (scores φ) 2
  fixed : ∀ h (i j k : Mode), i ≠ j → i ≠ k → j ≠ k →
    Settings (left i j) (left i k) (rPlus i j k) (rMinus i j k) ∧
    (z.1 h).report.2.1 (experiment i j k) = ↑(2 * Real.sqrt 2) ∧
    (∀ b : Temp, (z.2 h).family b (experiment i j k) = ↑(curve b.val i j k)) ∧
    Function.Injective (fun b : Temp => (z.2 h).family b (experiment i j k)) ∧
    ∃! b : ℝ, 0 < b ∧ curve b i j k = 2 ∧
      ∀ d : ℝ, 0 ≤ d → (2 < curve d i j k ↔ b < d)
  highModes : ∀ h (b : Temp) (cutoff : ℕ), ∃ n ≥ cutoff,
    let i := shell n
    let j := shell (n+1)
    let k := shell (n+2)
    let φ := (z.2 h).family b
    Settings (left i j) (left i k) (rPlus i j k) (rMinus i j k) ∧
    2 < (φ (experiment i j k)).re ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      (a d e f : VacuumBell.Response μ),
      ¬ VacuumBell.Reproduces φ (left i j) (left i k) (rPlus i j k) (rMinus i j k) a d e f

theorem predictions {L : Type u} {G : Type v} {S : Foundation.Root.Consequence L G}
    {y : (ℝ → Trial) × AllScales} (r : Entailment.run S y) :
    Predictions y.2 := by
  have d := derivedFromRun r
  have model := (((determination.entailment S).complete y).mp r).2
  constructor
  · intro h
    rw [model]
    exact vacuum_scores
  · intro h b
    rw [model]
    exact thermal_scores b.property
  · intro h φ p
    exact trace_max ((d.base.hotLimit h φ).mpr p)
  · intro h i j k ij ik jk
    obtain ⟨a,b,c⟩ := from_run r h ij ik jk
    refine ⟨a,b,c,?_,threshold i j k⟩
    intro t u e
    simp only [c,Complex.ofReal_inj] at e
    exact Subtype.ext ((strict i j k).injOn (le_of_lt t.property) (le_of_lt u.property) e)
  · intro h b cutoff
    obtain ⟨n,hn,p⟩ := ((eventually_ge_atTop cutoff).and
      ((ultraviolet b.property).eventually (lt_mem_nhds high))).exists
    have a : 2 < ((y.2.2 h).family b
        (experiment (shell n) (shell (n+1)) (shell (n+2)))).re := by
      rw [model]
      change 2 < (state b.val _).re
      rw [(window n).2 b.val]
      exact p
    refine ⟨n,hn,(window n).1,a,?_⟩
    intro Ω _ μ _ x y z w
    exact excludes a x y z w

theorem from_inference {L : Type u} {G : Type v} (S : Foundation.Root.Consequence L G) :
    S.MU ↔ ∃! y, Comparison.run S y ∧ Derived y.2 ∧ Predictions y.2 := by
  rw [equationsFromInference]
  apply existsUnique_congr
  intro y
  rw [Comparison.run_iff]
  exact and_congr_right fun r => (and_iff_left (predictions r)).symm

theorem from_model :
    ∃ e : Equilibrium.Heat.Candidate ↪ Palomar.Candidate,
      ∀ (L : Type u) (G : Type v) (S : Palomar.Consequence L G) (z : Palomar.Candidate),
        z ∈ Palomar.physicalModels S ↔ ∃! y, Comparison.run S.stock y ∧
          z = e (Comparison.positive y.2) ∧ Derived y.2 ∧ Predictions y.2 := by
  obtain ⟨e,h⟩ := equationsFromModel.{u,v}
  refine ⟨e,fun L G S z => ?_⟩
  rw [h L G S z]
  exact existsUnique_congr fun y => and_congr_right fun r =>
    and_congr_right fun _ => (and_iff_left
      (predictions ((Comparison.run_iff S.stock y).mp r))).symm

end
end Physics.ModeBell
