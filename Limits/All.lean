module

public import Limits.Alike
public import Limits.AmbientCurrent
public import Limits.BlackHole
public import Limits.ColdEnergy
public import Limits.CurvedField
public import Limits.EveryHorizon
public import Limits.EverySpace
public import Limits.FieldMemory
public import Limits.FrameSigns
public import Limits.FreeMotion
public import Limits.FromRotations
public import Limits.HorizonRoots
public import Limits.JoinedConnection
public import Limits.JointReadings
public import Limits.MassReading
public import Limits.Operators
public import Limits.PlaneSpectrum
public import Limits.Recovered
public import Limits.ScalarReadout
public import Limits.ThermalReconstruction
public import Limits.Units
public import Limits.WarmField
public import Limits.WarmUniverse

@[expose] public section

namespace Physics
noncomputable section
universe u v

/-- The same law supplies each implication, with its hypotheses inside the conclusion. -/
structure Applications (z : AllScales) : Prop where
  extended : Extended z
  thermal : ThermalEight.Result z
  spectrum : CurrentPurity.Recovery z
  rate : Operators.RateBound z
  fluctuations : ∀ h, ThermalReconstruction.Fluctuations
    (ThermalReconstruction.atTemperature (z.2 h).family)

theorem applicationsOfSolution {L : Type u} {G : Type v} {S : Foundation.Root.Consequence L G}
    {y : Entries.Pair} (r : Comparison.run S y) : Applications y.2 := by
  have e := (Comparison.run_iff S y).mp r
  have d := extendedFromRun e
  refine ⟨d,ThermalEight.result r,CurrentPurity.recovered d.branch,Operators.rateBound e,?_⟩
  exact ((ThermalReconstruction.run_iff S y).mpr e).2

theorem applications {L : Type u} {G : Type v} (S : Foundation.Root.Consequence L G)
    (z : AllScales) (h : CurvatureLaw.fitsLaw S.CI z) : Applications z := by
  rw [CurvatureLaw.same_models] at h
  obtain ⟨x,r,_⟩ := (Recovery.returned S z).mp h
  exact applicationsOfSolution r

/-- Equivalence on every proposal. All application statements concern the law
recovered from that proposal, including at zero scale. -/
theorem reconstructionWithApplications :
    ∃ e : Equilibrium.Heat.Candidate ↪ Palomar.Candidate,
      ∀ (L : Type u) (G : Type v) (S : Palomar.Consequence L G) (z : Palomar.Candidate),
        z ∈ Palomar.physicalModels S ↔
          ∃! p : AllScales × Intrinsic.Decoder, CurvatureLaw.fitsLaw S.stock.CI p.1 ∧
            z = e (Direct.atPositive p.1) ∧ Intrinsic.decodes p.1 p.2 ∧ Applications p.1 := by
  obtain ⟨e,m⟩ := Cascade.reconstruction.{u,v}
  refine ⟨e,fun L G S z => ?_⟩
  have k := m L G S z
  rw [Palomar.ByDistance.exact_models] at k
  refine k.trans (existsUnique_congr fun p => ?_)
  exact and_congr_right fun h => and_congr_right fun _ =>
    (and_iff_left (applications S.stock p.1 h)).symm

end
end Physics
