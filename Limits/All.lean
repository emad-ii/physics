module

public import Limits.Alike
public import Limits.AmbientCurrent
public import Limits.CascadeBridge
public import Limits.Comparisons
public import Limits.DirectEntry
public import Limits.FamilyTrace
public import Limits.HorizonClock
public import Limits.HorizonRoots
public import Limits.MassSections
public import Limits.MassTrace
public import Limits.MeasurementBridge
public import Limits.ObservationBridge
public import Limits.Recovered
public import Limits.Reflection.Consolidation
public import Limits.Reflection.Orbit
public import Limits.ScalarReadout
public import Limits.SharedDoublet

@[expose] public section

namespace Physics
noncomputable section
universe u v

/-- The same law supplies each implication, with its hypotheses inside the conclusion. -/
structure Applications (z : AllScales) : Prop where
  extended : Extended z
  thermal : ThermalEight.Result z
  bell : ModeBell.Predictions z
  spectrum : CurrentPurity.Recovery z
  registers : MeasurementBridge.DetectorClass.response z

theorem applications {L : Type u} {G : Type v} (S : Foundation.Root.Consequence L G)
    (z : AllScales) (h : CurvatureLaw.fitsLaw S.CI z) : Applications z := by
  rw [CurvatureLaw.same_models] at h
  obtain ⟨x,r,_⟩ := (Recovery.returned S z).mp h
  have e := (Comparison.run_iff S (x,z)).mp r
  have d := extendedFromRun e
  have table := MeasurementBridge.DetectorClass.response_of_solution
    (S := (Palomar.systemsEquiv L G).symm S) ((Recovery.original S (x,z)).mpr r)
  exact ⟨d,ThermalEight.result r,ModeBell.predictions e,CurrentPurity.recovered d.branch,table⟩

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
