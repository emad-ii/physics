module

public import Limits.PlaneSpectrum

@[expose] public section

/- Passing back through Recovery.returned exhibits the solution table.
The plane spectrum and the Bell predictions hold on the very same law. -/
namespace Physics.Companion
noncomputable section
open Foundation.Root
universe u v

def observations (z : AllScales) :=
  Derived z ∧ ModeBell.Predictions z ∧ CurrentPurity.Recovery z

theorem from_direct {L : Type u} {G : Type v} (S : Consequence L G) (z : AllScales)
    (h : Direct.fitsLaw S.CI z) : observations z := by
  obtain ⟨x,r,_⟩ := (Recovery.returned S z).mp h
  have d := Recovery.consequences S z h
  exact ⟨d,ModeBell.predictions ((Comparison.run_iff S (x,z)).mp r),CurrentPurity.recovered d⟩

theorem from_inference {L : Type u} {G : Type v} (S : Consequence L G) :
    S.MU ↔ ∃! z, Direct.fitsLaw S.CI z ∧ observations z := by
  rw [←Direct.inference S]
  exact existsUnique_congr fun z => ⟨fun h => ⟨h,from_direct S z h⟩,fun h => h.1⟩

theorem from_model :
    ∃ e : Equilibrium.Heat.Candidate ↪ Palomar.Candidate,
      ∀ (L : Type u) (G : Type v) (S : Palomar.Consequence L G) (z : Palomar.Candidate),
        z ∈ Palomar.physicalModels S ↔
          ∃! y, Direct.fitsLaw S.CI y ∧ z = e (Direct.atPositive y) ∧ observations y := by
  obtain ⟨e,r⟩ := Direct.models.{u,v}
  refine ⟨e,fun L G S z => ?_⟩
  rw [r L G S z]
  exact existsUnique_congr fun y => and_congr_right fun h =>
    (and_iff_left (from_direct S.stock y h)).symm
end
end Physics.Companion
