module

public import Limits.Applications
public import Derivations.PublicContrast
public import Derivations.EightLaw

@[expose] public section

/- Connection to the existing Derived bundle, including its applications to specified data. -/
namespace Physics.ThermalEight
noncomputable section
open Foundation.Root Equilibrium.Heat
universe u v

theorem from_law {L : Type u} {G : Type v} (S : Consequence L G) (z : AllScales) :
    Direct.fitsLaw S.CI z ↔ (∃ x, InferenceLink.satisfies S x z) ∧ Derived z ∧ Result z := by
  refine ⟨fun f => ?_,fun a => (InferenceLink.models S z).mpr a.1⟩
  obtain ⟨x,r,_⟩ := (Physics.Recovery.returned S z).mp f
  exact ⟨(InferenceLink.models S z).mp f,Physics.Recovery.consequences S z f,result r⟩

theorem one_answer {L : Type u} {G : Type v} (S : Consequence L G) :
    S.MU ↔ ∃! z, (∃ x, InferenceLink.satisfies S x z) ∧ Derived z ∧ Result z := by
  rw [←Direct.inference S]
  exact existsUnique_congr (from_law S)

end
end Physics.ThermalEight

/- The original public candidate and all its scales. Replacing the
vacuum-set comparison and eliminating the pattern slot preserve membership
for every proposed law, on either side of the inference equivalence. -/
namespace Physics.Recovered
noncomputable section
open Foundation.Root
universe u v

theorem physical :
    ∃ e : Equilibrium.Heat.Candidate ↪ Palomar.Candidate,
      ∀ (L : Type u) (G : Type v) (S : Palomar.Consequence L G) (z : Palomar.Candidate),
        z ∈ Palomar.ByContrast.models Palomar.fieldAlgebra Palomar.field S ↔
          ∃! y, (∃ rows, InferenceLink.satisfies S.stock rows y) ∧
            z = e (Direct.atPositive y) ∧ Derived y ∧ ThermalEight.Result y := by
  obtain ⟨e,h⟩ := Direct.models.{u,v}
  refine ⟨e,fun L G S z => ?_⟩
  rw [Palomar.ByContrast.exact_models]
  change z ∈ Palomar.physicalModels S ↔ _
  rw [h L G S z]
  apply existsUnique_congr
  intro y
  exact ⟨fun ⟨f,a⟩ => by
    obtain ⟨eq,d,q⟩ := (ThermalEight.from_law S.stock y).mp f
    exact ⟨eq,a,d,q⟩,
    fun ⟨eq,a,_⟩ => ⟨(InferenceLink.models S.stock y).mpr eq,a⟩⟩

theorem universal :
    ∃! z : AllScales, ∀ (L : Type u) (G : Type v) (S : Consequence L G) (w : AllScales),
      ((∃ rows, InferenceLink.satisfies S rows w) ∧ Derived w ∧ ThermalEight.Result w) ↔
        S.MU ∧ w = z := by
  have fixed (L : Type u) (G : Type v) (S : Consequence L G) (w : AllScales) :
      ((∃ rows, InferenceLink.satisfies S rows w) ∧ Derived w ∧ ThermalEight.Result w) ↔
        S.MU ∧ w = determinedLaw := by
    rw [← ThermalEight.from_law S w,Direct.complete,SoundDistinction.distinction_iff]
    rfl
  refine ⟨determinedLaw,fixed,fun y hy => ?_⟩
  let S : Consequence (PUnit.{u+1}) (PUnit.{v+1}) := ⟨fun _ => True,fun _ _ => True⟩
  have live : S.MU := ⟨(PUnit.unit,PUnit.unit),trivial,trivial⟩
  exact ((fixed _ _ S y).mp ((hy _ _ S y).mpr ⟨live,rfl⟩)).2

theorem all_scales :
    ∀ (L : Type u) (G : Type v) (S : Consequence L G) (z : AllScales),
      Direct.fitsLaw S.CI z →
      Derived z ∧ ThermalEight.Result z := by
  exact fun _ _ S z f => ((ThermalEight.from_law S z).mp f).2
end
end Physics.Recovered
