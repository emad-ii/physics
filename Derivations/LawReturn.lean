module

public import Derivations.PairReturn

@[expose] public section

namespace Physics.LawReturn
noncomputable section
open Foundation.Root Single Entailment RealContinuation Dynamics.OneStructure
universe u v
variable {L : Type u} {G : Type v} (S : Consequence L G)

def Last (z : AllScales) : Prop :=
  ∃ x, Entries.Holds S {.fields,.operators,.planes} (x,z)

private theorem found : Last S determinedLaw := by
  obtain ⟨a,b⟩ := (Corollaries.unconditional Entries.found).mpr rfl
  refine ⟨values,?_,b⟩
  rintro h _ (rfl|rfl|rfl)
  exacts [a h .fields,a h .operators,a h .planes]

theorem law (z : AllScales) : z = determinedLaw ↔ Last S z ∧
    (∀ h, ∀ C ∈ (z.1 h).scalars, readPlanes (z.1 h).pair C (z.1 h).planes) ∧
    ∀ h, tangentMetric (z.1 h).pair 0 0 = -1 := by
  constructor
  · rintro rfl
    exact ⟨found S,fun h C hC => (readPlanes_iff C hC _).mpr rfl,
      fun _ => ((PairReturn.pairing _).mpr rfl).2⟩
  · rintro ⟨⟨x,a⟩,r,t⟩
    obtain ⟨B,rfl⟩ : ∃ B, z = _ := Entries.lastThree S subset_rfl a
    have k h : (B h,ground.2) = ground := by
      obtain ⟨C,hC⟩ := (Corollaries.reflection ground).mpr rfl
      have m := (family_iff ⟨1,one_pos⟩ C).mp ((scalar_iff _ C).mp hC)
      exact (PairReturn.pairing _).mp ⟨⟨C,_,hC,r h C m⟩,t h⟩
    simp only [k]; rfl

end
end Physics.LawReturn
