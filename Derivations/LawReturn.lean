module

public import Derivations.PairReturn

@[expose] public section

/-! Steps 4–6 and the assembly equations determine the law except for its pairing
matrix (`Entries.lastThree`). Step 6 specifies the boosts of the determined
pair by their columns (`Meeting.lift`). Comparing the proposed pair’s boosts
and fixing the time component of its metric recover the matrix (`law`). This
reconstruction is independent of the inference system, weights and scores. -/
namespace Physics.LawReturn
noncomputable section
open Foundation.Root Single Entailment RealContinuation Dynamics.OneStructure
universe u v
variable {L : Type u} {G : Type v} (S : Consequence L G)

/-- Some table satisfies steps 4–6 at every real scale and
assembles into z. These three steps are independent of S. -/
def Last (z : AllScales) : Prop :=
  ∃ x, Entries.Holds S {.fields,.operators,.planes} (x,z)

private theorem found : Last S determinedLaw := by
  obtain ⟨a,b⟩ := (Corollaries.unconditional Entries.found).mpr rfl
  refine ⟨values,?_,b⟩
  rintro h _ (rfl|rfl|rfl)
  exacts [a h .fields,a h .operators,a h .planes]

/-- A law z over all real scales equals `determinedLaw` exactly when three conditions
hold. Some table satisfies steps 4–6 and assembles into z (`Last`). At each scale the
boosts of the pair in z preserve every scalar field correlation in z and have its planes
as commutators (`readPlanes`). The time component of the pair’s metric is −1 at each scale.
The planes leave two possibilities ±I for the pairing matrix and the metric fixes the sign.
Step 6 requires a geometry, which step 4 supplies only where the vacuum set is unique. The
types specify a set of fields on ℝ⁴ for entry 4 and two 5 × 5 matrices for the pair. -/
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
