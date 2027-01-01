module

public import Cascade
public import Derivations.LawReturn
public import Derivations.FiniteReturns
public import Derivations.ScalarBlind
public import Derivations.StationaryCoherence

@[expose] public section

namespace Physics.Scope
noncomputable section
open Foundation.Root Entries.LowWidths
universe u v
variable {L : Type u} {G : Type v} (S : Consequence L G)

def retained (J : Set Node) (y : Entries.Pair) : Prop :=
  (∀ h, ∀ i ∈ J, Comparison.step S h i (y.1 h)) ∧ Assembles y.1 y.2

theorem retained_iff (J : Set Node) (y : Entries.Pair) :
    retained S J y ↔ Entries.Holds S J y := by
  simp only [retained,Entries.Holds,Comparison.step_iff]

theorem uniqueRun_iff (J : Set Node) :
    (∃! y, retained S J y) ↔ S.MU ∧ J = Set.univ := by
  simp only [retained_iff]
  exact Entries.whole S J

theorem uniqueOutput_iff (J : Set Node) :
    (∃! z, ∃ x, retained S J (x,z)) ↔ J = {.words}ᶜ ∨ (S.MU ∧ J = Set.univ) := by
  simp only [retained_iff]
  exact Entries.law_iff S J

def downstream (x : ℝ → Trial) (z : AllScales) : Prop := retained S {.words}ᶜ (x,z)

theorem downstream_iff (x : ℝ → Trial) (z : AllScales) :
    downstream S x z ↔ ∃ f, x = put f ∧ z = determinedLaw := by
  rw [downstream,retained_iff]
  constructor
  · intro h
    obtain ⟨f,e⟩ := (classify S).symm.surjective ⟨(x,z),h⟩
    exact ⟨f,Prod.mk.inj (congrArg Subtype.val e.symm)⟩
  · rintro ⟨f,rfl,rfl⟩
    exact assign S f

theorem output_iff (z : AllScales) : (∃ x, downstream S x z) ↔ z = determinedLaw := by
  simp only [downstream_iff]
  exact ⟨fun ⟨_,_,_,e⟩ => e,fun e => ⟨_,fun _ => fullLow,rfl,e⟩⟩

theorem distinctHistories :
    ∃ x y, x ≠ y ∧ downstream S x determinedLaw ∧ downstream S y determinedLaw := by
  let f : ℝ → Low := fun _ => (∅,∅,∅)
  let g : ℝ → Low := fun _ => fullLow
  refine ⟨put f,put g,?_,(downstream_iff S _ _).mpr ⟨f,rfl,rfl⟩,
    (downstream_iff S _ _).mpr ⟨g,rfl,rfl⟩⟩
  intro e
  have eq := congrArg (fun x : ℝ → Trial => (x 0 .words : Words) 1) e
  exact Finset.univ_nonempty.ne_empty eq.symm

theorem fullRun_iff (x : ℝ → Trial) (z : AllScales) :
    Comparison.run S (x,z) ↔ downstream S x z ∧ S.MU ∧ ∀ h, Restricts (x h .words) := by
  rw [Comparison.run_iff,downstream,retained_iff]
  have restore (d : Entries.Holds S {.words}ᶜ (x,z)) :
      Entailment.run S (x,z) ↔ S.MU ∧ ∀ h, Restricts (x h .words) := by
    exact (first_iff S ⟨(x,z),d⟩).trans (and_congr_left' (triple_iff S))
  constructor
  · intro r
    have d : Entries.Holds S {.words}ᶜ (x,z) := ⟨fun h i _ => r.1 h i,r.2⟩
    exact ⟨d,(restore d).mp r⟩
  · exact fun ⟨d,h⟩ => (restore d).mpr h

theorem models_iff :
    ∃ e : Palomar.Candidate ≃ Equilibrium.Heat.Candidate,
      ∀ (L : Type u) (G : Type v) (T : Palomar.Consequence L G) (p : Palomar.Candidate),
        p ∈ Palomar.physicalModels T ↔ T.MU ∧
          ∃ z, (∃ x, downstream T.stock x z) ∧ e p = Comparison.positive z := by
  obtain ⟨e,h⟩ := Cascade.law_iff.{u,v}
  refine ⟨e,fun L G T p => ?_⟩
  simp only [output_iff,exists_eq_left,h L G T p]

end
end Physics.Scope
