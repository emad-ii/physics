module

public import Bridge.Laws
public import Derivations.ComparisonCascade

@[expose] public section

namespace Physics.Cascade
noncomputable section
open Palomar
universe u v

def represents (d : Σ A : Algebra, FullSpinor → ↥A) : Prop :=
  ∃ e : CandidateFor d.1 ≃ Equilibrium.Heat.Candidate,
    ∀ (L : Type u) (G : Type v) (S : Palomar.Consequence L G) (z : CandidateFor d.1),
      z ∈ physicalModelsFor d.1 d.2 S ↔
        ∃! y, Comparison.run S.stock y ∧ e z = Comparison.positive y.2

theorem models_iff :
    ∃ e : Palomar.Candidate ≃ Equilibrium.Heat.Candidate,
      ∀ (L : Type u) (G : Type v) (S : Palomar.Consequence L G) (z : Palomar.Candidate),
        z ∈ Palomar.physicalModels S ↔
          ∃! y, Comparison.run S.stock y ∧ e z = Comparison.positive y.2 := by
  change represents.{u,v} ⟨fieldAlgebra,field⟩
  rw [field_pair_eq]
  exact ⟨candidateEquiv,fun _ _ S z =>
    (Palomar.models_iff S z).trans (Comparison.models_iff S.stock (candidateEquiv z))⟩

theorem law_iff :
    ∃ e : Palomar.Candidate ≃ Equilibrium.Heat.Candidate,
      ∀ (L : Type u) (G : Type v) (S : Palomar.Consequence L G) (z : Palomar.Candidate),
        z ∈ Palomar.physicalModels S ↔ S.MU ∧ e z = Comparison.positive determinedLaw := by
  obtain ⟨e,models⟩ := models_iff.{u,v}
  refine ⟨e,fun L G S z => ?_⟩
  rw [models L G S z,mu_stock]
  constructor
  · rintro ⟨y,⟨r,h⟩,_⟩
    obtain ⟨m,rfl⟩ := (Comparison.complete S.stock y).mp r
    exact ⟨m,h⟩
  · rintro ⟨m,h⟩
    exact ⟨(values,determinedLaw),⟨(Comparison.complete S.stock _).mpr ⟨m,rfl⟩,h⟩,
      fun y hy => ((Comparison.complete S.stock y).mp hy.1).2⟩

theorem oneLaw : ∃! law : Palomar.Candidate, ∀ (L : Type u) (G : Type v)
    (S : Palomar.Consequence L G) (z : Palomar.Candidate),
    z ∈ Palomar.physicalModels S ↔
      (∃ context sentence, S.consistent context ∧ S.valid context sentence) ∧ z = law := by
  obtain ⟨e,h⟩ := law_iff.{u,v}
  refine ⟨e.symm (Comparison.positive determinedLaw),?_,?_⟩
  · intro L G S z
    rw [h L G S z,e.eq_symm_apply]
    exact and_congr_left' ⟨fun ⟨⟨c,s⟩,w⟩ => ⟨c,s,w⟩,fun ⟨c,s,w⟩ => ⟨(c,s),w⟩⟩
  · intro z hz
    let S : Palomar.Consequence (PUnit.{u+1}) (PUnit.{v+1}) := ⟨fun _ => True,fun _ _ => True⟩
    exact e.eq_symm_apply.mpr (((h _ _ S z).mp
      ((hz _ _ S z).mpr ⟨⟨PUnit.unit,PUnit.unit,trivial,trivial⟩,rfl⟩)).2)

end
end Physics.Cascade
