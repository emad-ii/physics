module

public import Bridge.Laws
public import Derivations.Direct
public import Derivations.CurvatureLaw
public import Derivations.ScoreDistance

@[expose] public section

/-!
`Physics.oneLaw` in `Solution` is the public theorem. This file gives the
comparison proof and the equivalence of the score and curvature descriptions.
`Limits.All` collects applications with specified data.
-/

namespace Physics.Cascade
noncomputable section
open Palomar
universe u v

def represents (d : Σ A : Algebra, FullSpinor → ↥A) : Prop :=
  ∃ e : Equilibrium.Heat.Candidate ↪ CandidateFor d.1,
    ∀ (L : Type u) (G : Type v) (S : Palomar.Consequence L G) (z : CandidateFor d.1),
      z ∈ physicalModelsFor d.1 d.2 S ↔
        ∃! y, Comparison.run S.stock y ∧ z = e (Comparison.positive y.2)

theorem models_iff :
    ∃ e : Equilibrium.Heat.Candidate ↪ Palomar.Candidate,
      ∀ (L : Type u) (G : Type v) (S : Palomar.Consequence L G) (z : Palomar.Candidate),
        z ∈ Palomar.physicalModels S ↔
          ∃! y, Comparison.run S.stock y ∧ z = e (Comparison.positive y.2) := by
  change represents.{u,v} ⟨fieldAlgebra,field⟩
  rw [field_pair_eq]
  refine ⟨⟨lift,lift_injective⟩,fun _ _ S z => (Palomar.models_iff S z).trans ?_⟩
  constructor
  · rintro ⟨w,hw,rfl⟩
    simpa [lift_injective.eq_iff] using (Comparison.models_iff S.stock w).mp hw
  · rintro ⟨y,⟨r,rfl⟩,one⟩
    exact ⟨_,(Comparison.models_iff S.stock _).mpr
      ⟨y,⟨r,rfl⟩,fun t h => one t ⟨h.1,congrArg lift h.2⟩⟩,rfl⟩

theorem law_iff :
    ∃ e : Equilibrium.Heat.Candidate ↪ Palomar.Candidate,
      ∀ (L : Type u) (G : Type v) (S : Palomar.Consequence L G) (z : Palomar.Candidate),
        z ∈ Palomar.physicalModels S ↔ S.MU ∧ z = e (Comparison.positive determinedLaw) := by
  obtain ⟨e,models⟩ := models_iff.{u,v}
  refine ⟨e,fun L G S z => ?_⟩
  rw [models L G S z,mu_stock]
  constructor
  · rintro ⟨y,⟨r,rfl⟩,_⟩
    obtain ⟨m,rfl⟩ := (Comparison.complete S.stock y).mp r
    exact ⟨m,rfl⟩
  · rintro ⟨m,rfl⟩
    obtain ⟨y,r,one⟩ := (Comparison.positive_iff S.stock _).mpr ⟨m,rfl⟩
    exact ⟨y,⟨r.1,congrArg e r.2⟩,fun t h => one t ⟨h.1,e.injective h.2⟩⟩

theorem oneLaw : ∃! law : Palomar.Candidate, ∀ (L : Type u) (G : Type v)
    (S : Palomar.Consequence L G) (z : Palomar.Candidate),
    z ∈ Palomar.physicalModels S ↔
      (∃ context sentence, S.consistent context ∧ S.valid context sentence) ∧ z = law := by
  obtain ⟨e,h⟩ := law_iff.{u,v}
  refine ⟨e (Comparison.positive determinedLaw),?_,?_⟩
  · intro L G S z
    rw [h L G S z]
    exact and_congr_left' ⟨fun ⟨⟨c,s⟩,w⟩ => ⟨c,s,w⟩,fun ⟨c,s,w⟩ => ⟨(c,s),w⟩⟩
  · intro z hz
    let S : Palomar.Consequence (PUnit.{u+1}) (PUnit.{v+1}) := ⟨fun _ => True,fun _ _ => True⟩
    exact ((h _ _ S z).mp
      ((hz _ _ S z).mpr ⟨⟨PUnit.unit,PUnit.unit,trivial,trivial⟩,rfl⟩)).2

/-- A candidate may carry spacetimes of any dimension `v.1 + 1`. Every model
carries at least one, and `Cartan.onlyThree` gives dimension four for each. -/
theorem fourDimensions {L : Type u} {G : Type v} {S : Palomar.Consequence L G}
    {z : Palomar.Candidate} (hz : z ∈ Palomar.physicalModels S) (h : Palomar.Cal) :
    (z.1 h).patches.Nonempty ∧ ∀ v ∈ (z.1 h).patches, v.1 + 1 = 4 := by
  obtain ⟨n,p,C,g,r,a,q⟩ := hz.1 h
  obtain ⟨⟨hn,hp,hC,hc,hk,hv,hr⟩,ha⟩ := (hz.2 h n p C g r a).mp q
  refine ⟨⟨_,hv⟩,fun v hv => ?_⟩
  have k := (hz.2 h n p C ⟨g.coefficient,g.planes,v⟩ r a).mpr ⟨⟨hn,hp,hC,hc,hk,hv,hr⟩,ha⟩
  obtain ⟨⟨⟨_,_,_,⟨one,_⟩,_⟩,_⟩,_⟩ := k
  rw [Palomar.Cartan.onlyThree h.val v.1 one]

/-- The one-distance equations on the positive scales and the curvature equations
on all real scales recover the same law. The observed scalar also fixes the decoder. -/
theorem reconstruction :
    ∃ e : Equilibrium.Heat.Candidate ↪ Candidate,
      ∀ (L : Type u) (G : Type v) (S : Palomar.Consequence L G) (z : Candidate),
        z ∈ ByDistance.models fieldAlgebra field S ↔
          ∃! p : AllScales × Intrinsic.Decoder, CurvatureLaw.fitsLaw S.stock.CI p.1 ∧
            z = e (Direct.atPositive p.1) ∧ Intrinsic.decodes p.1 p.2 := by
  obtain ⟨e,models⟩ := Intrinsic.public_graph.{u,v}
  refine ⟨e,fun L G S z => ?_⟩
  rw [ByDistance.exact_models,← ByContrast.exact_models,models L G S z]
  refine existsUnique_congr fun p => ?_
  rw [CurvatureLaw.same_models,InferenceLink.models]

end
end Physics.Cascade
