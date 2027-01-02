module

public import Bridge.Laws
public import Derivations.Direct
public import Derivations.CurvatureLaw
public import Derivations.CommonSignal
public import Derivations.ScoreDistance
public import Derivations.VacuumBell
public import Derivations.ModeRelabelling
public import Derivations.MatterFamilies

@[expose] public section

/-!
`Physics.oneLaw` in `Solution` is the public theorem. This file gives the
comparison proof and the equivalence of the score, curvature and common-signal descriptions.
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

/-- A single configuration satisfying the equations already entails
a consistent inference, at any value of the curvature scale. -/
theorem inferenceOfRelations {L : Type u} {G : Type v} {S : Palomar.Consequence L G}
    {H n p C g} (r : Palomar.relations S H n p C g) : S.MU := by
  obtain ⟨d,_,_,_,q,m,_⟩ := r.1
  exact ((Physics.scorePair S d q).mp m).1

/-- At any positive scale, every configuration satisfying the relations
extends to exactly one law across all scales, with exactly one report. -/
theorem uniqueCompletion {L : Type u} {G : Type v} (S : Palomar.Consequence L G)
    (h : Palomar.Cal) (n p C g) :
    Palomar.relations S h.val n p C g ↔
      ∃! z, z ∈ Palomar.physicalModels S ∧ ∃! r, (z.1 h).covers n p C g r := by
  constructor
  · intro e
    obtain ⟨⟨c,l⟩,hc,hl⟩ := inferenceOfRelations e
    obtain ⟨law,models,_⟩ := oneLaw.{u,v}
    have live := (models L G S law).mpr ⟨⟨c,l,hc,hl⟩,rfl⟩
    obtain ⟨_,_,_,_,r,a,_,fields⟩ := live.1 h
    have covered := ((live.2 h n p C g r a).mp ⟨e,fields⟩).1
    refine ⟨law,⟨live,r,covered,?_⟩, fun z hz => ((models L G S z).mp hz.1).2⟩
    exact fun b hb => hb.2.2.2.2.2.2.trans covered.2.2.2.2.2.2.symm
  · rintro ⟨z,⟨hz,r,covered,_⟩,_⟩
    exact ((hz.2 h n p C g r (z.2 h)).mpr ⟨covered,rfl⟩).1

/-- Existence at one positive scale, a consistent inference and a unique
solution of the complete equations have the same domain. -/
theorem existence {L : Type u} {G : Type v} (S : Palomar.Consequence L G)
    (h : Palomar.Cal) :
    ((∃ n p C g, Palomar.relations S h.val n p C g) ↔ S.MU) ∧
      (S.MU ↔ ∃! z, z ∈ Palomar.physicalModels S) := by
  obtain ⟨law,models,_⟩ := oneLaw.{u,v}
  have member : S.MU → law ∈ Palomar.physicalModels S := by
    rintro ⟨⟨c,l⟩,hc,hl⟩
    exact (models L G S law).mpr ⟨⟨c,l,hc,hl⟩,rfl⟩
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rintro ⟨_,_,_,_,r⟩
    exact inferenceOfRelations r
  · intro m
    obtain ⟨n,p,C,g,_,_,r,_⟩ := (member m).1 h
    exact ⟨n,p,C,g,r⟩
  · exact fun m => ⟨law,member m,fun z hz => ((models L G S z).mp hz).2⟩
  · rintro ⟨z,hz,_⟩
    obtain ⟨_,_,_,_,_,_,r,_⟩ := hz.1 h
    exact inferenceOfRelations r

/-- Any finite pattern with an affirmative entry detects a consistent
inference in the same system, in either direction. -/
theorem pattern_iff {L : Type u} {G : Type v} (S : Palomar.Consequence L G)
    {n : ℕ} (f : Fin n → Bool) (yes : ∃ i, f i = true) :
    f ∈ Palomar.patterns S n ↔ S.MU := by
  classical
  refine ⟨?_,fun m => (Physics.patternsComplete S).mp m n f⟩
  intro h
  unfold Palomar.patterns at h
  obtain ⟨_,g,c,T,sound,read⟩ := Finset.mem_filter.mp h
  obtain ⟨i,hi⟩ := yes
  exact ⟨(g,c),sound i g c ((read i).mp hi)⟩

/-- Attainability of any such pattern is equivalent to existence and
uniqueness of the law for the original system. -/
theorem patternDetermination {L : Type u} {G : Type v} (S : Palomar.Consequence L G)
    {n : ℕ} (f : Fin n → Bool) (yes : ∃ i, f i = true) :
    f ∈ Palomar.patterns S n ↔ ∃! z, z ∈ Palomar.physicalModels S := by
  exact (pattern_iff S f yes).trans (existence S ⟨1,one_pos⟩).2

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
