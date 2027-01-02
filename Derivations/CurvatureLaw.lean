module

public import Derivations.PlaneDuality
public import Derivations.Intrinsic

@[expose] public section

/- Recover the local vacuum geometries from the scalar bracket and
the two actions of the dual. The equivalence is on every proposal. -/
namespace Physics.CurvatureLaw
open Single SoundDistinction PlaneWeights OwnPlanes
open FieldTheory.Cartan Equilibrium.Heat Dynamics.SolutionLaw
open FieldTheory.Vacuum.ModeReadings Foundation.Root
noncomputable section
universe a u v
variable {W : Type a} (C : W → Prop)

/-- The scalar contraction at any point reads the common coefficient. -/
theorem coefficient {s t : ℝ} {v : Patch}
    (hs : v ∈ PlaneDuality.patches s) (ht : v ∈ PlaneDuality.patches t) : s = t := by
  obtain ⟨x,hx⟩ := hs.1.2.1
  exact ((hs.2.2 x hx).2).symm.trans (ht.2.2 x hx).2

/-- Every retained covariance gives the very same geometric predicate. -/
theorem read (H : ℝ) (D : Cov) (v : Patch) (hD : D ∈ (determinedLaw.1 H).scalars) :
    v ∈ (determinedLaw.1 H).patches ↔
      regular v ∧ Set.EqOn v.Γ (FieldVacuum.levi v.E) v.U ∧
        ∀ x ∈ v.U, PlaneDuality.internal (FieldVacuum.curvature v.E v.Γ x) =
          PlaneDuality.dual (FieldVacuum.curvature v.E v.Γ x) ∧
            measuredBracket H D (-(scalarCurvature v x / 12)) := by
  simp_rw [Physics.bracket_iff H D hD]
  exact (PlaneDuality.patch_iff (-(H^2)) v).symm

/-- A positive supported scalar already witnesses the inference premise.
The zeroth spectral value is s 0. Support must separate 0 from 1. -/
theorem scalar_iff (D : Cov) :
    operator C D ↔ (∃ w, C w) ∧ D ∈ Observables.massiveCovariances 5 := by
  constructor
  · intro h
    have live : ∃ w, C w := by
      obtain ⟨s,g,sup,_⟩ := h
      have pos : 0 < s 0 := by
        simpa [RadialComparison.spectrum,RadialComparison.z0] using g.1 0
      by_contra none
      have collision : tied C (varying C) traceAt 0 1 :=
        fun T e w a => False.elim (none ⟨w,e.1 0 w a⟩)
      exact Nat.zero_ne_one (sup 0 pos.ne' 1 collision)
    exact ⟨live,(operator_iff C ((distinction_iff C).mpr live) D).mp h⟩
  · rintro ⟨live,h⟩
    exact (operator_iff C ((distinction_iff C).mpr live) D).mpr h

theorem exists_scalar (L : Type u) (G : Type v) (S : Consequence L G) :
    (∃ D, operator S.CI D) ↔ S.MU := by
  constructor
  · rintro ⟨D,h⟩
    exact ((scalar_iff S.CI D).mp h).1
  · intro m
    let D : Cov := FieldTheory.Scalar.RoundClosed.massiveResolvent 1 one_pos
    exact ⟨D,(scalar_iff S.CI D).mpr ⟨m,1,1,one_pos,one_pos,fun _ => by simp [D]⟩⟩

/-- The parameters of the two backgrounds and the ordering of the
two answers are quantified. -/
def contrast (H : ℝ) (n : ℕ) : Prop := ∃ a b, Uniform.Distinguish H n a b

theorem contrast_iff (H : ℝ) (n : ℕ) : contrast H n ↔ n+1 = 4 := by
  constructor
  · rintro ⟨a,b,s⟩
    exact ((Uniform.anyTwo H n a b).mp s).1
  · exact fun e => ⟨_,_,(Uniform.twoProbes H n).mpr e⟩

open FieldTheory.Vacuum.WeylBasis
open scoped Matrix

def thermal (z : Profile) (p : Mat × Mat) : Prop :=
  ∃ (e : Ix ↪ Mode) (w : (Ix → Bool) → ℝ), OwnPlanes.possible z e w ∧
    (∀ x, p.1 *ᵥ x = PlaneWeights.response w x) ∧
    ∃ u, (∃ i j, u i ≠ u j) ∧
      ∀ x, SingleReading.measured w u (p.2 *ᵥ x) = SingleReading.measured w u x

theorem thermal_iff (m : Distinction C) (z : Profile) (p : Mat × Mat) :
    thermal z p ↔ responds C z p := by
  constructor
  · rintro ⟨e,w,h,q,u,n,t⟩
    refine ⟨e,w,h,q,u,n,fun x => ?_⟩
    apply propagate
    exact Linked.step (r:=()) trivial (t x)
  · rintro ⟨e,w,h,q,u,n,t⟩
    exact ⟨e,w,h,q,u,n,fun x => single ((recover C _ _ m _ _).mp (t x))⟩

/-- The inference predicate occurs only in scalar support. The scalar
and geometric readings have a common coefficient. -/
def atParameter (H : ℝ) (d : ℕ) (z : Equilibrium.Law × Profile) :=
  let L := z.1
  let r := L.report
  L.labels = d+3 ∧
    contrast H (d+1) ∧
    (∀ D, D ∈ L.scalars ↔ operator C D) ∧
    thermal z.2 L.pair ∧
    (∃ D ∈ L.scalars, measuredBracket H D L.coefficient ∧ readPlanes L.pair D L.planes) ∧
    L.patches = PlaneDuality.patches L.coefficient ∧
    r.1 = PlaneRead.read L.planes ∧ Extends r.1 r.2.1 z.2 ∧
    ∀ u, r.2.2 u = r.2.1 (field u * star (field u))

/-- Local substitution. The proof uses the individual equations, independently
of the determination of the complete law. -/
theorem substitute (H : ℝ) (d : ℕ) (z : Equilibrium.Law × Profile) :
    atParameter C H d z ↔ Direct.atParameter C H d z := by
  constructor
  · rintro ⟨n,a,u,t,⟨D,hD,br,pl⟩,pats,vel,ext,obs⟩
    obtain ⟨live,op⟩ := (scalar_iff C D).mp ((u D).mp hD)
    have m := (distinction_iff C).mpr live
    have r := (thermal_iff C m _ _).mp t
    have dim := (contrast_iff H _).mp a
    obtain rfl : d = 2 := by omega
    have co := (Physics.bracket_iff H D op _).mp br
    have fields (v) : v ∈ z.1.patches ↔ SoundDistinction.patch H 2 v := by
      rw [pats,co,PlaneDuality.patch_iff,SoundDistinction.patch_iff]
    obtain ⟨l,hl,yes,_⟩ := linear_signal H 3 (by decide)
    have hp := (Uniform.universalGravity H l hl _).mp yes
    have hv := (fields _).mpr ((SoundDistinction.patch_iff H _).mpr hp)
    obtain ⟨x,hx⟩ := hp.1.2.1
    exact ⟨n,(four C H _).mpr ⟨m,dim⟩,fields,u,r,
      ⟨_,hv,x,hx,D,hD,H,Direct.ricci hp hx,br,pl⟩,vel,ext,obs⟩
  · rintro ⟨n,b,v,u,r,⟨p,hp,x,hx,D,hD,k,scale,br,pl⟩,vel,ext,obs⟩
    obtain ⟨m,dim⟩ := (four C H _).mp b
    obtain rfl : d = 2 := by omega
    have op := ((scalar_iff C D).mp ((u D).mp hD)).2
    have law := (SoundDistinction.patch_iff H p).mp ((v p).mp hp)
    have eq : k^2 = H^2 := by linarith [Direct.ricci law hx]
    have co : z.1.coefficient = -(H^2) :=
      ((Physics.bracket_iff k D op _).mp br).trans (congrArg Neg.neg eq)
    refine ⟨n,(contrast_iff H _).mpr dim,u,(thermal_iff C m _ _).mpr r,
      ⟨D,hD,(Physics.bracket_iff H D op _).mpr co,pl⟩,?_,vel,ext,obs⟩
    rw [co]
    exact Set.ext fun w => (v w).trans
      ((SoundDistinction.patch_iff H w).trans (PlaneDuality.patch_iff (-(H^2)) w).symm)

/-- Every patch identifies the coefficient. Every scalar identifies
both the coefficient and the ordered planes. Both families are inhabited. -/
theorem every {H : ℝ} {d : ℕ} {z : Equilibrium.Law × Profile}
    (h : atParameter C H d z) :
    z.1.scalars.Nonempty ∧ z.1.patches.Nonempty ∧
    (∀ v ∈ z.1.patches, ∀ a, v ∈ PlaneDuality.patches a ↔ a = z.1.coefficient) ∧
    (∀ E ∈ z.1.scalars,
      (∀ a, measuredBracket H E a ↔ a = z.1.coefficient) ∧
      (∀ R, readPlanes z.1.pair E R ↔ R = z.1.planes)) := by
  obtain ⟨_,_,_,_,_,⟨p,hp,_⟩,_⟩ := (substitute C H d z).mp h
  obtain ⟨_,_,u,t,⟨D,hD,br,pl⟩,pats,_,ext,_⟩ := h
  obtain ⟨live,op⟩ := (scalar_iff C D).mp ((u D).mp hD)
  have m := (distinction_iff C).mpr live
  have r := (thermal_iff C m _ _).mp t
  have co := (Physics.bracket_iff H D op _).mp br
  obtain ⟨g,s⟩ := lock C m r (fun i => (ext.2.1 i).1) pl
  refine ⟨⟨D,hD⟩,⟨p,hp⟩,?_,?_⟩
  · intro v hv a
    rw [pats] at hv
    exact ⟨fun ha => coefficient ha hv,fun e => e.symm ▸ hv⟩
  · intro E he
    have op' := ((scalar_iff C E).mp ((u E).mp he)).2
    rw [g,co,s]
    exact ⟨Physics.bracket_iff H E op',readPlanes_iff E op'⟩

def fitsLaw (z : AllScales) := ∀ H, ∃ d, atParameter C H d (z.1 H,z.2 H)

theorem same_models : fitsLaw C = Direct.fitsLaw C := by
  funext z
  apply propext
  unfold fitsLaw Direct.fitsLaw
  simp_rw [substitute]

theorem recovery (z : AllScales) (h : fitsLaw C z) (H : ℝ) :
    (z.1 H).scalars.Nonempty ∧ (z.1 H).patches.Nonempty ∧
      ∀ D ∈ (z.1 H).scalars, ∃! a, measuredBracket H D a ∧
        (z.1 H).patches = PlaneDuality.patches a := by
  obtain ⟨d,hp⟩ := h H
  obtain ⟨scalars,patches,_,all⟩ := every C hp
  obtain ⟨_,_,_,_,_,pats,_⟩ := hp
  refine ⟨scalars,patches,fun D hD => ?_⟩
  have unique := (all D hD).1
  exact ⟨_,⟨(unique _).mpr rfl,pats⟩,fun a ha => (unique a).mp ha.1⟩

theorem together :
    ∃! p : AllScales × Intrinsic.Decoder,
      (∀ (L : Type u) (G : Type v) (S : Consequence L G) (z : AllScales),
        fitsLaw S.CI z ↔ S.MU ∧ z = p.1) ∧ Intrinsic.decodes p.1 p.2 := by
  simp_rw [same_models]
  exact Intrinsic.together

end
end Physics.CurvatureLaw
