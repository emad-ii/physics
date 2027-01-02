module

public import Derivations.CommonReadings
public import Derivations.CommonSamples
public import Derivations.CurvatureLaw

@[expose] public section

/-! # A common signal between scalar and vacuum readings

In the four-dimensional comparison, range over every raw response and
every scalar covariance recovered from sound traces. A common signal fixes
the vacuum predicate on every regular patch.
-/

namespace Physics.CommonSignal
open Single SoundDistinction ScalarRecovery RadialComparison
open Physics.Comparison
noncomputable section
variable {W : Type*} (C : W → Prop)

def scalar (D : Cov) := ∃ s, good s ∧ Descends C s ∧ inverseOnModes D s

def measured (H : ℝ) (D : Cov) (v : Field) :=
  ∃ c, measuredBracket H D c ∧ Uniform.patchEquiv v.val ∈ PlaneDuality.patches c

/-- The proposed reading and every scalar reading must share some sound distinction. -/
def agrees (H : ℝ) (r : Response) :=
  signal C (fun p : Field → Prop => p = vacuum r ∨ ∃ D, scalar C D ∧ p = measured H D) id

theorem scalar_iff (D : Cov) : scalar C D ↔ operator C D := (operator_descent C D).symm

/-- Resolve the scalar family directly through the common radial partition. -/
theorem resolved (D : Cov) :
    scalar C D ↔ Distinction C ∧ D ∈ Observables.massiveCovariances 5 := by
  rw [← ScalarRecovery.massive]
  constructor
  · rintro ⟨s,g,d,i⟩
    obtain ⟨m,e⟩ := (exact_iff_descent C s).mp ⟨g,d⟩
    exact ⟨m,s,e,i⟩
  · rintro ⟨m,s,e,i⟩
    obtain ⟨g,d⟩ := (exact_iff_descent C s).mpr ⟨m,e⟩
    exact ⟨s,g,d,i⟩

theorem available (m : Distinction C) : ∃ D, scalar C D := by
  let D : Cov := FieldTheory.Scalar.RoundClosed.massiveResolvent 1 one_pos
  exact ⟨D,(resolved C D).mpr ⟨m,1,1,one_pos,one_pos,fun _ => by simp [D]⟩⟩

theorem measured_eq {D : Cov} (h : scalar C D) (H : ℝ) :
    measured H D = geometric (H^2) := by
  have u := ((resolved C D).mp h).2
  funext v
  simp only [measured,Physics.bracket_iff H D u,exists_eq_left,geometric]

private theorem image_signal {X Y R : Type*} (P : R → Prop) (f : R → X → Y) :
    signal C (fun p => ∃ r, P r ∧ p = f r) id ↔ signal C P f := by
  constructor
  · rintro ⟨⟨_,r,hr,_⟩,T,x,y,w,⟨s,e⟩,a,b⟩
    exact ⟨⟨r,hr⟩,T,x,y,w,⟨s,fun q h => e _ ⟨q,h,rfl⟩⟩,a,b⟩
  · rintro ⟨⟨r,hr⟩,T,x,y,w,⟨s,e⟩,a,b⟩
    refine ⟨⟨_,r,hr,rfl⟩,T,x,y,w,⟨s,?_⟩,a,b⟩
    rintro _ ⟨q,h,rfl⟩
    exact e q h

/-- Agreement characterizes a single predicate directly on the unrestricted domain. -/
theorem classified (H : ℝ) (r : Response) :
    agrees C H r ↔ Distinction C ∧ vacuum r = geometric (H^2) := by
  by_cases m : Distinction C
  · obtain ⟨D,hD⟩ := available C m
    let t := reader (geometric (H^2))
    have t0 : vacuum t = geometric (H^2) := realize _
    have same (p) : (p = vacuum r ∨ ∃ F, scalar C F ∧ p = measured H F) ↔
        ∃ s, (s = r ∨ s = t) ∧ p = vacuum s := by
      constructor
      · rintro (rfl|⟨F,hF,rfl⟩)
        · exact ⟨r,.inl rfl,rfl⟩
        · exact ⟨t,.inr rfl,(measured_eq C hF H).trans t0.symm⟩
      · rintro ⟨s,h,rfl⟩
        rcases h with u|u
        · exact .inl (congrArg vacuum u)
        · exact .inr ⟨D,hD,((congrArg vacuum u).trans t0).trans (measured_eq C hD H).symm⟩
    rw [agrees,funext (fun p => propext (same p))]
    refine (image_signal C (fun s => s = r ∨ s = t) vacuum).trans
      ((Uniform.signal_iff_common (n:=3) C (fun s => s = r ∨ s = t)).trans ?_)
    constructor
    · rintro ⟨_,s,_,_,k⟩
      exact ⟨m,((k r (.inl rfl)).trans (k t (.inr rfl)).symm).trans t0⟩
    · rintro ⟨_,e⟩
      have diff : Informative (vacuum t) := by
        rw [t0]
        refine ⟨Uniform.probe 3 H,Uniform.probe 3 (Real.sqrt (H^2+1)),fun he => ?_⟩
        have a := (probe_iff _ _).mp (he.mp ((probe_iff _ _).mpr rfl))
        rw [Real.sq_sqrt (by positivity)] at a
        linarith
      refine ⟨m,t,.inr rfl,diff,fun s h => ?_⟩
      rcases h with rfl | rfl
      · exact e.trans t0.symm
      · rfl
  · refine iff_of_false (fun h => m ?_) (fun h => m h.1)
    obtain ⟨_,_,_,_,w,t,u,_⟩ := h
    exact (distinction_iff C).mpr ⟨w,t.1 _ w u⟩

/-- The recovered class coincides with the observational closure of the
    original family. -/
theorem agrees_iff (H : ℝ) (r : Response) :
    agrees C H r ↔ Distinction C ∧ Uniform.Observational H 3 r := by
  rw [classified]
  refine and_congr_right' (Iff.trans ?_ (Uniform.observational_gravity H r).symm)
  exact (Iff.intro
    (fun e v => ((congrFun e v).to_iff).trans (PlaneDuality.patch_iff _ _))
    (fun h => funext fun v => propext ((h v).trans (PlaneDuality.patch_iff _ _).symm)))

/-- A sound distinction is necessary and sufficient for a unique vacuum class. -/
theorem unique_vacuum (H : ℝ) :
    (∃ w, C w) ↔ ∃! p, ∃ r, agrees C H r ∧ p = vacuum r := by
  rw [← distinction_iff C]
  constructor
  · intro m
    refine ⟨geometric (H^2),⟨reader (geometric (H^2)),
      (classified C H _).mpr ⟨m,realize _⟩,(realize _).symm⟩,?_⟩
    rintro _ ⟨r,a,rfl⟩
    exact ((classified C H r).mp a).2
  · rintro ⟨_,⟨r,a,_⟩,_⟩
    exact ((classified C H r).mp a).1

/-- Each scalar and each response in the common class give identical readings. -/
theorem every {H : ℝ} {r : Response} (a : agrees C H r) {D : Cov} (d : scalar C D) :
    vacuum r = measured H D :=
  ((classified C H r).mp a).2.trans (measured_eq C d H).symm

/-- The data on which every agreeing response vanishes are exactly those
    occurring in the scalar family. Both sides include existence. -/
theorem forced (H : ℝ) (d : Uniform.Datum 3) :
    (∃ D, scalar C D ∧ occurs (measured H D) d) ↔
    (∃ r, agrees C H r) ∧ ∀ r, agrees C H r → vanishes r d := by
  constructor
  · rintro ⟨D,h,u⟩
    have m := (resolved C D).mp h
    refine ⟨⟨_,(classified C H _).mpr ⟨m.1,realize _⟩⟩,?_⟩
    intro r a
    obtain ⟨v,hv,x,hx,e,rfl⟩ := u
    exact (congrFun (every C a h) v).mpr hv x hx e
  · rintro ⟨⟨r,a⟩,h⟩
    have m := ((classified C H r).mp a).1
    obtain ⟨D,hD⟩ := available C m
    refine ⟨D,hD,?_⟩
    rw [measured_eq C hD]
    exact (local_iff _ _).mp (h _ ((classified C H _).mpr ⟨m,realize _⟩))

def region (r : Response) : Set Patch :=
  {v | ∃ w : Field, Uniform.patchEquiv w.val = v ∧ vacuum r w}

/-- Every agreement gives the same nonempty region. -/
theorem region_iff {H : ℝ} {r : Response} (a : agrees C H r) (v : Patch) :
    v ∈ region r ↔ v ∈ PlaneDuality.patches (-(H^2)) := by
  have u := ((classified C H r).mp a).2
  constructor
  · rintro ⟨w,rfl,h⟩
    exact (congrFun u w).mp h
  · intro h
    let w : Field := ⟨Uniform.patchEquiv.symm v,h.1⟩
    exact ⟨w,rfl,(congrFun u w).mpr h⟩

open PlaneWeights OwnPlanes Equilibrium.Heat Dynamics.SolutionLaw
open FieldTheory.Vacuum.ModeReadings FieldTheory.Cartan
open Foundation.Root
universe u v

/-- The dimension comparison stays fixed. Read the coefficient at one event
    of the common region. Recover the operators by descent on traces. -/
def atParameter (H : ℝ) (d : ℕ) (z : Equilibrium.Law × Profile) :=
  let L := z.1
  let r := L.report
  L.labels = d+3 ∧
    CurvatureLaw.contrast H (d+1) ∧
    (∀ D, D ∈ L.scalars ↔ scalar C D) ∧
    CurvatureLaw.thermal z.2 L.pair ∧
    (∃ D ∈ L.scalars, readPlanes L.pair D L.planes) ∧
    (∃ s, agrees C H s ∧ L.patches = region s) ∧
    (∃ v ∈ L.patches, ∃ x ∈ v.U, -(scalarCurvature v x / 12) = L.coefficient) ∧
    r.1 = PlaneRead.read L.planes ∧ Extends r.1 r.2.1 z.2 ∧
    ∀ u, r.2.2 u = r.2.1 (FieldTheory.Vacuum.ModeReadings.field u *
      star (FieldTheory.Vacuum.ModeReadings.field u))

/-- The two systems of equations agree on every proposal at every scale. -/
theorem substitute (H : ℝ) (d : ℕ) (z : Equilibrium.Law × Profile) :
    atParameter C H d z ↔ CurvatureLaw.atParameter C H d z := by
  unfold atParameter
  simp only [scalar_iff]
  constructor
  · rintro ⟨n,q,u,t,⟨D,hD,p⟩,⟨r,a,e⟩,⟨v,hv,x,hx,f⟩,rest⟩
    have g : z.1.patches = PlaneDuality.patches (-(H^2)) :=
      e.trans (Set.ext (region_iff C a))
    have m : z.1.coefficient = -(H^2) := f.symm.trans (((g ▸ hv).2.2 x hx).2)
    have op := ((CurvatureLaw.scalar_iff C D).mp ((u D).mp hD)).2
    exact ⟨n,q,u,t,⟨D,hD,(Physics.bracket_iff H D op _).mpr m,p⟩,by rw [m]; exact g,rest⟩
  · intro h
    obtain ⟨v,hv⟩ := (CurvatureLaw.every C h).2.1
    obtain ⟨n,q,u,t,⟨D,hD,b,p⟩,g,rest⟩ := h
    obtain ⟨live,op⟩ := (CurvatureLaw.scalar_iff C D).mp ((u D).mp hD)
    have m := (Physics.bracket_iff H D op _).mp b
    obtain ⟨_,⟨s,a,_⟩,_⟩ := (unique_vacuum C H).mp live
    have hv' : v ∈ PlaneDuality.patches z.1.coefficient := g ▸ hv
    obtain ⟨x,hx⟩ := hv'.1.2.1
    refine ⟨n,q,u,t,⟨D,hD,p⟩,⟨s,a,?_⟩,⟨v,hv,x,hx,(hv'.2.2 x hx).2⟩,rest⟩
    rw [g,m]
    exact (Set.ext (region_iff C a)).symm

def fitsLaw (z : AllScales) := ∀ H, ∃ d, atParameter C H d (z.1 H,z.2 H)

theorem same_models : fitsLaw C = CurvatureLaw.fitsLaw C := by
  funext z
  apply propext
  unfold fitsLaw CurvatureLaw.fitsLaw
  simp_rw [substitute]

theorem together :
    ∃! p : AllScales × Intrinsic.Decoder,
      (∀ (L : Type u) (G : Type v) (S : Consequence L G) (z : AllScales),
        fitsLaw S.CI z ↔ S.MU ∧ z = p.1) ∧ Intrinsic.decodes p.1 p.2 := by
  simp_rw [same_models]
  exact CurvatureLaw.together

end
end Physics.CommonSignal
