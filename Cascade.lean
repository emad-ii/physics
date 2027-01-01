module

public import Bridge.Laws
public import Derivations.Universality
public import Derivations.Dirac
public import Derivations.Gravity
public import Derivations.ResolvedTransport
public import Derivations.SlotOrbit
public import Derivations.Waves
public import Derivations.YangMills

@[expose] public section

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

end
end Physics.Cascade

namespace Physics
noncomputable section
open Foundation.Root Single Equilibrium.Heat
open FieldTheory.Vacuum FieldTheory.Vacuum.ConcreteWeyl
open EightMaxwell
universe u v

structure Derived (z : AllScales) : Prop where
  base : Consequences z
  thermalGauge : ∀ h b, ThermalGauge.Recovery (z.2 h) b
  chargeLattice : ∀ h b M, let C := ThermalGauge.correlation (z.2 h) b
    ThermalGauge.TracelessInvariant C M ∧ ThermalGauge.IntegralSpectrum M ↔
      ∃! k : ℤ, M = (k : ℂ) • ThermalGauge.chargeMatrix C
  kernelCenter : ∀ h b X, ThermalGauge.PreservesKernel X ↔
    ∃! M, ThermalGauge.Central (ThermalGauge.correlation (z.2 h) b) M ∧ X = ThermalGauge.extend M
  flrw : ∀ {H : ℝ} {p : Patch}, p ∈ (z.1 H).patches →
    ∀ {x}, x ∈ p.U → ∀ {a u w k : ℝ}, 0 < a →
      FieldTheory.Cartan.FieldVacuum.curvature p.E p.Γ x = Gravity.flrw a u w k →
      w = H^2*a ∧ u^2+k = H^2*a^2
  radiation : ∀ M : EightCurrent.Eight, M.trace = 0 →
    ∃! y : EightMaxwell.Source × EightMaxwell.Vector × EightMaxwell.Vector,
      records M y.1 ∧ maxwell y.1 y.2 ∧
      waveOp y.2.1 = -dot y.1.2 ∧ waveOp y.2.2 = curl y.1.2
  dirac : ∀ (h : ℝ) (C : Cov), C ∈ (z.1 h).scalars →
    ∃! p : Cal × Cal, Equilibrium.Round.readsPair C p ∧ Pairing.Statement p.2.val ∧
      Dirac.Dynamics (Real.sqrt p.2.val) ∧
      ∀ x : Spinor × Spinor, ∃! u, u 0 = x ∧ Dirac.Solves (Real.sqrt p.2.val) u
  balance : ∀ h b i j k l,
    ResolvedTransport.pauli (ResolvedTransport.occupation z h b) i j k l = 0 ↔
      ResolvedTransport.defect i j k l = 0
  spin : RoundGauge.vacuum RoundGauge.spin 0 0 ∧ RoundGauge.magnetic RoundGauge.spin ≠ 0
  orders : ∀ X, SlotOrbit.KeepsLines X ∧ SlotOrbit.KeepsOrders X ↔
    ∃! c : ℂ, X = c • (1:EightCurrent.Three)

theorem derivedFromRun {L : Type u} {G : Type v} {S : Consequence L G}
    {y : (ℝ → Trial) × AllScales} (r : Entailment.run S y) : Derived y.2 := by
  have c : Consequences y.2 := by
    rw [((determination.entailment S).complete y |>.mp r).2]
    exact determination.{0,0}.direct.physics _ ((determination.{0,0}.direct.answer _).mpr rfl)
  let d := determination.{u,v}
  have run := (Comparison.run_iff S y).mpr r
  exact {
    base := c
    thermalGauge := ThermalGauge.fromSolution run
    chargeLattice := ThermalGauge.latticeFromSolution run
    kernelCenter := ThermalGauge.centerFromSolution run
    flrw := Gravity.friedmann c.geometry
    radiation := radiation d.transport d.eightMaxwell
    dirac := Dirac.fromRun r
    balance := fun h b i j k l => (ResolvedTransport.binary r h b i j k l).2
    spin := by
      have h := (RoundGauge.distinguished (1/2)).mpr RoundGauge.actual.symm
      rwa [← RoundGauge.actual] at h
    orders := SlotOrbit.scalar d.mixed
  }

theorem equationsFromModel :
    ∃ e : Equilibrium.Heat.Candidate ↪ Palomar.Candidate,
      ∀ (L : Type u) (G : Type v) (S : Palomar.Consequence L G) (z : Palomar.Candidate),
        z ∈ Palomar.physicalModels S ↔ ∃! y, Comparison.run S.stock y ∧
          z = e (Comparison.positive y.2) ∧ Derived y.2 := by
  obtain ⟨e,h⟩ := Cascade.models_iff.{u,v}
  refine ⟨e,fun L G S z => ?_⟩
  rw [h L G S z]
  exact existsUnique_congr fun y => and_congr_right fun r =>
    (and_iff_left (derivedFromRun ((Comparison.run_iff S.stock y).mp r))).symm

theorem equationsFromInference {L : Type u} {G : Type v} (S : Consequence L G) :
    S.MU ↔ ∃! y, Entailment.run S y ∧ Derived y.2 := by
  constructor
  · intro m
    obtain ⟨y,r,one⟩ := (determination.entailment S).determined.mp m
    exact ⟨y, ⟨r,derivedFromRun r⟩, fun x hx => one x hx.1⟩
  · rintro ⟨y,⟨r,_⟩,_⟩
    exact (((determination.entailment S).complete y).mp r).1

theorem fromTrue : ∃! y, Entailment.run Corollaries.implication y ∧ Derived y.2 :=
  (equationsFromInference _).mp ⟨(True,True),fun k => k trivial,id⟩

end
end Physics

namespace Physics.Direct
open Single SoundDistinction PlaneWeights OwnPlanes
open FieldTheory.Cartan Equilibrium.Heat Dynamics.SolutionLaw
open FieldTheory.Vacuum.ModeReadings
noncomputable section
universe a u v
variable {W : Type a} (C : W → Prop)

def atParameter (H : ℝ) (d : ℕ) (z : Equilibrium.Law × Profile) :=
  let U := Physics.Uniform.uniform (d+1) H
  let L := z.1
  let r := L.report
  L.labels = d+3 ∧
    signal C U.admissible U.vacuum ∧
    (∀ v, v ∈ L.patches ↔ SoundDistinction.patch H d v) ∧
    (∀ D, D ∈ L.scalars ↔ operator C D) ∧
    responds C z.2 L.pair ∧
    meet L.pair L.patches L.scalars (L.coefficient,L.planes) ∧
    r.1 = PlaneRead.read L.planes ∧ Extends r.1 r.2.1 z.2 ∧
    ∀ u, r.2.2 u = r.2.1 (field u * star (field u))

def fitsLaw (z : AllScales) := ∀ H, ∃ d, atParameter C H d (z.1 H,z.2 H)

theorem ricci {H : ℝ} {v : Patch} (h : einstein ground (-(H^2)) v)
    {x : FieldVacuum.Point} (hx : x ∈ v.U) :
    curvatureRicci (FieldVacuum.curvature v.E v.Γ x) 0 0 = -3*H^2 := by
  rw [FieldVacuum.curvature_congr v.E h.1.1 h.2.1 hx, h.2.2 x hx, tangent_metric,
    show lorentzMetric 0 0 = -1 from rfl]
  ring

theorem exists_meeting (H : ℝ) :
    meet ground {v | einstein ground (-(H^2)) v} (Observables.massiveCovariances 5)
      (-(H^2),standard) := by
  obtain ⟨r,hr,yes,_⟩ := linear_signal H 3 (by decide)
  have hv := (Physics.Uniform.universalGravity H r hr _).mp yes
  obtain ⟨x,hx⟩ := hv.1.2.1
  let D : Cov := FieldTheory.Scalar.RoundClosed.massiveResolvent 1 one_pos
  have hc : D ∈ Observables.massiveCovariances 5 := ⟨1,1,one_pos,one_pos,fun _ => by simp [D]⟩
  exact ⟨_,hv,x,hx,D,hc,H,ricci hv hx,(Physics.bracket_iff H D hc _).mpr rfl,
    (readPlanes_iff D hc _).mpr rfl⟩

theorem atParameter_iff (H : ℝ) (d : ℕ) (z : Equilibrium.Law × Profile) :
    atParameter C H d z ↔ Distinction C ∧ d = 2 ∧ z = (atScale H,resolved) := by
  constructor
  · rintro ⟨n,b,v,u,r,⟨p,hp,x,hx,D,hD,k,scale,br,pl⟩,vel,ext,obs⟩
    obtain ⟨m,dim⟩ := (four C H _).mp b
    obtain rfl : d = 2 := by omega
    have fields : z.1.patches = {v | einstein ground (-(H^2)) v} :=
      Set.ext fun t => (v t).trans (patch_iff H t)
    have ops : z.1.scalars = Observables.massiveCovariances 5 :=
      Set.ext fun t => (u t).trans (operator_iff C m t)
    have law := (patch_iff H p).mp ((v p).mp hp)
    have eq : k^2 = H^2 := by linarith [ricci law hx]
    have co : z.1.coefficient = -(H^2) :=
      ((Physics.bracket_iff k D (ops ▸ hD) _).mp br).trans (congrArg Neg.neg eq)
    obtain ⟨g,s⟩ := lock C m r (fun i => (ext.2.1 i).1) pl
    have fit := (Dynamics.SolutionLaw.determined ⟨1,one_pos⟩ _).mpr
      (vel.trans ((congrArg PlaneRead.read s).trans PlaneRead.read_standard))
    obtain ⟨vac,profile⟩ := (extends_iff fit _ _).mp ext
    have report := (Equilibrium.complete ⟨1,one_pos⟩ _).mp ⟨fit,vac,obs⟩
    exact ⟨m,rfl,Prod.ext (Equilibrium.Law.ext n g ops co s fields report) profile⟩
  · rintro ⟨m,rfl,rfl⟩
    obtain ⟨fit,vac,obs⟩ := (Equilibrium.complete ⟨1,one_pos⟩ Equilibrium.answer).mpr rfl
    exact ⟨rfl,(four C H 3).mpr ⟨m,rfl⟩,fun v => (patch_iff H v).symm,
      fun D => (operator_iff C m D).symm,
      standard_response C,exists_meeting H,
      ((Dynamics.SolutionLaw.determined ⟨1,one_pos⟩ _).mp fit).trans PlaneRead.read_standard.symm,
      (extends_iff fit _ _).mpr ⟨vac,rfl⟩,obs⟩

open Filter in
theorem temperature {H d z} (a : atParameter C H d z) {F : Filter Temp} [F.NeBot] :
    observes C z.2 z.1.pair F ↔ F ≤ atBot := by
  obtain ⟨_,_,rfl⟩ := (atParameter_iff C H d z).mp a
  exact direction C

open Filter in
theorem no_finite {H d z} (a : atParameter C H d z) (b : Temp) :
    ¬observes C z.2 z.1.pair (pure b) := by
  intro t
  have hb : 0 < b.val := b.property
  let c : Temp := ⟨b.val / 2, half_pos hb⟩
  have le : b ≤ c := eventually_pure.mp (tendsto_atBot.mp
    (tendsto_id'.mpr ((temperature C a).mp t)) c)
  exact (half_lt_self hb).not_ge le

theorem complete (z : AllScales) : fitsLaw C z ↔ Distinction C ∧ z = determinedLaw := by
  constructor
  · intro h
    have e (H : ℝ) : Distinction C ∧ (z.1 H,z.2 H) = (atScale H,resolved) := by
      obtain ⟨d,t⟩ := h H
      obtain ⟨m,_,v⟩ := (atParameter_iff C H d _).mp t
      exact ⟨m,v⟩
    exact ⟨(e 0).1,Prod.ext (funext fun H => congrArg Prod.fst (e H).2)
      (funext fun H => congrArg Prod.snd (e H).2)⟩
  · rintro ⟨m,rfl⟩ H
    exact ⟨2,(atParameter_iff C H 2 _).mpr ⟨m,rfl,rfl⟩⟩

theorem unique : (∃! z, fitsLaw C z) ↔ Distinction C :=
  ⟨fun ⟨z,h,_⟩ => ((complete C z).mp h).1,
    fun m => ⟨_,(complete C _).mpr ⟨m,rfl⟩,fun z h => ((complete C z).mp h).2⟩⟩

variable {L : Type u} {G : Type v} (S : Foundation.Root.Consequence L G)

theorem inference : (∃! z, fitsLaw S.CI z) ↔ S.MU := by
  rw [unique,distinction_iff]
  rfl

open Dynamics.OneStructure

def atPositive (z : AllScales) : Candidate := (fun H => z.1 H.val,fun H => z.2 H.val)

theorem row_iff (H : Single.Cal) (n p D g r a) :
    geometric S H.val n p D g r a ↔
      Distinction S.CI ∧ (atScale H.val).covers n p D g r ∧ a = resolved := by
  have start (v : Patch) :
      starts (Equilibrium.Context.patterns S) H.val n p v ↔
        Distinction S.CI ∧ n = 5 ∧ p = ground ∧ einstein ground (-(H.val^2)) v := by
    rw [distinction_iff]
    constructor
    · rintro ⟨d,hn,hv,q,hq,hp⟩
      obtain rfl : d = 2 := (RealContinuation.uniqueVacuum H.val d).mp hv.choose
      obtain ⟨m,e⟩ := (Equilibrium.Context.scored S 2 q).mp hq
      exact ⟨m,hn,(eq_of_heq hp).symm.trans e,(accepted_iff H.val v).mp hv⟩
    · rintro ⟨m,rfl,rfl,hv⟩
      exact ⟨2,rfl,(accepted_iff H.val v).mpr hv,ground,
        (Equilibrium.Context.scored S 2 _).mpr ⟨m,rfl⟩,HEq.rfl⟩
  have mass := (Single.scalar_iff H D).trans (Single.family_iff H D)
  rw [geometric,start,SignedSpin.normal_iff H.property.ne' H]
  constructor
  · rintro ⟨⟨⟨m,hn,rfl,hv⟩,hc,bc,pl⟩,fit,ext,obs⟩
    have cm := mass.mp hc
    obtain ⟨vac,prof⟩ := (extends_iff fit _ _).mp ext
    exact ⟨m,⟨hn,rfl,cm,(Physics.bracket_iff H.val D cm _).mp bc,(readPlanes_iff D cm _).mp pl,
      hv,(Equilibrium.complete H r).mp ⟨fit,vac,obs⟩⟩,prof⟩
  · rintro ⟨m,⟨hn,hp,hc,bc,pl,hv,hr⟩,rfl⟩
    change p = ground at hp
    subst p
    have t := (Equilibrium.complete H r).mpr hr
    exact ⟨⟨⟨m,hn,rfl,hv⟩,mass.mpr hc,(Physics.bracket_iff H.val D hc _).mpr bc,
      (readPlanes_iff D hc _).mpr pl⟩,t.1,(extends_iff t.1 _ _).mpr ⟨t.2.1,rfl⟩,t.2.2⟩

theorem row_report {y : AllScales} (r : fitsLaw S.CI y) (H : Single.Cal) (n p D g b a) :
    geometric S H.val n p D g b a ↔ (y.1 H.val).covers n p D g b ∧ a = y.2 H.val := by
  obtain ⟨m,rfl⟩ := (complete S.CI y).mp r
  exact (row_iff S H n p D g b a).trans (and_iff_right m)

theorem internal (z : Candidate) :
    z ∈ physicalModels S ↔ ∃! y, fitsLaw S.CI y ∧ z = atPositive y := by
  constructor
  · rintro ⟨live,agree⟩
    let h : Single.Cal := ⟨1,one_pos⟩
    obtain ⟨_,_,_,_,_,_,t⟩ := live h
    have r := (complete S.CI _).mpr ⟨((row_iff S h ..).mp t).1,rfl⟩
    have same (H : Single.Cal) :
        (z.1 H,z.2 H) = (determinedLaw.1 H.val,determinedLaw.2 H.val) :=
      eq_of_coverage (geometric S) H.val _ _ (live H) (agree H) (row_report S r H)
    exact ⟨_,⟨r,Prod.ext (funext fun H => congrArg Prod.fst (same H))
      (funext fun H => congrArg Prod.snd (same H))⟩,
      fun y h => ((complete S.CI y).mp h.1).2⟩
  · rintro ⟨y,⟨r,rfl⟩,_⟩
    refine ⟨fun H => ?_,row_report S r⟩
    obtain ⟨_,_,_,_,_,_,⟨v,hv,_,_,D,hD,_⟩,_⟩ := r H.val
    let L := y.1 H.val
    exact ⟨L.labels,L.pair,D,⟨L.coefficient,L.planes,v⟩,L.report,y.2 H.val,
      (row_report S r H ..).mpr ⟨⟨rfl,rfl,hD,rfl,rfl,hv,rfl⟩,rfl⟩⟩

def realizes (d : Σ A : Palomar.Algebra, Palomar.FullSpinor → ↥A) :=
  ∃ e : Candidate ↪ Palomar.CandidateFor d.1,
    ∀ (L : Type u) (G : Type v) (T : Palomar.Consequence L G) (z : Palomar.CandidateFor d.1),
      z ∈ Palomar.physicalModelsFor d.1 d.2 T ↔
        ∃! y, fitsLaw T.CI y ∧ z = e (atPositive y)

theorem models :
    ∃ e : Candidate ↪ Palomar.Candidate,
      ∀ (L : Type u) (G : Type v) (T : Palomar.Consequence L G) (z : Palomar.Candidate),
        z ∈ Palomar.physicalModels T ↔
          ∃! y, fitsLaw T.CI y ∧ z = e (atPositive y) := by
  change realizes.{u,v} ⟨Palomar.fieldAlgebra,Palomar.field⟩
  rw [Palomar.field_pair_eq]
  refine ⟨⟨Palomar.lift,Palomar.lift_injective⟩,fun _ _ T z => (Palomar.models_iff T z).trans ?_⟩
  constructor
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨y,⟨r,e⟩,one⟩ := (internal T.stock w).mp hw
    exact ⟨y,⟨r,congrArg Palomar.lift e⟩,fun t h => one t ⟨h.1,Palomar.lift_injective h.2⟩⟩
  · rintro ⟨y,⟨r,rfl⟩,one⟩
    exact ⟨_,(internal T.stock _).mpr
      ⟨y,⟨r,rfl⟩,fun t h => one t ⟨h.1,congrArg Palomar.lift h.2⟩⟩,rfl⟩

theorem oneLaw : ∃! z : Palomar.Candidate,
    ∀ (L : Type u) (G : Type v) (T : Palomar.Consequence L G) (x : Palomar.Candidate),
      x ∈ Palomar.physicalModels T ↔ Distinction T.CI ∧ x = z := by
  obtain ⟨e,k⟩ := models.{u,v}
  have iff (L : Type u) (G : Type v) (T : Palomar.Consequence L G) (x : Palomar.Candidate) :
      x ∈ Palomar.physicalModels T ↔
        Distinction T.CI ∧ x = e (atPositive determinedLaw) := by
    rw [k L G T x]
    constructor
    · rintro ⟨y,⟨a,h⟩,_⟩
      obtain ⟨m,rfl⟩ := (complete T.CI y).mp a
      exact ⟨m,h⟩
    · rintro ⟨m,h⟩
      exact ⟨_,⟨(complete T.CI _).mpr ⟨m,rfl⟩,h⟩,
        fun y a => ((complete T.CI y).mp a.1).2⟩
  refine ⟨_,iff,?_⟩
  intro z a
  let T : Palomar.Consequence (PUnit.{u+1}) (PUnit.{v+1}) := ⟨fun _ => True,fun _ _ => True⟩
  have d : Distinction T.CI := (distinction_iff _).mpr ⟨(PUnit.unit,PUnit.unit),trivial,trivial⟩
  exact ((iff _ _ T z).mp ((a _ _ T z).mpr ⟨d,rfl⟩)).2

theorem challenge : ∃! law : Palomar.Candidate, ∀ (L : Type u) (G : Type v)
    (S : Palomar.Consequence L G) (z : Palomar.Candidate),
    z ∈ Palomar.physicalModels S ↔
      (∃ context sentence, S.consistent context ∧ S.valid context sentence) ∧ z = law := by
  have h (L : Type u) (G : Type v) (S : Palomar.Consequence L G) :
      Distinction S.CI ↔ ∃ context sentence, S.consistent context ∧ S.valid context sentence :=
    (distinction_iff S.CI).trans ⟨fun ⟨⟨c,s⟩,w⟩ => ⟨c,s,w⟩,fun ⟨c,s,w⟩ => ⟨(c,s),w⟩⟩
  simpa only [h] using oneLaw.{u,v}
end
end Physics.Direct

namespace Physics.ThermalClosure
open Single SoundDistinction PlaneWeights Equilibrium.Heat FieldTheory.Vacuum.WeylBasis
open Filter
open scoped Topology Matrix
noncomputable section
universe a u v

def occurs (z : Profile) {n : ℕ} (f : Fin n → Bool) :=
  ∃ (e : Fin n ↪ Mode) (b : Temp), 0 < table (z.family b) e f

def wordsFrom (z : Profile) (A : Words) :=
  ∀ n f, f ∈ A n ↔ occurs z f

theorem everyReading {n : ℕ} (e : Fin n ↪ Mode) (b : Temp) (f : Fin n → Bool) :
    0 < table (resolved.family b) e f := by
  change 0 < table (state b.val) e f
  rw [table_eq]
  exact (Equilibrium.ThermalTable.gibbs_full _ _).1 f

theorem everyWord {n : ℕ} (f : Fin n → Bool) : occurs resolved f := by
  obtain ⟨e⟩ := modes n
  exact ⟨e,⟨1,show (0:ℝ) < 1 from one_pos⟩,everyReading _ _ _⟩

theorem words_iff (A : Words) : wordsFrom resolved A ↔ A = cube := by
  constructor
  · exact fun a => funext fun n => Finset.eq_univ_of_forall fun f => (a n f).mpr (everyWord f)
  · rintro rfl n f
    exact ⟨fun _ => everyWord f,fun _ => Finset.mem_univ _⟩

section Readout
variable {W : Type a} (C : W → Prop) {d : ℕ}
local notation "I" => Fin (d+3)
local notation "V" => (I → ℝ)
local notation "M" => Matrix I I ℝ

open FieldTheory.Foundation BinaryComparison
local notation "B" => (I → Bool)

variable {e : Fin (d+3) ↪ Mode} {w : (Fin (d+3) → Bool) → ℝ}

theorem power_eq (u : hotTable resolved e w) (x : V) (i j : I) :
    probePower w x i j = Compatibility.power x + 2 * Compatibility.contrast x i j +
      euclidean (label i - label j) (label i - label j) := by
  have spread (z : V) : euclidean (x + z) (x + z) =
      euclidean x x + 2 * (∑ k, x k * z k) + euclidean z z := by
    simp only [euclidean, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have integral (z : V) : (∑ f, w f * (signed f z)^2) = euclidean z z := by
    rw [← PlaneWeights.power]
    rw [covariance u]
    rfl
  rw [probePower,integral,Compatibility.power_eq,spread]
  simp [label,Compatibility.contrast,mul_sub,Finset.sum_sub_distrib]

theorem readings_iff (u : hotTable resolved e w) (x y : V) :
    probePower w x = probePower w y ↔ Compatibility.observe x = Compatibility.observe y := by
  constructor
  · intro a
    have p := congrFun (congrFun a 0) 0
    rw [power_eq u,power_eq u] at p
    simp only [Compatibility.contrast,sub_self,mul_zero,add_zero,add_left_inj] at p
    refine Prod.ext ?_ p
    funext i j
    have t := congrFun (congrFun a i) j
    rw [power_eq u,power_eq u,p] at t
    change Compatibility.contrast x i j = Compatibility.contrast y i j
    linarith
  · intro a
    obtain ⟨b,c⟩ := Prod.mk.inj a
    funext i j
    rw [power_eq u,power_eq u,b,c]

theorem alternatives (A K D : M) (h : ∀ x, A *ᵥ x = K *ᵥ x ∨ A *ᵥ x = D *ᵥ x) :
    A = K ∨ A = D := by
  by_cases b : ∀ x, A *ᵥ x = K *ᵥ x
  · exact .inl (Matrix.mulVec_injective (funext b))
  push Not at b
  obtain ⟨x,hx⟩ := b
  have bx := (h x).resolve_left hx
  refine .inr (Matrix.mulVec_injective (funext fun y => ?_))
  rcases h y with hy | hy
  · have t := h (x+y)
    simp only [Matrix.mulVec_add] at t
    rcases t with p | p
    · rw [hy] at p
      exact (hx (add_right_cancel p)).elim
    · rw [bx] at p
      exact add_left_cancel p
  · exact hy

theorem classification (m : Distinction C) (u : hotTable resolved e w) (T : M) :
    invisible C w T ↔ T = 1 ∨ T = thetaMatrix := by
  have k (x : V) : tied C (fun _ : Unit => True) (fun _ => probePower w) (T *ᵥ x) x ↔
      T *ᵥ x = (1 : M) *ᵥ x ∨ T *ᵥ x = thetaMatrix *ᵥ x := by
    rw [recover _ _ _ m,Matrix.one_mulVec,thetaMatrix_action,← Compatibility.record_iff,
      ← readings_iff u]
    exact ⟨fun h => single h,fun a => .step (r:=()) trivial a⟩
  exact ⟨fun h => alternatives _ _ _ fun x => (k x).mp (h x),
    fun h x => (k x).mpr (h.imp (fun a => by rw [a]) (fun a => by rw [a]))⟩

end Readout
end
end Physics.ThermalClosure

namespace Physics.OwnPlanes
open SoundDistinction PlaneWeights ThermalClosure Mutual Single
open FieldTheory.Foundation FieldTheory.Vacuum.WeylBasis Equilibrium.ThermalTable
open Equilibrium.Heat hiding response
open Filter
open scoped Topology Matrix
noncomputable section
universe a u v
variable {W : Type a} (C : W → Prop)

section Readings
variable {n : ℕ}
local notation "I" => Fin (n+3)
local notation "B" => (I → Bool)
local notation "M" => Matrix I I ℝ

theorem alternatives (m : Distinction C) (p : M × M) {F : Filter Temp} [F.NeBot]
    (h : F ≤ atBot) :
    along C resolved p F ↔ p.1 = 1 ∧ (p.2 = 1 ∨ p.2 = thetaMatrix) := by
  constructor
  · rintro ⟨e,w,u,a,b⟩
    have t := (Temperature.reading_iff h).mp u
    exact ⟨Matrix.mulVec_injective (funext fun v =>
      (a v).trans ((covariance t v).trans (Matrix.one_mulVec v).symm)),
      (classification C m t _).mp b⟩
  · rintro ⟨a,b⟩
    obtain ⟨e⟩ := modes (n+3)
    let U : B → ℝ := fun _ => 1 / (Fintype.card B : ℝ)
    have t : hotTable resolved e U := (endpoint e U).mpr fun _ => rfl
    refine ⟨e,U,(Temperature.reading_iff h).mpr t,?_,(classification C m t _).mpr b⟩
    intro x
    rw [a,Matrix.one_mulVec,covariance t]

def visible (T : M) :=
  ∃ x, separatesAt C (fun _ : Unit => True) (fun _ => id) (T *ᵥ x) x

theorem visible_iff (m : Distinction C) (T : M) : visible C T ↔ T ≠ 1 := by
  constructor
  · rintro ⟨x,t⟩ rfl
    rw [Matrix.one_mulVec] at t
    exact (accessible _ _ _ m _ _).mp t (.refl _)
  · intro ne
    by_contra none
    apply ne
    apply Matrix.mulVec_injective
    funext x
    rw [Matrix.one_mulVec]
    by_contra h
    exact none ⟨x,(accessible _ _ _ m _ _).mpr fun l => h (single (g:=id) l)⟩

theorem change_iff (m : Distinction C) {e : I ↪ Mode} {w : B → ℝ}
    (l : hotTable resolved e w) (T : M) :
    visible C T ∧ invisible C w T ↔ T = thetaMatrix := by
  rw [visible_iff C m,classification C m l]
  exact ⟨fun a => a.2.resolve_left a.1,by rintro rfl; exact ⟨(twice n).2,.inr rfl⟩⟩

end Readings

def changes (P : Pairs) := ∀ d, visible C (P d).2

theorem repeated (m : Distinction C) (P : Pairs)
    (a : ∀ d, (P d).1 = 1 ∧ ((P d).2 = 1 ∨ (P d).2 = thetaMatrix)) :
    changes C P ↔ P = pair := by
  constructor
  · intro h
    funext d
    exact Prod.ext (a d).1 ((a d).2.resolve_left ((visible_iff C m _).mp (h d)))
  · rintro rfl d
    exact (visible_iff C m _).mpr (twice d).2
end
end Physics.OwnPlanes

namespace Physics.Recovery
open SoundDistinction ThermalClosure OwnPlanes Single Equilibrium.Heat
open FieldTheory.Foundation
noncomputable section
universe a u v
variable {W : Type a} (C : W → Prop)

def compatible (z : Equilibrium.Law × Profile) (P : Pairs) :=
  (∃ F : Filter Temp, F.NeBot ∧ ∀ d, along C z.2 (P d) F) ∧ HEq z.1.pair (P (z.1.labels-3))

theorem choices (m : Distinction C) (H : ℝ) (P : Pairs) :
    compatible C (atScale H,resolved) P ↔ P 2 = ground ∧
      ∀ d, (P d).1 = 1 ∧ ((P d).2 = 1 ∨ (P d).2 = thetaMatrix) := by
  change ((∃ F : Filter Temp, F.NeBot ∧ ∀ d, along C resolved (P d) F) ∧ HEq ground (P 2)) ↔ _
  constructor
  · rintro ⟨⟨F,nf,a⟩,b⟩
    have g : P 2 = ground := (eq_of_heq b).symm
    have f : F ≤ Filter.atBot := (direction C).mp (extract C (g ▸ a 2))
    exact ⟨g,fun d => (OwnPlanes.alternatives C m _ f).mp (a d)⟩
  · rintro ⟨a,b⟩
    exact ⟨⟨Filter.atBot,inferInstance,fun d =>
      (OwnPlanes.alternatives C m _ (F:=Filter.atBot) le_rfl).mpr (b d)⟩,heq_of_eq a.symm⟩

theorem coordinated (m : Distinction C) (H : ℝ) (P : Pairs) :
    compatible C (atScale H,resolved) P ∧ OwnPlanes.changes C P ↔ P = pair := by
  rw [choices C m]
  constructor
  · rintro ⟨⟨_,a⟩,b⟩
    exact (repeated C m P a).mp b
  · rintro rfl
    have h : ∀ d, (pair d).1 = 1 ∧ ((pair d).2 = 1 ∨ (pair d).2 = thetaMatrix) :=
      fun _ => ⟨rfl,.inr rfl⟩
    exact ⟨⟨rfl,h⟩,(repeated C m _ h).mpr rfl⟩

def report (z : Equilibrium.Law × Profile) (x : Trial) :=
  wordsFrom z.2 (x .words) ∧ compatible C z (x .scores) ∧
    x .index = (z.1.labels-3,z.1.pair) ∧ x .fields = z.1.patches ∧
    x .operators = z.1.scalars ∧ x .planes = (z.1.coefficient,z.1.planes)

def replacePairs (H : ℝ) (P : Pairs) : Trial
  | .scores => P
  | i => values H i

theorem report_iff (H : ℝ) (x : Trial) :
    report C (atScale H,resolved) x ↔
      compatible C (atScale H,resolved) (x .scores) ∧ x = replacePairs H (x .scores) := by
  constructor
  · rintro ⟨w,p,i,f,a,r⟩
    refine ⟨p,?_⟩
    funext j
    cases j
    · exact (words_iff _).mp w
    · rfl
    · exact i
    · exact f
    · exact a
    · exact r
  · rintro ⟨p,e⟩
    rw [e]
    exact ⟨(words_iff _).mpr rfl,p,rfl,rfl,rfl,rfl⟩

theorem faithful (m : Distinction C) (H : ℝ) (x : Trial) :
    report C (atScale H,resolved) x ∧ OwnPlanes.changes C (x .scores) ↔ x = values H := by
  constructor
  · rintro ⟨a,b⟩
    obtain ⟨p,k⟩ := (report_iff C H x).mp a
    have h := (coordinated C m H _).mp ⟨p,b⟩
    rw [h] at k
    exact k.trans (by funext i;cases i <;> rfl)
  · rintro rfl
    have h := (coordinated C m H pair).mpr rfl
    exact ⟨⟨(words_iff _).mpr rfl,h.1,rfl,rfl,rfl,rfl⟩,h.2⟩

variable {L : Type u} {G : Type v} (S : Foundation.Root.Consequence L G)

def run (y : Entries.Pair) :=
  Direct.fitsLaw S.CI y.2 ∧
  ∀ H, report S.CI (y.2.1 H,y.2.2 H) (y.1 H) ∧ OwnPlanes.changes S.CI (y.1 H .scores)

theorem complete (y : Entries.Pair) :
    run S y ↔ Distinction S.CI ∧ y = (values,determinedLaw) := by
  rcases y with ⟨x,z⟩
  constructor
  · rintro ⟨h,k⟩
    obtain ⟨m,rfl⟩ := (Direct.complete S.CI z).mp h
    exact ⟨m,Prod.ext (funext fun H => (faithful _ m H _).mp (k H)) rfl⟩
  · rintro ⟨m,e⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact ⟨(Direct.complete _ _).mpr ⟨m,rfl⟩,fun H => (faithful _ m H _).mpr rfl⟩

theorem original (y : Entries.Pair) : run S y ↔ Comparison.run S y := by
  rw [complete,distinction_iff,Comparison.complete]
  rfl

theorem table (z : AllScales) :
    Direct.fitsLaw S.CI z ↔ ∃! x, run S (x,z) := by
  constructor
  · intro h
    obtain ⟨m,rfl⟩ := (Direct.complete _ _).mp h
    exact ⟨_,(complete S _).mpr ⟨m,rfl⟩,fun x a => congrArg Prod.fst ((complete S _).mp a).2⟩
  · exact fun ⟨_,t,_⟩ => t.1

theorem returned (z : AllScales) :
    Direct.fitsLaw S.CI z ↔ ∃! x, Comparison.run S (x,z) := by
  simp only [table S,original S]

theorem consequences (z : AllScales) (h : Direct.fitsLaw S.CI z) : Derived z := by
  obtain ⟨x,r,_⟩ := (returned S _).mp h
  exact derivedFromRun ((Comparison.run_iff S (x,z)).mp r)
end
end Physics.Recovery

namespace Physics.Scope
noncomputable section
open Foundation.Root
universe u v
variable {L : Type u} {G : Type v} (S : Consequence L G)

theorem fixedWidth_iff (S : Palomar.Consequence L G) (n : ℕ) :
    (∃ T : Fin n → G → L → Prop, (∀ i a b, T i a b → S.CI (a,b)) ∧
      ∀ f : Fin n → Bool, ∃ a b, ∀ i, f i = true ↔ T i a b) ↔
    ∃ e : (Fin n → Bool) ↪ G × L, ∀ f i, f i = true → S.CI (e f) := by
  constructor
  · rintro ⟨T,sound,all⟩
    choose a b h using all
    have inj : Function.Injective (fun f => (a f,b f)) := by
      intro f g eq
      obtain ⟨x,y⟩ := Prod.mk.inj eq
      funext i
      exact Bool.eq_iff_iff.mpr ((h f i).trans (by rw [x,y,h]))
    exact ⟨⟨_,inj⟩,fun f i p => sound i _ _ ((h f i).mp p)⟩
  · rintro ⟨e,h⟩
    refine ⟨fun i a b => ∃ f, e f = (a,b) ∧ f i = true,?_,fun f => ?_⟩
    · rintro i a b ⟨f,eq,p⟩
      exact eq ▸ h f i p
    · refine ⟨(e f).1,(e f).2,fun i => ⟨fun p => ⟨_,rfl,p⟩,?_⟩⟩
      rintro ⟨g,eq,p⟩
      exact (e.injective (show e g = e f from eq)) ▸ p

theorem fixedPredicates_iff (S : Palomar.Consequence L G) :
    (∃ T : ℕ → G → L → Prop, (∀ i a b, T i a b → S.CI (a,b)) ∧
      ∀ n (f : Fin n → Bool), ∃ a b, ∀ i : Fin n, f i = true ↔ T i.val a b) ↔
    Infinite {x // S.CI x} := by
  constructor
  · rintro ⟨T,sound,all⟩
    have single (n : ℕ) : ∃ x : {x // S.CI x}, ∀ i ≤ n, T i x.val.1 x.val.2 ↔ i = n := by
      obtain ⟨a,b,h⟩ := all (n+1) fun i => decide (i.val = n)
      have eq (i : ℕ) (hi : i ≤ n) : T i a b ↔ i = n := by
        simpa using (h ⟨i,Nat.lt_succ_of_le hi⟩).symm
      exact ⟨⟨(a,b),sound n a b ((eq n le_rfl).mpr rfl)⟩,eq⟩
    choose x hx using single
    apply Infinite.of_injective x
    have bound {i j : ℕ} (h : x i = x j) (le : i ≤ j) : i = j := by
      have p := (hx i i le_rfl).mpr rfl
      rw [h] at p
      exact (hx j i le).mp p
    exact fun i j h => (le_total i j).elim (bound h) (fun le => (bound h.symm le).symm)
  · intro h
    let Words := Σ n : ℕ, Fin n → Bool
    obtain ⟨f,hf⟩ := Countable.exists_injective_nat Words
    let e : Words ↪ {x // S.CI x} := (⟨f,hf⟩ : Words ↪ ℕ).trans (Infinite.natEmbedding _)
    let T (i : ℕ) (a : G) (b : L) :=
      ∃ w : Words, (e w).val = (a,b) ∧ ∃ j : Fin w.1, j.val = i ∧ w.2 j = true
    refine ⟨T,?_,fun n g => ?_⟩
    · rintro i a b ⟨w,eq,_⟩
      exact eq ▸ (e w).property
    · let w : Words := ⟨n,g⟩
      refine ⟨(e w).val.1,(e w).val.2,fun i => ⟨fun p => ⟨w,rfl,i,rfl,p⟩,?_⟩⟩
      rintro ⟨z,eq,j,r,p⟩
      obtain rfl : z = w := e.injective (Subtype.ext eq)
      exact (show j = i from Fin.ext r) ▸ p

def retained (J : Set Node) (y : Entries.Pair) : Prop :=
  (∀ h, ∀ i ∈ J, Comparison.step S h i (y.1 h)) ∧ Assembles y.1 y.2

theorem retained_iff (J : Set Node) (y : Entries.Pair) :
    retained S J y ↔ Entries.Holds S J y := by
  simp only [retained,Entries.Holds,Comparison.step_iff]

theorem twoOutputs {J : Set Node} {i : Node} (missing : i ∉ J) (later : i ≠ .words) (m : S.MU) :
    ∃ y z, retained S J y ∧ retained S J z ∧ ∀ h : ℝ, y.2.1 h ≠ z.2.1 h :=
  ⟨Entries.other S i 0,Entries.other S i 1,
    (retained_iff S _ _).mpr (Entries.free S missing (.inl m) 0),
    (retained_iff S _ _).mpr (Entries.free S missing (.inl m) 1),
    fun h e => later (Entries.distinguishAt S i h e)⟩

open Equilibrium.Heat

def outputs (J : Set Node) (z : Candidate) : Prop :=
  ∃ y, retained S J y ∧ z = Comparison.positive y.2

theorem outputs_full (z : Candidate) : outputs S Set.univ z ↔ z ∈ physicalModels S := by
  rw [Comparison.models_iff]
  have all (y : Entries.Pair) : retained S Set.univ y ↔ Comparison.run S y := by
    simp only [retained,Comparison.run,Set.mem_univ,forall_true_left]
  simp only [outputs,all]
  refine ⟨fun ⟨y,p⟩ => ⟨y,p,fun t q => ?_⟩,ExistsUnique.exists⟩
  exact ((Comparison.complete S _).mp q.1).2.trans ((Comparison.complete S _).mp p.1).2.symm

theorem oneLaw_iff (J : Set Node) :
    (∃! law : Candidate, ∀ (L : Type u) (G : Type v) (T : Consequence L G) (z : Candidate),
      outputs T J z ↔ T.MU ∧ z = law) ↔ J = Set.univ := by
  let yes : Consequence PUnit.{u+1} PUnit.{v+1} := ⟨fun _ => True,fun _ _ => True⟩
  have m : yes.MU := ⟨(PUnit.unit,PUnit.unit),trivial,trivial⟩
  constructor
  · rintro ⟨law,h,_⟩
    refine Set.eq_univ_of_forall fun i => by_contra fun out => ?_
    by_cases e : i = .words
    · let no : Consequence PUnit.{u+1} PUnit.{v+1} := ⟨fun _ => True,fun _ _ => False⟩
      have ok := (retained_iff no _ _).mpr (Entries.free no out (.inr (.inl e)) 0)
      obtain ⟨⟨_,_,bad⟩,_⟩ := (h _ _ no _).mp ⟨_,ok,rfl⟩
      exact bad
    · obtain ⟨y,t,a,b,ne⟩ := twoOutputs yes out e m
      have eq := ((h _ _ yes _).mp ⟨y,a,rfl⟩).2.trans ((h _ _ yes _).mp ⟨t,b,rfl⟩).2.symm
      exact ne 1 (congrArg (fun z : Candidate => z.1 ⟨1,one_pos⟩) eq)
  · rintro rfl
    have full (L : Type u) (G : Type v) (T : Consequence L G) (z : Candidate) :
        outputs T Set.univ z ↔ T.MU ∧ z = Comparison.positive determinedLaw := by
      rw [outputs_full,Comparison.models_iff,Comparison.positive_iff]
    exact ⟨_,full,fun z h => ((full _ _ yes z).mp ((h _ _ yes z).mpr ⟨m,rfl⟩)).2⟩

theorem preservesModels_iff (J : Set Node) :
    (∃ e : Candidate ↪ Palomar.Candidate,
      ∀ (L : Type u) (G : Type v) (T : Palomar.Consequence L G) (z : Palomar.Candidate),
        z ∈ Palomar.physicalModels T ↔ ∃ w, outputs T.stock J w ∧ z = e w) ↔ J = Set.univ := by
  obtain ⟨f,models⟩ := Cascade.law_iff.{u,v}
  let yes : Palomar.Consequence PUnit.{u+1} PUnit.{v+1} := ⟨fun _ => True,fun _ _ => True⟩
  have m : yes.MU := ⟨(PUnit.unit,PUnit.unit),trivial,trivial⟩
  constructor
  · rintro ⟨e,h⟩
    apply (oneLaw_iff.{u,v} J).mp
    obtain ⟨law,_,eq⟩ := (h _ _ yes _).mp ((models _ _ yes _).mpr ⟨m,rfl⟩)
    have same (L : Type u) (G : Type v) (T : Consequence L G) (z : Candidate) :
        outputs T J z ↔ T.MU ∧ z = law := by
      let U : Palomar.Consequence L G := ⟨T.consistent,T.valid⟩
      have bridge := (h L G U (e z)).symm.trans (models L G U (e z))
      rw [eq,e.injective.eq_iff] at bridge
      exact Iff.trans ⟨fun k => ⟨z,k,rfl⟩,fun ⟨_,k,q⟩ => e.injective q ▸ k⟩ bridge
    exact ⟨law,same,fun z hz => ((same _ _ yes.stock z).mp ((hz _ _ yes.stock z).mpr ⟨m,rfl⟩)).2⟩
  · rintro rfl
    refine ⟨f,fun L G T z => ?_⟩
    rw [models]
    simp only [outputs_full,Comparison.models_iff,Comparison.positive_iff]
    exact ⟨fun ⟨q,k⟩ => ⟨_,⟨q,rfl⟩,k⟩,fun ⟨_,⟨q,k⟩,l⟩ => ⟨q,k ▸ l⟩⟩

theorem outputs_of_mu (m : S.MU) {J : Set Node}
    (keep : ∀ i : Node, i ≠ .words → i ∈ J) (z : Candidate) :
    outputs S J z ↔ z = Comparison.positive determinedLaw := by
  have full : Comparison.run S Entries.found :=
    (Comparison.complete S Entries.found).mpr ⟨m,rfl⟩
  constructor
  · rintro ⟨y,⟨tests,assembly⟩,rfl⟩
    let restored (h : ℝ) : Trial
      | .words => values h .words
      | i => y.1 h i
    have passes : Comparison.run S (restored,y.2) := by
      refine ⟨?_,assembly⟩
      intro h i
      cases i with
      | words => exact full.1 h .words
      | scores =>
        intro d
        exact ⟨(full.1 h .scores d).1,(tests h .scores (keep _ (by decide)) d).2⟩
      | index => exact tests h .index (keep _ (by decide))
      | fields => exact tests h .fields (keep _ (by decide))
      | operators => exact tests h .operators (keep _ (by decide))
      | planes => exact tests h .planes (keep _ (by decide))
    have e := congrArg Prod.snd ((Comparison.complete _ _).mp passes).2
    exact congrArg Comparison.positive e
  · rintro rfl
    exact ⟨Entries.found,⟨fun h i _ => full.1 h i,full.2⟩,rfl⟩

theorem onMU (m : S.MU) (J : Set Node) :
    (∃! z, outputs S J z) ↔ ∀ i : Node, i ≠ .words → i ∈ J := by
  constructor
  · intro one i later
    by_contra out
    obtain ⟨y,z,a,b,ne⟩ := twoOutputs S out later m
    have same := one.unique
      (show outputs S J (Comparison.positive y.2) from ⟨y,a,rfl⟩)
      (show outputs S J (Comparison.positive z.2) from ⟨z,b,rfl⟩)
    exact ne 1 (congrArg (fun v : Candidate => v.1 ⟨1,one_pos⟩) same)
  · intro keep
    simp only [outputs_of_mu S m keep]
    exact existsUnique_eq

theorem retained_onMU (m : S.MU) (J : Set Node) :
    (∃! y, retained S J y) ↔ J = Set.univ := by
  constructor
  · intro one
    refine Set.eq_univ_of_forall fun i => by_contra fun out => ?_
    have both (c : ℝ) : retained S J (Entries.other S i c) :=
      (retained_iff S _ _).mpr (Entries.free S out (.inl m) c)
    have same := one.unique (both 0) (both 1)
    have e := Entries.distinguishAt S i 0 (congrArg (fun v : Entries.Pair => v.2.1 0) same)
    subst i
    have zero (c : ℝ) :
        (fun _ : Fin 0 => false) ∈ (Entries.other S .words c).1 0 .words 0 ↔
          (c = 0 → 3 ≤ (0 : ℕ)) :=
      Finset.mem_filter_univ (fun _ : Fin 0 => false)
    have yes := (zero 1).mpr (fun h => (one_ne_zero h).elim)
    rw [← same] at yes
    exact (by decide : ¬3 ≤ (0 : ℕ)) ((zero 0).mp yes rfl)
  · rintro rfl
    have eq (y : Entries.Pair) : retained S Set.univ y ↔ Comparison.run S y := by
      simp only [retained,Comparison.run,Set.mem_univ,forall_true_left]
    simp only [eq,Comparison.complete,m,true_and]
    exact existsUnique_eq

end
end Physics.Scope
