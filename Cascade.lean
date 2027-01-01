module

public import Bridge.Laws
public import Derivations.ComparisonCascade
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
  rw [models L G S z,mu_stock,Comparison.positive_iff]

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

namespace Physics
noncomputable section
open Foundation.Root Single Equilibrium.Heat
open FieldTheory.Vacuum FieldTheory.Vacuum.ConcreteWeyl
open EightMaxwell
universe u v

open scoped Matrix

/-- The five-mode measurement sets the time scale of the flow reconstructed
from all finite occupation tables. -/
theorem clockFromCorrelation {L : Type u} {G : Type v} {S : Consequence L G}
    {y : (ℝ → Trial) × AllScales} (r : Comparison.run S y)
    (H : ℝ) (b : Temp) (U : ThermalGauge.U 5) :
    let p := y.2.2 H
    let t := ThermalGauge.logOdds (U.val * ThermalGauge.correlation p b * U.valᴴ)
    (∀ σ, HorizonFlow.FromTables (p.family b) σ ↔ σ = HorizonFlow.scaled p.flow (2*t/21)) ∧
    (FreeFall.Temperature H b.val⁻¹ ↔ H*t = 21*Real.pi) := by
  have run := (Comparison.run_iff S y).mp r
  dsimp only
  rw [ThermalGauge.logOdds_from_solution r,show 2*(21*b.val/2)/21 = b.val by ring]
  refine ⟨fun _ => HorizonFlow.unique_extension run H b,?_⟩
  rw [HorizonFlow.temperature_iff_period run, HorizonFlow.table_period run]
  have hb : 0 < b.val := b.property
  rw [eq_div_iff hb.ne']
  constructor <;> intro e <;> linarith

section
variable {L : Type u} {G : Type v} {S : Consequence L G} {y : (ℝ → Trial) × AllScales}

def freeFallMeasurement (p : Profile) (H : ℝ) (C : Gauge.Five) : Prop :=
  ∃ (b : Temp) (U : ThermalGauge.U 5),
    C = U.val * ThermalGauge.correlation p b * U.valᴴ ∧ FreeFall.Temperature H b.val⁻¹

theorem freeFallMeasurement_iff (r : Comparison.run S y) (H : ℝ) (C : Gauge.Five) :
    freeFallMeasurement (y.2.2 H) H C ↔
      0 < H ∧ ThermalGauge.measured (y.2.2 H) C ∧
      ThermalGauge.logOdds C = 21 * Real.pi / H := by
  constructor
  · rintro ⟨b,U,rfl,f⟩
    refine ⟨f.1,⟨b,U,rfl⟩,?_⟩
    rw [eq_div_iff f.1.ne',mul_comm]
    exact (clockFromCorrelation r H b U).2.mp f
  · rintro ⟨h,⟨b,U,rfl⟩,t⟩
    refine ⟨b,U,rfl,(clockFromCorrelation r H b U).2.mpr ?_⟩
    rw [t,mul_div_cancel₀ _ h.ne']

theorem freeFall_pair (r : Comparison.run S y) (H : ℝ) (Y C : Gauge.Five) :
    (freeFallMeasurement (y.2.2 H) H C ∧ ThermalGauge.chargeMatrix C = Y) ↔
      0 < H ∧ ThermalGauge.ChargeShape Y ∧
        C = ThermalGauge.combineReadings (21*Real.pi/H) Y := by
  rw [freeFallMeasurement_iff r,and_assoc,and_assoc,ThermalGauge.readings_iff r]
  exact and_congr_right fun h => and_iff_right (by positivity)

/-- At fixed curvature scale, each charge matrix in the orbit has a unique
thermal correlation with the free-fall temperature exactly when the scale
is positive. -/
theorem freeFall_matrix (r : Comparison.run S y) (H : ℝ) (Y : Gauge.Five) :
    (∃! C, freeFallMeasurement (y.2.2 H) H C ∧ ThermalGauge.chargeMatrix C = Y) ↔
      0 < H ∧ ThermalGauge.ChargeShape Y := by
  rw [existsUnique_congr fun C => and_congr_left' (freeFallMeasurement_iff r H C)]
  by_cases h : 0 < H
  · simp only [h,true_and,and_assoc]
    exact (ThermalGauge.coordinates r H (21 * Real.pi / H) Y).trans
      (and_iff_right (by positivity))
  · simp [h]

end

structure Derived (z : AllScales) : Prop where
  base : Consequences z
  thermalGauge : ∀ h b, ThermalGauge.Recovery (z.2 h) b
  chargeLattice : ∀ h b M, let C := ThermalGauge.correlation (z.2 h) b
    ThermalGauge.TracelessInvariant C M ∧ ThermalGauge.IntegralSpectrum M ↔
      ∃! k : ℤ, M = (k : ℂ) • ThermalGauge.chargeMatrix C
  kernelCenter : ∀ h b X, ThermalGauge.PreservesKernel X ↔
    ∃! M, ThermalGauge.Central (ThermalGauge.correlation (z.2 h) b) M ∧ X = ThermalGauge.extend M
  thermalCoordinates : ∀ H t Y,
    (∃! C, ThermalGauge.measured (z.2 H) C ∧ ThermalGauge.logOdds C = t ∧
      ThermalGauge.chargeMatrix C = Y) ↔
    0 < t ∧ ThermalGauge.ChargeShape Y
  measuredClock : ∀ H (b : Temp) (U : ThermalGauge.U 5),
    let t := ThermalGauge.logOdds (U.val * ThermalGauge.correlation (z.2 H) b * U.valᴴ)
    (∀ σ, HorizonFlow.FromTables ((z.2 H).family b) σ ↔ σ = HorizonFlow.scaled (z.2 H).flow (2*t/21)) ∧
    (FreeFall.Temperature H b.val⁻¹ ↔ H*t = 21*Real.pi)
  freeFallReading : ∀ H Y C,
    (freeFallMeasurement (z.2 H) H C ∧ ThermalGauge.chargeMatrix C = Y) ↔
      0 < H ∧ ThermalGauge.ChargeShape Y ∧ C = ThermalGauge.combineReadings (21*Real.pi/H) Y
  freeFallMatrix : ∀ H Y,
    (∃! C, freeFallMeasurement (z.2 H) H C ∧ ThermalGauge.chargeMatrix C = Y) ↔
      0 < H ∧ ThermalGauge.ChargeShape Y
  freeFallClock : ∀ H (b : Temp), FreeFall.Temperature H b.val⁻¹ ↔
    ∃! σ, HorizonFlow.FromTables ((z.2 H).family b) σ ∧ HorizonFlow.FirstReturn σ (2*H)
  scalarMixture : ∀ H {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (m : Ω → ℝ),
    (∀ᵐ ω ∂μ, 0 < m ω) → 0 < ScalarMixture.response μ m 0 →
      ((∃! C, C ∈ (z.1 H).scalars ∧ ScalarMixture.Matches μ m C) ↔
        ∃ a : ℝ, 0 < a ∧ ∀ᵐ ω ∂μ, m ω = a)
  scalarChord : ∀ H {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (m : Ω → ℝ),
    (∀ᵐ ω ∂μ, 0 < m ω) → ∀ {u v w : ℝ}, 0 ≤ u → u < v → v < w →
      let R := ScalarMixture.response μ m
      0 < R u → ((w-v)/R u + (v-u)/R w = (w-u)/R v ↔
        ∃! C, C ∈ (z.1 H).scalars ∧
          ScalarRecovery.inverseOnModes C (RadialComparison.moments (ScalarMixture.levels μ m)))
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
    thermalCoordinates := ThermalGauge.coordinates run
    measuredClock := clockFromCorrelation run
    freeFallReading := freeFall_pair run
    freeFallMatrix := freeFall_matrix run
    freeFallClock := HorizonFlow.temperature_iff_period r
    scalarMixture := fun H {_} [_] μ m => ScalarMixture.unique_in_solution μ m run H
    scalarChord := fun H {_} [_] μ m => ScalarMixture.chord_iff_operator μ m run H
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
    ∃ e : Palomar.Candidate ≃ Equilibrium.Heat.Candidate,
      ∀ (L : Type u) (G : Type v) (S : Palomar.Consequence L G) (z : Palomar.Candidate),
        z ∈ Palomar.physicalModels S ↔ ∃! y, Comparison.run S.stock y ∧
          e z = Comparison.positive y.2 ∧ Derived y.2 := by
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
    (∃ e : Palomar.Candidate ≃ Candidate,
      ∀ (L : Type u) (G : Type v) (T : Palomar.Consequence L G) (z : Palomar.Candidate),
        z ∈ Palomar.physicalModels T ↔ outputs T.stock J (e z)) ↔ J = Set.univ := by
  obtain ⟨f,models⟩ := Cascade.models_iff.{u,v}
  constructor
  · rintro ⟨e,h⟩
    apply (oneLaw_iff.{u,v} J).mp
    have same (L : Type u) (G : Type v) (T : Consequence L G) (z : Candidate) :
        outputs T J z ↔ T.MU ∧ z = e (f.symm (Comparison.positive determinedLaw)) := by
      let U : Palomar.Consequence L G := ⟨T.consistent,T.valid⟩
      have bridge := h L G U (e.symm z)
      rw [e.apply_symm_apply,models,Comparison.positive_iff] at bridge
      exact bridge.symm.trans (and_congr_right' (f.eq_symm_apply.symm.trans
        e.symm_apply_eq))
    refine ⟨_,same,fun z hz => ?_⟩
    let T : Consequence PUnit.{u+1} PUnit.{v+1} := ⟨fun _ => True,fun _ _ => True⟩
    exact ((same _ _ T z).mp ((hz _ _ T z).mpr ⟨⟨(PUnit.unit,PUnit.unit),trivial,trivial⟩,rfl⟩)).2
  · rintro rfl
    refine ⟨f,fun L G T z => ?_⟩
    rw [models,outputs_full,Comparison.models_iff]

end
end Physics.Scope
