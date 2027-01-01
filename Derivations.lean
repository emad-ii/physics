module

public import Cascade
public import Derivations.BeforeReading
public import Derivations.Feedback
public import Derivations.FixedLambda
public import Derivations.Waves
public import Derivations.Alike
public import Derivations.Backreaction
public import Derivations.ChargeLink
public import Derivations.FourteenEvents
public import Derivations.FrameSigns
public import Derivations.InverseSource
public import Derivations.MassReading
public import Derivations.Operators
public import Derivations.ScalarMixture
public import Derivations.SlotComparison
public import Derivations.SplitMoments
public import Derivations.StepSixMatter
public import Derivations.ThermalCenter
public import Derivations.ThermalGeometry
public import Derivations.ThermalReconstruction

@[expose] public section

namespace Physics
noncomputable section
open Foundation.Root Single Equilibrium.Heat
open FieldTheory.Vacuum FieldTheory.Vacuum.ConcreteWeyl
open EightMaxwell
open scoped Matrix
universe u v

structure Derived (z : AllScales) : Prop where
  base : Consequences z
  fibre : FibreDynamics.Determined z
  comparison : ∀ h, FrameMeeting.Result z h
  observers : ObserverResponse.Facts z
  curvature : CurvatureDynamics.Facts z
  dynamics : ∀ h, BeforeReading.Together z h
  thermalGauge : ∀ h b, ThermalGauge.Recovery (z.2 h) b
  chargeLattice : ∀ h b M, let C := ThermalGauge.correlation (z.2 h) b
    ThermalGauge.TracelessInvariant C M ∧ ThermalGauge.IntegralSpectrum M ↔
      ∃! k : ℤ, M = (k : ℂ) • ThermalGauge.chargeMatrix C
  kernelCenter : ∀ h b X, ThermalGauge.PreservesKernel X ↔
    ∃! M, ThermalGauge.Central (ThermalGauge.correlation (z.2 h) b) M ∧ X = ThermalGauge.extend M
  thermalClock : ∀ h (b : Temp) σ, HorizonFlow.FromTables ((z.2 h).family b) σ ↔
    σ = HorizonFlow.scaled (z.2 h).flow b.val
  freeFallClock : ∀ {r : ℝ}, 0 < r → ∀ b : Temp, FreeFall.Temperature r⁻¹ b.val⁻¹ ↔
    ∃! σ, HorizonFlow.FromTables ((z.2 r⁻¹).family b) σ ∧ HorizonFlow.FirstReturn σ (2/r)
  scalarMixture : ∀ H {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (m : Ω → ℝ),
    (∀ᵐ ω ∂μ, 0 < m ω) → 0 < ScalarMixture.response μ m 0 →
      ((∃! C, C ∈ (z.1 H).scalars ∧ ScalarMixture.Matches μ m C) ↔
        ∃ a : ℝ, 0 < a ∧ ∀ᵐ ω ∂μ, m ω = a)
  common : ∀ H, CrossChecks.Joint z H
  light : ∀ M N, EightCurrent.silent (M-N) ∧ NullData.read M = NullData.read N ↔ M = N
  defect : ∀ {R K}, TraceResponse.Algebraic R → TraceResponse.Algebraic K →
    (MatterDuality.defect R = MatterDuality.defect K ↔
      MatterDuality.recover R = MatterDuality.recover K)
  nullPatch : ∀ H p, p ∈ (z.1 H).patches ↔ regular p ∧
    Set.EqOn p.Γ (FieldTheory.Cartan.FieldVacuum.levi p.E) p.U ∧ ∀ x ∈ p.U,
      MatterDuality.data (FieldTheory.Cartan.FieldVacuum.curvature p.E p.Γ x) = 0 ∧
      scalarCurvature p x = 12*H^2
  alignment : ∀ H, Joint.Alignment z H
  rotations : ∀ H, RotationTests.AllFrames z H
  reference : ∀ H C, BeatMass.Records z H C ↔ VacuumScalar.adjacent C
  orders : ∀ X, SlotOrbit.KeepsLines X ∧ SlotOrbit.KeepsOrders X ↔
    ∃! c : ℂ, X = c • (1:EightCurrent.Three)
  rotatedPair : ∀ v, Gauge.unitPoint v → ∀ x (u : ℂ), u * star u = 1 → ∀ q ω t,
    RotatedPair.Solves v x u q ω t ↔ q = 1 ∧ ω = BeatMass.visible
  fixed : ∀ U, (∃! M : EightCurrent.Eight, Mᴴ = M ∧ EventMoments.Matches M U) ↔
    ∃ T, TraceResponse.Stress T ∧ ∀ t x, U t x = T
  duality : ∀ H v, v ∈ (z.1 H).patches ↔ regular v ∧
    Set.EqOn v.Γ (FieldTheory.Cartan.FieldVacuum.levi v.E) v.U ∧ ∀ x ∈ v.U,
      PatchConnection.internal (FieldTheory.Cartan.FieldVacuum.curvature v.E v.Γ x) =
        PatchConnection.dual (FieldTheory.Cartan.FieldVacuum.curvature v.E v.Γ x) ∧
      scalarCurvature v x = 12 * H^2
  settled : ∀ h (F : (WeylOccupation.FieldAlgebra ≃⋆ₐ[ℂ] WeylOccupation.FieldAlgebra) → ℝ) l,
    Filter.Tendsto (fun t => F ((z.2 h).flow t)) Filter.atTop (nhds l) →
      ∀ t, F ((z.2 h).flow t) = l
  moments : ∀ T, (∃! M : EightCurrent.Eight, Mᴴ = M ∧ Stress.Reads M T) ↔
    TraceResponse.Stress T
  projection : ∀ p t q ω F, SpinProjection.Solution p t q ω F ↔
    q = 1 ∧ (ω:ℂ) = Gauge.energy 0 0 - Gauge.energy 3 3 ∧ F = (0,SpinProjection.hopf)
  balance : ∀ h b i j k l,
    ResolvedTransport.pauli (ResolvedTransport.occupation z h b) i j k l = 0 ↔
      ResolvedTransport.defect i j k l = 0
  odds : ∀ h k, ∃ j, Equilibrium.Heat.gap j = 3/2 ∧ ∀ b : Temp,
    ResolvedTransport.measuredOdds z h b k / ResolvedTransport.measuredOdds z h b j =
      Equilibrium.Round.decay (ResolvedTransport.exponent k)
        (b.val / (Equilibrium.Heat.gap k + Equilibrium.Heat.gap j))
  horizon : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (e : ι ↪ WeylBasis.Mode)
    (b : ℝ → Temp) {k : ℝ}, 0 < k → ∀ c, ¬ ∀ r, 0 < r →
      Equilibrium.ThermalTable.entropy (table ((z.2 r⁻¹).family (b r)) e) = k * Gravity.area r + c
  dirac : ∀ (h : ℝ) (C : Cov), C ∈ (z.1 h).scalars →
    ∃! p : Cal × Cal, Equilibrium.Round.readsPair C p ∧ Pairing.Statement p.2.val ∧
      Dirac.Dynamics (Real.sqrt p.2.val) ∧
      ∀ x : Spinor × Spinor, ∃! u, u 0 = x ∧ Dirac.Solves (Real.sqrt p.2.val) u
  radiation : ∀ M : EightCurrent.Eight, M.trace = 0 →
    ∃! y : EightMaxwell.Source × EightMaxwell.Vector × EightMaxwell.Vector,
      records M y.1 ∧ maxwell y.1 y.2 ∧
      waveOp y.2.1 = -dot y.1.2 ∧ waveOp y.2.2 = curl y.1.2
  neutral : ∀ u, (∃ q Z, records (pureCurrent u) q ∧ solves q Z) ↔ u = 0
  spin : RoundGauge.vacuum RoundGauge.spin 0 0 ∧ RoundGauge.magnetic RoundGauge.spin ≠ 0
  insertion : ∀ i : Fin 5, Commute (Gauge.lifted Gauge.charge) (Word.M i) →
    ∀ (x : Family.EvenFive) (y : ℤ),
    Gauge.total Gauge.hypercharge x + Gauge.total Gauge.hypercharge (Yukawa.partner x) + y = 0 ↔
      y = if x.val i then -Gauge.hypercharge i else Gauge.hypercharge i
  flrw : ∀ {H : ℝ} {p : Patch}, p ∈ (z.1 H).patches →
    ∀ {x}, x ∈ p.U → ∀ {a u w k : ℝ}, 0 < a →
      FieldTheory.Cartan.FieldVacuum.curvature p.E p.Γ x = Gravity.flrw a u w k →
      w = H^2*a ∧ u^2+k = H^2*a^2
  cosmological : FixedLambda.Facts z

theorem derivedFromRun {L : Type u} {G : Type v} {S : Consequence L G}
    {y : (ℝ → Trial) × AllScales} (r : Entailment.run S y) : Derived y.2 := by
  have c : Consequences y.2 := by
    rw [((determination.entailment S).complete y |>.mp r).2]
    exact determination.{0,0}.direct.physics _ ((determination.{0,0}.direct.answer _).mpr rfl)
  let d := determination.{u,v}
  have sol := (Comparison.run_iff S y).mpr r
  refine ⟨c,FibreDynamics.fromRun r,FrameMeeting.fromRun r,ObserverResponse.together r,
    CurvatureDynamics.together r c.geometry,BeforeReading.fromRun r,
    ThermalGauge.fromSolution sol,ThermalGauge.latticeFromSolution sol,ThermalGauge.centerFromSolution sol,
    fun h b _ => HorizonFlow.unique_extension r h b,
    HorizonFlow.temperature_iff_return r,
    fun h {_} [_] μ m => ScalarMixture.unique_in_solution μ m sol h,
    CrossChecks.fromRun r,NullData.complete d.eightCurrent,
    MatterDuality.same_source d.eightCurrent,MatterDuality.retained r,
    Joint.alignment r,RotationTests.fromRun r,BeatMass.adjacent r,
    SlotOrbit.scalar d.mixed,fun _ hv x _ hu => RotatedPair.fromRun r hv x hu,
    EventMoments.global_iff c.affine d.eightCurrent,
    PatchConnection.retained_iff r, fun h F _ lim => Settling.settles r h F lim,
    Stress.characterization d.eightCurrent,
    fun p t => (SpinProjection.fromRun r p t).2.2.2.2.2.2,
    fun h b i j k l => (ResolvedTransport.binary r h b i j k l).2,?_,
    fun e b _ hk c' => Horizons.family_no_area c e b hk c',
    Dirac.fromRun r, radiation d.transport d.eightMaxwell, pure_iff d.transport,
    ?_, Yukawa.insertion c.gauge, Gravity.friedmann c.geometry, FixedLambda.fromRun r c⟩
  · intro h k
    obtain ⟨j,_,low,_,odds,_⟩ := ResolvedTransport.thermal_vortex r h k
    exact ⟨j,low,odds⟩
  have h := (RoundGauge.distinguished (1/2)).mpr RoundGauge.actual.symm
  rwa [← RoundGauge.actual] at h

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

structure Conditional : Prop where
  vortex : ∀ a ν, Transport.NavierStokes ν (ResolvedTransport.vortex a)
    (ResolvedTransport.pressure a) ↔ ν = a/2
  coupled : ∀ (g a ω t : ℝ) (x : Maxwell.Point),
    Feedback.maxwell g a ω t x ∧ Feedback.weyl g a (Feedback.plus ω) t ∧
      Feedback.weyl (-g) a (Feedback.minus ω) t ↔ a = -g/2 ∧ ω = -(3+g^2)/2
  massive : ∀ m ω, Chiral.Orbit m ω ↔ ω = Real.sqrt (1+m^2)
  doublet : ∀ V, Higgs.Invariant V → Higgs.Quartic V →
    ∃! p : ℝ × ℝ × ℝ, V = Higgs.potential p.1 p.2.1 p.2.2 ∧
      ∀ z acc, Higgs.balance V z acc ↔ acc + (3/4+p.2.1+p.2.2*Higgs.size z) • z = 0
  cylinder : ∀ p H κ,
    (∀ i j, Gravity.einsteinTensor StaticCylinder.patch H p i j =
      κ * StaticCylinder.total p i j) ↔ H^2 = 1/2 ∧ κ = 1

theorem conditional {L : Type u} {G : Type v} {S : Consequence L G}
    {y : (ℝ → Trial) × AllScales} (r : Entailment.run S y) : Conditional :=
  ⟨ResolvedTransport.viscosity_iff,Feedback.coupled determination.{0,0}.maxwell,
    Chiral.dispersion r,fun _ => Higgs.doublet,StaticCylinder.compatible⟩

#print axioms equationsFromInference
#print axioms fromTrue
#print axioms conditional
end
end Physics
