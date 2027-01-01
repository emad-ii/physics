module

public import Derivations.Cylinder
public import Derivations.Waves
public import Derivations.Pairing
public import Derivations.Operators
public import Derivations.Dirac
public import Derivations.Transport
public import Derivations.Feedback
public import Derivations.Higgs
public import Derivations.Joint
public import Derivations.RotatedPair
public import Derivations.SplitMoments
public import Derivations.PlaneConnection
public import Derivations.PatchConnection
public import Derivations.Settling
public import Derivations.CrossChecks
public import Derivations.ScaleRigidity
public import Derivations.ThermalGeometry
public import Derivations.InverseSource
public import Derivations.CollisionOrbit
public import Derivations.FluidProjection
public import Derivations.HorizonModes
public import Derivations.BeforeReading
public import Derivations.FrameMeeting
public import Derivations.FixedLambda
public import Derivations.Corollaries
public import Derivations.Opposite
public import Derivations.FourDimensions
public import Derivations.Entries
public import Derivations.Weights
public import Derivations.Alike
public import Derivations.FrameSigns
public import Derivations.MassReading
public import Derivations.Backreaction
public import Derivations.FourteenEvents
public import Derivations.StepSixMatter
public import Derivations.OneVacuum
public import Derivations.LawReturn
public import Derivations.ChargeLink
public import Derivations.ThermalReconstruction
public import Derivations.StationaryCoherence
public import Derivations.BeforeProjection
public import Derivations.MassCosmos
public import Derivations.CommonCoupling
public import Derivations.MassScale
public import Derivations.VacuumBell
public import Derivations.FreeFallTest
public import Derivations.ActiveMass
public import Derivations.StaticDust
public import Derivations.PersistentMass
public import Derivations.FamilyMass
public import Derivations.FamilyTrace
public import Derivations.StablePotential
public import Derivations.KineticNormalization
public import Derivations.SharedDoublet
public import Derivations.MassResponse
public import Derivations.TraceFreedom
public import Derivations.ScalarFluctuation
public import Derivations.ScalarCharge
@[expose] public section

/-! Results proved from the solution of the six steps. Each clause of `Derived` states its
parameters and relations. `Conditional` gives the corresponding comparisons for a flat fluid, a
variable charge, a variable mass, a potential of bounded degree and a static source. -/
namespace Physics
noncomputable section
open Foundation.Root Single Equilibrium.Heat
open FieldTheory.Vacuum FieldTheory.Vacuum.ConcreteWeyl
open EightMaxwell
open scoped Matrix
universe u v

/-- Consequences of the solution, stated for its law z. Each clause specifies the fields, masses,
curvature tensors or measurements over which it ranges. -/
structure Derived (z : AllScales) : Prop where
  /-- The law has all properties in `Consequences`, including four dimensions, local solutions of
  Einstein’s vacuum equations with Λ = 3h², the Weyl equation and the thermal states. -/
  base : Consequences z
  /-- Common-time evolution fixes every quadratic hidden from the currents. An ordered thermal probe
  measures the two-time transport. The spatial mixed derivatives recover the coefficient and their
  real trace is −4 times the thermal measurement. For Hermitian coefficients in this space, the
  response comparison concerns algebraic curvatures. Every local solution of Einstein’s vacuum
  equations in the table has zero response trace. -/
  fibre : FibreDynamics.Determined z
  /-- For each h an adjacent pair gives a transition frame satisfying the displacement
  comparison throughout its chart exactly when the clock and comparison scale are
  both zero. In that case its response trace is −3, so it is outside the vacuum family. -/
  comparison : ∀ h, FrameMeeting.Result z h
  /-- Changes of observer recover the nine null measurements. The transition calculation
  distinguishes both possible time directions. -/
  observers : ObserverResponse.Facts z
  /-- Finite tidal measurements determine curvature. Its first derivatives obey the moving-frame
  identities wherever the required limits exist. The wave family gives exact examples at scale
  zero. -/
  curvature : CurvatureDynamics.Facts z
  /-- At every h some scalar field correlation of the table and some pair of modes whose gaps differ
  by one satisfy all comparisons in `BeforeReading.Together`, with the flow, a sourced Einstein
  frame, gauge and doublet profiles, a charged pair and a drift. For any real log-odds uᵢ of the
  modes, exactly one normalized state φ satisfies φ(x aᵢ) = e^(uᵢ) φ(aᵢ x) for every mode i and
  observable x, with aᵢ the lowering operator of mode i. Its projected collision responses on four
  distinct modes all vanish exactly when uᵢ is affine in the gap of mode i. -/
  dynamics : ∀ h, BeforeReading.Together z h
  /-- At every h and inverse temperature b > 0, the conjugations built from the finite occupation
  tables of the thermal state extend to exactly one family of automorphisms, σ(s) = α(bs), with α
  the flow of the law. -/
  thermalClock : ∀ h (b : Temp) σ, HorizonFlow.FromTables ((z.2 h).family b) σ ↔
    σ = HorizonFlow.scaled (z.2 h).flow b.val
  /-- At each H the integrated contrasts determine exactly one scalar field correlation in the
  table. Its mass relation holds exactly when m² = 2. The two-charge orbit at frequency √3, the
  sourced coframe at any event and the Gram matrix of each signed matching at any unit doublet give
  the same condition on m. -/
  common : ∀ H, CrossChecks.Joint z H
  /-- Two complex 8×8 matrices are equal exactly when their difference has zero density and current
  at every event and their nine null measurements agree. -/
  light : ∀ M N, EightCurrent.silent (M-N) ∧ NullData.read M = NullData.read N ↔ M = N
  /-- For two algebraic curvature tensors, the difference between internal and spacetime dual is the
  same exactly when their Ricci tensors, read on the nine null directions, give the same 8×8
  matrix. -/
  defect : ∀ {R K}, TraceResponse.Algebraic R → TraceResponse.Algebraic K →
    (MatterDuality.defect R = MatterDuality.defect K ↔
      MatterDuality.recover R = MatterDuality.recover K)
  /-- A local geometry belongs to the table at H exactly when it is regular with its Levi-Civita
  connection and, throughout its domain, the Ricci tensor vanishes on the nine sampled null
  directions and the scalar curvature is 12H². -/
  nullPatch : ∀ H p, p ∈ (z.1 H).patches ↔ regular p ∧
    Set.EqOn p.Γ (FieldTheory.Cartan.FieldVacuum.levi p.E) p.U ∧ ∀ x ∈ p.U,
      MatterDuality.data (FieldTheory.Cartan.FieldVacuum.curvature p.E p.Γ x) = 0 ∧
      scalarCurvature p x = 12*H^2
  /-- At each H exactly one scalar field correlation in the table has coefficient 1/((n+1)(n+2)) on
  layer n and satisfies the mass relation exactly when m² is minus the energy of one fixed matrix
  hidden from the currents. Its pulse measurement decodes to −4 times the encoded magnetic stress at
  the pole. -/
  alignment : ∀ H, Joint.Alignment z H
  /-- At each H exactly one scalar field correlation in the table serves all unit points z and all
  six ordered matchings. Its mass relation holds exactly when m² is minus the energy of K(D), a
  matrix hidden from the currents. Here D is the matching’s Gram line rotated to z. Only the factor
  −4 turns the sum of the three magnetic lifts at z into the difference between the signed current
  and the five-mode current. -/
  rotations : ∀ H, RotationTests.AllFrames z H
  /-- A scalar field correlation is recorded by the time integrals of limiting ratios of repeated
  mode contrasts, for some reference pair of modes whose gaps differ by one, exactly when its
  coefficient on every mode of layer n is 1/((n+1)(n+2)). -/
  reference : ∀ H C, BeatMass.Records z H C ↔ VacuumScalar.adjacent C
  /-- A complex 3×3 matrix commutes with the Gram lines and the slot matrices of all six ordered
  matchings exactly when it is a scalar multiple of the identity. -/
  orders : ∀ X, SlotOrbit.KeepsLines X ∧ SlotOrbit.KeepsOrders X ↔
    ∃! c : ℂ, X = c • (1:EightCurrent.Three)
  /-- For a unit doublet v, a unit phase u, a point x of the three-sphere and a time t, the rotated
  pair with charges ±q and frequency ω solves the Maxwell and Weyl equations with matching current
  there exactly when q = 1 and ω equals the energy gap of the five modes, which is 1. -/
  rotatedPair : ∀ v, Gauge.unitPoint v → ∀ x (u : ℂ), u * star u = 1 → ∀ q ω t,
    RotatedPair.Solves v x u q ω t ↔ q = 1 ∧ ω = BeatMass.visible
  /-- A tensor field on the round cylinder is read at every event by the first moments of exactly
  one Hermitian 8×8 matrix with zero density and current exactly when it is constant in the left
  frame, symmetric and trace-free. -/
  fixed : ∀ U, (∃! M : EightCurrent.Eight, Mᴴ = M ∧ EventMoments.Matches M U) ↔
    ∃ T, TraceResponse.Stress T ∧ ∀ t x, U t x = T
  /-- Einstein’s vacuum equations have a duality formulation. A local geometry belongs to the table
  at H exactly when it is regular with its Levi-Civita connection and, throughout its domain, its
  internal and spacetime curvature duals agree and its scalar curvature is 12H². -/
  duality : ∀ H v, v ∈ (z.1 H).patches ↔ regular v ∧
    Set.EqOn v.Γ (FieldTheory.Cartan.FieldVacuum.levi v.E) v.U ∧ ∀ x ∈ v.U,
      PatchConnection.internal (FieldTheory.Cartan.FieldVacuum.curvature v.E v.Γ x) =
        PatchConnection.dual (FieldTheory.Cartan.FieldVacuum.curvature v.E v.Γ x) ∧
      scalarCurvature v x = 12 * H^2
  /-- If the real function F of the automorphisms tends to l
  along the flow as t → ∞, then F equals l at every time. -/
  settled : ∀ h (F : (WeylOccupation.FieldAlgebra ≃⋆ₐ[ℂ] WeylOccupation.FieldAlgebra) → ℝ) l,
    Filter.Tendsto (fun t => F ((z.2 h).flow t)) Filter.atTop (nhds l) →
      ∀ t, F ((z.2 h).flow t) = l
  /-- A real 4×4 tensor T is the first-moment tensor of exactly one Hermitian 8×8 matrix with zero
  density and current exactly when T is symmetric and trace-free. -/
  moments : ∀ T, (∃! M : EightCurrent.Eight, Mᴴ = M ∧ Stress.Reads M T) ↔
    TraceResponse.Stress T
  /-- At each point of the three-sphere and each time, the singlet pair with charges ±q and
  frequency ω has the five-mode current and solves the Weyl equations, and F solves Maxwell’s
  equations for that current, exactly when q = 1, ω equals the energy gap 5/2 − 3/2 of the five
  modes and F is the magnetic Hopf field with zero electric part. -/
  projection : ∀ p t q ω F, SpinProjection.Solution p t q ω F ↔
    q = 1 ∧ (ω:ℂ) = Gauge.energy 0 0 - Gauge.energy 3 3 ∧ F = (0,SpinProjection.hopf)
  /-- Detailed balance: in the thermal state at any b > 0, Pauli-blocked gain and loss between the
  mode pairs i, j and k, l cancel exactly when gap i + gap j = gap k + gap l. -/
  balance : ∀ h b i j k l,
    ResolvedTransport.pauli (ResolvedTransport.occupation z h b) i j k l = 0 ↔
      ResolvedTransport.defect i j k l = 0
  /-- For each h and mode k some mode j has gap 3/2, and at every b > 0 the thermal odds of k
  divided by those of j are the heat factor exp(−λτ), with λ = gap(k)² − 9/4 and τ = b/(gap k + gap
  j). -/
  odds : ∀ h k, ∃ j, Equilibrium.Heat.gap j = 3/2 ∧ ∀ b : Temp,
    ResolvedTransport.measuredOdds z h b k / ResolvedTransport.measuredOdds z h b j =
      Equilibrium.Round.decay (ResolvedTransport.exponent k)
        (b.val / (Equilibrium.Heat.gap k + Equilibrium.Heat.gap j))
  /-- The joint occupation entropy of a fixed finite set of modes, at scale 1/r and any choice of
  inverse temperatures b(r) > 0, cannot equal k·4πr² + c at every radius r > 0 when k > 0. -/
  horizon : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (e : ι ↪ WeylBasis.Mode)
    (b : ℝ → Temp) {k : ℝ}, 0 < k → ∀ c, ¬ ∀ r, 0 < r →
      Equilibrium.ThermalTable.entropy (table ((z.2 r⁻¹).family (b r)) e) = k * Gravity.area r + c
  /-- Each scalar field correlation of the table fixes exactly one pair (b, s) of positive numbers.
  With mass √s the free Dirac equation on pairs of polynomial spinors has exactly one solution over
  all real times for each initial value. -/
  dirac : ∀ (h : ℝ) (C : Cov), C ∈ (z.1 h).scalars →
    ∃! p : Cal × Cal, Equilibrium.Round.readsPair C p ∧ Pairing.Statement p.2.val ∧
      Dirac.Dynamics (Real.sqrt p.2.val) ∧
      ∀ x : Spinor × Spinor, ∃! u, u 0 = x ∧ Dirac.Solves (Real.sqrt p.2.val) u
  /-- An 8×8 matrix of trace zero records exactly one source (ρ, j) with exactly one Maxwell field
  (E, B) in the 18 harmonics. The field solves the wave equations with sources −∂ₜj for E and curl j
  for B. -/
  radiation : ∀ M : EightCurrent.Eight, M.trace = 0 →
    ∃! y : EightMaxwell.Source × EightMaxwell.Vector × EightMaxwell.Vector,
      records M y.1 ∧ maxwell y.1 y.2 ∧
      waveOp y.2.1 = -dot y.1.2 ∧ waveOp y.2.2 = curl y.1.2
  /-- A single charged amplitude u on the eight modes, with matrix u uᴴ, records a source that has a
  Maxwell field in the 18 harmonics exactly when u = 0. -/
  neutral : ∀ u, (∃ q Z, records (pureCurrent u) q ∧ solves q Z) ↔ u = 0
  /-- The spin connection of the round three-sphere is a static solution of the source-free
  Yang–Mills equations, and its magnetic curvature is not zero. -/
  spin : RoundGauge.vacuum RoundGauge.spin 0 0 ∧ RoundGauge.magnetic RoundGauge.spin ≠ 0
  /-- For a Yukawa insertion, let the normal of slot i commute with the electric charge. Form the
  partner of an even occupation pattern x by flipping its four charged slots. The hypercharges of x,
  its partner and y sum to zero exactly when y is minus the hypercharge of i if xᵢ is set, and plus
  it otherwise. -/
  insertion : ∀ i : Fin 5, Commute (Gauge.lifted Gauge.charge) (Word.M i) →
    ∀ (x : Family.EvenFive) (y : ℤ),
    Gauge.total Gauge.hypercharge x + Gauge.total Gauge.hypercharge (Yukawa.partner x) + y = 0 ↔
      y = if x.val i then -Gauge.hypercharge i else Gauge.hypercharge i
  /-- Suppose a local solution of Einstein’s vacuum equations in the table at H has FLRW curvature
  at some point, with scale factor a > 0, first and second derivatives u and w, and spatial
  curvature k. Then the Friedmann equations give w = H²a and u² + k = H²a². -/
  flrw : ∀ {H : ℝ} {p : Patch}, p ∈ (z.1 H).patches →
    ∀ {x}, x ∈ p.U → ∀ {a u w k : ℝ}, 0 < a →
      FieldTheory.Cartan.FieldVacuum.curvature p.E p.Γ x = Gravity.flrw a u w k →
      w = H^2*a ∧ u^2+k = H^2*a^2
  /-- If Ricci equals a function times the metric on a connected local geometry satisfying `Smooth`,
  that function is a constant c. The table at H contains the geometry exactly
  when c = 3H². With a differentiable source it is constant exactly when the source is conserved.
  For H ≠ 0 a change of the unit of length gives Λ = 3. -/
  cosmological : FixedLambda.Facts z
  /-- At any scale and positive inverse temperature, the five-mode correlation recovers the
  hypercharge matrix and the unitary and determinant-one stabilizers. -/
  thermalGauge : ∀ h b, ThermalGauge.Recovery (z.2 h) b
  /-- The traceless matrices with integral spectrum commuting with the determinant-one
  stabilizer are precisely the integer multiples of the recovered charge matrix. -/
  chargeLattice : ∀ h b M, let C := ThermalGauge.correlation (z.2 h) b
    ThermalGauge.TracelessInvariant C M ∧ ThermalGauge.IntegralSpectrum M ↔
      ∃! k : ℤ, M = (k : ℂ) • ThermalGauge.chargeMatrix C
  /-- Among special unitaries fixing the last three basis vectors, the ones that preserve the
  current kernel are exactly the extensions of central elements of the determinant-one stabilizer.
  Each such extension determines its central element uniquely. -/
  kernelCenter : ∀ h b X, ThermalGauge.PreservesKernel X ↔
    ∃! M, ThermalGauge.Central (ThermalGauge.correlation (z.2 h) b) M ∧ X = ThermalGauge.extend M

/-- Whenever S has a consistent inference, the solution of the six steps is a table and its law over
all real scales. That law satisfies every clause of `Derived`. -/
theorem derivedFromRun {L : Type u} {G : Type v} {S : Consequence L G}
    {y : (ℝ → Trial) × AllScales} (r : Entailment.run S y) : Derived y.2 := by
  have c : Consequences y.2 := by
    rw [((determination.entailment S).complete y |>.mp r).2]
    exact determination.{0,0}.direct.physics _ ((determination.{0,0}.direct.answer _).mpr rfl)
  let d := determination.{u,v}
  have run := (Comparison.run_iff S y).mpr r
  exact {
    base := c
    fibre := FibreDynamics.fromRun r
    comparison := FrameMeeting.fromRun r
    observers := ObserverResponse.together r
    curvature := CurvatureDynamics.together r c.geometry
    dynamics := BeforeReading.fromRun r
    thermalClock := fun h b _ => HorizonFlow.unique_extension r h b
    common := CrossChecks.fromRun r
    light := NullData.complete d.eightCurrent
    defect := MatterDuality.same_source d.eightCurrent
    nullPatch := MatterDuality.retained r
    alignment := Joint.alignment r
    rotations := RotationTests.fromRun r
    reference := BeatMass.adjacent r
    orders := SlotOrbit.scalar d.mixed
    rotatedPair := fun _ hv x _ hu => RotatedPair.fromRun r hv x hu
    fixed := EventMoments.global_iff c.affine d.eightCurrent
    duality := PatchConnection.retained_iff r
    settled := fun h F _ lim => Settling.settles r h F lim
    moments := Stress.characterization d.eightCurrent
    projection := fun p t => (SpinProjection.fromRun r p t).2.2.2.2.2.2
    balance := fun h b i j k l => (ResolvedTransport.binary r h b i j k l).2
    odds := by
      intro h k
      obtain ⟨j,_,low,_,odds,_⟩ := ResolvedTransport.thermal_vortex r h k
      exact ⟨j,low,odds⟩
    horizon := fun e b _ hk c' => Horizons.family_no_area c e b hk c'
    dirac := Dirac.fromRun r
    radiation := radiation d.transport d.eightMaxwell
    neutral := pure_iff d.transport
    spin := by
      have h := (RoundGauge.distinguished (1/2)).mpr RoundGauge.actual.symm
      rwa [← RoundGauge.actual] at h
    insertion := Yukawa.insertion c.gauge
    flrw := Gravity.friedmann c.geometry
    cosmological := FixedLambda.fromRun r c
    thermalGauge := ThermalGauge.fromSolution run
    chargeLattice := ThermalGauge.latticeFromSolution run
    kernelCenter := ThermalGauge.centerFromSolution run
  }

/-- An inference system S has a consistent inference exactly when there is a unique solution for S
whose law satisfies `Derived`. The solution comprises the table and law at all real scales. -/
theorem equationsFromInference {L : Type u} {G : Type v} (S : Consequence L G) :
    S.MU ↔ ∃! y, Entailment.run S y ∧ Derived y.2 := by
  constructor
  · intro m
    obtain ⟨y,r,one⟩ := (determination.entailment S).determined.mp m
    exact ⟨y, ⟨r,derivedFromRun r⟩, fun x hx => one x hx.1⟩
  · rintro ⟨y,⟨r,_⟩,_⟩
    exact (((determination.entailment S).complete y).mp r).1

/-- For propositions under implication, “True, therefore True” gives the consistent inference
in `equationsFromInference`. The solution is unique and its law satisfies `Derived`. -/
theorem fromTrue : ∃! y, Entailment.run Corollaries.implication y ∧ Derived y.2 :=
  (equationsFromInference _).mp ⟨(True,True),fun k => k trivial,id⟩

/-- Five comparisons with explicit data. They concern a fluid on flat space, a charge on two
homogeneous columns, a mass on the rotated charged pair, an invariant potential of bounded degree
with a kinetic term and a sourced static geometry. The orbit comparison in `Derived.common`
evaluates `massive` at frequency √3 with the mass read from the solution’s scalar field correlation. -/
structure Conditional : Prop where
  /-- The Taylor–Green vortex on flat space with unit wave numbers and amplitude decay rate a, with
  its pressure, solves the Navier–Stokes equations at viscosity ν exactly when ν = a/2. -/
  vortex : ∀ a ν, Transport.NavierStokes ν (ResolvedTransport.vortex a)
    (ResolvedTransport.pressure a) ↔ ν = a/2
  /-- Coupled Maxwell–Weyl equations on the round cylinder: at any event, two spatially constant
  columns with charges ±g and frequency ω in the constant potential a along the first frame vector
  solve them exactly when a = −g/2 and ω = −(3 + g²)/2. -/
  coupled : ∀ (g a ω t : ℝ) (x : Maxwell.Point),
    Feedback.maxwell g a ω t x ∧ Feedback.weyl g a (Feedback.plus ω) t ∧
      Feedback.weyl (-g) a (Feedback.minus ω) t ↔ a = -g/2 ∧ ω = -(3+g^2)/2
  /-- Massive dispersion relation: two real amplitudes exist with which the oppositely charged pair
  of mass m and frequency ω solves its Maxwell and Dirac equations at all events exactly when
  ω = √(1 + m²). -/
  massive : ∀ m ω, Chiral.Orbit m ω ↔ ω = Real.sqrt (1+m^2)
  /-- A potential on doublets that is SU(2)-invariant and a polynomial of degree at most four on the
  neutral real line is a + (μ/2)|z|² + (b/4)|z|⁴ for exactly one triple (a, μ, b). Its balance
  equation with the spin Laplacian is z̈ + (3/4 + μ + b|z|²)z = 0. -/
  doublet : ∀ V, Higgs.Invariant V → Higgs.Quartic V →
    ∃! p : ℝ × ℝ × ℝ, V = Higgs.potential p.1 p.2.1 p.2.2 ∧
      ∀ z acc, Higgs.balance V z acc ↔ acc + (3/4+p.2.1+p.2.2*Higgs.size z) • z = 0
  /-- At any point of the static round cylinder, Einstein's equation with cosmological constant 3H²
  and κ times the sum of three magnetic stresses as source holds exactly when H² = 1/2 and κ = 1. -/
  cylinder : ∀ p H κ,
    (∀ i j, Gravity.einsteinTensor StaticCylinder.patch H p i j =
      κ * StaticCylinder.total p i j) ↔ H^2 = 1/2 ∧ κ = 1

/-- The solution of the six steps gives all clauses of `Conditional`. -/
theorem conditional {L : Type u} {G : Type v} {S : Consequence L G}
    {y : (ℝ → Trial) × AllScales} (r : Entailment.run S y) : Conditional :=
  ⟨ResolvedTransport.viscosity_iff,Feedback.coupled determination.{0,0}.maxwell,
    Chiral.dispersion r,fun _ => Higgs.doublet,StaticCylinder.compatible⟩

#print axioms equationsFromInference
#print axioms fromTrue
#print axioms conditional
end
end Physics
