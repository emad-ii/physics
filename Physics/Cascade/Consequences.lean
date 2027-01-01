module

public import Physics.Cascade.Geometry
public import Physics.Cascade.Mass
public import Physics.Cascade.Pairing
public import Physics.Cascade.Response

@[expose] public section

/-! ## Physical consequences on the determined law -/

namespace Physics
noncomputable section
open FieldTheory.Vacuum FieldTheory.Vacuum.WeylBasis FieldTheory.Vacuum.WeylOccupation
open FieldTheory.Vacuum.FieldEvolution FieldTheory.Vacuum.ConcreteWeyl FieldTheory.Vacuum.ModeReadings
open Single hiding Report
open Dynamics.SolutionLaw Equilibrium.Heat Equilibrium.ThermalTable MeasureTheory Filter
open scoped ComplexOrder Topology
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

/-- The family whose data at every positive scale are those of z at the one real value H. -/
def sampleAt (z : AllScales) (H : ℝ) : Candidate := (fun _ => z.1 H, fun _ => z.2 H)

section
open Equilibrium.Boson
open FieldTheory.Scalar.GaussianHilbert FieldTheory.Scalar.RealGaussianHilbert FieldTheory.Scalar.FockDirectSum
open FieldTheory.Scalar.RoundClosed FieldTheory.Scalar.RoundDetermination

private theorem scalarFacts (H : ℝ) : Equilibrium.Boson.ScalarFacts (sampleAt determinedLaw H) := by
  refine ⟨fun h C hc => ?_, fun h b => ?_⟩
  · change C ∈ Observables.massiveCovariances 5 at hc
    obtain ⟨a,s,ha,hs,k⟩ := hc
    have r := link_form C s hs a⁻¹ (inv_pos.mpr ha).le (link_real C s hs a⁻¹ k)
    refine ⟨⟨_,r,fun D hd => only_form _ _ _ hd r⟩,fun D hd => ⟨completed_all _,?_,wick D⟩⟩
    obtain ⟨n,hn⟩ := live s hs
    refine ⟨n,?_⟩
    rw [hd]
    unfold covReal
    rw [k,inner_smul_right,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact mul_pos (inv_pos.mpr ha) hn
  · have id (w) : Balanced fieldEvolution w (state b.val) ↔ w = boltzmann b.val := by
      rw [classify]
      constructor
      · rintro ⟨d,⟨_,e,u⟩,_⟩
        rwa [many u]
      · intro e
        exact ⟨b.val,⟨b.property,e,rfl⟩,fun _ k => (many k.2.2).symm⟩
    refine ⟨⟨_,(id _).mpr rfl,fun w => (id w).mp⟩,?_⟩
    intro w hw
    have e := (id w).mp hw
    refine ⟨e,fun _ _ D _ => ?_⟩
    rw [e]
    exact fun f => planck D f b.property
end

open Equilibrium.Round in
private theorem heatFacts (H : ℝ) : Equilibrium.Round.HeatFacts (sampleAt determinedLaw H) :=
  ⟨fun _ _ h => parameters h, fun _ _ h f => ⟨unique_path h f, exact_solutions h f⟩,
    heat_zero, contract, fun _ _ => heat_add, strong, fun _ ht => derivative ht,
    fun _ ht => heat_equation ht⟩

/-- Work and fluctuations for the joint measurement probabilities. -/
structure Measurements (b : Temp) {ι : Type} [Fintype ι] [DecidableEq ι]
    (e : ι ↪ Mode) (g : (ι → Bool) → ℝ) : Prop extends TableFacts b.val e g where
  path : ∀ (F : (ι → Bool) → ℝ) (K : (ι → Bool) → (ι → Bool) → ℝ) i j,
    g i * K i j * Real.exp (-(b.val * Equilibrium.Work.work (levels e) F i j)) =
      Z b.val F / Z b.val (levels e) * (gibbs b.val F j * K i j)
  protocol : ∀ {K : (ι → Bool) → (ι → Bool) → ℝ}, Channel K →
    ((∀ F : (ι → Bool) → ℝ, (∑ i, ∑ j, g i * K i j *
      Real.exp (-(b.val * Equilibrium.Work.work (levels e) F i j))) =
      Z b.val F / Z b.val (levels e)) ↔ Channel (fun j i => K i j))
  response : ∀ U V : (ι → Bool) → ℝ,
    HasDerivAt (fun u => energy U (gibbs b.val (perturbed (levels e) V u)))
      (b.val * covariance U V g) 0
  cumulants : HasDerivAt (fun u => Real.log (Z u (levels e))) (-energy (levels e) g) b.val ∧
    HasDerivAt (fun u => deriv (fun t => Real.log (Z t (levels e))) u)
      (variance (levels e) g) b.val

open Single.Dimension (Pass)
open FieldTheory.RealForm FieldTheory.Scalar.RoundClosed FieldTheory.Scalar.ReflectedLieAction FieldTheory.Scalar.ReflectedFixedPoints
attribute [local instance] LieRing.ofAssociativeRing
local notation "A" => FieldAlgebra
local notation "St" => State FieldAlgebra

structure Consequences (z : AllScales) : Prop where
  /-- At every real scale D = d + 2 = 4 is the only dimension where some response is admissible,
  all admissible responses have the same vacuum fields, and one of these fields is curved (at D = 4:
  of nonconstant curvature). -/
  dimension : ∀ h d, Pass (RealContinuation.formulation h d) ↔ d + 2 = 4
  /-- D = 4 is also the only such dimension in any family of formulations that covers the reference
  comparison at a positive scale h. Covering requires the calibration at D = 2, a Weyl tensor at D =
  3, the same local solutions of Einstein’s vacuum equations at D = 4, and at least the two
  specified responses and their fields for D ≥ 5. -/
  coverage : ∀ {h C}, Equilibrium.Wide.Coverage h C → ∀ d, Pass (C d) ↔ d + 2 = 4
  /-- Local solutions of Einstein’s vacuum equations in the table have the Levi-Civita connection,
  Ricci tensor 3h² times the Lorentz metric and scalar curvature 12h². Two scales h and k share a
  solution exactly when h = ±k. Every scale has a solution of nonconstant curvature. -/
  geometry : GeometryFacts z
  /-- One point of one local solution and one scalar field correlation suffice. The curvature and
  commutator measurements agree with (k, q) exactly when k² = h² and q gives the coefficient and
  planes determined by every scalar field correlation in the table. -/
  meeting : Meeting.Exact z
  /-- Λ = 3H² is the only continuous function of the real scale that equals −3a at every H ≠ 0,
  where a is the coefficient fixed by the commutators of time displacement with the ten
  generators. -/
  continuousLambda : ∀ f, Continues f ↔ f = FieldTheory.Projections.vacuumLambda
  /-- The score on patterns of three yes/no answers, evaluated at the coefficient, is 2(1+H²)² +
  1/3. The square of time displacement on the ten generators has trace 6H², positive exactly when H
  ≠ 0. -/
  finite : ∀ H, Tree.Facts H (z.1 H).coefficient ∧ Adjoint.Facts H (z.1 H).coefficient
  /-- For each scalar field correlation in the table, a real number a is the coefficient of its
  displacement commutator exactly when Λ = 3H² = −3a. -/
  lambda : ∀ H, ∀ C ∈ (z.1 H).scalars, ∀ a,
    measuredBracket H C a ↔ FieldTheory.Projections.vacuumLambda H = -3*a
  /-- The scale zero: its table contains flat Minkowski space, and there the spinor equation taken
  at H = 0 fits no velocity law. For H ≠ 0 a curve solves it at H exactly when it solves it at
  scales K ≠ H arbitrarily near H. -/
  contraction : RealContinuation.minkowski ∈ (z.1 0).patches ∧
    (∀ H : ℝ, H ≠ 0 → SignedSpin.normal H = nearby H) ∧
    (∀ F, ¬fits (SignedSpin.normal 0) F)
  /-- Two real scales H and K have the same table, motion and thermal states exactly when H = K or
  H = −K. -/
  reflection : ∀ H K, (z.1 H,z.2 H) = (z.1 K,z.2 K) ↔ H = K ∨ H = -K
  /-- On the 32 occupation patterns of the five modes, the five signed normals square to −1,
  anticommute and reverse occupation parity. Each parity has 16 patterns. Every pattern of yes/no
  answers to the five occupation measurements fixes one state. -/
  words : Word.Facts
  /-- A complex structure on the five-mode occupation patterns that commutes with all products of
  two modes and anticommutes with the marked normal must be J = ±iΓ, where Γ is occupation parity.
  Both signs work. -/
  convention : ∀ J, Word.Compatible J ↔
    J = Complex.I • FieldTheory.Vacuum.Finite.grading 5 ∨ J = -(Complex.I • FieldTheory.Vacuum.Finite.grading 5)
  /-- Let M be the marked normal and s > 0. For J commuting with all products of two modes,
  (−wJ + mM)² = −(w² + s) holds at every real w exactly when J = ±iΓ and m² = s; the two frequencies
  w = −3/2 and −5/2 already suffice. -/
  twoLevels : Word.Spectrum
  /-- Coupling the Weyl operators D and −D by a real mass m gives the square D² + m², with levels ω²
  + m². On the scalar layer matching |ω|, a scalar field correlation in the table with pair (b, s)
  gives 1/(b(ω² + m² − 9/4)) exactly when m² = s. -/
  mass : Mass.Facts
  /-- Among spinor fields of degree at most one on the three-sphere, eight negative modes at
  frequencies −3/2 and −5/2 obey the fermion exchange relations. A combination of them is fixed by
  its values at four affinely independent points, or by one value and three orthonormal
  derivatives. -/
  affine : Affine.Facts
  /-- At a unit point, a rank-two projection splits the five modes as 3 + 2. Their integer weights
  are 6Y = (−2,−2,−2,3,3) and 3Q = (−1,−1,−1,3,0). On even occupation patterns ΣT₃²/ΣQ² = 3/8.
  Maxwell’s equations are in `Result.maxwell`. -/
  gauge : Gauge.Facts
  /-- The connection of a moving projection P with velocity X = PX + XP on ℂ⁵: A = [P, X] is the
  unique solution of X + [A, P] = 0 with no block inside P or 1 − P. For two velocities X and Y its
  curvature is [X, Y]. -/
  connection : Connection.Facts
  /-- Along the phases that preserve their plane, the five modes recover their amplitudes at a point
  exactly at multiples of t = 4π/3. The three complementary modes then carry a power of the cube
  root of unity ω₃. -/
  clock : Clock.Facts
  /-- Each occupation pattern of the five modes has three labels of its own parity, giving 96 pairs.
  Each label has three bits and contains one or two ones. A flip preserves the pairing exactly when
  it reverses all three label bits for an odd number of slot flips and leaves them unchanged for an
  even number. -/
  grade : Grade.Facts
  /-- Linear response of occupations at positive temperature, with P the rank-two projection of a
  unit point: i times the thermal commutator of the count on P and the count on 1 − P at time t is A
  sin t, with A = (17/18)(f(3/2) − f(5/2)) > 0 and f(ω) = 1/(1 + e^{βω}). -/
  occupationResponse : ∀ H, Response.Facts (z.2 H)
  /-- Mass shift and temperature on the neutral line N and the charged line P − N at a unit point:
  scalar precisions b(s+2) and b(s+8/3), whose ratio gives s for b, s > 0. The mean occupations
  decrease strictly in β and recover the Fermi–Dirac values at 3/2 and 5/2. -/
  readout : ∀ H, Response.Readout (z.2 H)
  /-- The charge matrix Q(z) at a unit point z determines z by an explicit formula, so distinct unit
  points have distinct charge matrices. The inner product of two unit points is one third of a trace
  formed from their matrices. -/
  position : Position.Facts
  /-- For the return matrix Z at t = 4π/3 on the two triplets at gap 5/2, averaging 1, Z and Z²
  projects onto the triplet within the five modes. Replacing Z by Z² gives the same projection. -/
  triplet : Clock.average Clock.highReturn = Clock.triplet ∧
    Clock.average (Clock.highReturn ^ 2) = Clock.triplet
  /-- A connected, cyclic, antisymmetric, weight-conserving coupling of uniform strength, nonzero on
  some three operators, exists exactly for three moving and five fixed slots. Its 48 occupation
  patterns form three copies of the 16 even patterns on five slots. The three copies of 10 ⊕ 5̄ ⊕ 1
  ⊕ 1 are in `Result.kernel`. -/
  families : Family.Facts
  /-- On eight-mode occupation patterns the products of two of the 16 mode operators close under
  commutation as in so(16). Their invariant forms agree up to a scalar for each parity. The form
  fixes the bracket of two occupation patterns. -/
  closure : Closure.Facts 8
  /-- Two integer clocks on the 240 roots of the E₈ lattice (112 + 128): level K and count J, with
  ω₃^(K+q) = ω₃^J for the charge q; K and the pair (K, J) mod 3 have listed multiplicities, eight
  zero vectors included. Over three lattice vectors summing to zero, K and q sum to zero and J to
  zero mod 3. -/
  turns : TwoClocks.Statement
  /-- The E₈ roots with equal colour entries and equal weak entries are exactly the differences of
  two distinct vectors among six fixed ones. On the difference of the i-th and j-th vector, K and 6Y
  are the differences of the i-th and j-th entries of (−5, 1, 4, 0, 0, 0) and (1, −5, 1, 1, 1,
  1). -/
  centralizer : Pairing.Restriction
  /-- Each scalar field correlation in the table fixes exactly one positive pair (b, s). In the 3×3
  identities of the neutral pairing, let P = diag(0, 1, 0). For S S† = 1 − P the squared strengths
  are 0, 1, 2 with multiplicities 51, 20, 10, and s fixes the normalization. -/
  pairing : ∀ H, ∀ C ∈ (z.1 H).scalars, ∃! p : Cal × Cal,
    Equilibrium.Round.readsPair C p ∧ Pairing.Statement p.2.val
  /-- Multiplying the frame and connection by a real r ≠ 0 carries the local solutions of Einstein’s
  vacuum equations at scale h exactly onto those at scale rh. Curvature and coefficient are
  multiplied by r². -/
  rescaling : Scale.Transport z
  /-- Fix a local geometry v and positive parameters p = (b, s). It solves the vacuum equations at
  some real scale exactly when there is a unique pair of a scale h ≥ 0 and a scalar field
  correlation such that v and the correlation both belong to the table at h and the correlation
  gives p. -/
  coordinates : ∀ v (p : Cal × Cal), (∃ h, vacuumAt h v) ↔
    ∃! y : {h : ℝ // 0 ≤ h} × Cov, v ∈ (z.1 y.1.val).patches ∧
      y.2 ∈ (z.1 y.1.val).scalars ∧ Equilibrium.Round.readsPair y.2 p
  /-- In the signed form of the table, let n have square 1 and let u, v be orthogonal to n. The
  displacements by h along u and v act on each scalar field correlation, and their commutator is the
  generator in the plane (u, v) times the coefficient of the table. -/
  displacement : ∀ h, ∀ C ∈ (z.1 h).scalars, ∀ n u v : Vec,
    polarized (z.1 h).pair n n = 1 → polarized (z.1 h).pair n u = 0 →
    polarized (z.1 h).pair n v = 0 → ∃ X Y : Alg 5,
      realizes C (fromSeed (z.1 h).pair h u n) X ∧
      realizes C (fromSeed (z.1 h).pair h v n) Y ∧
      realizes C (fromSeed (z.1 h).pair (z.1 h).coefficient u v) ⁅X,Y⁆
  /-- The generator read from the planes of the table is the Weyl operator D on the unit
  three-sphere, at every scale. -/
  spin : ∀ h, PlaneRead.generator (z.1 h).planes = dirac
  /-- The Weyl equation: a spinor curve solves the geometric Cauchy equation at scales K ≠ h
  arbitrarily near h exactly when it follows the velocity read from the planes, u′ = −iDu, for
  conformal time in (−π/2, π/2). -/
  solutions : ∀ h u, nearby h u ↔ ∀ t : FrameBoost.Transport.strip,
    HasDerivAt u (PlaneRead.read (z.1 h).planes t (u t.val)) t.val
  /-- D² = K + 9/4 for the Weyl operator D on the unit three-sphere, where K is half the sum of the
  squared differences of its three first-order terms. -/
  kinetic : Kinetic.K + (9/4:ℂ) • (1:FrameBoost.Op) = dirac ^ 2
  /-- Every spin mode in layer n has frequency ω = −(n + 3/2) or ω = n + 1/2, the two roots of its
  quadratic equation. The 240 lattice roots are in `turns`. -/
  roots : ∀ k : Mode, omega k = -((k.1:ℝ)+3/2) ∨ omega k = (k.1:ℝ)+1/2
  /-- Every mode has |ω| = n + 3/2 for some n ≥ 0, and the kinetic operator K acts on it as n(n+3),
  an eigenvalue of the Laplacian on the unit four-sphere. -/
  spectrum : ∀ k : Mode, ∃ n : ℕ, |omega k| = (n:ℝ)+3/2 ∧
    Kinetic.K (coreMode k) = (FieldTheory.Scalar.RoundEigenvalues.lambda 5 n:ℂ) • coreMode k ∧
    ∃ i : FieldTheory.Scalar.RoundBasis.Mode 5,
      FieldTheory.Scalar.RoundBasis.eigenvalue i = FieldTheory.Scalar.RoundEigenvalues.lambda 5 n
  /-- Every level occurs: for each n ≥ 0 some mode has frequency ω = −(n + 3/2). -/
  realized : ∀ n : ℕ, ∃ k, omega k = -((n:ℝ)+3/2)
  /-- The sign after a full turn: at every scale, motion by time 2π sends each mode operator to its
  negative. -/
  parity : ∀ h k, (z.2 h).flow (2 * Real.pi) (algebraMode k) = -algebraMode k
  /-- At every scale the motion has period 4π: the flow at time t + 4π equals the flow at time t. -/
  period : ∀ h t, (z.2 h).flow (t + 4 * Real.pi) = (z.2 h).flow t
  /-- No positive time shorter than 4π returns the motion to its start, so with `period` the least
  period is 4π. -/
  least : ∀ h s, 0 < s → (z.2 h).flow s = (z.2 h).flow 0 → 4 * Real.pi ≤ s
  /-- In the determined dimension, the gauge anomaly has order three: a generator decouples exactly
  when every cubic trace with it vanishes. The cancellation on the matter charges is
  `Result.cartan`. -/
  anomaly : ∀ h d, Pass (RealContinuation.formulation h d) → ∀ {ι L : Type} [Fintype ι] [DecidableEq ι]
    (T : L → Matrix ι ι ℂ) x, Equilibrium.Anomaly.order (d+2) = 3 ∧
    (Equilibrium.Anomaly.Decouples (d+2) T x ↔ ∀ y w, Equilibrium.Anomaly.cubicTrace (T x) (T y) (T w) = 0)
  /-- Each scalar field correlation has a unique reflected form B with creation and annihilation on
  Fock space. At b > 0, normalized counts with p(n+1) = e^(−bx) p(n), x = B(f,f) > 0, follow the
  Bose law with mean 1/(eᵇˣ − 1). -/
  scalar : ∀ H, Equilibrium.Boson.ScalarFacts (sampleAt z H)
  /-- On the unit four-sphere, each scalar field correlation fixes its two positive parameters and
  the closed Laplacian. For each initial field the heat semigroup gives the unique solution of the
  heat equation for t ≥ 0. -/
  heat : ∀ H, Equilibrium.Round.HeatFacts (sampleAt z H)
  /-- Heisenberg's equation: for observables x built from finitely many modes, d/dt αₜ(x) = i[E,
  αₜ(x)] with the energy operator E = Σ |ωᵢ| nᵢ over those modes. -/
  generator : ∀ h {s : Finset Mode} {x : A}, x ∈ observables s → ∀ t : ℝ,
    HasDerivAt (fun r => (z.2 h).flow r x)
      (Complex.I • (localH s * (z.2 h).flow t x - (z.2 h).flow t x * localH s)) t
  /-- Kubo's first-order formula, for b > 0 and continuous f: conjugating αₜ(X) by exp(isB), B = ∫₀ᵗ
  f(u) αᵤ(Z) du, changes its thermal mean with s-derivative i ∫₀ᵗ f(u) ⟨[Z, αₜ₋ᵤ(X)]⟩ du at
  s = 0. -/
  response : ∀ h (b : Temp) (Z X : A) {f : ℝ → ℝ}, Continuous f → ∀ t : ℝ,
    HasDerivAt (fun s => (z.2 h).family b
      (pulse (impulse (z.2 h).flow Z f t) ((z.2 h).flow t X) s))
      (Complex.I * ∫ u in (0:ℝ)..t, (f u : ℂ) *
        Equilibrium.Heat.kernel (z.2 h).flow ((z.2 h).family b) Z X (t-u)) 0
  /-- Heat capacity of finitely many modes at T > 0: the thermal mean energy U satisfies
  dU/dT = Var(E)/T². -/
  capacity : ∀ h {ι : Type} [Fintype ι] [DecidableEq ι] (e : ι ↪ Mode)
    (p : ℝ → (ι → Bool) → ℝ),
    (∀ t (ht : 0 < t), p t = table ((z.2 h).family ⟨t⁻¹,inv_pos.mpr ht⟩) e) →
    ∀ {T : ℝ}, 0 < T → HasDerivAt (fun t => energy (levels e) (p t))
      (variance (levels e) (p T) / T^2) T
  /-- First law for finite Gibbs tables: at a time where b = 1/T > 0 and both b and the levels Eᵢ
  are differentiable in time, dU = T dS + Σ pᵢ dEᵢ. -/
  differential : ∀ {ι : Type} [Fintype ι] [Nonempty ι] {B : ℝ → ℝ} {L : ℝ → ι → ℝ}
    {t r : ℝ} {v : ι → ℝ}, HasDerivAt B r t →
    (∀ i, HasDerivAt (fun s => L s i) (v i) t) → 0 < B t →
    deriv (fun s => energy (L s) (gibbs (B s) (L s))) t =
      (B t)⁻¹ * deriv (fun s => entropy (gibbs (B s) (L s))) t +
      energy v (gibbs (B t) (L t))
  /-- A family of automorphisms αₛ of the field algebra multiplies the field operator of every
  stationary spinor of the law's evolution by that spinor's phase e^(−iνs) exactly when it is the
  law's motion. -/
  flow : ∀ h α, HeatFlow (z.1 h).report.1 α ↔ α = (z.2 h).flow
  /-- For each b = 1/T > 0 a state satisfies the KMS condition for the motion exactly when it is the
  law's thermal state at b. -/
  states : ∀ h (b : Temp) φ, KMS (z.2 h).flow b.val φ ↔ φ = (z.2 h).family b
  /-- Equilibrium without a given temperature: a state is balanced for the motion with a strictly
  decreasing weight w, w(μ+ν) = w(μ)w(ν), exactly when it is the thermal state of one unique b > 0
  and w(ν) = e^(−bν). -/
  intrinsic : ∀ h w φ, Balanced (z.2 h).flow w φ ↔
    ∃! b : Temp, w = boltzmann b.val ∧ φ = (z.2 h).family b
  /-- The canonical anticommutation relations of the lowering operators: aᵢaⱼ = −aⱼaᵢ and aᵢaⱼ* +
  aⱼ*aᵢ = δᵢⱼ. At i = j they give the exclusion principle aᵢ² = 0. -/
  car : Exchange Equilibrium.Heat.lower
  /-- Odds qᵢ ≥ 0 assigned to all modes fix exactly one normalized state with φ(x aᵢ) = qᵢ φ(aᵢ x)
  for every mode i and observable x. -/
  schedules : ∀ q : Mode → ℝ, (∀ i, 0 ≤ q i) → ∃! φ, Fits q φ
  /-- The mean occupation of any single mode determines the temperature: different b > 0 give
  different occupations. The relation T = H/2π is in `Result.freeFall`. -/
  temperature : ∀ h i, Function.Injective (fun b => (z.2 h).family b (Equilibrium.Heat.number i))
  /-- As T → 0 (b → ∞) the thermal mean of every observable tends to its value in the vacuum state
  of the law's report. -/
  coldLimit : ∀ h x, Tendsto (fun b => (z.2 h).family b x) atTop
    (𝓝 ((z.1 h).report.2.1 x))
  /-- A state is a normalized trace exactly when it is the limit of the thermal states on every
  observable as b → 0⁺ (T → ∞). -/
  hotLimit : ∀ h φ, TraceLaw φ ↔ ∀ x, Tendsto (fun b => (z.2 h).family b x) atBot (𝓝 (φ x))
  /-- The field algebra has exactly one normalized trace, a state with φ(1) = 1 and φ(xy) = φ(yx);
  by `hotLimit` it is the limit of infinite temperature. -/
  uniqueTrace : ∃! φ, TraceLaw φ
  /-- Fermi–Dirac law: at b = 1/T > 0 the mean occupation of mode i is 1/(1 + e^(b|ωᵢ|)). The field
  equations are in `solutions` (Weyl), `geometry` (Einstein) and `Result.maxwell`. -/
  fields : ∀ h (b : Temp) i, (z.2 h).family b (Equilibrium.Heat.number i) = (fermi b.val i : ℂ)
  /-- For finitely many distinct modes the joint occupation events are nonzero projections, mutually
  orthogonal and summing to 1, so every normalized state gives them a probability table. -/
  measurement : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (e : ι ↪ Mode),
    (∀ n, IsStarProjection (block e n) ∧ block e n ≠ 0) ∧
    (∀ m n, m ≠ n → block e m * block e n = 0) ∧ (∑ n, block e n) = 1 ∧
    (∀ φ : St, φ 1 = 1 → Prob (table φ e))
  /-- Thermal occupation tables of finitely many modes at b > 0 are Gibbs tables. They satisfy the
  second law (a stochastic map never raises the free energy exactly when it preserves the table),
  Crooks' identity, fluctuation and Bayes identities, and Jarzynski's equality for all final
  energies exactly when the map is doubly stochastic. -/
  finiteTables : ∀ h (b : Temp) {ι : Type} [Fintype ι] [DecidableEq ι] (e : ι ↪ Mode),
    Measurements b e (table ((z.2 h).family b) e)
  /-- On m modes the vacuum gives the empty configuration probability 1 and all others 0, while the
  trace gives each of the 2ᵐ configurations probability 1/2ᵐ. -/
  extremes : ∀ h {ι : Type} [Fintype ι] [DecidableEq ι] (e : ι ↪ Mode) n,
    ((z.1 h).report.2.1 (block e n) = if n = (fun _ => false) then 1 else 0) ∧
    (∀ φ, TraceLaw φ → table φ e n = 1 / (2:ℝ)^Fintype.card ι)
  /-- Zeroth law, for a mode's Fermi–Dirac occupation: mixing in any share s > 0 of the occupation
  at inverse temperature d leaves the occupation at inverse temperature b unchanged exactly when
  b = d. -/
  zeroth : ∀ i b d s, 0 < s →
    ((1-s)*fermi b i + s*fermi d i = fermi b i ↔ b = d)
  /-- Partial swap of two copies of a finite system with the same energy levels: mixing a joint
  table with its swapped copy mixes the two marginals and conserves the sum of their mean energies.
  The anticommutation relations are in `car`. -/
  exchange : ∀ {ι : Type} [Fintype ι] s (E : ι → ℝ) J,
    (left (swapMix s J) = mix s (left J) (right J) ∧
     right (swapMix s J) = mix s (right J) (left J)) ∧
     energy E (left (swapMix s J)) + energy E (right (swapMix s J)) =
       energy E (left J) + energy E (right J)
  /-- A mode starting from any occupation p ≥ 0 has positive occupation after every nonempty finite
  list of contacts with shares 0 < s ≤ 1 at positive temperature. -/
  finiteWarm : ∀ i p, 0 ≤ p → ∀ l, l ≠ [] → 0 < after i p l
  /-- Two finite systems whose energies add have independent Gibbs tables: at the same b the joint
  probability is the product of the two. -/
  composition : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] b (E : ι → ℝ) (F : κ → ℝ) i j,
    gibbs b (fun x : ι × κ => E x.1 + F x.2) (i,j) = gibbs b E i * gibbs b F j
  /-- Successive Bayes updates combine: from a table with positive probabilities, updating by a
  positive likelihood l and then by w equals one update by the product l·w on the remaining
  cells. -/
  update : ∀ {ι κ δ : Type} [Fintype ι] [Fintype κ] [Nonempty κ] [Fintype δ]
    (r : κ ↪ ι) g l, Full g → (∀ j, 0 < l j) → ∀ (u : δ ↪ κ) w,
    posterior (posterior g r l) u w = posterior g (u.trans r) (fun j => l (u j)*w j)

theorem physical : Consequences determinedLaw where
  dimension := Physics.RealContinuation.dimensionCriterion
  coverage := by intro h C cover d; rw [Equilibrium.Wide.dimension cover d]; omega
  geometry := Physics.geometryFacts
  meeting := Physics.Meeting.exact_reading
  continuousLambda := Physics.continues_iff
  finite := fun H => ⟨Physics.Tree.facts H _ rfl, Physics.Adjoint.facts H _ rfl⟩
  lambda := by
    intro H C hc a
    rw [Physics.bracket_iff H C hc, FieldTheory.Projections.lambda_from_displacement,
      mul_right_inj' (show (-3:ℝ) ≠ 0 by norm_num)]
    exact eq_comm
  contraction := by
    refine ⟨?_,fun H h => ?_, Physics.SignedSpin.normal_zero⟩
    · change einstein ground (-((0:ℝ)^2)) _
      simpa using Physics.RealContinuation.flat
    · rw [Physics.nearby_solution H ⟨1,one_pos⟩, Physics.SignedSpin.normal_iff h ⟨1,one_pos⟩]
  reflection := by
    intro H K
    rw [← sq_eq_sq_iff_eq_or_eq_neg]
    constructor
    · intro e
      exact neg_injective (congrArg (fun p : Equilibrium.Law × Profile => p.1.coefficient) e)
    · intro e
      simp only [determinedLaw, atScale, e]
  words := Physics.Word.facts
  convention := Physics.Word.convention
  twoLevels := Physics.Word.spectrum
  mass := Physics.Mass.facts
  affine := Physics.Affine.facts
  gauge := Physics.Gauge.facts
  connection := Physics.Connection.facts
  clock := Physics.Clock.facts
  grade := Physics.Grade.facts
  occupationResponse := fun _ => Physics.Response.facts Physics.Affine.facts Physics.Gauge.facts
  readout := fun _ => Physics.Response.readout Physics.Affine.facts Physics.Gauge.facts
  position := Physics.Position.facts Physics.Gauge.facts
  triplet := Physics.Clock.recover Physics.Clock.facts Physics.Grade.facts
  families := Physics.Family.facts
  closure := Physics.Closure.facts rfl
  turns := Physics.TwoClocks.proved Physics.Clock.facts Physics.Grade.facts
  centralizer := Physics.Pairing.restriction
  pairing := by
    intro H C hc
    obtain ⟨p,hp,unique⟩ := (Equilibrium.Round.parameters (C := C) hc).1
    exact ⟨p,⟨hp,Physics.Pairing.proved p.2.property⟩,fun q hq => unique q hq.1⟩
  rescaling := Physics.Scale.transport
  coordinates := by
    intro v p
    constructor
    · rintro ⟨h, hv⟩
      let C : Cov := ((p.1.val⁻¹ : ℝ) : ℂ) • massiveResolvent p.2.val p.2.property
      have hp : Equilibrium.Round.presents C p := fun _ => rfl
      have ok := (Physics.geometryFacts.fields h v).mpr hv
      have ok' : v ∈ (atScale |h|).patches := by
        change einstein ground (-(|h|^2)) v
        rw [sq_abs]
        exact ok
      refine ⟨(⟨|h|,abs_nonneg _⟩,C), ⟨ok', ⟨_, _, p.1.property, p.2.property, hp⟩,
        (Equilibrium.Round.probes_exact hp p).mpr rfl⟩, ?_⟩
      rintro ⟨k,D⟩ ⟨hk,hd,e⟩
      have eq := ((Equilibrium.Round.parameters hd).2.1 p).mp e
      have ke := abs_eq_abs.mpr ((Physics.geometryFacts.shared k.val h).mp ⟨v,hk,ok⟩)
      rw [abs_of_nonneg k.property] at ke
      exact Prod.ext (Subtype.ext ke)
        (ContinuousLinearMap.ext fun f => (eq f).trans (hp f).symm)
    · rintro ⟨y, ⟨hv, _⟩, _⟩
      exact ⟨y.1.val, (Physics.geometryFacts.fields y.1.val v).mp hv⟩
  displacement := by
    intro h C hc n u v hn hu hv
    change polarized ground n n = 1 at hn
    change polarized ground n u = 0 at hu
    change polarized ground n v = 0 at hv
    rw [signed_chart] at hn hu hv
    change ∃ X Y : Alg 5, realizes C (fromSeed ground h u n) X ∧
      realizes C (fromSeed ground h v n) Y ∧ realizes C (fromSeed ground (-(h^2)) u v) ⁅X,Y⁆
    simp only [from_ground]
    refine ⟨_,_,measuredZ C hc _ _ _,measuredZ C hc _ _ _,?_⟩
    rw [bracketZ _ _ _ _ hn hu hv]
    exact measuredZ C hc _ _ _
  spin := fun _ => Physics.PlaneRead.direct
  solutions := by
    intro h u
    change nearby h u ↔ ∀ t : FrameBoost.Transport.strip,
      HasDerivAt u (PlaneRead.read standard t (u t.val)) t.val
    rw [Physics.PlaneRead.read_standard, Physics.nearby_solution h ⟨1,one_pos⟩]
    exact Dynamics.SolutionLaw.transport _ u
  kinetic := Physics.Kinetic.gap
  roots := Physics.Frequency.roots
  spectrum := Physics.Frequency.levels
  realized := Physics.Frequency.attained
  parity := fun _ => Physics.Frequency.parity
  period := fun _ => Physics.Frequency.full
  least := fun _ => Physics.Frequency.least
  anomaly := by
    intro h d pass _ _ _ _ T x
    rw [(Physics.RealContinuation.dimensionCriterion h d).mp pass]
    exact ⟨rfl,Equilibrium.Anomaly.at_four T x⟩
  scalar := scalarFacts
  heat := heatFacts
  generator := by
    intro h s x hx t
    have hf := ((Equilibrium.complete ⟨1,one_pos⟩ Equilibrium.answer).mpr rfl).1
    exact heisenberg hf ((flow_iff hf fieldEvolution).mpr rfl) hx t
  response := fun _ b Z X _ hf t => Equilibrium.Heat.response (fixed b.property) Z X hf t
  capacity := by
    intro h ι _ _ e p matchesTable T ht
    have eq (t : ℝ) (hp : 0 < t) : p t = gibbs t⁻¹ (levels e) :=
      (matchesTable t hp).trans (table_eq e t⁻¹)
    rw [eq T ht]
    apply (heat_capacity ht (levels e)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds ht] with t hp
    exact congrArg (energy (levels e)) (eq t hp)
  differential := fun b e h => first_law b e h
  flow := fun _ => flow_iff ((Equilibrium.complete ⟨1,one_pos⟩ Equilibrium.answer).mpr rfl).1
  states := fun _ b => kms_iff b.property
  intrinsic := by
    intro h w φ
    change Balanced fieldEvolution w φ ↔
      ∃! b : Temp, w = boltzmann b.val ∧ φ = state b.val
    rw [classify]
    constructor
    · rintro ⟨b,⟨hb,hb'⟩,one⟩
      exact ⟨⟨b,hb⟩,hb',fun c hc => Subtype.ext (one _ ⟨c.property,hc⟩)⟩
    · rintro ⟨b,hb,one⟩
      exact ⟨b.val,⟨b.property,hb⟩,fun c hc => congrArg Subtype.val (one ⟨c,hc.1⟩ hc.2)⟩
  car := Equilibrium.Heat.exchange
  schedules := schedule
  temperature := fun _ i _ _ e => Subtype.ext (separated i e)
  coldLimit := fun _ => cold_end
  hotLimit := by
    intro h φ
    rw [endpoint]
    apply forall_congr'
    intro x
    exact (tendsto_comp_coe_Ioi_atBot (a := (0:ℝ)) (f := fun b => state b x)
      (l := 𝓝 (φ x))).symm
  uniqueTrace := ⟨state 0,(trace_iff _).mpr rfl,fun φ => (trace_iff φ).mp⟩
  fields := fun _ b => occupation b.val
  measurement := fun e => ⟨fun n => ⟨block_proj e n,block_nonzero e n⟩,
    fun _ _ hn => disjoint e hn,exhaustive e,prob_any e⟩
  finiteTables := by
    intro _ b _ _ _ e
    change Measurements b e (table (state b.val) e)
    have q := table_facts e b
    refine ⟨q, ?_, ?_, ?_, ?_⟩ <;> rw [q.gibbsLaw]
    · exact fun F K i j => Equilibrium.Work.crooks b.val (levels e) F K i j
    · intro K hk
      exact Equilibrium.Work.protocol_iff b.property (levels e) hk
    · exact fun _ _ => static_response _ _ _ _
    · exact ⟨log_partition _ _, partition_curvature _ _⟩
  extremes := by
    intro h ι _ _ e n
    refine ⟨cold_block e n,fun φ hp => ?_⟩
    rw [(trace_iff φ).mp hp,uniform]
  zeroth := same_gap
  exchange := fun s E J => ⟨Equilibrium.ThermalTable.exchange s J,balance_joint s E J⟩
  finiteWarm := fun i _ hp l => (finite_contact i hp l).2
  composition := product_law
  update := fun r _ _ hg hl => successive r hg hl

end
end Physics
