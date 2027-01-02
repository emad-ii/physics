module

import Lean
public import Solution
public import Cascade
public import Limits.All

@[expose] public section

open Physics Single Equilibrium.Heat Foundation.Root
universe u v

section
open Physics.Comparison
variable {R X Y Z : Type*} {A : R → Prop} {read : R → X → Y} {r s : R}

example (h : Exact A read r) (a : A s) :
    ∃! d : Set.range (read s) → Y, ∀ x, d ⟨read s x,x,rfl⟩ = read r x :=
  h.recover a

example (h : Exact A read r) (g : X → Z) :
    (∀ s, A s → Factors (read s) g) ↔ Factors (read r) g :=
  h.universal g

example (h : Exact A read r) (a : ¬A s) :
    Exact (fun t => A t ∨ t = s) read r ↔ Factors (read s) (read r) := by
  rw [h.enlarge (fun _ ht => Or.inl ht)]
  refine ⟨fun k => k s (.inr rfl) a,fun k t ht no => ?_⟩
  obtain rfl := ht.resolve_left no
  exact k

end

open Physics.RadialComparison in
example : ¬∀ m, good m → Physics.Comparison.Factors (read m) (fun k => k = 2) := by
  intro h
  have e := (common_iff _).mp h 2 3 le_rfl (by decide)
  exact (by decide : (2 : ℕ) ≠ 3) (e.mp rfl).symm

example {L : Type u} {G : Type v} {S : Consequence L G} (m : S.MU) (H : ℝ) (x : Trial)
    (fields : x .fields = values H .fields) (ops : x .operators = values H .operators) :
    Physics.Comparison.step S H .planes x ↔ x .planes = (-(H^2),Single.standard) := by
  apply Physics.Comparison.universalStep m H .planes x
  rintro j (rfl | rfl)
  · exact fields
  · exact ops

example {L : Type u} {G : Type v} (S : Palomar.Consequence L G)
    (h : Palomar.Cal) (n p C g) :
    Palomar.relations S h.val n p C g ↔
      ∃! z, z ∈ Palomar.physicalModels S ∧ ∃! r, (z.1 h).covers n p C g r :=
  Physics.Cascade.uniqueCompletion S h n p C g

example {L : Type u} {G : Type v} (S : Palomar.Consequence L G) (h : Palomar.Cal) :
    ((∃ n p C g, Palomar.relations S h.val n p C g) ↔ S.MU) ∧
      (S.MU ↔ ∃! z, z ∈ Palomar.physicalModels S) :=
  Physics.Cascade.existence S h

section
variable {L : Type u} {G : Type v} (S : Consequence L G)

example (h : ℝ) (i : Physics.Node) (x : Trial) :
    Physics.Comparison.step S h i x ↔ Entailment.step (source S) h i x :=
  Physics.Comparison.step_iff S h i x

example (y : (ℝ → Trial) × AllScales) :
    Physics.Comparison.run S y ↔ S.MU ∧ y = (values,determinedLaw) :=
  Physics.Comparison.complete S y

example (z : Candidate) :
    z ∈ physicalModels S ↔ ∃! y, Physics.Comparison.run S y ∧ z = Physics.Comparison.positive y.2 :=
  Physics.Comparison.models_iff S z

example (d : ℕ) (A : ScoreComparison.Lift (d+3)) :
    Physics.Comparison.Exact (fun _ => True) ScoreComparison.record A ↔ ScoreComparison.anti A :=
  ScoreComparison.exact_anti A

example (H : ℝ) (n : ℕ) :
    (∃ r, Physics.Comparison.Exact (Uniform.uniform n H).admissible (Uniform.uniform n H).vacuum r ∧
      Physics.Comparison.Informative ((Uniform.uniform n H).vacuum r)) ↔ n+1 = 4 :=
  Uniform.exactVacuum H n

example (p : Single.Mat × Single.Mat) (C : Cov) :
    ScalarRecovery.accepts p C ↔ ScalarTest p C :=
  ScalarRecovery.accepts_iff p C

end

example {L : Type u} {G : Type v} (S : Consequence L G) :
    S.MU ↔ ∃! y, Physics.Comparison.run S y ∧ Derived y.2 := by
  simp only [Physics.Comparison.run_iff]
  exact Physics.equationsFromInference S

example (H : ℝ) (n : ℕ) : Single.Dimension.Pass (Uniform.uniform n H) ↔ n + 1 = 4 :=
  Uniform.uniform_only_four H n

example (H : ℝ) (r) : (Uniform.uniform 3 H).admissible r ↔
    (Physics.RealContinuation.fourDimensional H).admissible r :=
  (Uniform.atFour H r.1 r.2).trans (Physics.Axes.matched H _ _).symm

example {L : Type u} {G : Type v} (S : Consequence L G) (h : S.MU) (y) :
    Entailment.run S y ↔ y = (values,determinedLaw) := Corollaries.solution S h y

example {L : Type u} {G : Type v} (S : Consequence L G) :
    S.MU ↔ ∃! y, Entailment.run S y ∧ Extended y.2 := extendedFromInference S

example : ∃! law : Palomar.Candidate, ∀ (L : Type u) (G : Type v)
    (S : Palomar.Consequence L G) (z : Palomar.Candidate),
    z ∈ Palomar.physicalModels S ↔
      (∃ context sentence, S.consistent context ∧ S.valid context sentence) ∧ z = law :=
  Physics.oneLaw.{u,v}

example : ∃! law : Candidate, ∀ (L : Type u) (G : Type v)
    (S : Consequence L G) (z : Candidate), z ∈ physicalModels S ↔ S.MU ∧ z = law :=
  Palomar.oneLaw_iff.{u,v}.mp Physics.oneLaw.{u,v}

example (z : AllScales) : z ∈ models raw ↔ z = determinedLaw :=
  Physics.determination.{0,0}.direct.answer z

example {L : Type u} {G : Type v} (S : Consequence L G) :
    Determination (source S) (rows S) ↔ ∃ x : G × L, S.consistent x.1 ∧ S.valid x.1 x.2 :=
  (Physics.determination.{u,v}.systems S).1

example : ∃! law : Candidate, ∀ (L : Type u) (G : Type v)
    (S : Consequence L G) (z : Candidate), z ∈ physicalModels S ↔ S.MU ∧ z = law :=
  Physics.determination.{u,v}.oneLaw

example : ∃! law : AllScales, ∀ (L : Type u) (G : Type v)
    (S : Consequence L G) (z : AllScales), z ∈ models (rows S) ↔ S.MU ∧ z = law :=
  Physics.determination.{u,v}.continuedLaw

example {L : Type u} {G : Type v} (S : Consequence L G) (m : S.MU) :
    ∃! y, Physics.Entailment.run S y :=
  (Physics.determination.{u,v}.entailment S).determined.mp m

example {L : Type u} {G : Type v} (S : Consequence L G) (y) :
    Physics.Entailment.run S y ↔ S.MU ∧ y = (values, determinedLaw) :=
  (Physics.determination.{u,v}.entailment S).complete y

open Physics.RealContinuation in
example (h : ℝ) (d : ℕ) :
    (∃! V, realized (formulation h d) V ∧ V.Nonempty ∧ Vᶜ.Nonempty) ↔ d + 2 = 4 :=
  Physics.determination.{0,0}.informative h d

open FieldTheory.Projections in
example (h : ℝ) : vacuumLambda h = 3*h^2 ∧ vacuumLambda h = -3 * displacementCoefficient h ∧
    (0 < vacuumLambda h ↔ h ≠ 0) :=
  ⟨rfl,lambda_from_displacement h,(Physics.determination.{0,0}.intrinsic h).lambda⟩

example {L : Type u} {G : Type v} (S : Consequence L G) (h : ℝ) (p : Single.Mat × Single.Mat) :
    InferenceOpening.matchesScores (Equilibrium.Context.patterns S 5) p →
      ∀ i j, tangentMetric p i j = FieldTheory.Cartan.lorentzMetric i j :=
  (Physics.determination.{u,v}.continuation S h).tangent p

example (U V : Gauge.Two) :
    (∃ v : Gauge.Pair, v ≠ 0 ∧ EightEvent.visible U v = EightEvent.visible V v) ↔ (U - V).det = 0 :=
  Physics.determination.{0,0}.events.separation U V

example {L : Type u} {G : Type v} (S : Consequence L G) (h : ℝ) :
    (∃ n p C g r a, geometric S h n p C g r a) ↔ S.MU ∧ h ≠ 0 :=
  Physics.determination.{u,v}.domain S h

section Electromagnetism
open Physics.Maxwell

example (e b et bt : Fin 3 → ℝ) (de db : Fin 3 → Fin 3 → ℝ) (ρ : ℝ) (j : Fin 3 → ℝ) :
    Equation (Maxwell.pair e b) (Maxwell.pair et bt)
      (fun i => Maxwell.pair (de i) (db i)) ρ (Maxwell.pair j 0) ↔
      div de = ρ ∧ div db = 0 ∧ et = curl b db - j ∧ bt = -curl e de :=
  Physics.determination.{0,0}.maxwell.real e b et bt de db ρ j

example (z dt : Fin 3 → ℂ) (d : Fin 3 → Fin 3 → ℂ) (ρ : ℂ) (j : Fin 3 → ℂ) :
    Equation z dt d ρ j ↔ div d = ρ ∧ Complex.I • dt = curl z d - Complex.I • j :=
  Physics.determination.{0,0}.maxwell.source z dt d ρ j

example : Maxwell.Balance := Physics.determination.{0,0}.maxwell.poynting

example (M : Gauge.Five) :
    (∃! F, Radiation.solves (Radiation.source M) F) ↔ M.trace = 0 :=
  Physics.determination.{0,0}.radiation.unique M

example (y : Fin 4 → Fin 6 → ℂ) : ∃! M : Gauge.Five, M.trace = 0 ∧ Radiation.readout M = y :=
  Physics.determination.{0,0}.sampling.complete y

end Electromagnetism

example (H T : ℝ) : FreeFall.Temperature H T ↔ 0 < H ∧ T = H/(2*Real.pi) :=
  Physics.determination.{0,0}.freeFall.temperature H T

section
variable {L : Type u} {G : Type v} {S : Consequence L G} {y : (ℝ → Trial) × AllScales}

private theorem consequences (r : Physics.Comparison.run S y) : Consequences y.2 :=
  (Physics.derivedFromRun ((Physics.Comparison.run_iff S y).mp r)).base

variable (r : Physics.Comparison.run S y)
include r

example (h : ℝ) (v : Patch) (hv : v ∈ (y.2.1 h).patches) (x) (hx : x ∈ v.U) (i j) :
    FieldTheory.Cartan.curvatureRicci (FieldTheory.Cartan.FieldVacuum.curvature v.E v.Γ x) i j =
      3 * h^2 * FieldTheory.Cartan.lorentzMetric i j :=
  (consequences r).geometry.ricci h v hv x hx i j

section Quantum
open FieldTheory.Vacuum.WeylBasis FieldTheory.Vacuum.WeylOccupation

example (h : ℝ) (u : Dynamics.SolutionLaw.Curve) :
    nearby h u ↔ ∀ t : FrameBoost.Transport.strip,
      HasDerivAt u (PlaneRead.read (y.2.1 h).planes t (u t.val)) t.val :=
  (consequences r).solutions h u

example (i : Mode) : FieldTheory.Vacuum.Exchange Equilibrium.Heat.lower ∧
    lower i * star (lower i) + star (lower i) * lower i = 1 ∧ lower i * lower i = 0 :=
  ⟨(consequences r).car,Equilibrium.Heat.mixed i,Equilibrium.Heat.square i⟩

example (h : ℝ) {s : Finset Mode} {x : FieldAlgebra} (hx : x ∈ observables s) (t : ℝ) :
    HasDerivAt (fun a => (y.2.2 h).flow a x)
      (Complex.I • (localH s * (y.2.2 h).flow t x - (y.2.2 h).flow t x * localH s)) t :=
  (consequences r).generator h hx t

example (ω : ℝ) :
    (∃ k : Mode, |omega k| = ω) ↔ ∃ n : ℕ, ω = (n:ℝ) + 3/2 := by
  constructor
  · rintro ⟨k,rfl⟩
    obtain ⟨n,a,_⟩ := (consequences r).spectrum k
    exact ⟨n,a⟩
  · rintro ⟨n,rfl⟩
    obtain ⟨k,a⟩ := (consequences r).realized n
    exact ⟨k,by rw [a,abs_neg,abs_of_nonneg (by positivity)]⟩

example (h : ℝ) (k : Mode) :
    (y.2.2 h).flow (2*Real.pi) (algebraMode k) = -algebraMode k ∧
    (∀ t, (y.2.2 h).flow (t + 4*Real.pi) = (y.2.2 h).flow t) ∧
    ∀ s, 0 < s → (y.2.2 h).flow s = (y.2.2 h).flow 0 → 4*Real.pi ≤ s :=
  ⟨(consequences r).parity h k,(consequences r).period h,(consequences r).least h⟩

end Quantum

section Thermodynamics
open FieldTheory.Vacuum.WeylBasis Equilibrium.ThermalTable

example (h : ℝ) (b : Temp) (i : Mode) :
    (y.2.2 h).family b (number i) = ((1 / (1 + Real.exp (b.val * gap i)) : ℝ) : ℂ) :=
  (consequences r).fields h b i

example (h : ℝ) (b : Temp) (w : ℝ → ℝ)
    (hw : Balanced (y.2.2 h).flow w ((y.2.2 h).family b))
    (C : Cov) (hc : C ∈ (y.2.1 h).scalars)
    (D : FieldTheory.Scalar.GaussianHilbert.ReflectedForm Single.RealNorth5)
    (hd : Single.reflected C D) : Equilibrium.Boson.Ladder D b w :=
  ((((consequences r).scalar h).common ⟨1,one_pos⟩ b).2 w hw).2 C hc D hd

example (i : Mode) (b d s : ℝ) (hs : 0 < s) :
    (1-s)*fermi b i + s*fermi d i = fermi b i ↔ b = d :=
  (consequences r).zeroth i b d s hs

example {ι : Type} [Fintype ι] [Nonempty ι] {B : ℝ → ℝ} {E : ℝ → ι → ℝ}
    {t d : ℝ} {v : ι → ℝ} (a : HasDerivAt B d t)
    (b : ∀ i, HasDerivAt (fun s => E s i) (v i) t) (c : 0 < B t) :
    deriv (fun s => energy (E s) (gibbs (B s) (E s))) t =
      (B t)⁻¹ * deriv (fun s => entropy (gibbs (B s) (E s))) t + energy v (gibbs (B t) (E t)) :=
  (consequences r).differential a b c

example (h : ℝ) (b : Temp) {ι : Type} [Fintype ι] [DecidableEq ι] (e : ι ↪ Mode)
    (K : (ι → Bool) → (ι → Bool) → ℝ) (hk : Channel K) :
    (∀ p, Prob p → cost b.val (levels e) (push K p) ≤ cost b.val (levels e) p) ↔
      push K (table ((y.2.2 h).family b) e) = table ((y.2.2 h).family b) e :=
  ((consequences r).finiteTables h b e).criterion K hk

example (i : Mode) (p : ℝ) (hp : 0 ≤ p) (l : List Contact) (hl : l ≠ []) :
    0 < after i p l := (consequences r).finiteWarm i p hp l hl

end Thermodynamics

section Gauge
open Matrix

example (U : Gauge.Five) :
    U ∈ Gauge.SU ∧ U * Gauge.energy = Gauge.energy * U ↔
      ∃ A : EightCurrent.Three, ∃ B : Gauge.Two, Gauge.splitFive U = fromBlocks A 0 0 B ∧
        A ∈ unitaryGroup (Fin 3) ℂ ∧ B ∈ unitaryGroup (Fin 2) ℂ ∧ A.det * B.det = 1 :=
  (consequences r).gauge.energyCentralizer U

example : Gauge.counts Gauge.charge [-3,-2,-1,0,1,2,3] = [1,3,3,2,3,3,1] :=
  (consequences r).gauge.charges

example : (5:ℂ) • ((Gauge.energy.trace/5) • (1 : Gauge.Five) - Gauge.energy) =
    diagonal (fun i => (Gauge.hypercharge i : ℂ)) :=
  (consequences r).gauge.scale.2

example :
    let q := Gauge.total Gauge.charge
    let y := Gauge.total Gauge.hypercharge
    ((↑(∑ x, (2*q x-y x)^2 : ℤ) : ℚ) / 36) / ((↑(∑ x, q x^2 : ℤ) : ℚ) / 9) = 3/8 := by
  obtain ⟨_,_,_,_,_,_,ratio⟩ := (consequences r).gauge.traceRatio
  exact ratio

end Gauge

example {n m : ℕ} {T} (h : Family.Comparison n m T) : n = 3 ∧ m = 5 :=
  (consequences r).families.selection h

example : Fintype.card Family.EvenFive = 16 ∧ Fintype.card (Family.Words 3 5) = 48 ∧
    Fintype.card (Family.Operators 3 5) = 33 ∧ Fintype.card (Family.Vertex 3 5) = 81 :=
  (consequences r).families.count

example : TwoClocks.spectrum TwoClocks.K [-5,1,4] = [27,27,27] ∧
    (TwoClocks.spectrum TwoClocks.K [-5,1,4]).sum = 81 :=
  (consequences r).turns.threeLevels

end

open Module in
example : finrank ℂ EightCurrent.Eight = 64 ∧ finrank ℂ EightMaxwell.Vector = 54 ∧
    finrank ℂ ℂ = 1 ∧ finrank ℂ EightCurrent.Three = 9 ∧
    ∀ a Z Y, ∃! M, EightMaxwell.records M (EightMaxwell.decode a Z) ∧ EightPulse.read M = Y := by
  have d := Physics.determination.{0,0}
  exact ⟨by simp [EightCurrent.Eight,finrank_matrix], d.eightMaxwell.dimensions.2.1,
    finrank_self ℂ, by simp [EightCurrent.Three,finrank_matrix], d.reconstruct⟩

example (i j : Fin 3) (h : i ≠ j) :
    let w := Pairing.label ∘ Pairing.transported i j ∘ Pairing.vertex i j
    Pairing.free.length = 3*(10+5)+6 ∧ (Pairing.free.map w).Perm
      (Pairing.generation ++ Pairing.generation ++ Pairing.generation) := by
  obtain ⟨_,_,_,_,_,_,_,hw⟩ := Physics.determination.{0,0}.kernel i j h
  exact hw

example : Pairing.Anomaly := Physics.determination.{0,0}.cartan

example : Cubic.census.length = 270 ∧ Cubic.census.count Cubic.aaa = 90 ∧
    ∀ i, Cubic.census.count (Cubic.mixed i) = 60 :=
  Physics.determination.{0,0}.cubic.counts

open Limits.Static in
example (β c r : ℝ) (hc : 0 < c) (hr : (β/c*r)^2 < 1) :
    (deSitter (β/c) r hr).lap (1/c^2) = -3*β^2 + 4*β^4*r^2/c^2 :=
  (deSitter_lap β c r hc hr).2.2

open Limits.Slow FieldTheory.Vacuum.Evolution in
open scoped lp in
example {ι : Type} (e : ι → ℝ) (ψ : ℝ → ℓ²(ι, ℂ)) :
    Solves e ψ ↔ (∃ g, Graph e (ψ 0) g) ∧ ∀ t, ψ t = act e t (ψ 0) :=
  solution_iff ψ

example (H : ℝ) (n : ℕ) (a b : ℝ) :
    Uniform.Distinguish H n a b ↔ n + 1 = 4 ∧ ¬(a^2 = H^2 ↔ b^2 = H^2) :=
  Uniform.anyTwo H n a b

open RadialComparison in
example (t : Seq) :
    Comparison.Exact good read (moments t) ↔
      0 < t 0 ∧ t 0 < t 1 ∧ ∀ n, t n = t 0 + (t 1 - t 0) / 4 * RadialComparison.L n :=
  twoModes t

open RadialComparison in
example (x y : ℝ) :
    (∃! C : Cov, ∃ m, Comparison.Exact good read m ∧ ScalarRecovery.inverseOnModes C m ∧
      spectrum m 0 = x ∧ spectrum m 1 = y) ↔ 0 < x ∧ x < y :=
  ScalarRecovery.fromTwoModes x y

section
variable {L : Type u} {G : Type v} {S : Consequence L G} {y : (ℝ → Trial) × AllScales}
    (r : Comparison.run S y) (h : ℝ) (b : Temp)
include r

example : ThermalGauge.Recovery (y.2.2 h) b :=
  ThermalGauge.fromSolution r h b

example (M : Gauge.Five) : let C := ThermalGauge.correlation (y.2.2 h) b
    ThermalGauge.TracelessInvariant C M ∧ ThermalGauge.IntegralSpectrum M ↔
      ∃! k : ℤ, M = (k : ℂ) • ThermalGauge.chargeMatrix C :=
  ThermalGauge.latticeFromSolution r h b M

example (X : EightCurrent.Eight) : ThermalGauge.PreservesKernel X ↔
    ∃! M, ThermalGauge.Central (ThermalGauge.correlation (y.2.2 h) b) M ∧
      X = ThermalGauge.extend M :=
  ThermalGauge.centerFromSolution r h b X

example (u : ThermalGauge.U 5) : let C := ThermalGauge.correlation (y.2.2 h) b
    u ∈ ThermalGauge.special C ↔ ∃ v ∈ ThermalGauge.stabilizer C, ∃ m,
      DeterminantOne.Cancels 0 1 m ∧ u = DeterminantOne.along v m 1 :=
  (DeterminantOne.fromSolution r h b (by decide)).2 u

example (u : ThermalGauge.U 5) : let C := ThermalGauge.correlation (y.2.2 h) b
    KernelSymmetry.Compatible C u ↔ u ∈ ThermalGauge.special C :=
  KernelSymmetry.fromSolution r h b u

example {i j : Fin 3} (ij : i ≠ j) (u : ThermalGauge.U 5) :
    let C := ThermalGauge.correlation (y.2.2 h) b
    u ∈ ThermalGauge.stabilizer C ∧ MatterAction.Isometry i j ((MatterAction.chart ij).action u) ↔
      ∃! p : ThermalGauge.S32, ThermalGauge.embed p.val = u :=
  MatterAction.fromSolution r h b ij u

omit r in
example {i j : Fin 3} (ij : i ≠ j) :
    Function.Injective ((MatterAction.chart ij).onKernel ij) ∧
    Module.finrank ℂ (MatterAction.nullSpace i j) = 51 ∧
    Function.Bijective (MatterAction.address : MatterAction.Kept → Family.Words 3 5 ⊕ Fin 3) :=
  ⟨(MatterAction.chart ij).faithful ij, MatterAction.dimension ij, MatterAction.packets⟩

end

open Lean in
run_cmd do
  unless getStructureFields (← getEnv) `Physics.Derived == #[
    `base, `fibre, `comparison, `observers, `curvature, `dynamics,
    `thermalClock, `common, `light, `defect, `nullPatch, `alignment,
    `rotations, `reference, `orders, `rotatedPair, `fixed, `duality,
    `settled, `moments, `projection, `balance, `odds, `horizon,
    `dirac, `radiation, `neutral, `spin, `insertion, `flrw,
    `cosmological, `thermalGauge, `chargeLattice, `kernelCenter] do
    throwError "Changed Derived fields"
  unless getStructureFields (← getEnv) `Physics.Extended == #[
    `branch, `thermalCoordinates, `measuredClock, `freeFallReading, `freeFallMatrix, `freeFallClock,
    `scalarMixture, `scalarChord] do
    throwError "Changed Extended fields"
  unless getStructureFields (← getEnv) `Physics.Applications == #[
    `extended, `thermal, `spectrum, `rate, `fluctuations] do
    throwError "Changed Applications fields"
  let axioms ← collectAxioms `Physics.determination
  unless axioms.qsort Name.lt == #[`propext, `Classical.choice, `Quot.sound].qsort Name.lt do
    throwError "Unexpected determination axioms {axioms}"
  IO.println s!"Determination axioms {axioms}"

  for n in #[`Physics.SoundDistinction.whole, `Physics.SoundDistinction.four, `Physics.SoundDistinction.time,
    `Physics.SoundDistinction.operator_iff, `Physics.Mutual.product, `Physics.MetricCore.upToSign,
    `Physics.SingleReading.offsets, `Physics.SingleReading.zero_iff, `Physics.SingleReading.rigid,
    `Physics.Mutual.unique_candidate, `Physics.Mutual.inference, `Physics.OwnPlanes.lock,
    `Physics.OwnPlanes.uniform_iff, `Physics.OwnPlanes.direction, `Physics.Temperature.factorized,
    `Physics.Temperature.calibrated, `Physics.Direct.complete, `Physics.Direct.inference,
    `Physics.Direct.temperature, `Physics.Direct.no_finite, `Physics.OwnPlanes.change_iff,
    `Physics.Direct.row_iff, `Physics.Direct.row_report, `Physics.Direct.models,
    `Physics.Direct.oneLaw, `Physics.Direct.challenge,
    `Physics.ThermalClosure.classification, `Physics.OwnPlanes.repeated, `Physics.Recovery.complete,
    `Physics.Recovery.original, `Physics.Recovery.returned, `Physics.Recovery.consequences,
    `Physics.Cascade.models_iff, `Physics.Cascade.law_iff, `Physics.Cascade.oneLaw,
    `Physics.Cascade.inferenceOfRelations, `Physics.Cascade.uniqueCompletion, `Physics.Cascade.existence,
    `Physics.Cascade.pattern_iff, `Physics.Cascade.patternDetermination,
    `Physics.ScoreDistance.nonzero_iff, `Physics.Operators.schrodingerRobertson,
    `Physics.Operators.expectationRate, `Physics.ThermalReconstruction.public_iff,
    `Physics.Uniform.anyTwo,
    `Physics.MotionModes.fromInference, `Physics.MotionModes.identified,
    `Physics.MotionModes.matrix_iff, `Physics.MotionModes.clock,
    `Physics.ModeRelabelling.matches_iff, `Physics.ModeRelabelling.agrees,
    `Physics.ModeRelabelling.decomposition, `Physics.ModeRelabelling.projector,
    `Physics.VacuumBell.commonSettings, `Physics.VacuumBell.fromInference,
    `Physics.VacuumBell.quantum, `Physics.VacuumBell.mixture,
    `Physics.CurvedField.conformal, `Physics.CurvedField.wave, `Physics.CurvedField.blackHole,
    `Physics.WarmField.everywhere, `Physics.WarmField.weighted, `Physics.WarmUniverse.temperature,
    `Physics.WarmUniverse.measuredTemperature, `Physics.WarmUniverse.pressure, `Physics.WarmUniverse.measuredSource,
    `Physics.WarmUniverse.curved, `Physics.FromRotations.operator, `Physics.JoinedConnection.flat,
    `Physics.FieldMemory.records_iff, `Physics.FieldMemory.conserved, `Physics.FieldMemory.two_times,
    `Physics.FieldMemory.unique_input, `Physics.FieldMemory.weights, `Physics.FieldMemory.positive,
    `Physics.FieldMemory.sector, `Physics.FieldMemory.move_cell, `Physics.FieldMemory.profile,
    `Physics.FieldMemory.one_reading, `Physics.FieldMemory.future, `Physics.FieldMemory.reset,
    `Physics.FieldMemory.relative, `Physics.FieldMemory.clock_iff, `Physics.FieldMemory.dense,
    `Physics.FieldMemory.autonomous, `Physics.FreeMotion.trace_eq, `Physics.FreeMotion.connection_c1,
    `Physics.FreeMotion.tide_joint, `Physics.FreeMotion.symbol_jet, `Physics.FreeMotion.characteristic,
    `Physics.FreeMotion.dispersion, `Physics.FreeMotion.hamilton_eq, `Physics.FreeMotion.evolves_iff,
    `Physics.FreeMotion.deterministic, `Physics.FreeMotion.necessary, `Physics.FreeMotion.localize,
    `Physics.FreeMotion.from_solution,
    `Physics.EveryHorizon.focusing, `Physics.EveryHorizon.price, `Physics.EveryHorizon.einstein,
    `Physics.EveryHorizon.firstLaw_iff, `Physics.EveryHorizon.horizon_entropy,
    `Physics.EveryHorizon.nine_iff, `Physics.EveryHorizon.nine_balance, `Physics.EveryHorizon.finite,
    `Physics.ColdEnergy.split, `Physics.ColdEnergy.cold, `Physics.ColdEnergy.finitePart,
    `Physics.ColdEnergy.curved, `Physics.EverySpace.conserved, `Physics.EverySpace.quantum,
    `Physics.EverySpace.vanishes, `Physics.EverySpace.pairing, `Physics.EverySpace.identifies,
    `Physics.BlackHole.retained, `Physics.BlackHole.field, `Physics.BlackHole.around,
    `Physics.BlackHole.unit_top, `Physics.BlackHole.nonzero, `Physics.Units.one_number,
    `Physics.Units.field_finer, `Physics.Units.residual_iff, `Physics.Units.entropy, `Physics.Units.size,
    `Physics.ThermalGauge.fromSolution, `Physics.ThermalGauge.centerFromSolution,
    `Physics.ThermalGauge.chargeLine, `Physics.ThermalGauge.latticeFromSolution,
    `Physics.DeterminantOne.agree, `Physics.DeterminantOne.fromSolution,
    `Physics.KernelSymmetry.preserves_iff, `Physics.KernelSymmetry.direction, `Physics.KernelSymmetry.fromSolution,
    `Physics.OccupationKernel.complete, `Physics.OccupationKernel.matches_iff, `Physics.OccupationKernel.cancellation,
    `Physics.MatterAction.uniqueLayout, `Physics.MatterAction.charts, `Physics.MatterAction.Chart.graph,
    `Physics.MatterAction.minors, `Physics.MatterAction.Chart.diagonal, `Physics.MatterAction.Chart.original,
    `Physics.MatterAction.Chart.stabilizer, `Physics.MatterAction.Chart.isometry, `Physics.MatterAction.Chart.direction,
    `Physics.MatterAction.fromSolution, `Physics.MatterAction.Chart.faithful, `Physics.MatterAction.packets,
    `Physics.MatterAction.Chart.charges, `Physics.MatterAction.dimension, `Physics.MatterAction.Chart.families,
    `Physics.MatterAction.equivalent,
    `Physics.Radiation.source_injective, `Physics.EightCurrent.silent_iff,
    `Physics.ScalarRecovery.fromTwoModes, `Physics.RadialComparison.twoModes,
    `Physics.equationsFromModel, `Physics.equationsFromInference, `Physics.Corollaries.solution,
    `Physics.SoundDistinction.sameTies, `Physics.SoundDistinction.descends_iff,
    `Physics.SoundDistinction.exact_iff_descent, `Physics.SoundDistinction.support_eq,
    `Physics.Uniform.signal_iff_common, `Physics.Uniform.observational_four,
    `Physics.PlaneDuality.contraction_iff, `Physics.CommonSignal.four_samples,
    `Physics.CommonSignal.classified, `Physics.CommonSignal.agrees_iff,
    `Physics.CommonSignal.unique_vacuum, `Physics.CommonSignal.forced,
    `Physics.CommonSignal.substitute, `Physics.CommonSignal.same_models, `Physics.CommonSignal.together,
    `Physics.CurvatureLaw.together, `Physics.CurvatureLaw.recovery, `Physics.CurvatureLaw.substitute,
    `Physics.Intrinsic.public_graph, `Physics.Intrinsic.decoder, `Physics.ScoreDistance.relations_iff,
    `Palomar.ByDistance.exact_models, `Physics.Cascade.reconstruction,
    `Physics.applicationsOfSolution, `Physics.applications, `Physics.reconstructionWithApplications, `Physics.extendedFromInference,
    `Physics.oneLaw, `Physics.commonLaw, `Palomar.oneLaw_iff,
    `Palomar.models_iff, `Palomar.geometric_iff, `Palomar.Spin.derivative_unique,
    `Palomar.fieldGraph_unique, `Palomar.field_pair_eq,
    `Limits.right_limit, `Limits.Spherical.mass,
    `Limits.Static.deSitter_lap, `Limits.Static.criteria, `Limits.Static.slow_limit,
    `Limits.Static.poisson_from_tree, `Limits.Static.vacuum_lap, `Limits.Particle.trajectory_iff,
    `Limits.Slow.solution_iff, `Limits.Slow.spin_to_slow,
    `Physics.derivedFromRun, `Physics.physical, `Physics.Gauge.Facts.energyCentralizer,
    `Physics.TwoClocks.Statement.threeLevels, `Physics.Gravity.kottler] do
    let deps ← collectAxioms n
    unless deps.all (fun a => axioms.contains a) do
      throwError "Unexpected axioms for {n} {deps}"
    IO.println s!"{n} axioms {deps}"
