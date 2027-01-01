module

import Lean
public import Solution
public import Cascade

@[expose] public section

open Physics Single Equilibrium.Heat Foundation.Root
universe u v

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

example : ∃! y, Entailment.run Corollaries.implication y ∧ Derived y.2 := Physics.fromTrue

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

example (J : Set Physics.Node) :
    (∃! law : Candidate, ∀ (L : Type u) (G : Type v) (T : Consequence L G) (z : Candidate),
      Physics.Scope.outputs T J z ↔ T.MU ∧ z = law) ↔ J = Set.univ :=
  Physics.Scope.oneLaw_iff J

example (J : Set Physics.Node) :
    (∃ e : Palomar.Candidate ≃ Candidate,
      ∀ (L : Type u) (G : Type v) (T : Palomar.Consequence L G) (z : Palomar.Candidate),
        z ∈ Palomar.physicalModels T ↔ Physics.Scope.outputs T.stock J (e z)) ↔ J = Set.univ :=
  Physics.Scope.preservesModels_iff J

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

-- A two-shift mixture and a single resolvent agree at 0 and 4, then separate at 10.
example :
    let d (t : ℝ) := 1/(1+t) + 1/(2+t) - (33/17)/(22/17+t)
    d 0 = 0 ∧ d 4 = 0 ∧ d 10 = 5/2112 := by
  norm_num

section
open Matrix
open scoped Matrix
open Physics.Gauge

-- An off-diagonal entry between different eigenspaces preserves the
-- polynomial and trace, while changing the adjoint.
set_option maxHeartbeats 1800000 in
example :
    ∃ Y : Five, ¬Y.IsHermitian ∧ Y.trace = 0 ∧ Y * Y = Y + (6:ℂ) • (1 : Five) := by
  let Y : Five := diagonal ![-2,-2,-2,3,3] + Matrix.single 0 4 1
  refine ⟨Y,?_,?_,?_⟩
  · intro h
    have e := congrArg (fun M : Five => M 0 4) h.eq
    norm_num [Y,Matrix.single_apply,conjTranspose_apply] at e
  · norm_num [Y,trace,diag,Fin.sum_univ_succ,Matrix.single_apply]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Y,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.single_apply]

example :
    ∃ Y : Five, Y.IsHermitian ∧ Y.trace ≠ 0 ∧ Y * Y = Y + (6:ℂ) • (1 : Five) := by
  refine ⟨(3:ℂ) • (1 : Five),?_,?_,?_⟩
  · simp [Matrix.IsHermitian]
  · norm_num [trace_smul]
  · rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, ← add_smul]
    norm_num

example :
    ∃ Y : Five, Y.IsHermitian ∧ Y.trace = 0 ∧ Y * Y ≠ Y + (6:ℂ) • (1 : Five) := by
  refine ⟨0,by simp [Matrix.IsHermitian],by simp,?_⟩
  intro h
  have e := congrArg (fun M : Five => M 0 0) h
  norm_num at e

end

section
variable {L : Type u} {G : Type v} {S : Consequence L G} {y : (ℝ → Trial) × AllScales}
    (r : Comparison.run S y) (h : ℝ) (b : Temp)
include r

open MeasureTheory in
example (H : ℝ) :
    let μ := Measure.dirac (1:ℝ) + Measure.dirac 2
    ¬ ∃ C ∈ (y.2.1 H).scalars, ScalarMixture.Matches μ id C := by
  intro μ
  have p : ∀ᵐ ω ∂μ, 0 < id ω := by
    simp [μ]
  have q : 0 < ScalarMixture.response μ id 0 := by
    unfold ScalarMixture.response μ
    rw [integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp))]
    norm_num
  rw [ScalarMixture.exists_iff_exact μ id r H p q,ScalarMixture.exact_iff_one_shift μ id p q]
  simp [μ]

example (H : ℝ) (Y C : Gauge.Five) :
    (freeFallMeasurement (y.2.2 H) H C ∧ ThermalGauge.chargeMatrix C = Y) ↔
      0 < H ∧ ThermalGauge.ChargeShape Y ∧ C = ThermalGauge.combineReadings (21*Real.pi/H) Y :=
  (derivedFromRun ((Comparison.run_iff S y).mp r)).freeFallReading H Y C

open scoped Matrix in
example (H : ℝ) (U : ThermalGauge.U 5) :
    let t := ThermalGauge.logOdds (U.val * ThermalGauge.correlation (y.2.2 H) b * U.valᴴ)
    FreeFall.Temperature H b.val⁻¹ ↔ H*t = 21*Real.pi :=
  ((derivedFromRun ((Comparison.run_iff S y).mp r)).measuredClock H b U).2

example (ρ : ℝ) :
    FreeFall.Temperature ρ⁻¹ b.val⁻¹ ↔
      ∃! σ, HorizonFlow.FromTables ((y.2.2 ρ⁻¹).family b) σ ∧ HorizonFlow.FirstReturn σ (2/ρ) :=
  HorizonFlow.temperature_iff_return ((Comparison.run_iff S y).mp r) ρ b

example : ¬FreeFall.Temperature 0 b.val⁻¹ := by
  rw [(derivedFromRun ((Comparison.run_iff S y).mp r)).freeFallClock 0 b]
  rintro ⟨_,⟨_,first⟩,_⟩
  exact (lt_irrefl (0:ℝ)) (by simpa using first.1)

example (d : Temp) (ne : b ≠ d) :
    let C := ThermalGauge.correlation (y.2.2 h)
    ThermalGauge.chargeMatrix (C b) = ThermalGauge.chargeMatrix (C d) ∧ C b ≠ C d := by
  obtain ⟨_,rfl⟩ := (Comparison.complete S y).mp r
  exact ⟨(ThermalGauge.projection b).2.trans (ThermalGauge.projection d).2.symm,fun eq => by
    have v := congrArg ThermalGauge.logOdds (show ThermalGauge.correlation resolved b =
      ThermalGauge.correlation resolved d from eq)
    rw [ThermalGauge.logOdds_resolved,ThermalGauge.logOdds_resolved] at v
    exact ne (Subtype.ext (by linarith))⟩

example {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (m : Ω → ℝ)
    (pos : ∀ᵐ ω ∂μ, 0 < m ω) (nonzero : 0 < ScalarMixture.response μ m 0) :
    (∃! C, C ∈ (y.2.1 h).scalars ∧ ScalarMixture.Matches μ m C) ↔
      ∃ a : ℝ, 0 < a ∧ ∀ᵐ ω ∂μ, m ω = a :=
  (derivedFromRun ((Comparison.run_iff S y).mp r)).scalarMixture h μ m pos nonzero

example {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (m : Ω → ℝ)
    (pos : ∀ᵐ ω ∂μ, 0 < m ω) (nonzero : 0 < ScalarMixture.response μ m 0) :
    let R := ScalarMixture.response μ m
    6 / R 0 + 4 / R 10 = 10 / R 4 ↔
      ∃! C, C ∈ (y.2.1 h).scalars ∧
        ScalarRecovery.inverseOnModes C (RadialComparison.moments (ScalarMixture.levels μ m)) := by
  have k := (derivedFromRun ((Comparison.run_iff S y).mp r)).scalarChord h μ m pos
    (u := 0) (v := 4) (w := 10) le_rfl (by norm_num) (by norm_num) nonzero
  norm_num at k
  exact k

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

end

open Lean in
run_cmd do
  let axioms ← collectAxioms `Physics.determination
  unless axioms.qsort Name.lt == #[`propext, `Classical.choice, `Quot.sound].qsort Name.lt do
    throwError "Unexpected determination axioms {axioms}"
  IO.println s!"Determination axioms {axioms}"

  for n in #[`Physics.Cascade.models_iff, `Physics.Cascade.law_iff, `Physics.Cascade.oneLaw,
    `Physics.Scope.fixedWidth_iff, `Physics.Scope.fixedPredicates_iff,
    `Physics.Scope.oneLaw_iff, `Physics.Scope.preservesModels_iff, `Physics.Uniform.anyTwo,
    `Physics.ThermalGauge.fromSolution, `Physics.ThermalGauge.centerFromSolution,
    `Physics.ThermalGauge.chargeLine, `Physics.ThermalGauge.latticeFromSolution,
    `Physics.Radiation.source_injective, `Physics.EightCurrent.silent_iff,
    `Physics.ScalarRecovery.fromTwoModes, `Physics.RadialComparison.twoModes,
    `Physics.ScalarMixture.inverse_chord, `Physics.ScalarMixture.chord_iff_operator,
    `Physics.ScalarMixture.unique_in_solution, `Physics.ScalarMixture.exists_iff_exact,
    `Physics.ScalarMixture.any_two, `Physics.ThermalGauge.coordinates,
    `Physics.ThermalGauge.readings_iff, `Physics.ThermalGauge.orbit_iff, `Physics.freeFall_pair,
    `Physics.ThermalGauge.determinant_ratio, `Physics.freeFall_matrix,
    `Physics.HorizonFlow.temperature_iff_period, `Physics.clockFromCorrelation,
    `Physics.equationsFromModel, `Physics.equationsFromInference, `Physics.fromTrue, `Physics.oneLaw, `Physics.commonLaw, `Palomar.oneLaw_iff,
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
