module

import Lean
public import Solution
public import Cascade
public import Derivations
public import Reflection.Consolidation
public import Limits
public import Scope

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
    S.MU ↔ ∃! y, Entailment.run S y ∧ Derived y.2 :=
  Physics.equationsFromInference S

example {L : Type u} {G : Type v} (S : Consequence L G) (m : S.MU) :
    ∃ y, Entailment.run S y ∧ ObserverResponse.Facts y.2 := by
  obtain ⟨y,⟨r,d⟩,_⟩ := (Physics.equationsFromInference S).mp m
  exact ⟨y,r,d.observers⟩

example {L : Type u} {G : Type v} {S : Consequence L G}
    {y : (ℝ → Trial) × AllScales} (r : Entailment.run S y)
    (H : ℝ) (p : Patch) {s : ℝ} (hs : s ≠ 0) :
    p ∈ (y.2.1 H).patches ↔ regular p ∧
      Set.EqOn p.Γ (FieldTheory.Cartan.FieldVacuum.levi p.E) p.U ∧ ∀ x ∈ p.U,
        ObserverInverse.allMatch H s
          (FieldTheory.Cartan.curvatureRicci (FieldTheory.Cartan.FieldVacuum.curvature p.E p.Γ x)) :=
  (Physics.derivedFromRun r).observers.vacuum H p s hs

section
open Physics.ObserverData Physics.NullData
open scoped Matrix
set_option maxHeartbeats 5500000 in
example (T : TraceResponse.Tensor) :
    let p : Fin 3 → ℝ := ![slope T (direction 0),slope T (direction 2),slope T (direction 4)]
    let a := bend T (direction 0)
    let b := bend T (direction 2)
    let c := bend T (direction 4)
    let mix := fun (i : Fin 9) (x y : ℝ) => (25*bend T (direction i)-9*x-16*y)/24
    let H : Matrix (Fin 3) (Fin 3) ℝ :=
      !![a,mix 6 a b,mix 7 a c; mix 6 a b,b,mix 8 b c; mix 7 a c,mix 8 b c,c]
    decode (samples T) = fun i j =>
      ((H i j : ℂ) - (if i = j then (H.trace:ℂ)/2 else 0) +
        Complex.I * Physics.Stress.cross p i j)/8 := by
  have h (i : Fin 9) : samples T i = (flux T (direction i) : ℂ) := by
    rw [samples,ObserverData.light]
  dsimp only
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [decode,h,fun n => (derivatives T n).1,fun n => (derivatives T n).2] <;>
    norm_num [oddPart,evenPart,direction,flux,ray,Physics.Stress.cross,Matrix.trace,
      Fin.sum_univ_succ] <;> ring
end

section
open FieldTheory.Cartan.Contractions FieldTheory.Cartan.FieldVacuum

example {L : Type u} {G : Type v} {S : Consequence L G} (m : S.MU) :
    ∃ y, Entailment.run S y ∧
      ∃ p ∈ (y.2.1 0).patches, ∃ q ∈ (y.2.1 0).patches,
        (∀ x, VacuumWave.phase x ≤ 0 → curvature p.E p.Γ x = curvature q.E q.Γ x) ∧
        (∀ t, 0 < t → curvature p.E p.Γ (VacuumWave.line t) 0 1 0 1 ≠
          curvature q.E q.Γ (VacuumWave.line t) 0 1 0 1) := by
  obtain ⟨y,⟨r,d⟩,_⟩ := (Physics.equationsFromInference S).mp m
  obtain ⟨p,hp,q,hq,_,_,past,_,future⟩ := d.curvature.incoming
  exact ⟨y,r,p,hp,q,hq,fun x hx => (past x hx).2.2,future⟩

example {L : Type u} {G : Type v} {S : Consequence L G}
    {y : (ℝ → Trial) × AllScales} (r : Entailment.run S y)
    {H H' : ℝ} {p q : Patch} (hp : p ∈ (y.2.1 H).patches) (hq : q ∈ (y.2.1 H').patches)
    {x z : Point} (hx : x ∈ p.U) (hz : z ∈ q.U)
    (dp : CurvatureDynamics.Limit p x) (dq : CurvatureDynamics.Limit q z)
    {s : ℝ} (hs : s ≠ 0)
    (same : ∀ i : Idx, i ≠ 0 →
      TidalObservers.finite (CurvatureJet.jet p.E p.Γ x i) s =
      TidalObservers.finite (CurvatureJet.jet q.E q.Γ z i) s) :
    CurvatureJet.jet p.E p.Γ x 0 = CurvatureJet.jet q.E q.Γ z 0 := by
  have c := (Physics.derivedFromRun r).curvature
  exact congrFun ((CurvatureDynamics.spatial_scan (c.retained hp hx dp).1
    (c.retained hq hz dq).1 hs).mp same) 0
end

example {L : Type u} {G : Type v} (S : Consequence L G) (m : S.MU) :
    ∃ y, Entailment.run S y ∧ FibreDynamics.Determined y.2 := by
  obtain ⟨y,⟨r,d⟩,_⟩ := (Physics.equationsFromInference S).mp m
  exact ⟨y,r,d.fibre⟩

example {L : Type u} {G : Type v} {S : Consequence L G}
    {y : (ℝ → Trial) × AllScales} (r : Entailment.run S y) (h t : ℝ) (b : Temp)
    (M : EightCurrent.Eight) (m : EightCurrent.silent M) (s : ℝ) (x : FrameBoost.S) :
    (SecondTrace.spatial M s x).trace.re = -4 * ThermalTrace.reading y.2 h t b M :=
  ((Physics.derivedFromRun r).fibre.localData h t b M m s x).2.2

example {L : Type u} {G : Type v} (S : Consequence L G) (m : S.MU) (h : ℝ) :
    ∃ y, Entailment.run S y ∧ BeforeReading.Together y.2 h ∧
      ∀ b : Temp, ∃! σ, HorizonFlow.FromTables ((y.2.2 h).family b) σ := by
  obtain ⟨y,⟨r,d⟩,_⟩ := (Physics.equationsFromInference S).mp m
  exact ⟨y,r,d.dynamics h,fun b =>
    ⟨_,(d.thermalClock h b _).mpr rfl,fun σ k => (d.thermalClock h b σ).mp k⟩⟩

example {L : Type u} {G : Type v} (S : Consequence L G) (h : S.MU) (H : ℝ) :
    ∃ y, Entailment.run S y ∧ ∃ C : Cov, C ∈ (y.2.1 H).scalars ∧ BeatMass.Records y.2 H C ∧
      ∀ k m, (SignedMass.Match C k m ↔ Chiral.Orbit m (Real.sqrt 3)) ∧
        ∀ p, Chiral.Orbit m (Real.sqrt 3) ↔ ExpandingCylinder.matchesGeometry m p := by
  obtain ⟨y,⟨r,d⟩,_⟩ := (Physics.equationsFromInference S).mp h
  obtain ⟨C,⟨c,a,g⟩,_⟩ := d.common H
  refine ⟨y,r,C,c,a,fun k m => ?_⟩
  obtain ⟨_,b,e,_⟩ := g k m
  exact ⟨b,fun p => b.symm.trans (e p)⟩

open scoped Matrix in
example {L : Type u} {G : Type v} (S : Consequence L G) (m : S.MU) :
    ∃ y, Entailment.run S y ∧ (∀ H, Joint.Alignment y.2 H) ∧
      (∀ T, (∃! M : EightCurrent.Eight, Mᴴ = M ∧ Stress.Reads M T) ↔ TraceResponse.Stress T) ∧
      ∀ x t, SpinProjection.Solution x t 1 1 (0,SpinProjection.hopf) := by
  obtain ⟨y,⟨r,d⟩,_⟩ := (Physics.equationsFromInference S).mp m
  refine ⟨y,r,d.alignment,d.moments,fun x t => (d.projection x t 1 1 _).mpr ?_⟩
  norm_num [Gauge.energy,Matrix.diagonal]

open scoped Matrix in
example {L : Type u} {G : Type v} (S : Consequence L G) (m : S.MU) (H : ℝ) :
    ∃ y, Entailment.run S y ∧ ∃ C : Cov, C ∈ (y.2.1 H).scalars ∧ BeatMass.Records y.2 H C ∧
      ∀ z, Gauge.unitPoint z →
        let R := RotationTests.basis z
        let D := Rᴴ * SlotOrbit.gramLine 1 2 * R
        EightCurrent.silent (EightCurrent.K D) ∧
          ∀ k a, SignedMass.Match C k a ↔ a^2 = -(Moments.energy (EightCurrent.K D)).re := by
  obtain ⟨y,⟨r,d⟩,_⟩ := (Physics.equationsFromInference S).mp m
  obtain ⟨C,⟨hc,adj,all⟩,_⟩ := d.rotations H
  refine ⟨y,r,C,hc,(d.reference H C).mpr adj,fun z hz => ?_⟩
  have h := (all z hz).2 1 2 (by decide)
  exact ⟨h.2.2.1,h.2.2.2.2.1⟩

open FieldTheory.Cartan.FieldVacuum (curvature levi) in
example {L : Type u} {G : Type v} (S : Consequence L G) (m : S.MU) (H : ℝ) :
    ∃ y, Entailment.run S y ∧ ∀ v : Patch, regular v → Set.EqOn v.Γ (levi v.E) v.U →
      (∀ x ∈ v.U, PatchConnection.internal (curvature v.E v.Γ x) =
        PatchConnection.dual (curvature v.E v.Γ x) ∧ scalarCurvature v x = 12 * H^2) →
      ∀ x ∈ v.U, ∀ i j, FieldTheory.Cartan.curvatureRicci (curvature v.E v.Γ x) i j =
        3 * H^2 * FieldTheory.Cartan.lorentzMetric i j := by
  obtain ⟨y,⟨r,d⟩,_⟩ := (Physics.equationsFromInference S).mp m
  exact ⟨y,r,fun v g e all => d.base.geometry.ricci H v ((d.duality H v).mpr ⟨g,e,all⟩)⟩

open FieldTheory.Cartan.FieldVacuum (curvature) in
example {L : Type u} {G : Type v} {S : Consequence L G} {y : (ℝ → Trial) × AllScales}
    (r : Entailment.run S y) {v : Patch} (s : FixedLambda.Smooth v)
    (l : FieldTheory.Cartan.FieldVacuum.Point → ℝ)
    (pos : ∀ x ∈ v.U, 0 < l x) (ric : ∀ x ∈ v.U, ∀ i j,
      FieldTheory.Cartan.curvatureRicci (curvature v.E v.Γ x) i j =
        l x * FieldTheory.Cartan.lorentzMetric i j) :
    ∃! H : ℝ, 0 < H ∧ v ∈ (y.2.1 H).patches ∧ ∀ x ∈ v.U, l x = 3*H^2 := by
  obtain ⟨c,h,mem⟩ := (Physics.derivedFromRun r).cosmological.constant s ric
  obtain ⟨x,hx⟩ := s.reg.2.1
  have cp : 0 < c := h x hx ▸ pos x hx
  have sq : 3*(Real.sqrt (c/3))^2 = c := by rw [Real.sq_sqrt (by positivity)]; ring
  refine ⟨Real.sqrt (c/3),⟨Real.sqrt_pos.mpr (by positivity),(mem _).mpr sq.symm,
    fun y hy => by rw [h y hy,sq]⟩,?_⟩
  rintro K ⟨kp,k,_⟩
  rw [show c/3 = K^2 by linarith [(mem K).mp k],Real.sqrt_sq kp.le]

example (H : ℝ) (n : ℕ) : Single.Dimension.Pass (Uniform.uniform n H) ↔ n + 1 = 4 :=
  Uniform.uniform_only_four H n
example (H : ℝ) (r) : (Uniform.uniform 3 H).admissible r ↔
    (Physics.RealContinuation.fourDimensional H).admissible r :=
  (Uniform.atFour H r.1 r.2).trans (Physics.Axes.matched H _ _).symm

open Single.Dimension RealContinuation FieldTheory.Cartan.HigherTorsionDetection
  FieldTheory.Cartan.HigherDimensionWitness FieldTheory.Cartan.HigherDeSitter in
example (m : ℕ) {h : ℝ} (hh : h ≠ 0) :
    let C : Comparison := {formulation h (m+3) with admissible := fun r => r = false}
    let f : ℝ := (Real.sqrt 2)⁻¹
    (∃! V, realized C V) ∧ C.vacuum false (1 : ℝ) ∧ ¬C.vacuum false f := by
  refine ⟨⟨_,⟨false,rfl,rfl⟩,by rintro _ ⟨_,rfl,rfl⟩; rfl⟩,⟨rescaled_torsion_free h 1,?_⟩,
    (Corollaries.higherDimensions m hh).2.2.2⟩
  intro p probe axes
  have eq : (fun i j => curvatureEval h p (axes i) (axes j)) =
      coframeWedge (testRows h 1 p probe axes) (testRows h 1 p probe axes) :=
    sub_eq_zero.mp ((shifted_test_ratio h 1 0 (by norm_num) p probe axes).trans (zero_smul ℝ _))
  rw [eq]
  exact ((candidates_in_class m false).calibration (testRows h 1 p probe axes) 0).2

example : ∃! y, Entailment.run Corollaries.implication y ∧ Derived y.2 := Physics.fromTrue

example {L : Type u} {G : Type v} (S : Consequence L G) (m : S.MU) (n : ℕ)
    (e : Fin n ↪ FieldTheory.Vacuum.WeylBasis.Mode) (b : ℝ → Temp) (c : ℝ) :
    ∃ y, Entailment.run S y ∧ ¬ ∀ r, 0 < r →
      Equilibrium.ThermalTable.entropy (table ((y.2.2 r⁻¹).family (b r)) e) =
        1/4 * Gravity.area r + c := by
  obtain ⟨y,⟨r,d⟩,_⟩ := (Physics.equationsFromInference S).mp m
  exact ⟨y,r,d.horizon e b (by norm_num) c⟩

example {L : Type u} {G : Type v} {S : Consequence L G} {y : (ℝ → Trial) × AllScales}
    (r : Entailment.run S y) (ν : ℝ) : ∃ a, Transport.NavierStokes ν (ResolvedTransport.vortex a)
      (ResolvedTransport.pressure a) :=
  ⟨2*ν,((Physics.conditional r).vortex _ _).mpr (by ring)⟩

example (H : ℝ) (η : ℝ → ℝ) (start : η 0 = 0) (h : ∀ τ, HasDerivAt η (H*Real.cos (η τ)) τ)
    (a b : ℝ) : Real.sin ((η a-η b)/2)^2 / (Real.cos (η a)*Real.cos (η b)) =
      Real.sinh (H*(a-b)/2)^2 := by
  rw [(Settling.proper H η).mp ⟨start,h⟩]
  exact Settling.interval H a b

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

example (h : ℝ) : (∃! H : Cal, (fixedLaw.1 H, fixedLaw.2 H) = (atScale h, resolved)) ↔ h ≠ 0 :=
  (Physics.determination.{0,0}.intrinsic h).representative

example {L G : Type} (S : Consequence L G) (T x y : ℝ) :
    (∃! u : ℝ × Cov, readings S T x y u) ↔ S.MU ∧ 7/3 < T ∧ 0 < x ∧ x < y :=
  Physics.determination.{0,0}.threeReadings S T x y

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

open Physics.RealContinuation in
example (h : ℝ) (d : ℕ) :
    (∃! V, realized (formulation h d) V ∧ V.Nonempty) ↔ d = 2 ∨ d = 1 := by
  rw [Physics.determination.{0,0}.counting h d Set.Nonempty (fun _ h _ => h)]
  by_cases hd : d = 1
  · subst d
    have z : (formulation h 1).Field :=
      ⟨fun _ _ _ _ => 0,by intros; simp,by intros; simp,by intros; rfl,by intros; simp⟩
    have u : (Set.univ : Set (formulation h 1).Field).Nonempty := ⟨z,Set.mem_univ _⟩
    simp [u]
  · simp [hd]

example : Score.Facts := Physics.determination.{0,0}.score
example : Axes.Correspondence := Physics.determination.{0,0}.calibration

open Limits.Static in
example (β c r : ℝ) (hc : 0 < c) (hr : (β/c*r)^2 < 1) :
    (deSitter (β/c) r hr).lap (1/c^2) = -3*β^2 + 4*β^4*r^2/c^2 :=
  (deSitter_lap β c r hc hr).2.2

open Limits.Slow FieldTheory.Vacuum.Evolution in
open scoped lp in
example {ι : Type} (e : ι → ℝ) (ψ : ℝ → ℓ²(ι, ℂ)) :
    Solves e ψ ↔ (∃ g, Graph e (ψ 0) g) ∧ ∀ t, ψ t = act e t (ψ 0) :=
  solution_iff ψ

example : Set.BijOn Pairing.exchange Rotation.clockGrade Rotation.wordGrade :=
  Physics.determination.{0,0}.rotation.grades

open Physics.Response Real in
example (b : Temp) {z} (h : Gauge.unitPoint z) :
    changeOfMean resolved b z π π = -32 * (contrast b : ℂ)/54 :=
  (Physics.determination.{0,0}.pulse.readings b h).2.2.2

open Physics.FreeFall Real in
example (H T : ℝ) : Temperature H T ↔ 0 < H ∧ T = H/(2*π) :=
  Physics.determination.{0,0}.freeFall.temperature H T

example : Transfer.Law := Physics.determination.{0,0}.transfer

open Physics.Radiation in
example (M : Gauge.Five) :
    (∃! F, solves (Radiation.source M) F) ↔ M.trace = 0 :=
  Physics.determination.{0,0}.radiation.unique M

open Physics.Radiation in
example (M : Gauge.Five) :
    (∃ F, solves (Radiation.source M) F) ↔ MaxCurrent.preserves 3 M :=
  Physics.determination.{0,0}.radiation.pairing M

open Physics.Radiation in
example (M N : Gauge.Five) (m : M.trace = 0) (n : N.trace = 0)
    (h : readout M = readout N) : M = N :=
  Physics.determination.{0,0}.radiation.reconstruction M N m n h

open Physics.Radiation in
example : Function.Bijective Inverse.coordinates :=
  Physics.determination.{0,0}.inverse.bijection

open Physics.Radiation in
example (q : Radiation.Source) :
    (∃! M, Radiation.source M = q) ↔ dt q.1 + div q.2 = 0 :=
  Physics.determination.{0,0}.inverse.conserved_iff q

open Physics.Radiation in
example (M : Gauge.Five) :
    Inverse.lightField (Radiation.source M) = 0 ↔ M = (M.trace / 2) • Gauge.W :=
  Physics.determination.{0,0}.inverse.kernel M

open Physics.Radiation in
example (y : Fin 4 → Fin 6 → ℂ) : ∃! M : Gauge.Five, M.trace = 0 ∧ readout M = y :=
  Physics.determination.{0,0}.sampling.complete y

open Physics.Radiation in
example (z : Fin 3 → Gauge.Pair) :
    ∃ M : Gauge.Five, M ≠ 0 ∧ M.trace = 0 ∧ (fun p => channels (z p) M) = 0 :=
  Physics.determination.{0,0}.sampling.minimal (by decide) z

example : Maxwell.Balance := Physics.determination.{0,0}.maxwell.poynting
example : Maxwell.NullWave := Physics.determination.{0,0}.maxwell.radiation

example : Rotation.Alternates := Physics.determination.{0,0}.alternation
example : Pairing.SignedContraction := Physics.determination.{0,0}.signedContraction
example (i j : Fin 3) (h : i ≠ j) :
    let w := Pairing.label ∘ Pairing.transported i j ∘ Pairing.vertex i j
    Pairing.free.length = 51 ∧ (Pairing.free.map w).Perm
      (Pairing.generation ++ Pairing.generation ++ Pairing.generation) := by
  obtain ⟨_,_,_,_,_,_,_,hw⟩ := Physics.determination.{0,0}.kernel i j h
  exact hw

example : Pairing.Anomaly := Physics.determination.{0,0}.cartan
example : Cubic.census.length = 270 :=
  Physics.determination.{0,0}.cubic.counts.1

example (x : FieldTheory.Vacuum.PolynomialDensity.Round 4 1) (n : ℕ) :
    Set.BijOn (Affine.frameJet x) (Affine.segment n) Set.univ ↔ n = 1 :=
  ((Physics.determination.{0,0}.direct.physics _
    ((Physics.determination.{0,0}.direct.answer _).mpr rfl)).affine.cutoff).2.2 x n

example : Closure.RealizesVacuum Affine.lower := Physics.determination.{0,0}.vacuumReading
example : Pairing.PairedClock := Physics.determination.{0,0}.pairedClock

example : Closure.GaugeLift 3 := Physics.determination.{0,0}.gaugeLift

section
open Dynamics.OneStructure Dynamics.SolutionLaw

example {L : Type u} {G : Type v} (S : Consequence L G) (h : ℝ) :
    (∃ n p C g r a, geometric S h n p C g r a) ↔ S.MU ∧ h ≠ 0 :=
  Physics.determination.{u,v}.domain S h

example {L : Type u} {G : Type v} (S : Consequence L G) (m : S.MU)
    (J : ℝ → Set Node) (x : ℝ → Trial) (c : ∀ h, Prefix (J h))
    (ok : ∀ h, Passes (source S) h (J h) (x h)) :
    ∃! y, solved (source S) y ∧ ∀ h i, i ∈ J h → y h i = x h i :=
  ((Physics.determination.{u,v}.systems S).1.mpr m).complete J x c ok

example {L : Type u} {G : Type v} (S : Consequence L G) (m : S.MU) (z : AllScales)
    (ne : z ≠ determinedLaw) :
    ∃ h n p C g r a, ¬(rows S h n p C g r a ↔ (z.1 h).covers n p C g r ∧ a = z.2 h) :=
  ((Physics.determination.{u,v}.systems S).1.mpr m).excludes z ne

open FieldTheory.Vacuum.Finite Matrix in
example {n : ℕ} (h : Closure.GaugeLift n) (X : Gauge.Five) :
    (Closure.action n X)ᵀ * Closure.form (5+n) + Closure.form (5+n) * Closure.action n X = 0 ↔
      X.trace = 0 := (h X).2.1

open Matrix in
example (U : Matrix (Fin 3) (Fin 3) ℂ) (u : Uᴴ * U = 1) : (Transfer.movingProjector U).rank = 5 :=
  (Physics.determination.{0,0}.transfer.2 U u).2.2.2.2.1

example {L : Type u} {G : Type v} (S : Consequence L G) (z : Candidate) :
    z ∈ physicalModels S ↔ ∃! w, w ∈ models (rows S) ∧
      ((fun h : Cal => w.1 h.val), fun h : Cal => w.2 h.val) = z := by
  let d := Physics.determination.{u,v}
  have restricts (w : AllScales) (hw : w ∈ models (rows S)) :
      ((fun h : Cal => w.1 h.val), fun h : Cal => w.2 h.val) ∈ physicalModels S := by
    constructor
    · intro h
      obtain ⟨n,p,C,g,r,a,t⟩ := hw.1 h.val
      exact ⟨n,p,C,g,r,a,(d.geometric_iff S _ _ _ _ _ _ _).mpr ⟨h.property.ne',t⟩⟩
    intro h n p C g r a
    rw [d.geometric_iff,and_iff_right h.property.ne']
    exact hw.2 h.val n p C g r a
  constructor
  · intro hz
    obtain ⟨_,pos,_⟩ := d.oneLaw
    obtain ⟨w,all,_⟩ := d.continuedLaw
    obtain ⟨m,e⟩ := (pos L G S z).mp hz
    have hw := (all L G S w).mpr ⟨m,rfl⟩
    exact ⟨w,⟨hw,((pos L G S _).mp (restricts w hw)).2.trans e.symm⟩,
      fun y hy => ((all L G S y).mp hy.1).2⟩
  rintro ⟨w,⟨hw,rfl⟩,_⟩
  exact restricts w hw
end

section
open Physics.Meeting FieldTheory.Cartan FieldTheory.RealForm
open FieldTheory.Scalar.ReflectedLieAction FieldTheory.Scalar.ReflectedAdjoint
open FieldTheory.Scalar.ReflectedFixedPoints
attribute [local instance] LieRing.ofAssociativeRing

private theorem lift_unique {C : Cov} {i : J} {X Y : Alg 5} (a : Meeting.lift C i X)
    (b : Meeting.lift C i Y) : X = Y := by
  have skew (W : Alg 5) (k l : Ix) : W.val k l = -W.val l k :=
    congrFun (congrFun ((LieAlgebra.Orthogonal.mem_so Ix ℂ _).mp W.property) l) k
  ext k l
  by_cases hl : l = 0
  · subst l
    exact (a.1.1 k).trans (b.1.1 k).symm
  by_cases hk : k = 0
  · subst k
    rw [skew X,skew Y,a.1.1,b.1.1]
  rw [a.1.2 k l hk hl,b.1.2 k l hk hl]

set_option maxHeartbeats 1200000 in
example (E : Set Patch) (A : Set Cov) :
    (∃! q, samples E A q) ↔ (∃ q, samples E A q) ∧ ∃ C ∈ A, C ∈ Observables.massiveCovariances 5 := by
  constructor
  · rintro ⟨q,hq,u⟩
    refine ⟨⟨q,hq⟩,?_⟩
    by_contra h
    have alt : samples E A (q.1+1,q.2) := by
      refine ⟨hq.1,hq.2.1,?_⟩
      intro v hv x hx C hC
      obtain ⟨k,e,_,w⟩ := hq.2.2 v hv x hx C hC
      exact ⟨k,e,fun b t hb ht f => (h ⟨C,hC,b,t,hb,ht,f⟩).elim,w⟩
    have bad : q.1 + 1 = q.1 := congrArg Prod.fst (u _ alt)
    exact one_ne_zero (add_left_cancel (bad.trans (add_zero q.1).symm))
  rintro ⟨⟨q,hq⟩,C,hC,b,t,hb,ht,f⟩
  refine ⟨q,hq,?_⟩
  intro r hr
  obtain ⟨v,hv,x,hx⟩ := hq.1
  obtain ⟨k,e,g,a⟩ := hr.2.2 v hv x hx C hC
  obtain ⟨l,e',g',a'⟩ := hq.2.2 v hv x hx C hC
  refine Prod.ext ?_ ?_
  · rw [(coefficient_iff t ht k _).mp (g b t hb ht f),
      (coefficient_iff t ht l _).mp (g' b t hb ht f)]
    linarith
  funext i j
  obtain ⟨X,Y,hx,hy,hxy⟩ := a i j
  obtain ⟨U,V,hu,hv,huv⟩ := a' i j
  obtain rfl := lift_unique hx hu
  obtain rfl := lift_unique hy hv
  exact unwind (hxy.1.symm.trans huv.1)
end

section
open Dynamics.Opening
open scoped BigOperators

example {L G : Type} (S : Foundation.Root.Consequence L G) (m : S.MU) :
    ∃ w : (Fin 3 → Bool) → ℝ,
      (∀ f, 0 < w f ∧ Equilibrium.Context.Attainable S f) ∧
      (∑ f, w f) = 1 ∧ (∀ f, w (fun i => !(f i)) = w f) ∧
      (∀ (e : Equiv.Perm (Fin 3)) f, w (f ∘ e) = w f) ∧
      (∑ f, w f * sign f 0 * sign f 1) = 1/2 := by
  let w : (Fin 3 → Bool) → ℚ := fun f =>
    if f 0 = f 1 ∧ f 1 = f 2 then 5/16 else 1/16
  let s : (Fin 3 → Bool) → Fin 3 → ℚ := fun f i => if f i then 1 else -1
  have total : (∑ f, w f) = 1 := by decide +kernel
  have corr : (∑ f, w f * s f 0 * s f 1) = 1/2 := by decide +kernel
  have all : ∀ f, 0 < w f := by decide +kernel
  have neg : ∀ f, w (fun i => !(f i)) = w f := by decide +kernel
  refine ⟨fun f => ↑(w f),
    fun f => ⟨by simpa only [Rat.cast_pos] using all f,Equilibrium.Context.all_of_mu S m f⟩,
    by simpa using congrArg (fun z : ℚ => (z : ℝ)) total,fun f => by simp only [neg],?_,?_⟩
  · intro e f
    have a (g : Fin 3 → Bool) : (g 0 = g 1 ∧ g 1 = g 2) ↔ ∀ i j, g i = g j := by
      constructor
      · rintro ⟨b,c⟩ i j
        fin_cases i <;> fin_cases j <;> simp [b,c]
      · exact fun h => ⟨h 0 1,h 1 2⟩
    have k : (∀ i j, (f ∘ e) i = (f ∘ e) j) ↔ ∀ i j, f i = f j :=
      ⟨fun h i j => by simpa using h (e.symm i) (e.symm j),fun h i j => h _ _⟩
    simp only [w,a,k]
  · have t (f : Fin 3 → Bool) (i : Fin 3) : sign f i = (s f i : ℝ) := by
      simp [sign,s,apply_ite (fun z : ℚ => (z : ℝ))]
    simp_rw [t]
    simpa using congrArg (fun z : ℚ => (z : ℝ)) corr
end

example : Physics.OccupationSigns.Agreement := Physics.determination.{0,0}.occupationSigns
example : Physics.SignedAction.Agreement := Physics.determination.{0,0}.signedAction

section
open Physics Matrix

example (M : EightCurrent.Eight) : EightCurrent.silent M ↔ ∃! D, M = EightCurrent.K D :=
  (Physics.determination.{0,0}.eightCurrent.physical M).trans (Physics.determination.{0,0}.eightCurrent.reduction.kernel M)

example (U V : Gauge.Two) : (∃ v : Gauge.Pair, v ≠ 0 ∧ EightEvent.visible U v = EightEvent.visible V v) ↔
    (U - V).det = 0 := Physics.determination.{0,0}.events.separation U V

example (M : EightCurrent.Eight) : (∃ q Z, EightMaxwell.records M q ∧ EightMaxwell.solves q Z) ↔ M.trace = 0 :=
  Physics.determination.{0,0}.transport.netZero M

example (a : ℂ) (Z : EightMaxwell.Vector) (Y : EightCurrent.Three) :
    ∃! M, EightMaxwell.records M (EightMaxwell.decode a Z) ∧ EightPulse.read M = Y :=
  Physics.determination.{0,0}.reconstruct a Z Y

example : (EightCircle.circleOf Gauge.hypercharge ∩ EightCircle.circleOf Gauge.charge).ncard = 3 :=
  Physics.determination.{0,0}.circle.order

example : EightBridge.Intertwines := Physics.determination.{0,0}.mixed.signed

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
    `Physics.ScalarMixture.unique_in_solution, `Physics.ScalarMixture.exists_iff_exact,
    `Physics.ScalarMixture.any_two, `Physics.HorizonFlow.temperature_iff_return,
    `Physics.equationsFromModel, `Physics.equationsFromInference, `Physics.fromTrue, `Physics.oneLaw, `Physics.commonLaw, `Palomar.oneLaw_iff,
    `Physics.Entries.LowWidths.classify, `Physics.Entries.LowWidths.count,
    `Physics.Entries.LowWidths.first_iff,
    `Palomar.models_iff, `Palomar.geometric_iff, `Palomar.Spin.derivative_unique,
    `Palomar.fieldGraph_unique, `Palomar.field_pair_eq,
    `Return.closed_iff, `Return.Grading.universal, `Return.Operators.simultaneous,
    `SignedWords.Packets.determination_of_table, `SignedWords.Packets.two_witnesses,
    `Return.Quotient.maxwell, `Return.Quotient.fixed_clock, `Return.Signal.recovery,
    `Limits.right_limit, `Limits.Spherical.mass,
    `Limits.Static.deSitter_lap, `Limits.Static.criteria, `Limits.Static.slow_limit,
    `Limits.Static.poisson_from_tree, `Limits.Static.vacuum_lap, `Limits.Particle.trajectory_iff,
    `Limits.Slow.solution_iff, `Limits.Slow.spin_to_slow,
    `Physics.Scope.uniqueRun_iff, `Physics.Scope.uniqueOutput_iff,
    `Physics.Scope.distinctHistories, `Physics.Scope.fullRun_iff, `Physics.Scope.models_iff] do
    let deps ← collectAxioms n
    unless deps.all (fun a => axioms.contains a) do
      throwError "Unexpected axioms for {n} {deps}"
    IO.println s!"{n} axioms {deps}"

section
open FieldTheory.Vacuum FieldTheory.Vacuum.WeylBasis FieldTheory.Vacuum.FieldEvolution
open scoped ComplexOrder
local notation "St" => FieldTheory.Vacuum.State FieldTheory.Vacuum.WeylOccupation.FieldAlgebra

example (p : Mode → Bool) : ∃! φ : St, φ 1 = 1 ∧ ∀ i, φ (Equilibrium.Heat.number i) =
    if p i then 1 else 0 :=
  OccupationRecords.definite p

example (R : St → Prop) (h : OccupationSymmetry.Respects R) (β : ℝ)
    (one : ∃! φ, R φ) (tables : ∀ φ, R φ → OccupationSymmetry.GivenTables β φ) :
    ∀ φ, R φ ↔ φ = Equilibrium.Heat.state β :=
  OccupationSymmetry.thermal_rules h tables one

example (β : ℝ) (hb : 0 < β) (φ : St) :
    FlowSymmetry.Symmetric φ ∧ FlowSymmetry.PairTable β φ ↔ KMS fieldEvolution β φ :=
  FlowSymmetry.clock_and_pairs hb φ

example (F G : ℝ → St) (h : ThermalReconstruction.Fluctuations F)
    (k : ThermalReconstruction.Fluctuations G) : ∀ t, 0 < t → F t = G t :=
  ThermalReconstruction.rigidity h k

example : ∃! f : Temp → St, ThermalReconstruction.Fluctuations
    (ThermalReconstruction.atTemperature f) :=
  ThermalReconstruction.uniqueFamily

example {L : Type u} {G : Type v} (S : Consequence L G) (y : (ℝ → Trial) × AllScales) :
    ThermalReconstruction.byFluctuations S y ↔ Entailment.run S y :=
  ThermalReconstruction.run_iff S y

example : ∃ f : ℝ → St, ∀ β, 0 < β →
    f β 1 = 1 ∧ (∀ t X, f β (fieldEvolution t X) = f β X) ∧
      OccupationSymmetry.GivenTables β (f β) ∧ ¬ KMS fieldEvolution β (f β) := by
  obtain ⟨f,_,h,_⟩ := StationaryCoherence.stationaryFamily
  refine ⟨f,fun β hb => ?_⟩
  obtain ⟨u,v,p,_,k⟩ := h β hb
  exact ⟨u,v,fun s => p (OccupationSymmetry.incl s),k⟩
end

example {L : Type u} {G : Type v} (S : Consequence L G) (J : Set Physics.Node) :
    (∃! y, Entries.Holds S J y) ↔ S.MU ∧ J = Set.univ :=
  Entries.whole S J

example {L : Type u} {G : Type v} (S : Consequence L G) (J : Set Physics.Node) :
    (∃! z : AllScales, ∃ x, Entries.Holds S J (x,z)) ↔
      J = {.words}ᶜ ∨ (S.MU ∧ J = Set.univ) :=
  Entries.law_iff S J

section
variable {L : Type u} {G : Type v} (S : Consequence L G)

example (h : ℝ) :
    (Set.range (fun y : {p : Entries.Pair // Entries.Holds S {Node.words}ᶜ p} =>
      (y.val.1 h .words : Words))).ncard = 128 :=
  Entries.LowWidths.count S h

example (y : Entries.Pair) (hy : Entries.Holds S {Node.words}ᶜ y) :
    Entailment.run S y ↔ Equilibrium.Context.Attainable S (fun _ : Fin 3 => true) ∧
      ∀ h (n : ℕ) (lt : n < 3) (g : Fin 3 → Bool), g ∈ (y.1 h .words : Words) 3 →
        (fun i : Fin n => g (Fin.castLE lt.le i)) ∈ (y.1 h .words : Words) n :=
  Entries.LowWidths.first_iff S ⟨y,hy⟩
end

section
variable {L : Type u} {G : Type v} (S : Consequence L G)

example (J : Set Physics.Node) :
    (∃! y, Physics.Scope.retained S J y) ↔ S.MU ∧ J = Set.univ :=
  Physics.Scope.uniqueRun_iff S J

example (J : Set Physics.Node) :
    (∃! z, ∃ x, Physics.Scope.retained S J (x,z)) ↔ J = {.words}ᶜ ∨ (S.MU ∧ J = Set.univ) :=
  Physics.Scope.uniqueOutput_iff S J

example (x : ℝ → Trial) (z : AllScales) :
    Physics.Comparison.run S (x,z) ↔ Physics.Scope.downstream S x z ∧
      S.MU ∧ ∀ h, Entries.LowWidths.Restricts (x h .words) :=
  Physics.Scope.fullRun_iff S x z

example : ∃ x y, x ≠ y ∧ Physics.Scope.downstream S x determinedLaw ∧
    Physics.Scope.downstream S y determinedLaw :=
  Physics.Scope.distinctHistories S

end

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
variable {L : Type u} {G : Type v} {S : Consequence L G} {y : (ℝ → Trial) × AllScales}
    (r : Comparison.run S y) (h : ℝ) (b : Temp)
include r

example {ρ : ℝ} (pos : 0 < ρ) :
    FreeFall.Temperature ρ⁻¹ b.val⁻¹ ↔
      ∃! σ, HorizonFlow.FromTables ((y.2.2 ρ⁻¹).family b) σ ∧ HorizonFlow.FirstReturn σ (2/ρ) :=
  (derivedFromRun ((Comparison.run_iff S y).mp r)).freeFallClock pos b

example {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (m : Ω → ℝ)
    (pos : ∀ᵐ ω ∂μ, 0 < m ω) (nonzero : 0 < ScalarMixture.response μ m 0) :
    (∃! C, C ∈ (y.2.1 h).scalars ∧ ScalarMixture.Matches μ m C) ↔
      ∃ a : ℝ, 0 < a ∧ ∀ᵐ ω ∂μ, m ω = a :=
  (derivedFromRun ((Comparison.run_iff S y).mp r)).scalarMixture h μ m pos nonzero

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
