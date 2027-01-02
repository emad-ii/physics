module

public import MeasurementBridge
public import Limits.AnySpacetime
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section

/-!
# Local dynamics, finite separation, and the scope of the law

For emad-ii/physics at 4e8e6a45004ee39c838cffda888e5829a8737dbf.
The unmodified MeasurementBridge.lean is a companion module.

The Cauchy calculation below uses the law's pointwise Weyl equation. A
spatial jet fixes a temporal component. Realizing such jets at finitely
many events is weaker than solving a spacetime PDE on a neighbourhood.
We keep these claims separate from the existence of a localized physical
preparation or a law coupling it to a writable probe.

## Guide

All theorem names are under Physics.

* CommonLaw.withoutUnique removes the outer uniqueness quantifier.
* LocalInteraction.public_patterns constructs one test field for arbitrary
  finite data on every admitted patch. Only the values of the spinor are
  used in the pulse. Its input is chosen to be local intensity.
* LocalInteraction.solutions_iff deals with the stronger full field equation.
* HomogeneousWave.seven_intensities separates all points of the original
  homogeneous example, at any positive scale, using seven fixed exact waves.
* HomogeneousWave.public_comparison proves that just one appropriately
  chosen wave gives opposite records. It compares two interaction classes.
* HomogeneousWave.reachability_gap instead varies the preparations and
  gives a decoder the whole family of centered fields at once.
* CartanTrial.public_separation and PassiveDynamics.common delimit two
  other routes to a signal, via varying the connection or free evolution.

To reproduce, put MeasurementBridge.lean and this module at the project
root of the indicated revision, after installing its dependencies.

    lake build Solution Derivations.Universality Physics.Cascade.Spectrum Physics.Thermal.Response Limits.AnySpacetime
    lake env lean -DwarningAsError=true -o .lake/build/lib/lean/MeasurementBridge.olean MeasurementBridge.lean
    lake env lean -DwarningAsError=true -o .lake/build/lib/lean/EventSeparation.olean EventSeparation.lean
    lake env leanchecker -v EventSeparation
-/

namespace Physics.CommonLaw
open Palomar
universe u v

/-- The body of oneLaw with the same quantifiers, before the outer binder. -/
def Spec (w : Palomar.Candidate) : Prop :=
  ∀ (L : Type u) (G : Type v) (S : Consequence L G) (z : Palomar.Candidate),
    z ∈ Palomar.physicalModels S ↔
      (∃ a b, S.consistent a ∧ S.valid a b) ∧ z = w

/-- Use one inhabited inference system. No appeal to oneLaw. -/
theorem forced {w z : Palomar.Candidate} (hw : Spec.{u,v} w) (hz : Spec.{u,v} z) :
    w = z := by
  let S : Consequence PUnit.{u+1} PUnit.{v+1} := ⟨fun _ => True, fun _ _ => True⟩
  have h : w ∈ Palomar.physicalModels S :=
    (hw _ _ S w).mpr ⟨⟨.unit,.unit,trivial,trivial⟩,rfl⟩
  exact ((hz _ _ S w).mp h).2

theorem withoutUnique :
    (∃ w, Spec.{u,v} w) ↔ ∃! w, Spec.{u,v} w :=
  ⟨fun ⟨w,h⟩ => ⟨w,h,fun _ k => forced k h⟩, ExistsUnique.exists⟩

end Physics.CommonLaw

namespace Physics.LocalInteraction
open Palomar Palomar.Spin AnySpacetime
open scoped Topology ContDiff Matrix
noncomputable section
universe u v
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 180000

variable {n : ℕ}
abbrev TwoSpin := Fin 2 → ℂ

/-- Spatial labels start at 1. We only use the four-dimensional case
after applying Cartan.onlyThree. -/
def spatial (n : ℕ) (i : Fin 3) : Fin (n+1) := Fin.ofNat (n+1) (i.val+1)
def slot (n : ℕ) : Tetrad → Fin (n+1) := Sum.elim (fun _ => 0) (spatial n)

def brackets (E : Frame n) (x : Point n) : Br := fun a b c =>
  (Cartan.bracket E x (slot n a) (slot n b) (slot n c) : ℂ)

def polarized (t : ℝ) : TwoSpin := ![(t : ℂ),0]

/-- Insert the time component u as the unknown. The spatial components
come from a single scalar function via the actual frame of the patch. -/
def equation (E : Frame n) (f : Point n → ℝ) (x : Point n) (u : TwoSpin) :=
  weyl (brackets E x)
    (Sum.elim (fun _ => u) (fun i => polarized (Cartan.along E (spatial n i) f x)))
    (polarized (f x)) = 0

def velocity (E : Frame n) (f : Point n → ℝ) (x : Point n) : TwoSpin :=
  -((∑ i, spatialBlock i *ᵥ polarized (Cartan.along E (spatial n i) f x)) +
    conn (brackets E x) *ᵥ polarized (f x))

theorem equation_iff (E : Frame n) (f : Point n → ℝ) (x : Point n) (u : TwoSpin) :
    equation E f x u ↔ u = velocity E f x := by
  simp only [equation, weyl_eq, Fintype.sum_sum_type, Finset.univ_unique,
    Finset.sum_singleton, AnySpacetime.S, Sum.elim_inl, Sum.elim_inr,
    Matrix.one_mulVec, add_assoc, velocity, eq_neg_iff_add_eq_zero]

theorem wellPosedAtPoint (E : Frame n) (f : Point n → ℝ) (x : Point n) :
    ∃! u, equation E f x u :=
  ⟨_, (equation_iff ..).mpr rfl, fun _ h => (equation_iff ..).mp h⟩

def dual (E : Frame n) (x : Point n) : Point n →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n+1) => ℝ) (spatial n 0)).comp
    (E x).symm.toContinuousLinearMap

theorem dual_axis (E : Frame n) (x : Point n) (i : Fin 3) :
    dual E x (Cartan.axis E (spatial n i) x) =
      (Pi.single (spatial n i) (1 : ℝ) : Point n) (spatial n 0) := by
  simp only [dual, Cartan.axis, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
  rfl

theorem velocity_at {E : Frame n} {x : Point n} {f : Point n → ℝ} {a : ℝ}
    (three : n = 3) (h : f x = 0) (d : HasFDerivAt f (a • dual E x) x) :
    velocity E f x = polarized a := by
  subst n
  have dz : polarized 0 = 0 := by ext i; fin_cases i <;> simp [polarized]
  rw [velocity,h,dz,Matrix.mulVec_zero,add_zero,Fin.sum_univ_three]
  simp only [Cartan.along, d.fderiv, smul_apply, dual_axis]
  have s0 : spatial 3 0 = 1 := rfl
  have s1 : spatial 3 1 = 2 := rfl
  have s2 : spatial 3 2 = 3 := rfl
  simp only [s0,s1,s2,Pi.single_eq_same, Pi.single_eq_of_ne (show (1 : Fin 4) ≠ 2 by decide),
    Pi.single_eq_of_ne (show (1 : Fin 4) ≠ 3 by decide), smul_eq_mul, mul_one, mul_zero,
    dz, Matrix.mulVec_zero, add_zero, sb0]
  funext i
  fin_cases i <;> simp [polarized]

section Interpolate

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A test function has compact support inside the original domain. -/
def Test (U : Set (Point n)) (f : Point n → V) : Prop :=
  ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ U

theorem localJet {x : Point n} {U : Set (Point n)} (hU : U ∈ 𝓝 x)
    (v : V) (l : Point n →L[ℝ] V) :
    ∃ f, Test U f ∧ f x = v ∧ HasFDerivAt f l x := by
  obtain ⟨b,sub,compact,smooth,_,one⟩ :=
    exists_contDiff_tsupport_subset (n := ⊤) hU
  let g : Point n → V := fun y => l y - l x + v
  have dg : HasFDerivAt g l x := (l.hasFDerivAt.sub_const (l x)).add_const v
  let f : Point n → V := fun z => Real.smoothTransition (2 * b z) • g z
  have eq : f =ᶠ[𝓝 x] g := by
    have nh : {z | (1:ℝ) < 2 * b z} ∈ 𝓝 x :=
      (isOpen_lt continuous_const (continuous_const.mul smooth.continuous)).mem_nhds
        (by simp [one])
    filter_upwards [nh] with z hz
    exact (congrArg (· • g z) (Real.smoothTransition.one_of_one_le (le_of_lt hz))).trans
      (one_smul ℝ _)
  have small : tsupport f ⊆ tsupport b := by
    apply closure_mono
    intro y hy
    change b y ≠ 0
    intro he
    exact hy (by simp [f,he])
  exact ⟨f, ⟨by unfold f g; fun_prop,
    IsCompact.of_isClosed_subset compact (isClosed_tsupport f) small,small.trans sub⟩,
    eq.self_of_nhds.trans (by simp [g]),dg.congr_of_eventuallyEq eq⟩

theorem outside {x : Point n} {f : Point n → V} (h : x ∉ tsupport f) :
    f x = 0 ∧ HasFDerivAt f (0 : Point n →L[ℝ] V) x := by
  refine ⟨image_eq_zero_of_notMem_tsupport h, ?_⟩
  exact (hasFDerivAt_const (0 : V) x).congr_of_eventuallyEq
    (notMem_tsupport_iff_eventuallyEq.mp h)


theorem interpolate (s : Finset (Point n)) (w : Point n → V) (L : Point n → Point n →L[ℝ] V)
    {U : Set (Point n)} (op : IsOpen U) (inside : ∀ x ∈ s, x ∈ U) :
    ∃ f, Test U f ∧ ∀ x ∈ s, f x = w x ∧ HasFDerivAt f (L x) x := by
  classical
  induction s using Finset.induction_on generalizing U with
  | empty =>
    refine ⟨0, ⟨contDiff_const, HasCompactSupport.zero, ?_⟩, by simp⟩
    simp
  | @insert x s fresh ih =>
    have hx : x ∈ U := inside x (Finset.mem_insert_self ..)
    have hxs : x ∉ (s : Set (Point n)) := fresh
    obtain ⟨f,hf,fx,fd⟩ := localJet
      ((op.sdiff s.finite_toSet.isClosed).mem_nhds ⟨hx,hxs⟩) (w x) (L x)
    have h : ∀ y ∈ s, y ∈ U \ {x} := by
      intro y hy
      exact ⟨inside y (Finset.mem_insert_of_mem hy), fun he =>
        fresh ((show y = x from he) ▸ hy)⟩
    obtain ⟨g,hg,hgd⟩ := ih (op.sdiff isClosed_singleton) h
    refine ⟨f + g, ⟨hf.1.add hg.1, hf.2.1.add hg.2.1,
      (tsupport_add f g).trans (Set.union_subset (fun _ a => (hf.2.2 a).1)
        (fun _ a => (hg.2.2 a).1))⟩, ?_⟩
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | k
    · obtain ⟨gz,gd⟩ := outside (f := g) (x := y) (fun e => (hg.2.2 e).2 rfl)
      exact ⟨by simp [fx,gz], by simpa only [add_zero] using fd.add gd⟩
    · obtain ⟨fz,fd'⟩ := outside (f := f) (x := y) (fun e => (hf.2.2 e).2 k)
      obtain ⟨gz,gd⟩ := hgd y k
      exact ⟨by simp [fz,gz], by simpa only [zero_add] using fd'.add gd⟩

end Interpolate

/-- Every prescribed finite tuple of real slopes is forced by one smooth,
compactly supported test. Even the values supplied at those points are
identically zero. This is a theorem about pointwise Cauchy data. -/
theorem finite_slopes {H : ℝ} {v : Spacetime} (a : Cartan.accepts H v)
    (s : Finset (Point v.1)) (inside : ∀ x ∈ s, x ∈ v.2.U) (r : Point v.1 → ℝ) :
    ∃ f, Test v.2.U f ∧ ∀ x ∈ s, f x = 0 ∧
      ∀ u, equation v.2.E f x u ↔ u = polarized (r x) := by
  obtain ⟨f,t,k⟩ := interpolate s (fun _ => 0) (fun x => r x • dual v.2.E x) a.2.1.1 inside
  refine ⟨f,t,fun x hx => ⟨(k x hx).1,fun u => ?_⟩⟩
  rw [equation_iff,velocity_at (Cartan.onlyThree _ _ a.1) (k x hx).1 (k x hx).2]


/-- Directional derivatives here are calculated from the field, not
arguments to the apparatus. Use the actual frame and all four directions. -/
def differential (E : Frame n) (ψ : Point n → TwoSpin) (x : Point n) (i : Tetrad) :=
  fderiv ℝ ψ x (Cartan.axis E (slot n i) x)

def SolvesAt (E : Frame n) (ψ : Point n → TwoSpin) (x : Point n) :=
  weyl (brackets E x) (differential E ψ x) (ψ x) = 0

/-- This stronger predicate will be used only where the field equation
is proved at every point of the domain. -/
def Solution (v : Spacetime) (ψ : Point v.1 → TwoSpin) :=
  (∀ x ∈ v.2.U, DifferentiableAt ℝ ψ x) ∧ ∀ x ∈ v.2.U, SolvesAt v.2.E ψ x

def toChart (E : Frame n) (x : Point n) (d : Tetrad → TwoSpin) :
    Point n →L[ℝ] TwoSpin :=
  ∑ i : Tetrad, ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n+1) => ℝ)
    (slot n i)).comp (E x).symm.toContinuousLinearMap).smulRight (d i)

theorem toChart_axis (three : n = 3) (E : Frame n) (x : Point n)
    (d : Tetrad → TwoSpin) (a : Tetrad) :
    toChart E x d (Cartan.axis E (slot n a) x) = d a := by
  have inj : Function.Injective (slot n) := by
    subst n
    intro i j
    revert i j
    decide
  simp only [toChart,Cartan.axis,sum_apply,
    ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.symm_apply_apply,
    ContinuousLinearMap.proj_apply, Pi.single_apply, inj.eq_iff, ite_smul, zero_smul,
    one_smul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

/-- Interpolate the values with covariant derivative zero at the
specified points. No independent input jet or curvature oracle is needed. -/
theorem finite_fields {H : ℝ} {v : Spacetime} (a : Cartan.accepts H v)
    (s : Finset (Point v.1)) {U : Set (Point v.1)} (op : IsOpen U)
    (inside : ∀ x ∈ s, x ∈ U) (w : Point v.1 → TwoSpin) :
    ∃ ψ, Test U ψ ∧ ∀ x ∈ s, ψ x = w x ∧ SolvesAt v.2.E ψ x := by
  let d (x : Point v.1) (i : Tetrad) :=
    -(AnySpacetime.lift (brackets v.2.E x) i *ᵥ w x)
  obtain ⟨ψ,t,k⟩ := interpolate s w (fun x => toChart v.2.E x (d x)) op inside
  refine ⟨ψ,t,fun x hx => ⟨(k x hx).1,?_⟩⟩
  have eq : differential v.2.E ψ x = d x := by
    funext i
    rw [differential,(k x hx).2.fderiv,toChart_axis (Cartan.onlyThree _ _ a.1)]
  simp only [SolvesAt,eq,(k x hx).1,weyl,d,neg_add_cancel,Matrix.mulVec_zero,
    Finset.sum_const_zero]

/-- All responses to values in the spinor fibre, including arbitrary
nonlinear or binary postprocessing. For any fixed response the exact
condition for finite test data to separate two points is nonconstancy. -/
theorem response_iff {H : ℝ} {v : Spacetime} (a : Cartan.accepts H v)
    {Y : Type*} (R : TwoSpin → Y) {x y : Point v.1}
    (hx : x ∈ v.2.U) (hy : y ∈ v.2.U) :
    (∃ ψ, Test v.2.U ψ ∧ SolvesAt v.2.E ψ x ∧ SolvesAt v.2.E ψ y ∧ R (ψ x) ≠ R (ψ y)) ↔
      x ≠ y ∧ ∃ u w, R u ≠ R w := by
  classical
  refine ⟨fun ⟨ψ,_,_,_,ne⟩ => ⟨fun e => ne (congrArg (R ∘ ψ) e),_,_,ne⟩,?_⟩
  rintro ⟨ne,u,w,diff⟩
  have inside : ∀ z ∈ ({x,y} : Finset _), z ∈ v.2.U := by simp [hx,hy]
  obtain ⟨ψ,t,h⟩ := finite_fields a _ a.2.1.1 inside (fun z => if z = x then u else w)
  obtain ⟨px,sx⟩ := h x (by simp)
  obtain ⟨py,sy⟩ := h y (by simp)
  exact ⟨ψ,t,sx,sy,by simpa only [px,py,ite_true,ite_eq_right (Ne.symm ne)] using diff⟩

end
end Physics.LocalInteraction

namespace Physics.LocalInteraction
open NormedSpace Palomar PhysicalRecord RecordDynamics ArrivalMemory
noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 110000

theorem complete_algebra : CompleteSpace ↥Palomar.fieldAlgebra := by
  rw [Palomar.fieldAlgebra_eq]
  infer_instance

variable {A : Palomar.Algebra} (M : Apparatus A) (α : FlowFor A) (φ : StateFor A)

/-- A fixed generator of the first memory's turn, from the field algebra. -/
def generator : ↥A := M.write.choose
theorem selfAdjoint : star (generator M) = generator M := M.write.choose_spec.1

/-- An analogue input changes the rate of the same generator at each site. -/
def evolution (r t : ℝ) : ↥A :=
  NormedSpace.exp (t • (Complex.I • (r • generator M)))

theorem evolves [CompleteSpace ↥A] (r t : ℝ) :
    HasDerivAt (evolution M r)
      (evolution M r t * (Complex.I • (r • generator M))) t :=
  hasDerivAt_exp_smul_const _ _

theorem initial (r : ℝ) : evolution M r 0 = 1 := by
  rw [evolution,zero_smul,NormedSpace.exp_zero]

theorem unitary [CompleteSpace ↥A] (r t : ℝ) :
    star (evolution M r t) * evolution M r t = 1 ∧
      evolution M r t * star (evolution M r t) = 1 := by
  let X := t • (Complex.I • (r • generator M))
  have skew : star X = -X := by simp [X,star_smul,selfAdjoint]
  have rev : star (evolution M r t) = NormedSpace.exp (-X) :=
    (NormedSpace.star_exp X).trans (congrArg NormedSpace.exp skew)
  rw [rev]
  change NormedSpace.exp (-X) * NormedSpace.exp X = 1 ∧
    NormedSpace.exp X * NormedSpace.exp (-X) = 1
  have ball (x : ↥A) : x ∈ Metric.eball 0 (expSeries ℝ ↥A).radius :=
    (expSeries_radius_eq_top ℝ ↥A).symm ▸ edist_lt_top _ _
  rw [← exp_add_of_commute_of_mem_ball (Commute.refl X).neg_left (ball _) (ball _),
    ← exp_add_of_commute_of_mem_ball (Commute.refl X).neg_right (ball _) (ball _), neg_add_cancel,
    add_neg_cancel,NormedSpace.exp_zero]
  exact ⟨rfl,rfl⟩

theorem full_turn : evolution M 1 (Real.pi / 2) = M.first.K := by
  have h := M.write.choose_spec.2.1
  rw [Complex.coe_smul] at h
  rw [evolution,one_smul]
  exact h

theorem no_turn (t : ℝ) : evolution M 0 t = 1 := by
  rw [evolution,zero_smul,smul_zero,smul_zero,NormedSpace.exp_zero]

/-- Only occupation of the second pair is read. The coupling to the first
is the same fixed gate for every input and every delay. -/
def readout (r s t : ℝ) : ℝ :=
  let U := evolution M r (Real.pi / 2)
  let W := M.first.gate M.second
  (φ (U * α s (W * α t M.second.N * star W) * star U)).re

theorem readout_bit (ready : M.ready α φ) (b : Bool) (s t : ℝ) :
    readout M α φ (if b then 1 else 0) s t = if b then 1 else 0 := by
  have recd := value M.separate ready.1 ready.2 [(b,s)] t
  cases b
  · simpa only [Bool.false_eq_true, ite_false, readout, no_turn, one_mul, star_one, mul_one,
      output, Device.after, Device.run, Device.kick, parity, Bool.xor_false] using recd
  · simp only [ite_true, readout, full_turn]
    exact recd

end
end Physics.LocalInteraction

namespace Physics.LocalInteraction
open Palomar PhysicalRecord BinaryReaders
open scoped ContDiff
noncomputable section
universe u v
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 150000

/-- No spacetime coordinate enters this example of a local coupling. -/
def intensity (p : TwoSpin) : ℝ :=
  Complex.normSq (p 0) + Complex.normSq (p 1)

theorem intensity_bit (b : Bool) :
    intensity (polarized (if b then 1 else 0)) = if b then 1 else 0 := by
  cases b <;> simp [intensity,polarized]

variable {A : Palomar.Algebra} (M : Apparatus A) (α : FlowFor A) (φ : StateFor A)
variable {L : Type u} {G : Type v} (S : Consequence L G)

def report (k : TwoSpin → ℝ) (q : Reader) (a s t : ℝ) (p : TwoSpin) : Bool :=
  q.bit (a * readout M α φ (k p) s t)

/-- All settings and field values are permitted as contexts. Inference
is constrained by the actual output. No event identifier or prescribed
bit occurs in the context or the update rule. -/
def observer (k : TwoSpin → ℝ) (q : Reader) (a s t : ℝ) :
    Consequence (L × Bool) (G × TwoSpin) where
  consistent c := S.consistent c.1
  valid c l := S.valid c.1 l.1 ∧ report M α φ k q a s t c.2 = l.2

/-- The full public model set is insensitive to which of the couplings
is used. This holds also in the absence of any consistent inference. -/
theorem same_models (k : TwoSpin → ℝ) (q : Reader) (a s t : ℝ) :
    Palomar.physicalModels (observer M α φ S k q a s t) = Palomar.physicalModels S := by
  obtain ⟨_,law,_⟩ := Physics.oneLaw.{u,v}
  ext z
  rw [law,law]
  refine and_congr_left' ?_
  constructor
  · rintro ⟨⟨g,_⟩,⟨l,_⟩,c,h,_⟩
    exact ⟨g,l,c,h⟩
  · rintro ⟨g,l,c,h⟩
    exact ⟨(g,0),(l,report M α φ k q a s t 0),c,h,rfl⟩

variable {M α φ S}

theorem finite_records (ready : M.ready α φ) {H : ℝ} {V : Spacetime}
    (adm : Cartan.accepts H V) (s : Finset (Point V.1))
    {U : Set (Point V.1)} (op : IsOpen U) (sub : U ⊆ V.2.U) (inside : ∀ x ∈ s, x ∈ U)
    (b : Point V.1 → Bool) :
    ∃ ψ, Test U ψ ∧ Test V.2.U ψ ∧ ∀ x ∈ s, SolvesAt V.2.E ψ x ∧
      ∀ t r, readout M α φ (intensity (ψ x)) t r = if b x then 1 else 0 := by
  obtain ⟨ψ,hψ,k⟩ := finite_fields adm s op inside
    (fun x => polarized (if b x then 1 else 0))
  refine ⟨ψ,hψ,⟨hψ.1,hψ.2.1,hψ.2.2.trans sub⟩,fun x hx => ⟨(k x hx).2,fun t r => ?_⟩⟩
  rw [(k x hx).1,intensity_bit, readout_bit M α φ ready]

/-- One apparatus works at every positive scale, on every patch in the
law, for all finite event sets and every pattern, even on an arbitrarily
small open neighbourhood of that set. The Weyl constraint is imposed at
the sampled events. The input to the generator here is local intensity. -/
theorem public_patterns :
    ∃ M : Apparatus Palomar.fieldAlgebra,
      ∀ (L : Type u) (G : Type v) (S : Consequence L G) (z : Palomar.Candidate),
      z ∈ Palomar.physicalModels S → ∀ h, ∀ V ∈ (z.1 h).patches,
      ∀ q : Reader, ∃ a, q.bit a ≠ q.bit 0 ∧
      ∀ s : Finset (Point V.1), ∀ U ⊆ V.2.U, IsOpen U → (∀ x ∈ s, x ∈ U) →
      ∀ b : Point V.1 → Bool, ∃ ψ, Test U ψ ∧
        ∀ x ∈ s, SolvesAt V.2.E ψ x ∧ ∀ t r : ℝ,
          let T := observer M (z.2 h).flow (z.1 h).report.2.1 S intensity q a t r
          z ∈ Palomar.physicalModels T ∧
          ∀ w, S.CI w → ∀ answer, T.CI ((w.1,ψ x),(w.2,answer)) ↔
            answer = (if b x then q.bit a else q.bit 0) := by
  obtain ⟨M,hM⟩ := PhysicalRecord.common.{u,v}
  refine ⟨M,fun L G S z hz h V hv q => ?_⟩
  obtain ⟨n,p,C,g,f,α,row⟩ := hz.1 h
  obtain ⟨hn,hp,hC,hc,ht,_,hr⟩ := ((hz.2 h n p C g f α).mp row).1
  have cov : (z.1 h).covers n p C {g with patch := V} f := ⟨hn,hp,hC,hc,ht,hv,hr⟩
  have geom := (hz.2 h n p C {g with patch := V} f (z.2 h)).mpr ⟨cov,rfl⟩
  obtain ⟨_,_,_,adm,_⟩ := geom.1.1
  obtain ⟨a,ha⟩ := q.calibration
  refine ⟨a,ha,fun s U sub op inside b => ?_⟩
  obtain ⟨ψ,d,_,k⟩ := finite_records (V := V) (hM L G S z hz h) adm s op sub inside b
  refine ⟨ψ,d,fun x hx => ⟨(k x hx).1,fun t r => ?_⟩⟩
  dsimp only
  refine ⟨by rw [same_models]; exact hz,fun w hw answer => ?_⟩
  have e : report M (z.2 h).flow (z.1 h).report.2.1 intensity q a t r (ψ x) =
      (if b x then q.bit a else q.bit 0) := by
    rw [report,(k x hx).2 t r]
    cases b x <;> simp
  exact ⟨fun k => k.2.2.symm.trans e,fun b' => ⟨hw.1,hw.2,e.trans b'.symm⟩⟩

/-- The whole class of local response functions. The set F of fields
can be arbitrary, e.g. all solutions or all reachable preparations. -/
def Discerns {X : Type} (M : Apparatus A) (α : FlowFor A) (φ : StateFor A)
    (S : Consequence L G) (F : Set (X → TwoSpin)) (K : Set (TwoSpin → ℝ))
    (q : Reader) (a s t : ℝ) (x y : X) : Prop :=
  ∃ ψ ∈ F, ∃ k ∈ K, SoundDistinction.separatesAt S.CI (fun _ : Unit => True)
    (fun _ z => report M α φ k q a s t (ψ z)) x y

variable {X : Type} {q : Reader} {a : ℝ}

theorem discernment_iff (ready : M.ready α φ) (m : S.MU) (cal : q.bit a ≠ q.bit 0)
    (F : Set (X → TwoSpin)) (s t : ℝ) (x y : X) :
    Discerns M α φ S F Set.univ q a s t x y ↔ ∃ ψ ∈ F, ψ x ≠ ψ y := by
  refine ⟨fun ⟨ψ,hψ,k,_,sep⟩ => ⟨ψ,hψ,fun e => ?_⟩,?_⟩
  · exact (SoundDistinction.accessible _ _ _ ((SoundDistinction.distinction_iff _).mpr m)
      x y).mp sep (.step (r := ()) trivial (congrArg (report M α φ k q a s t) e))
  rintro ⟨ψ,hψ,ne⟩
  let k : TwoSpin → ℝ := fun p => ‖p - ψ y‖ / ‖ψ x - ψ y‖
  have left : k (ψ x) = 1 := div_self (norm_ne_zero_iff.mpr (sub_ne_zero.mpr ne))
  have right : k (ψ y) = 0 := by simp [k]
  refine ⟨ψ,hψ,k,Set.mem_univ _,?_⟩
  rw [SoundDistinction.accessible _ _ _ ((SoundDistinction.distinction_iff _).mpr m)]
  intro link
  have e := SoundDistinction.single link
  change report M α φ k q a s t (ψ x) = report M α φ k q a s t (ψ y) at e
  have one : readout M α φ 1 s t = 1 := readout_bit M α φ ready true s t
  have zero : readout M α φ 0 s t = 0 := readout_bit M α φ ready false s t
  rw [report,report,left,right,one,zero] at e
  exact cal (by simpa using e)

/-- Every real pulse strength is present, without any dependence on
the local field. This is a class of interactions, not one detector. -/
def uniform : Set (TwoSpin → ℝ) := Set.range fun r => fun _ => r

theorem same_one_site (p : TwoSpin) : (fun k : TwoSpin → ℝ => k p) '' uniform = Set.univ := by
  exact Set.eq_univ_of_forall fun r => ⟨fun _ => r, ⟨r,rfl⟩,rfl⟩

/-- This includes arbitrarily chosen fields, readers, delays and gains.
No choice of these, even outside the free equations, helps this family. -/
theorem blind (M : Apparatus A) (α : FlowFor A) (φ : StateFor A) (S : Consequence L G)
    (F : Set (X → TwoSpin)) (q : Reader) (a s t : ℝ) (x y : X) :
    ¬ Discerns M α φ S F uniform q a s t x y := by
  rintro ⟨ψ,_,_,⟨r,rfl⟩,T,w,ok,hx,hy⟩
  obtain ⟨_,_,h⟩ := ok.2 () trivial
  exact hy ((h y w).mp ((h x w).mpr hx))

/-- An actual solution on every patch, including disconnected patches. -/
theorem zero_solution (V : Spacetime) : Solution V 0 := by
  refine ⟨fun _ _ => differentiableAt_const _, fun x _ => ?_⟩
  have d : differential V.2.E 0 x = 0 := by
    funext i
    rw [differential,show (0 : Point V.1 → TwoSpin) = fun _ => 0 from rfl,
      fderiv_const_apply]
    rfl
  simp only [SolvesAt,d,Pi.zero_apply,AnySpacetime.weyl, Matrix.mulVec_zero,add_zero,
    Finset.sum_const_zero]

/-- Working on the actual solution space requires exactly separation
by the solution values. Here there is no finite-jet relaxation. -/
theorem solutions_iff (ready : M.ready α φ) (m : S.MU) (cal : q.bit a ≠ q.bit 0)
    (V : Spacetime) (s t : ℝ) (x y : Point V.1) :
    Discerns M α φ S {ψ | Solution V ψ} Set.univ q a s t x y ↔
      ∃ ψ, Solution V ψ ∧ ψ x ≠ ψ y :=
  discernment_iff ready m cal _ _ _ _ _

/-- Either family can be added to the same model while requiring that
every observer has exactly its original physical models. This requirement
by itself cannot choose between them. The two families have identical
single-site capacity and use the same pulse, gate and reader. -/
theorem alternatives (ready : M.ready α φ) (m : S.MU) (cal : q.bit a ≠ q.bit 0)
    (F : Set (X → TwoSpin)) (s t : ℝ) (x y : X) (sep : ∃ ψ ∈ F, ψ x ≠ ψ y) :
    (∀ K : Set (TwoSpin → ℝ), ∀ k ∈ K,
      Palomar.physicalModels (observer M α φ S k q a s t) = Palomar.physicalModels S) ∧
    (∀ p : TwoSpin, (fun k : TwoSpin → ℝ => k p) '' uniform = (fun k : TwoSpin → ℝ => k p) '' Set.univ) ∧
    ¬Discerns M α φ S F uniform q a s t x y ∧
    Discerns M α φ S F Set.univ q a s t x y := by
  refine ⟨fun _ k _ => same_models M α φ S k q a s t,fun p => ?_,
    blind M α φ S F q a s t x y,(discernment_iff ready m cal F s t x y).mpr sep⟩
  rw [same_one_site]
  symm
  exact Set.eq_univ_of_forall fun r => ⟨fun _ : TwoSpin => r,Set.mem_univ _,rfl⟩

/-- A full supply of finite compatible test data, on the same domain. -/
def testsAt (V : Spacetime) (x y : Point V.1) : Set (Point V.1 → TwoSpin) :=
  {ψ | Test V.2.U ψ ∧ SolvesAt V.2.E ψ x ∧ SolvesAt V.2.E ψ y}

/-- The two compared classes have exactly the same fields available.
Closure under the public equations, even together with every constant
pulse amplitude and every finite compatible field test, is insufficient
to force a coupling. No reachability predicate occurs in physicalModels. -/
theorem compatible_classes (ready : M.ready α φ) (m : S.MU) (cal : q.bit a ≠ q.bit 0)
    {H : ℝ} {V : Spacetime} (adm : Cartan.accepts H V)
    {x y : Point V.1} (hx : x ∈ V.2.U) (hy : y ∈ V.2.U) (ne : x ≠ y) (s t : ℝ) :
    (∀ k, Palomar.physicalModels (observer M α φ S k q a s t) = Palomar.physicalModels S) ∧
    ¬ Discerns M α φ S (testsAt V x y) uniform q a s t x y ∧
    Discerns M α φ S (testsAt V x y) Set.univ q a s t x y := by
  obtain ⟨ψ,f,sx,sy,d⟩ := (response_iff adm id hx hy).mpr
    ⟨ne,0,1,zero_ne_one⟩
  have h := alternatives ready m cal (testsAt V x y) s t x y ⟨ψ,⟨f,sx,sy⟩,d⟩
  exact ⟨fun k => h.1 Set.univ k (Set.mem_univ _),h.2.2⟩

end
end Physics.LocalInteraction

/-!
# An admitted geometry with translation symmetry

The data here are deliberately generous. At an event we hand over the whole
candidate (including every report and flow at every scale), together with
the domain, frame and connection at *all* displacements from that event.
The event itself is not supplied as an absolute label. This is a statement
about all inferences from those data. A physical marker left at a fixed
place as the event varies would supply additional relational information.
-/

namespace Physics.TranslationPair
open Palomar
noncomputable section
universe u v w
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

/-- The existing constant-curvature witness, in public patch notation. -/
def background (H : ℝ) : Palomar.Patch 3 :=
  ⟨(Uniform.curved 3 H).E,(Uniform.curved 3 H).Γ,(Uniform.curved 3 H).U⟩

theorem accepts (H : ℝ) : Cartan.accepts H ⟨3,background H⟩ := by
  let r := Cartan.responses.symm (Uniform.witness H)
  have a : Uniform.Admissible H (Uniform.witness H).1 (Uniform.witness H).2 :=
    (Uniform.atFour H _ _).mpr (Uniform.canonical H)
  refine ⟨(vacuumDimension H 3).mpr rfl, Uniform.curved_regular 3 H,
    r.1, r.2, (Cartan.response_stock H r).mpr a, ?_⟩
  intro x hx e
  change (∀ i j, (Uniform.witness H).1 i j (Uniform.datum (Uniform.torsion (Uniform.curved 3 H) x)
    (Uniform.curvature (Uniform.curved 3 H) x) e) = 0) ∧
      ∀ i, (Uniform.witness H).2 i (Uniform.datum (Uniform.torsion (Uniform.curved 3 H) x)
        (Uniform.curvature (Uniform.curved 3 H) x) e) = 0
  change x ∈ (Uniform.curved 3 H).U at hx
  rw [Uniform.curved_torsion hx,Uniform.curved_curvature hx]
  exact ⟨fun i j => Uniform.tors_zero 0 1 i j _ e,a.calibrated e⟩

variable {L : Type u} {G : Type v} {S : Consequence L G} {z : Palomar.Candidate}

/-- Every actual public solution includes this geometry at every scale. -/
theorem covered (hz : z ∈ Palomar.physicalModels S) (h : Cal) :
    ∃ n p C a R, (z.1 h).covers n p C ⟨a,R,⟨3,background h.val⟩⟩ (z.1 h).report := by
  obtain ⟨n,p,C,g,r,b,row⟩ := hz.1 h
  obtain ⟨⟨⟨d,hn,hd,ha,q⟩,rest⟩,more⟩ := row
  have three := Cartan.onlyThree h.val g.patch.1 ha.1
  let g' : Geometry := ⟨g.coefficient,g.planes,⟨3,background h.val⟩⟩
  have cov := ((hz.2 h n p C g' r b).mp
    ⟨⟨⟨d,hn,three.symm.trans hd,accepts h.val,q⟩,rest⟩,more⟩).1
  refine ⟨n,p,C,g.coefficient,g.planes,?_⟩
  have eq : r = (z.1 h).report := cov.2.2.2.2.2.2
  exact eq ▸ cov

/-- Retain the fields even outside the domain, along with the domain itself. -/
def centered (p : Palomar.Patch 3) (x : Point 3) : Palomar.Patch 3 :=
  ⟨fun d => p.E (x + d), fun d => p.Γ (x + d), {d | x + d ∈ p.U}⟩

def data (z : Palomar.Candidate) (h : Cal) (x : Point 3) :=
  (z, centered (background h.val) x)

theorem equal_data (z : Palomar.Candidate) (h : Cal) (x y : Point 3) :
    data z h x = data z h y ↔ x 0 = y 0 := by
  constructor
  · intro e
    have dom := congrArg (fun p : Palomar.Candidate × Palomar.Patch 3 => p.2.U) e
    have imp (x y : Point 3)
        (same : (centered (background h.val) x).U = (centered (background h.val) y).U) :
        y 0 ≤ x 0 := by
      by_contra! hy
      let d : Point 3 := fun _ => -h.val⁻¹ - x 0
      have hz : Uniform.speed h.val (x + d) = 0 := by
        simp only [Uniform.speed, Pi.add_apply, d]
        field_simp [h.property.ne']
        ring
      have pos : d ∈ (centered (background h.val) y).U := by
        change 0 < Uniform.speed h.val (y + d)
        simp only [Uniform.speed, Pi.add_apply] at hz ⊢
        nlinarith [mul_pos h.property (sub_pos.mpr hy)]
      rw [← same] at pos
      exact (ne_of_gt (show 0 < Uniform.speed h.val (x + d) from pos)) hz
    exact le_antisymm (imp y x dom.symm) (imp x y dom)
  · intro e
    simp only [data,centered,background,Uniform.curved,Uniform.cE,Uniform.speed,
      Set.mem_ofPred_eq,Pi.add_apply,e]
    rfl

/-- Exact partition under all sound tests of the entire centered data. -/
theorem sound_partition (hz : z ∈ Palomar.physicalModels S) (h : Cal) (x y : Point 3) :
    SoundDistinction.separatesAt S.CI (fun _ : Unit => True)
      (fun _ => data z h) x y ↔ x 0 ≠ y 0 := by
  obtain ⟨_,law,_⟩ := Physics.oneLaw.{u,v}
  obtain ⟨g,l,c,v⟩ := ((law L G S z).mp hz).1
  have m : S.MU := ⟨(g,l),c,v⟩
  rw [SoundDistinction.accessible _ _ _ ((SoundDistinction.distinction_iff _).mpr m)]
  exact ⟨fun n e => n (.step (r:=()) trivial ((equal_data z h x y).mpr e)),
    fun n link => n ((equal_data z h x y).mp (SoundDistinction.single link))⟩

/-- One pair defeats the entire class of decoders of these data at once.
In particular the decoder may implement an arbitrary adaptive strategy. -/
theorem obstruction (hz : z ∈ Palomar.physicalModels S) (h : Cal) :
    (∃ n p C a R, (z.1 h).covers n p C ⟨a,R,⟨3,background h.val⟩⟩ (z.1 h).report) ∧
    ∃ x ∈ (background h.val).U, ∃ y ∈ (background h.val).U, x ≠ y ∧
      (∀ (Y : Type w) (decode : Palomar.Candidate × Palomar.Patch 3 → Y),
        decode (data z h x) = decode (data z h y)) ∧
      ¬SoundDistinction.separatesAt S.CI (fun _ : Unit => True)
        (fun _ => data z h) x y := by
  let y : Point 3 := Pi.single 1 1
  have e : (0 : Point 3) 0 = y 0 := by simp [y]
  refine ⟨covered hz h,0,?_,y,?_,?_,fun _ f => congrArg f ((equal_data z h 0 y).mpr e),
    fun s => ((sound_partition hz h 0 y).mp s) e⟩
  · simp [background,Uniform.curved,Uniform.speed]
  · simp [background,Uniform.curved,Uniform.speed,← e]
  · intro eq
    have := congrFun eq 1
    simp [y] at this

end
end Physics.TranslationPair

namespace Physics.HomogeneousWave
open Palomar Palomar.Spin LocalInteraction AnySpacetime TranslationPair
open scoped Matrix
noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 180000

/-- The connection term on the homogeneous patch. -/
theorem connection {H : ℝ} {x : Point 3} (hx : x ∈ (background H).U) :
    conn (LocalInteraction.brackets (background H).E x) = (-((3/2:ℝ)*H)) • (1 : W) := by
  let g : Tetrad → ℂ := Sum.elim (fun _ => -(H:ℂ)) (fun _ => 0)
  have m (a b : Tetrad) : (Uniform.gm (LocalInteraction.slot 3 a) (LocalInteraction.slot 3 b) : ℂ) = if a = b then η a else 0 := by
    have inj : Function.Injective (LocalInteraction.slot 3) := by intro i j; revert i j; decide
    have ne (i : Fin 3) : spatial 3 i ≠ 0 := by revert i; decide
    simp only [Uniform.gm,inj.eq_iff]
    cases a <;> simp [Uniform.sg,LocalInteraction.slot,ne,η,apply_ite Complex.ofReal]
  have t (a : Tetrad) :
      (H:ℂ) * ((Pi.single (LocalInteraction.slot 3 a) 1 : Point 3) 0 : ℂ) = -g a := by
    have ne (i : Fin 3) : (0 : Fin 4) ≠ spatial 3 i := by revert i; decide
    cases a <;> simp [g,LocalInteraction.slot,ne]
  have br : LocalInteraction.brackets (background H).E x =
      fun a b e => (1:ℂ) * ((0:Br) a b e - (g a * (if b = e then η b else 0) -
        g b * (if a = e then η a else 0))) := by
    funext a b e
    change (Uniform.bracket (Uniform.cE H) x (LocalInteraction.slot 3 a) (LocalInteraction.slot 3 b) (LocalInteraction.slot 3 e) : ℂ) = _
    change x ∈ (Uniform.curved 3 H).U at hx
    rw [Uniform.curved_bracket hx]
    simp only [Complex.ofReal_mul,Complex.ofReal_sub,m,mul_sub,← mul_assoc,t,Pi.zero_apply]
    ring
  have z : conn 0 = 0 := by simp [conn,AnySpacetime.lift]
  rw [br,shift,z]
  simp only [grad,g,S,Fintype.sum_sum_type,Finset.univ_unique,Finset.sum_singleton,
      Sum.elim_inl,Sum.elim_inr,zero_smul,Finset.sum_const_zero,add_zero,zero_add,one_smul]
  ext i j
  simp [Complex.real_smul]
  ring

def weight (H : ℝ) (x : Point 3) : ℝ := Uniform.speed H x ^ (3/2:ℝ)
def flat (i : Fin 3) (b v : TwoSpin) (x : Point 3) : TwoSpin :=
  b + (x (spatial 3 i) • v - x 0 • (spatialBlock i *ᵥ v))

def wave (H : ℝ) (i : Fin 3) (b v : TwoSpin) (x : Point 3) : TwoSpin :=
  weight H x • flat i b v x

def proj (j : Fin 4) : Point 3 →L[ℝ] ℝ := ContinuousLinearMap.proj j

theorem dw {H : ℝ} {x : Point 3} (hx : x ∈ (background H).U) :
    HasFDerivAt (weight H)
      (((3/2:ℝ)*H*weight H x / Uniform.speed H x) • proj 0) x := by
  have hs : HasFDerivAt (Uniform.speed H) (H • proj 0) x :=
    (((proj 0).hasFDerivAt (x := x)).const_mul H).const_add 1
  have pos : 0 < Uniform.speed H x := hx
  have h := hs.rpow_const (p:= (3/2:ℝ)) (.inl pos.ne')
  rw [Real.rpow_sub_one pos.ne',smul_smul] at h
  convert! h using 2
  unfold weight
  ring

theorem df (i : Fin 3) (b v : TwoSpin) (x : Point 3) :
    HasFDerivAt (flat i b v)
      ((proj (spatial 3 i)).smulRight v - (proj 0).smulRight (spatialBlock i *ᵥ v)) x :=
  ((((proj (spatial 3 i)).hasFDerivAt (x := x)).smul_const v).sub
    (((proj 0).hasFDerivAt (x := x)).smul_const (spatialBlock i *ᵥ v))).const_add b

theorem solved (H : ℝ) (i : Fin 3) (b v : TwoSpin) :
    Solution ⟨3,background H⟩ (wave H i b v) := by
  refine ⟨fun x hx => ((dw hx).smul (df i b v x)).differentiableAt, fun x hx => ?_⟩
  change x ∈ (background H).U at hx
  have pos : 0 < Uniform.speed H x := hx
  have ax (j : Fin 4) : Cartan.axis (background H).E j x =
      Uniform.speed H x • (Pi.single j 1 : Point 3) :=
    (Uniform.curved_axis (n:=3) (k:=H) hx j).self_of_nhds
  have d := (dw hx).smul (df i b v x)
  have sp (j k : Fin 3) : spatial 3 j = spatial 3 k ↔ j = k := by revert j k; decide
  have z (j : Fin 3) : spatial 3 j ≠ 0 := by revert j; decide
  have z' (j : Fin 3) : (0 : Fin 4) ≠ spatial 3 j := by revert j; decide
  have dt : differential (background H).E (wave H i b v) x (.inl ()) =
      -(Uniform.speed H x * weight H x) • (spatialBlock i *ᵥ v) +
      ((3/2:ℝ)*H) • wave H i b v x := by
    change fderiv ℝ (weight H • flat i b v) x (Cartan.axis (background H).E 0 x) = _
    rw [d.fderiv,ax]
    simp [proj,z,wave,smul_smul,mul_div_cancel₀ _ pos.ne']
  have ds (j : Fin 3) : differential (background H).E (wave H i b v) x (.inr j) =
      if i = j then (Uniform.speed H x * weight H x) • v else 0 := by
    change fderiv ℝ (weight H • flat i b v) x (Cartan.axis (background H).E (spatial 3 j) x) = _
    rw [d.fderiv,ax]
    by_cases e : i = j <;> simp [e,proj,z',sp,smul_smul]
  change SolvesAt (background H).E (wave H i b v) x
  rw [SolvesAt,weyl_eq,connection hx,Matrix.smul_mulVec,Matrix.one_mulVec]
  simp only [Fintype.sum_sum_type,Finset.univ_unique,Finset.sum_singleton,
    S, PUnit.default_eq_unit,Sum.elim_inl, Sum.elim_inr,dt,ds,Matrix.one_mulVec,
    apply_ite (Matrix.mulVec _),Matrix.mulVec_zero,Finset.sum_ite_eq,Finset.mem_univ,
    ite_true,Matrix.mulVec_smul,neg_smul]
  abel


/-- A fixed family of four solutions, chosen before any events. -/
def probe (H : ℝ) : Option (Fin 3) → Point 3 → TwoSpin
  | none => wave H 0 (polarized 1) 0
  | some i => wave H i 0 (polarized 1)

theorem probe_solves (H : ℝ) (j : Option (Fin 3)) :
    Solution ⟨3,background H⟩ (probe H j) := by
  cases j <;> exact solved _ _ _ _

def signal (H : ℝ) (x : Point 3) (j : Option (Fin 3)) : ℝ :=
  (probe H j x 0).re

theorem base_signal (H : ℝ) (x : Point 3) :
    signal H x none = weight H x := by
  simp [signal,probe,wave,flat,polarized,Complex.real_smul]

theorem axis_signal (H : ℝ) (x : Point 3) (i : Fin 3) :
    signal H x (some i) = weight H x *
      (x (spatial 3 i) - x 0 * ((spatialBlock i *ᵥ polarized 1) 0).re) := by
  simp [signal,probe,wave,flat,polarized,Complex.real_smul]
  left
  change ((x 0 • ((spatialBlock i *ᵥ ![1,0]) 0) : ℂ)).re = _
  simp [Complex.real_smul]

theorem fixed_four (h : Cal) {x y : Point 3}
    (hx : x ∈ (background h.val).U) (hy : y ∈ (background h.val).U) :
    signal h.val x = signal h.val y ↔ x = y := by
  have px : 0 < Uniform.speed h.val x := hx
  have py : 0 < Uniform.speed h.val y := hy
  have nz : weight h.val x ≠ 0 := (Real.rpow_pos_of_pos px _).ne'
  refine ⟨fun e => ?_,congrArg _⟩
  have w := congrFun e none
  rw [base_signal,base_signal] at w
  have t := (Real.rpow_left_inj px.le py.le (show (3/2:ℝ) ≠ 0 by norm_num)).mp w
  have time : x 0 = y 0 := mul_left_cancel₀ h.property.ne' (add_left_cancel t)
  have space (i : Fin 3) : x (spatial 3 i) = y (spatial 3 i) := by
    have p := congrFun e (some i)
    rw [axis_signal,axis_signal,← w,time] at p
    exact sub_left_inj.mp (mul_left_cancel₀ nz p)
  funext j
  fin_cases j
  · exact time
  · exact space 0
  · exact space 1
  · exact space 2

end
end Physics.HomogeneousWave

namespace Physics.HomogeneousWave
open Palomar LocalInteraction TranslationPair
noncomputable section
set_option maxHeartbeats 1200000

/-- One common reference and four real Hermitian pairings. No individual
phase or component is read by this comparison. -/
def overlap (H : ℝ) (x : Point 3) (j : Option (Fin 3)) : ℝ :=
  (∑ a : Fin 2, star (probe H none x a) * probe H j x a).re

theorem overlap_eq (H : ℝ) (x : Point 3) (j : Option (Fin 3)) :
    overlap H x j = weight H x * signal H x j := by
  have e : probe H none x = polarized (weight H x) := by
    ext i
    fin_cases i <;> simp [probe,wave,flat,polarized,Complex.real_smul]
  rw [overlap,Fin.sum_univ_two,e]
  simp [polarized,signal]

theorem overlap_four (h : Cal) {x y : Point 3}
    (hx : x ∈ (background h.val).U) (hy : y ∈ (background h.val).U) :
    overlap h.val x = overlap h.val y ↔ x = y := by
  have px : 0 < weight h.val x := Real.rpow_pos_of_pos (show 0 < Uniform.speed h.val x from hx) _
  have py : 0 < weight h.val y := Real.rpow_pos_of_pos (show 0 < Uniform.speed h.val y from hy) _
  refine ⟨fun e => (fixed_four h hx hy).mp ?_,congrArg _⟩
  have p := congrFun e none
  rw [overlap_eq,overlap_eq,base_signal,base_signal] at p
  have w : weight h.val x = weight h.val y := by nlinarith
  funext i
  have q := congrFun e i
  rw [overlap_eq,overlap_eq,← w] at q
  exact mul_left_cancel₀ px.ne' q

end
end Physics.HomogeneousWave

namespace Physics.HomogeneousWave
open Palomar Palomar.Spin AnySpacetime LocalInteraction TranslationPair
open scoped Matrix
noncomputable section
universe u v
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000

/-- Internal polarization identity, using only the sum of squared moduli of
the two spinor components in each test. -/
theorem polarization (p q : TwoSpin) :
    intensity (p+q) - intensity p - intensity q =
      2 * (∑ a : Fin 2, star (p a) * q a).re := by
  simp [intensity,Complex.normSq_apply,Fin.sum_univ_two]
  ring

def added (H : ℝ) (i : Fin 3) := wave H i (polarized 1) (polarized 1)

theorem added_eq (H : ℝ) (i : Fin 3) (x : Point 3) :
    added H i x = probe H none x + probe H (some i) x := by
  simp [added,probe,wave,flat,smul_add,smul_sub]

/-- Seven fixed solutions. The same local intensity functional reads each. -/
def seven (H : ℝ) : Option (Fin 3) ⊕ Fin 3 → Point 3 → TwoSpin :=
  Sum.elim (probe H) (added H)

theorem seven_solve (H : ℝ) (i : Option (Fin 3) ⊕ Fin 3) :
    Solution ⟨3,background H⟩ (seven H i) := by
  cases i with
  | inl j => exact probe_solves H j
  | inr j => exact solved H j _ _

theorem seven_intensities (h : Cal) {x y : Point 3}
    (hx : x ∈ (background h.val).U) (hy : y ∈ (background h.val).U) :
    (∀ i, intensity (seven h.val i x) = intensity (seven h.val i y)) ↔ x = y := by
  refine ⟨fun eq => (overlap_four h hx hy).mp ?_,by rintro rfl _; rfl⟩
  have base (j) : intensity (probe h.val j x) = intensity (probe h.val j y) := eq (.inl j)
  funext j
  unfold overlap
  apply mul_left_cancel₀ (show (2 : ℝ) ≠ 0 by norm_num)
  rw [← polarization,← polarization,base,base]
  cases j with
  | none =>
    have twice (p : TwoSpin) : intensity (p+p) = 4 * intensity p := by
      simp only [intensity,Pi.add_apply,Complex.normSq_apply,Complex.add_re,Complex.add_im]
      ring
    rw [twice,twice,base]
  | some i =>
    rw [← added_eq,← added_eq]
    exact congrArg (fun z => z - intensity (probe h.val none y) -
      intensity (probe h.val (some i) y)) (eq (.inr i))

theorem flat_injective {x y : Point 3}
    (eq : ∀ i, flat i 0 (polarized 1) x = flat i 0 (polarized 1) y) : x = y := by
  have t := congrArg Complex.im (congrFun (eq 1) 1)
  have spin : (spatialBlock 1 *ᵥ polarized 1) 1 = -Complex.I := by
    rw [sb1,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
    simp [polarized]
  simp only [flat,zero_add,Pi.sub_apply,Pi.smul_apply,spin] at t
  have time : x 0 = y 0 := by simpa [polarized,Complex.real_smul] using t
  have space (i : Fin 3) : x (spatial 3 i) = y (spatial 3 i) := by
    have p := eq i
    simp only [flat,zero_add,time,sub_left_inj] at p
    simpa [polarized,Complex.real_smul] using congrArg Complex.re (congrFun p 0)
  funext j
  fin_cases j
  · exact time
  · exact space 0
  · exact space 1
  · exact space 2

theorem intensity_positive {p : TwoSpin} (h : p ≠ 0) : 0 < intensity p := by
  by_cases z : p 0 = 0
  · have n : p 1 ≠ 0 := by
      intro e
      exact h (funext fun i => by fin_cases i <;> assumption)
    exact add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (Complex.normSq_pos.mpr n)
  exact add_pos_of_pos_of_nonneg (Complex.normSq_pos.mpr z) (Complex.normSq_nonneg _)

theorem intensity_scale (a : ℝ) (p : TwoSpin) :
    intensity (a • p) = a^2 * intensity p := by
  simp [intensity,Complex.real_smul,Complex.normSq_apply]
  ring

theorem scaled (H : ℝ) (i : Fin 3) (b v : TwoSpin) (c : ℝ) (x : Point 3) :
    wave H i (c • b) (c • v) x = c • wave H i b v x := by
  simp only [wave,flat,Matrix.mulVec_smul,smul_add,smul_sub,smul_comm c (x 0),
    smul_comm c (x (spatial 3 i)),smul_comm c (weight H x)]

/-- One exact Weyl solution can drive the same intensity coupling to a
full turn at x and the identity at y. The solution can depend on the pair. -/
theorem exact_pair {H : ℝ} {x y : Point 3} (hx : x ∈ (background H).U) (ne : x ≠ y) :
    ∃ ψ, Solution ⟨3,background H⟩ ψ ∧ intensity (ψ x) = 1 ∧ intensity (ψ y) = 0 := by
  obtain ⟨i,d⟩ : ∃ i, flat i 0 (polarized 1) x ≠ flat i 0 (polarized 1) y :=
    not_forall.mp (fun e => ne (flat_injective e))
  let b := -flat i 0 (polarized 1) y
  have diff (z : Point 3) : flat i b (polarized 1) z =
      flat i 0 (polarized 1) z - flat i 0 (polarized 1) y := by
    simp only [b,flat,zero_add]
    abel
  have nz : wave H i b (polarized 1) x ≠ 0 := by
    rw [wave,diff]
    have pos : 0 < Uniform.speed H x := hx
    exact smul_ne_zero (Real.rpow_pos_of_pos pos _).ne' (sub_ne_zero.mpr d)
  have pos := intensity_positive nz
  let c := (Real.sqrt (intensity (wave H i b (polarized 1) x)))⁻¹
  refine ⟨_,solved H i (c • b) (c • polarized 1),?_,?_⟩
  · rw [scaled,intensity_scale]
    unfold c
    rw [inv_pow,Real.sq_sqrt pos.le,
      inv_mul_cancel₀ pos.ne']
  · rw [scaled,wave,diff,sub_self,smul_zero,smul_zero]
    simp [intensity]

end
end Physics.HomogeneousWave

namespace Physics.HomogeneousWave
open Palomar LocalInteraction TranslationPair PhysicalRecord BinaryReaders
noncomputable section
universe u v
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

def waves (h : Cal) : Set (Point 3 → TwoSpin) :=
  {ψ | Solution ⟨3,background h.val⟩ ψ}

/-- The field is one exact solution on the full background. No access
to coordinates, field derivatives or overlaps is needed by the detector.
The gain belongs to the binary reader, after the transfer. -/
theorem write_pair {A : Palomar.Algebra} {M : Apparatus A} {α : FlowFor A}
    {φ : StateFor A} (ready : M.ready α φ) (h : Cal) {x y : Point 3}
    (hx : x ∈ (background h.val).U) (ne : x ≠ y) :
    ∃ ψ ∈ waves h, ∀ s t, readout M α φ (intensity (ψ x)) s t = 1 ∧
      readout M α φ (intensity (ψ y)) s t = 0 := by
  obtain ⟨ψ,sol,left,right⟩ := exact_pair hx ne
  refine ⟨ψ,sol,fun s t => ?_⟩
  rw [left,right]
  exact ⟨readout_bit M α φ ready true s t,readout_bit M α φ ready false s t⟩

/-- Same law, same full PDE solution space, same output range at each
site. The comparison is between two possible specifications of available
couplings. All constant couplings together fail. Adding just intensity
makes every pair distinguishable. This compares specifications of an
extra predicate, not two different solutions of the public law. -/
theorem public_comparison :
    ∃ M : Apparatus Palomar.fieldAlgebra, ∀ (L : Type u) (G : Type v)
    (S : Consequence L G) (z : Palomar.Candidate), z ∈ Palomar.physicalModels S →
    ∀ h : Cal, (∃ n p C a R, (z.1 h).covers n p C ⟨a,R,⟨3,background h.val⟩⟩ (z.1 h).report) ∧
    ∀ q : Reader, ∃ a, q.bit a ≠ q.bit 0 ∧
    ∀ x ∈ (background h.val).U, ∀ y ∈ (background h.val).U, x ≠ y →
    ∃ ψ ∈ waves h, ∀ s t : ℝ,
      let α := (z.2 h).flow
      let φ := (z.1 h).report.2.1
      (∀ k, Palomar.physicalModels (observer M α φ S k q a s t) = Palomar.physicalModels S) ∧
      readout M α φ (intensity (ψ x)) s t = 1 ∧
      readout M α φ (intensity (ψ y)) s t = 0 ∧
      ¬ Discerns M α φ S (waves h) LocalInteraction.uniform q a s t x y ∧
      Discerns M α φ S (waves h) {intensity} q a s t x y := by
  obtain ⟨M,ok⟩ := PhysicalRecord.common.{u,v}
  refine ⟨M,fun L G S z hz h => ⟨covered hz h,fun q => ?_⟩⟩
  obtain ⟨a,cal⟩ := q.calibration
  refine ⟨a,cal,fun x hx y _ ne => ?_⟩
  obtain ⟨_,law,_⟩ := Physics.oneLaw.{u,v}
  obtain ⟨g,l,c,d⟩ := ((law L G S z).mp hz).1
  have m : S.MU := ⟨(g,l),c,d⟩
  obtain ⟨ψ,sol,read⟩ := write_pair (ok L G S z hz h) h hx ne
  refine ⟨ψ,sol,fun s t => ?_⟩
  dsimp only
  refine ⟨fun k => same_models _ _ _ S k _ _ _ _,(read s t).1,(read s t).2,
    blind _ _ _ S _ _ _ _ _ _ _,ψ,sol,intensity,rfl,?_⟩
  rw [SoundDistinction.accessible _ _ _ ((SoundDistinction.distinction_iff _).mpr m)]
  intro link
  have e := SoundDistinction.single link
  exact cal (by simpa only [report,(read s t).1,(read s t).2,mul_one,mul_zero] using e)

end
end Physics.HomogeneousWave

namespace Physics.HomogeneousWave
open Palomar LocalInteraction TranslationPair PhysicalRecord BinaryReaders
noncomputable section
universe u v w
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000

abbrev Family := Set (Point 3 → TwoSpin)

/-- Translation-invariant preparations. Every member is an actual solution
on the entire patch. The restriction is on the space of preparations
only. No restrictions will be placed on the processing of their data. -/
def homogeneous (h : Cal) : Family :=
  {ψ | ψ ∈ waves h ∧ ∀ x y, x 0 = y 0 → ψ x = ψ y}

/-- Require global Weyl evolution and every local spinor value at every
event, with no uniform bound on the amplitudes. -/
def completeAtSites (h : Cal) (F : Family) : Prop :=
  F ⊆ waves h ∧ ∀ x ∈ (background h.val).U, ∀ p : TwoSpin, ∃ ψ ∈ F, ψ x = p

theorem homogeneous_complete (h : Cal) : completeAtSites h (homogeneous h) := by
  refine ⟨fun _ hψ => hψ.1,fun x hx p => ?_⟩
  have pos : 0 < Uniform.speed h.val x := hx
  have nz : weight h.val x ≠ 0 := (Real.rpow_pos_of_pos pos _).ne'
  let b := (weight h.val x)⁻¹ • p
  refine ⟨wave h.val 0 b 0,⟨solved ..,fun y z e => ?_⟩,?_⟩
  · simp [wave,flat,weight,Uniform.speed,e]
  · simp [wave,flat,b,smul_smul,nz]

theorem waves_complete (h : Cal) : completeAtSites h (waves h) := by
  refine ⟨Set.Subset.rfl,fun x hx p => ?_⟩
  obtain ⟨ψ,a,b⟩ := (homogeneous_complete h).2 x hx p
  exact ⟨ψ,a.1,b⟩

/-- The entire field for every member, at all relative displacements,
the whole centered background and the complete public law. -/
def catalogue (z : Palomar.Candidate) (h : Cal) (F : Family) (x : Point 3) :=
  (data z h x, fun (ψ : ↥F) (d : Point 3) => ψ.val (x + d))

theorem homogeneous_equal (z : Palomar.Candidate) (h : Cal) {x y : Point 3}
    (e : x 0 = y 0) :
    catalogue z h (homogeneous h) x = catalogue z h (homogeneous h) y := by
  refine Prod.ext ((equal_data z h x y).mpr e) ?_
  funext ψ d
  exact ψ.property.2 _ _ (by simp [e])

theorem all_injective (z : Palomar.Candidate) (h : Cal) {x y : Point 3}
    (hx : x ∈ (background h.val).U) (hy : y ∈ (background h.val).U)
    (eq : catalogue z h (waves h) x = catalogue z h (waves h) y) : x = y := by
  apply (seven_intensities h hx hy).mp
  intro i
  have e := congrFun (congrFun (congrArg Prod.snd eq) ⟨_,seven_solve h.val i⟩) 0
  change seven h.val i (x + 0) = seven h.val i (y + 0) at e
  simpa only [add_zero] using congrArg intensity e

/-- A concrete separation of two quantifiers. Both classes consist of
exact solutions and realize every value at every site. The full class
separates all points. Even the most general function of the entire
centered data of the homogeneous class cannot separate this pair.
This refutes an implication from one-site completeness. It does not
refute separation by the class of all mathematical solutions. -/
theorem reachability_gap {L : Type u} {G : Type v} {S : Consequence L G}
    {z : Palomar.Candidate} (hz : z ∈ Palomar.physicalModels S) (h : Cal) :
    (∃ n p C a R, (z.1 h).covers n p C ⟨a,R,⟨3,background h.val⟩⟩ (z.1 h).report) ∧
    completeAtSites h (waves h) ∧
    Set.InjOn (catalogue z h (waves h)) (background h.val).U ∧
    ∃ F : Family, completeAtSites h F ∧
      ∃ x ∈ (background h.val).U, ∃ y ∈ (background h.val).U, x ≠ y ∧
      (∀ (Y : Type w) (decode : _ → Y),
        decode (catalogue z h F x) = decode (catalogue z h F y)) ∧
      ¬ SoundDistinction.separatesAt S.CI (fun _ : Unit => True)
        (fun _ => catalogue z h F) x y := by
  obtain ⟨cov,x,hx,y,hy,ne,bg,_⟩ := TranslationPair.obstruction.{u,v,0} hz h
  have t := (equal_data z h x y).mp (bg _ id)
  have e := homogeneous_equal z h t
  refine ⟨cov,waves_complete h,fun _ hx _ hy => all_injective z h hx hy,
    homogeneous h,homogeneous_complete h,x,hx,y,hy,ne,fun _ f => congrArg f e,?_⟩
  rintro ⟨T,w,ok,c,d⟩
  obtain ⟨R,_,k⟩ := ok.2 () trivial
  have r : R (catalogue z h (homogeneous h) x) w := (k x w).mpr c
  rw [e] at r
  exact d ((k y w).mp r)

end
end Physics.HomogeneousWave

/-!
# Spatial sensitivity of the Cartan response

A single response and a single output component resolve all pairs in the
patch by varying the support of a fixed skew connection increment. The
increment is smooth, with compact support anywhere inside the patch. These are regular
test fields in the definition of the vacuum. A nonzero reading means the
trial itself fails the vacuum equation. Nothing asserts that the free
evolution prepares this variation.
-/

namespace Physics.CartanTrial
open Palomar Palomar.Cartan IntrinsicGain BinaryReaders
open scoped ContDiff Topology
noncomputable section
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 150000

variable {H : ℝ} {n : ℕ}

private def standard (H : ℝ) : Biv 3 × VecRow 3 :=
  responses.symm (Uniform.witness H)

private theorem admissible (H : ℝ) :
    Response H (standard H).1 (standard H).2 := by
  apply (response_stock H (standard H)).mpr
  rw [standard, Equiv.apply_symm_apply]
  exact (Uniform.atFour H _ _).mpr (Uniform.canonical H)

/-- For this particular admissible response the tensor channel only sees
torsion. The curvature in each trial is still calculated from its fields. -/
private theorem independent (H : ℝ) (a b : Fin 4) (T : Torsion 3) (R : Tensor 3) (e) :
    (standard H).1 a b (sample T R e) = (standard H).1 a b (sample T 0 e) := rfl

open FieldTheory.Cartan.HigherDimensionWitness FieldTheory.Cartan.HigherNaturality in
private theorem rescale (H : ℝ) (s : ℝ) (a b : Fin 4) (T : Torsion 3) (e) :
    (standard H).1 a b (sample (s • T) 0 e) = s * (standard H).1 a b (sample T 0 e) := by
  let X := Uniform.rows a (Uniform.datum T 0 e)
  let u := unitRow (Uniform.lab 3 b)
  let Y := fun p q => Uniform.int (n := 3) fun c => T c (e p) (e q)
  change torsionChannel X u (fun p q => s • Y p q) 0 1 = s * torsionChannel X u Y 0 1
  unfold torsionChannel firstChannel
  rw [← mul_div_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  have w (p q) : wedge (s • Y p q) u = s • wedge (Y p q) u :=
    map_smul (wedgeProbe u) s (Y p q)
  simp only [w,contract_smul,mul_smul_comm]

private theorem zero (H : ℝ) (a b : Fin 4) (R : Tensor 3) (e) :
    (standard H).1 a b (sample 0 R e) = 0 :=
  Uniform.tors_zero 0 1 a b R e

/-- The same vacuum solutions for every admissible response, by the
uniqueness of the solution set in the public condition. -/
theorem same {v : Patch n} (hv : accepts H ⟨n,v⟩) {B : Biv n} {V : VecRow n}
    (r : Response H B V) : vacuum B V v := by
  obtain ⟨one,reg,B',V',r',ok⟩ := hv
  let A : Set {v : Patch n // regular v} := {w | vacuum B V w.val}
  let A' : Set {v : Patch n // regular v} := {w | vacuum B' V' w.val}
  have eq : A = A' := one.unique ⟨B,V,r,rfl⟩ ⟨B',V',r',rfl⟩
  change (⟨v,reg⟩ : {v : Patch n // regular v}) ∈ A
  rw [eq]
  exact ok

private theorem undisturbed {v : Patch 3} (hv : accepts H ⟨3,v⟩)
    {x : Point 3} (hx : x ∈ v.U) : torsion v.E v.Γ x = 0 := by
  apply (admissible H).detects
  · exact Uniform.torsion_skew ⟨v.E,v.Γ,v.U⟩ x
  intro e a b
  rw [← independent H a b _ (curvature v.E v.Γ x),zero]
  exact (same hv (admissible H) x hx e).1 a b

private def twist (i j k : Fin 4) : ℝ :=
  (if i = 1 ∧ j = 0 ∧ k = 1 then 1 else 0) -
  (if i = 1 ∧ k = 0 ∧ j = 1 then 1 else 0)

private theorem skew_twist (i j k : Fin 4) : twist i j k = -twist i k j := by
  unfold twist
  ring

private def defect : Torsion 3 :=
  fun a i j => sign a * (twist i j a - twist j i a)

private theorem sensitive (H : ℝ) :
    ∃ e a b, (standard H).1 a b (sample defect 0 e) ≠ 0 := by
  by_contra! h
  have hz : defect = 0 := (admissible H).detects defect
    (by intros; unfold defect; ring) (fun e a b => (h e a b).trans (zero H a b 0 e).symm)
  have q := congrFun (congrFun (congrFun hz 1) 1) 0
  norm_num [defect,sign,twist] at q

/-- The channel, component, arms and skew matrix are fixed before the
background or the pair of points is chosen. -/
structure Channel (H : ℝ) (n : ℕ) where
  B : Biv n
  V : VecRow n
  law : Response H B V
  K : Torsion n
  skew : ∀ i j k, K i j k = -K i k j
  e : Fin n → Fin (n+1)
  a : Fin (n+1)
  b : Fin (n+1)
  arm : Fin n

namespace Channel
variable (M : Channel H n) (v : Patch n) (f : Point n → ℝ)

def shift : Connection n := fun x i j k => f x * M.K i j k

def trial : Patch n := { v with Γ := v.Γ + M.shift f }

theorem smooth (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (M.shift f) := by
  unfold shift
  fun_prop

theorem regular_trial (hv : regular v) : regular (M.trial v f) := by
  refine ⟨hv.1,hv.2.1,?_,hv.2.2.2⟩
  intro x hx i j k
  change v.Γ x i j k + f x * M.K i j k = -(v.Γ x i k j + f x * M.K i k j)
  rw [hv.2.2.1 x hx i j k, M.skew i j k]
  ring

def read (x : Point n) : ℝ := M.B M.a M.b (datum (M.trial v f) x M.e)

def bit (q : Reader) (s : ℝ) (x : Point n) : Bool :=
  q.bit (M.B M.a M.b (scale (datum (M.trial v f) x M.e) M.arm s))

theorem bit_eq (q : Reader) (s : ℝ) (x : Point n) :
    M.bit v f q s x = q.bit (s * M.read v f x) := by
  rw [bit, gain (M.law.bivector M.a M.b)]
  rfl

end Channel

/-- The response is exactly proportional to the input amplitude throughout
every admitted four-dimensional patch. No small-signal limit is taken. -/
theorem response (H : ℝ) :
    ∃ (M : Channel H 3) (c : ℝ), c ≠ 0 ∧
      ∀ (v : Patch 3), accepts H ⟨3,v⟩ → ∀ (f : Point 3 → ℝ) (x : Point 3), x ∈ v.U →
        M.read v f x = f x * c := by
  obtain ⟨e,a,b,ne⟩ := sensitive H
  let M : Channel H 3 :=
    ⟨(standard H).1,(standard H).2,admissible H,twist,skew_twist,e,a,b,0⟩
  refine ⟨M,_,ne,fun v hv f x hx => ?_⟩
  have t : torsion v.E (M.trial v f).Γ x = f x • defect := by
    funext i j k
    have eq := congrFun (congrFun (congrFun (undisturbed hv hx) i) j) k
    change sign i * (v.Γ x j k i - v.Γ x k j i - bracket v.E x j k i) = 0 at eq
    change sign i * ((v.Γ x j k i + f x * twist j k i) -
      (v.Γ x k j i + f x * twist k j i) - bracket v.E x j k i) =
      f x * (sign i * (twist j k i - twist k j i))
    linear_combination eq
  change (standard H).1 a b
    (sample (torsion v.E (M.trial v f).Γ x) (curvature v.E (M.trial v f).Γ x) e) = _
  rw [t,independent,rescale]

private theorem localize {x y : Point n} (ne : x ≠ y)
    {W : Set (Point n)} (hw : W ∈ 𝓝 x) :
    ∃ f : Point n → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ W ∧
      (∀ᶠ z in 𝓝 x, f z = 1) ∧ (∀ᶠ z in 𝓝 y, f z = 0) := by
  have nw : W ∩ {y}ᶜ ∈ 𝓝 x :=
    Filter.inter_mem hw (isClosed_singleton.isOpen_compl.mem_nhds ne)
  obtain ⟨g,sub,comp,diff,_,one⟩ := exists_contDiff_tsupport_subset (n := ⊤) nw
  let f := fun z => Real.smoothTransition (2 * g z)
  have sub' : tsupport f ⊆ tsupport g := by
    apply closure_mono
    intro z nz
    change g z ≠ 0
    intro eq
    exact nz (by simp [f,eq])
  refine ⟨f,by unfold f; fun_prop, IsCompact.of_isClosed_subset comp (isClosed_tsupport f) sub',
    sub'.trans (sub.trans Set.inter_subset_left),?_,?_⟩
  · have nh : {z | (1:ℝ) < 2 * g z} ∈ 𝓝 x :=
      (isOpen_lt continuous_const (continuous_const.mul diff.continuous)).mem_nhds
        (by simp [one])
    filter_upwards [nh] with z hz
    exact Real.smoothTransition.one_of_one_le (le_of_lt hz)
  · have hy : y ∉ tsupport f := fun hy => (sub (sub' hy)).2 rfl
    exact notMem_tsupport_iff_eventuallyEq.mp hy

/-- The same component and the same gain work in arbitrarily small
neighborhoods of either point, with no cut in the original domain. -/
def Separates (v : Spacetime) (M : Channel H v.1) : Prop :=
  ∀ q : Reader, ∃ s : ℝ, s ≠ 0 ∧
    ∀ x ∈ v.2.U, ∀ y ∈ v.2.U, ∀ W ∈ 𝓝 x,
    (x ≠ y ↔ ∃ f : Point v.1 → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      tsupport f ⊆ W ∩ v.2.U ∧ regular (M.trial v.2 f) ∧
      (∀ᶠ z in 𝓝 x, M.bit v.2 f q s z ≠ q.bit 0) ∧
      (∀ᶠ z in 𝓝 y, M.bit v.2 f q s z = q.bit 0))

theorem separation {v : Spacetime} (hv : accepts H v) :
    ∃ M : Channel H v.1, vacuum M.B M.V v.2 ∧
      (∃ c : ℝ, c ≠ 0 ∧ ∀ f, ∀ x ∈ v.2.U, M.read v.2 f x = f x * c) ∧
      Separates v M := by
  obtain ⟨n,v⟩ := v
  obtain rfl : n = 3 := onlyThree H n hv.1
  obtain ⟨M,c,hc,h⟩ := response H
  refine ⟨M,same hv M.law,⟨c,hc,h v hv⟩,fun q => ?_⟩
  obtain ⟨a,ha⟩ := q.calibration
  have na : a ≠ 0 := fun e => ha (congrArg q.bit e)
  refine ⟨a/c,div_ne_zero na hc,fun x hx y hy W hw => ?_⟩
  constructor
  · intro ne
    have op := hv.2.1.1
    have ux := op.mem_nhds hx
    have uy := op.mem_nhds hy
    obtain ⟨f,d,k,sub,left,right⟩ := localize ne (Filter.inter_mem hw ux)
    refine ⟨f,d,k,sub,M.regular_trial v f hv.2.1,?_,?_⟩
    · filter_upwards [left,ux] with z hz hu
      rw [Channel.bit_eq,h v hv f z hu,hz,one_mul,div_mul_cancel₀ a hc]
      exact ha
    · filter_upwards [right,uy] with z hz hu
      rw [Channel.bit_eq,h v hv f z hu,hz,zero_mul,mul_zero]
  · rintro ⟨f,_,_,_,_,left,right⟩ rfl
    exact left.self_of_nhds right.self_of_nhds

/-- This exclusion holds for every admissible response, even if its
connection increment is different from the one constructed above. -/
theorem off_shell (M : Channel H n) (v : Patch n) (f : Point n → ℝ)
    (q : Reader) (s : ℝ) {x : Point n} (hx : x ∈ v.U)
    (live : M.bit v f q s x ≠ q.bit 0) :
    ¬ accepts H ⟨n,M.trial v f⟩ := by
  intro ok
  have z : M.read v f x = 0 := (same ok M.law x hx M.e).1 M.a M.b
  exact live (by rw [Channel.bit_eq,z,mul_zero])


def vary (g : Geometry) (M : Channel H g.patch.1) (f : Point g.patch.1 → ℝ) : Geometry :=
  { g with patch := ⟨g.patch.1,M.trial g.patch.2 f⟩ }

theorem vary_zero (g : Geometry) (M : Channel H g.patch.1) : vary g M 0 = g := by
  have eq : M.shift 0 = 0 := by
    funext x i j k
    simp [Channel.shift]
  simp [vary,Channel.trial,eq]

universe u w
variable {L : Type u} {G : Type w} {S : Consequence L G} {z : Candidate}
  {h : Cal} {m : ℕ} {p : Mat × Mat} {C : Cov} {g : Geometry} {rep : ReportFor fieldAlgebra}

private theorem accepted (hz : z ∈ Palomar.physicalModels S) (cov : (z.1 h).covers m p C g rep) :
    accepts h.val g.patch := by
  have row := (hz.2 h m p C g rep (z.2 h)).mpr ⟨cov,rfl⟩
  obtain ⟨_,_,_,ok,_⟩ := row.1.1
  exact ok

/-- For each covered geometry there is a channel distinguishing every
pair by regular trials. Within this same family of variations supported
inside the patch, exactly the zero variation remains a covered geometry. -/
theorem public_separation (hz : z ∈ Palomar.physicalModels S) (cov : (z.1 h).covers m p C g rep) :
    ∃ M : Channel h.val g.patch.1, Separates g.patch M ∧
      ∀ f, tsupport f ⊆ g.patch.2.U →
        ((z.1 h).covers m p C (vary g M f) rep ↔ f = 0) := by
  obtain ⟨M,_,⟨c,ne,read⟩,sep⟩ := separation (accepted hz cov)
  refine ⟨M,sep,fun f sub => ⟨fun ok => ?_,?_⟩⟩
  · funext x
    by_contra nz
    have hx : x ∈ g.patch.2.U := sub (subset_closure (show x ∈ Function.support f from nz))
    have trial : accepts h.val ⟨g.patch.1,M.trial g.patch.2 f⟩ := accepted hz ok
    have zeroed : M.read g.patch.2 f x = 0 := (same trial M.law x hx M.e).1 M.a M.b
    exact mul_ne_zero nz ne ((read f x hx).symm.trans zeroed)
  · rintro rfl
    rwa [vary_zero]

end
end Physics.CartanTrial

/-!
# What the public free flow can record

Give a reader the entire vacuum and thermal correlation table, including
ordered products at arbitrary relative delays and all calibrations. Even
allowing a separate time origin for each query at each event, the table is
independent of the event. This concerns a common translation within each
word. Event-dependent relative delays, preparations, observables and
interactions would be additional channels and are not covered here.
-/

namespace Physics.PassiveDynamics
open Palomar
open scoped Topology
noncomputable section
universe u v w
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000

/-- The flow law and invariance of both kinds of public state. -/
structure Stationary {A : Algebra} (z : CandidateFor A) : Prop where
  add : ∀ h (s t : ℝ) (X : ↥A),
    (z.2 h).flow (s+t) X = (z.2 h).flow s ((z.2 h).flow t X)
  vacuum : ∀ h (s : ℝ) (X : ↥A),
    (z.1 h).report.2.1 ((z.2 h).flow s X) = (z.1 h).report.2.1 X
  thermal : ∀ h (b : Temp) (s : ℝ) (X : ↥A),
    (z.2 h).family b ((z.2 h).flow s X) = (z.2 h).family b X

private def simultaneous (d : Σ A : Algebra, FullSpinor → ↥A) : Prop :=
  ∀ (L : Type u) (G : Type v) (S : Consequence L G) (z : CandidateFor d.1),
    z ∈ physicalModelsFor d.1 d.2 S → Stationary z

open FieldTheory.Vacuum.FieldEvolution in
theorem stationary {L : Type u} {G : Type v} {S : Consequence L G} {z : Candidate}
    (hz : z ∈ Palomar.physicalModels S) : Stationary z := by
  suffices h : simultaneous.{u,v} ⟨fieldAlgebra,field⟩ from h L G S z hz
  rw [field_pair_eq]
  intro L' G' S' z' hz'
  obtain ⟨y,hy,rfl⟩ := (Palomar.models_iff S' z').mp hz'
  obtain ⟨_,rfl⟩ := (Physics.exact_answer S'.stock y).mp hy
  exact ⟨fun _ => fieldEvolution_add, fun _ => fieldEvolution_preserves_vacuum,
    fun _ b => Equilibrium.Heat.fixed b.property⟩

variable {L : Type u} {G : Type v} {S : Consequence L G} {z : Candidate}

/-- Products are ordered. No commutation or factorization of correlations. -/
def word {A : Algebra} (α : FlowFor A) (s : ℝ) : List (ℝ × ↥A) → ↥A
  | [] => 1
  | (t,X) :: rest => α (s+t) X * word α s rest

theorem translated (hz : z ∈ Palomar.physicalModels S) (h : Cal) (s : ℝ)
    (l : List (ℝ × ↥fieldAlgebra)) :
    word (z.2 h).flow s l = (z.2 h).flow s (word (z.2 h).flow 0 l) := by
  induction l with
  | nil => exact (map_one _).symm
  | cons a l ih =>
    rcases a with ⟨t,X⟩
    simp only [word, zero_add]
    rw [map_mul, ih, (stationary hz).add]

structure Query where
  scale : Cal
  temperature : Option Temp
  tests : List (ℝ × ↥fieldAlgebra)

/-- None selects the vacuum, some b the corresponding thermal state.
Only the expectation is returned, never the time origin itself. -/
def table (z : Candidate) (origin : Query → ℝ) (q : Query) : ℂ :=
  let X := word (z.2 q.scale).flow (origin q) q.tests
  match q.temperature with
  | none => (z.1 q.scale).report.2.1 X
  | some b => (z.2 q.scale).family b X

theorem invariant (hz : z ∈ Palomar.physicalModels S) (f : Query → ℝ) :
    table z f = table z (fun _ => 0) := by
  funext q
  unfold table
  dsimp only
  rw [translated hz q.scale (f q)]
  cases q.temperature with
  | none => exact (stationary hz).vacuum _ _ _
  | some b => exact (stationary hz).thermal _ b _ _

/-- Even arbitrary subsequent processing of the entire table gives the
same answer. The processing need not be linear, continuous or computable. -/
theorem same_answer (hz : z ∈ Palomar.physicalModels S) (f g : Query → ℝ)
    {Y : Type w} (decode : (Query → ℂ) → Y) :
    decode (table z f) = decode (table z g) := by
  rw [invariant hz f, invariant hz g]

/-- Repository notion of separation by the entire class of sound tests
factoring through this table. -/
theorem no_test (hz : z ∈ Palomar.physicalModels S) {X : Type w} (origin : X → Query → ℝ)
    (x y : X) :
    ¬ SoundDistinction.separatesAt S.CI (fun _ : Unit => True)
      (fun _ e => table z (origin e)) x y := by
  rintro ⟨T,witness,ok,hx,hy⟩
  apply hy
  obtain ⟨U,_,hU⟩ := ok.2 () trivial
  apply (hU y witness).mp
  have e : U (table z (origin x)) witness := (hU x witness).mpr hx
  rw [invariant hz (origin x), ← invariant hz (origin y)] at e
  exact e

/-- On every covered patch the obstruction is nonvacuous. -/
theorem distinct_events (hz : z ∈ Palomar.physicalModels S)
    {h : Cal} {n p C g rep} (cov : (z.1 h).covers n p C g rep) :
    ∃ x ∈ g.patch.2.U, ∃ y ∈ g.patch.2.U, x ≠ y ∧
      ∀ origin : Point g.patch.1 → Query → ℝ,
        ¬ SoundDistinction.separatesAt S.CI (fun _ : Unit => True)
          (fun _ e => table z (origin e)) x y := by
  have row := (hz.2 h n p C g rep (z.2 h)).mpr ⟨cov,rfl⟩
  obtain ⟨_,_,_,accept,_⟩ := row.1.1
  obtain ⟨x,hx⟩ := accept.2.1.2.1
  have N : g.patch.2.U ∈ 𝓝[≠] x :=
    mem_nhdsWithin_of_mem_nhds (accept.2.1.1.mem_nhds hx)
  obtain ⟨y,hy,hne⟩ := Filter.nonempty_of_mem (Filter.inter_mem N self_mem_nhdsWithin)
  exact ⟨x,hx,y,hy,Ne.symm hne,fun f => no_test hz f x y⟩

/-- One public solution works simultaneously for every admitting system.
At every scale its patch family is inhabited, and every member contains a
distinct pair that no inference from the free correlation table separates. -/
theorem common :
    ∃ z : Candidate, ∀ (L : Type u) (G : Type v) (S : Consequence L G), S.MU →
      z ∈ Palomar.physicalModels S ∧ ∀ h, (z.1 h).patches.Nonempty ∧
        ∀ V ∈ (z.1 h).patches, ∃ x ∈ V.2.U, ∃ y ∈ V.2.U, x ≠ y ∧
          ∀ origin : Point V.1 → Query → ℝ,
            ¬ SoundDistinction.separatesAt S.CI (fun _ : Unit => True)
              (fun _ e => table z (origin e)) x y := by
  obtain ⟨law,ok,_⟩ := Physics.oneLaw.{u,v}
  refine ⟨law,fun L G S m => ?_⟩
  obtain ⟨⟨context,sentence⟩,hm⟩ := m
  have hz := (ok L G S law).mpr ⟨⟨context,sentence,hm⟩,rfl⟩
  refine ⟨hz,fun h => ?_⟩
  obtain ⟨n,p,C,g,r,a,row⟩ := hz.1 h
  obtain ⟨hn,hp,hC,hc,ht,hg,hr⟩ := ((hz.2 h n p C g r a).mp row).1
  refine ⟨⟨g.patch,hg⟩,fun V hv => ?_⟩
  have cov : (law.1 h).covers n p C {g with patch := V} r :=
    ⟨hn,hp,hC,hc,ht,hv,hr⟩
  exact distinct_events hz cov

/-- The common writable apparatus is an example within the same law.
Both occupation readings remain blank under free evolution alone. -/
theorem blank :
    ∃ M : PhysicalRecord.Apparatus fieldAlgebra, ∀ (L : Type u) (G : Type v)
      (S : Consequence L G) (z : Candidate), z ∈ Palomar.physicalModels S →
      ∀ h, M.ready (z.2 h).flow (z.1 h).report.2.1 ∧ ∀ t,
        (z.1 h).report.2.1 ((z.2 h).flow t M.first.N) = 0 ∧
        (z.1 h).report.2.1 ((z.2 h).flow t M.second.N) = 0 := by
  obtain ⟨M,ready⟩ := PhysicalRecord.common.{u,v}
  refine ⟨M,fun L G S z hz h => ?_⟩
  have r := ready L G S z hz h
  exact ⟨r, fun t => ⟨(stationary hz).vacuum h t _ |>.trans r.1.blank,
    (stationary hz).vacuum h t _ |>.trans r.2.blank⟩⟩

end
end Physics.PassiveDynamics
