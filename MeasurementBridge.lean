module

public import Formulation
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Physics.Quantum.Occupation
public import Physics.Thermal.Response
public import Physics.Cascade.Spectrum
public import Determination
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Solution
public import Derivations.Universality
import Batteries.Tactic.OpenPrivate
import all Physics.Cascade.Response

@[expose] public section

/-!
# From controlled interactions to later inferences

Prepared against emad-ii/physics at 3a9cdd6fac3e6f452b379d45dff3c637615ae901.
This module is independent of any earlier standalone clock files.

The main entry points are Physics.ControlledVacuum.universal,
Physics.PhysicalRecord.common, Physics.PhysicalRecord.public_separation,
Physics.PhysicalRecord.Apparatus.ready.successor, Physics.ArrivalMemory.criterion,
Physics.ClockTransfer.Trial.transport, Physics.SiteResponse.fixed_iff and
Physics.SiteResponse.binary_witness. The last two apply to EightEvent.
For general patches the event-to-control interface is explicit in LocalRuns.
-/

/-!
# Controlled binary observations and dynamical records

* BinaryReaders, IntrinsicGain, ControlledVacuum prove reader independence
  on the public Cartan equations and equality of the full sets of models.
* RecordDynamics and WeylRecorder derive stable occupations, physical
  control of another register and the finite generators for these operations.
* LocalRuns, ArrivalMemory and PhysicalRecord compare arrivals. A Port specifies
  an open domain and two locally constant controls. The domain is recovered as
  an admitted restriction. Implementability of all local controls is distinguished
  from admissibility of the domain.

This file uses only modules of the upstream project and its pinned dependencies.
-/

/-!
The reference and the trial use the same reader. Readers can differ between
components, events and patches. A gain acts on the signal before the reader.
-/

namespace Physics.BinaryReaders
noncomputable section

structure Reader where
  bit : ℝ → Bool
  live : ∃ x y, bit x ≠ bit y

namespace Reader
variable (d : Reader)

theorem calibration : ∃ a, d.bit a ≠ d.bit 0 := by
  obtain ⟨x,y,h⟩ := d.live
  by_cases t : d.bit x = d.bit 0
  · exact ⟨y,fun u => h (t.trans u.symm)⟩
  exact ⟨x,t⟩

/-- A single nonzero calibration suffices for the entire two-level sector. -/
theorem twoLevels : ∃ a : ℝ, a ≠ 0 ∧ ∀ x : ℝ, x = 0 ∨ x = 1 →
    (d.bit (a*x) = d.bit 0 ↔ x = 0) := by
  obtain ⟨a,h⟩ := d.calibration
  refine ⟨a,fun e => h (congrArg d.bit e),?_⟩
  rintro x (rfl|rfl) <;> simp [h]

def quiet (G : Set ℝ) (x : ℝ) := ∀ a ∈ G, d.bit (a*x) = d.bit 0

theorem zeroTest {G : Set ℝ} (all : ∀ a : ℝ, a ≠ 0 → a ∈ G) (x : ℝ) :
    d.quiet G x ↔ x = 0 := by
  constructor
  · intro q
    by_contra ne
    obtain ⟨a,h⟩ := d.calibration
    have k : a ≠ 0 := fun e => h (congrArg d.bit e)
    exact h (by simpa [div_mul_cancel₀ a ne] using q (a/x) (all _ (div_ne_zero k ne)))
  · rintro rfl a _
    rw [mul_zero]

/-- For arbitrary nonconstant readers on unrestricted real amplitudes this
is sharp. A missing gain can be the only setting that excites a reader. -/
theorem exactGains (G : Set ℝ) :
    (∀ q : Reader, ∀ x, q.quiet G x ↔ x = 0) ↔ ∀ a : ℝ, a ≠ 0 → a ∈ G := by
  classical
  refine ⟨?_,fun h q => q.zeroTest h⟩
  intro all a ha
  by_contra miss
  let q : Reader := ⟨fun x => decide (x = a),a,0,by simp [Ne.symm ha]⟩
  have silent : q.quiet G 1 := by
    intro b hb
    have h : b ≠ a := fun e => miss (e ▸ hb)
    simp [q, h, Ne.symm ha]
  exact one_ne_zero ((all q 1).mp silent)

/-- For a fixed reader there can be much smaller working gain sets. -/
theorem fixedGains (G : Set ℝ) :
    (∀ x, d.quiet G x ↔ x = 0) ↔
      ∀ x : ℝ, x ≠ 0 → ∃ a ∈ G, d.bit (a*x) ≠ d.bit 0 := by
  constructor
  · intro k x ne
    by_contra! q
    exact ne ((k x).mp q)
  · intro k x
    refine ⟨fun q => ?_,fun e a _ => by rw [e,mul_zero]⟩
    by_contra n
    obtain ⟨a,ha,h⟩ := k x n
    exact h (q a ha)

end Reader

/-- Changing readers between reference and trial without calibration can
erase a distinction, even with two individually bijective bit readers. -/
theorem polarity :
    ∃ f g : Bool ≃ Bool, f false = g true := by
  exact ⟨Equiv.refl _,Equiv.swap true false,by simp⟩

theorem bit_iff (f : Bool → Bool) (live : ∃ a b, f a ≠ f b) (x y : Bool) :
    f x = f y ↔ x = y := by
  obtain ⟨a,b,h⟩ := live
  have n : f false ≠ f true := by
    intro e
    apply h
    cases a <;> cases b <;> simp [e]
  cases x <;> cases y <;> simp [n,Ne.symm n]

end
end Physics.BinaryReaders

/-!
The one-arm response follows from Cartan naturality on the raw sample.
No field equations or regularity assumptions on the patch are needed.
-/
namespace Physics.IntrinsicGain
open Palomar Palomar.Cartan
noncomputable section

variable {n : ℕ}

def datum (v : Patch n) (x : Point n) (e : Fin n → Fin (n+1)) : Data n :=
  sample (torsion v.E v.Γ x) (curvature v.E v.Γ x) e

/-- Scaling arm i acts once per occurrence of that arm in each input. -/
def scale (d : Data n) (i : Fin n) (s : ℝ) : Data n :=
  let c (j : Fin n) := if j = i then s else 1
  ⟨fun j => c j • d.one j, fun j k => (c j * c k) • d.two j k⟩

private theorem bracket_skew (E : Frame n) (x : Point n) (i j a : Fin (n+1)) :
    bracket E x i j a = -bracket E x j i a := by
  simp only [bracket, map_sub, Pi.sub_apply]
  ring

private theorem torsion_skew (v : Patch n) (x : Point n) (a i j : Fin (n+1)) :
    torsion v.E v.Γ x a i j = -torsion v.E v.Γ x a j i := by
  unfold torsion
  rw [bracket_skew v.E x i j a]
  ring

private theorem curvature_right (v : Patch n) (x : Point n) (a b i j : Fin (n+1)) :
    curvature v.E v.Γ x a b i j = -curvature v.E v.Γ x a b j i := by
  unfold curvature
  simp_rw [bracket_skew v.E x j i]
  rw [neg_add, ← Finset.sum_neg_distrib]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun k _ => by ring

theorem skew (v : Patch n) (x : Point n) (e : Fin n → Fin (n+1)) (i j : Fin n) :
    (datum v x e).two i j = -(datum v x e).two j i := by
  funext a
  cases a with
  | inl b => exact torsion_skew v x b (e i) (e j)
  | inr b =>
    simp only [datum, sample, Sum.elim_inr, Pi.neg_apply]
    rw [curvature_right v x b.1 b.2 (e i) (e j),mul_neg]

private def pad (d : Data n) : Input (Option (Fin n)) (Point n) (Joint n) where
  one
    | none => 0
    | some i => d.one i
  two
    | some i, some j => d.two i j
    | _, _ => 0

private def axes (i : Fin n) : Carrier n := Pi.single (some i) 1

private theorem scaled (d : Data n) (i : Fin n) (s : ℝ) :
    pullback (pad d) (Function.update axes i (s • axes i)) = scale d i s := by
  unfold pullback scale
  congr 1
  · funext j
    by_cases h : j = i <;>
      simp [Function.update,h,axes,Pi.single_apply,ite_smul,pad]
  · funext j k
    by_cases h : j = i <;> by_cases l : k = i <;>
      simp [Function.update,h,l,axes,Pi.single_apply,ite_smul,mul_ite,ite_mul,pad]

/-- The only premise on the raw data is antisymmetry of its two-arm entries. -/
theorem gain_of_skew {F : Data n → ℝ} (h : natural F) (d : Data n)
    (alt : ∀ i j, d.two i j = -d.two j i) (i : Fin n) (s : ℝ) :
    F (scale d i s) = s * F d := by
  have anti (j k) : (pad d).two j k = -(pad d).two k j := by
    cases j <;> cases k <;> simp [pad]
    exact alt _ _
  have diag (j) : (pad d).two j j = 0 := by
    funext a
    exact CharZero.eq_neg_self_iff.mp (congrFun (anti j j) a)
  obtain ⟨A,read⟩ := h (pad d) diag anti
  have base : pullback (pad d) axes = d := by
    simpa [scale] using scaled d i 1
  rw [← scaled,read,A.map_update_smul,Function.update_eq_self,smul_eq_mul,← read,base]

theorem gain {F : Data n → ℝ} (h : natural F)
    (v : Patch n) (x : Point n) (e : Fin n → Fin (n+1)) (i : Fin n) (s : ℝ) :
    F (scale (datum v x e) i s) = s * F (datum v x e) :=
  gain_of_skew h _ (skew v x e) i s

/-- A nonzero Cartan response is impossible without an arm to vary. -/
theorem arm {H : ℝ} {B : Biv n} {V : VecRow n} (h : Response H B V) :
    Nonempty (Fin n) := by
  by_contra empty
  obtain ⟨R,_,_,_,e,a,ne⟩ := h.nonzero
  apply ne
  apply congrArg (V a)
  unfold sample
  congr 1
  funext i
  exact (empty ⟨i⟩).elim

end
end Physics.IntrinsicGain

namespace Physics.IntrinsicGain
open Palomar Palomar.Cartan BinaryReaders
noncomputable section
variable {n : ℕ} {H : ℝ} {B : Biv n} {V : VecRow n}

def alternating (d : Data n) := ∀ i j, d.two i j = -d.two j i

theorem scale_alt {d : Data n} (h : alternating d) (i : Fin n) (s : ℝ) :
    alternating (scale d i s) := by
  intro j k
  dsimp only [scale]
  rw [h j k,smul_neg,mul_comm]

private theorem sample_alt {R : Tensor n} (h : ∀ a b i j, R a b i j = -R a b j i)
    (e : Fin n → Fin (n+1)) : alternating (sample 0 R e) := by
  intro i j
  funext b
  cases b with
  | inl b => simp [sample]
  | inr b =>
    simp only [sample,Sum.elim_inr,Pi.neg_apply]
    rw [h b.1 b.2 (e i) (e j),mul_neg]

/-- A single response component has the full real range on raw alternating
data. This asserts nothing about nonzero values on a vacuum solution. -/
theorem fullRange (h : Response H B V) :
    ∃ a, ∀ x : ℝ, ∃ d, alternating d ∧ V a d = x := by
  obtain ⟨i⟩ := arm h
  obtain ⟨R,_,sk,_,e,a,ne⟩ := h.nonzero
  have start : ∃ d, alternating d ∧ V a d ≠ 0 := by
    by_cases k : V a (sample 0 R e) = 0
    · exact ⟨_,sample_alt (R:=0) (by simp) e,fun f => ne (k.trans f.symm)⟩
    exact ⟨_,sample_alt sk e,k⟩
  obtain ⟨d,alt,nz⟩ := start
  refine ⟨a,fun x => ⟨scale d i (x / V a d),scale_alt alt _ _,?_⟩⟩
  rw [gain_of_skew (h.vector a) d alt,div_mul_cancel₀ _ nz]

/-- Exactness is necessary even when inputs are restricted to the raw
alternating data of a fixed nontrivial Cartan response. -/
theorem gains_iff (h : Response H B V) (G : Set ℝ) :
    (∀ (q : Reader) a (d : Data n), alternating d →
      ((∀ i : Fin n, ∀ s ∈ G, q.bit (V a (scale d i s)) = q.bit 0) ↔ V a d = 0)) ↔
      ∀ s : ℝ, s ≠ 0 → s ∈ G := by
  constructor
  · intro all
    apply (Reader.exactGains G).mp
    intro q x
    obtain ⟨a,full⟩ := fullRange h
    obtain ⟨d,alt,hit⟩ := full x
    refine ⟨fun quiet => ?_,fun e s _ => by rw [e,mul_zero]⟩
    rw [← hit,← all q a d alt]
    intro i s hs
    rw [gain_of_skew (h.vector a) d alt,hit]
    exact quiet _ hs
  · intro cover q a d alt
    obtain ⟨i⟩ := arm h
    constructor
    · intro quiet
      apply (q.zeroTest cover _).mp
      intro s hs
      rw [← gain_of_skew (h.vector a) d alt i s]
      exact quiet i s hs
    · intro zero j s _
      rw [gain_of_skew (h.vector a) d alt,zero,mul_zero]

end
end Physics.IntrinsicGain

/-! Recover the public equations using binary readings of rescaled samples.
All settings below are inputs to the existing Cartan response. The reference
level uses the same binary reader as its trial. The reader can be different
at every patch, event, arm selection and output component. -/

namespace Physics.ControlledVacuum
open Palomar Palomar.Cartan Physics.IntrinsicGain Physics.BinaryReaders
noncomputable section
universe u w
variable {n : ℕ}

structure Bank (n : ℕ) where
  tensor : Patch n → Point n → (Fin n → Fin (n+1)) → Fin (n+1) → Fin (n+1) → Reader
  vector : Patch n → Point n → (Fin n → Fin (n+1)) → Fin (n+1) → Reader

def silent (q : Reader) (F : Data n → ℝ) (d : Data n) :=
  ∀ i : Fin n, ∀ s : ℝ, s ≠ 0 → q.bit (F (scale d i s)) = q.bit 0

theorem silent_iff (q : Reader) {F : Data n → ℝ} (h : natural F)
    (i : Fin n) (v : Patch n) (x : Point n) (e : Fin n → Fin (n+1)) :
    silent q F (datum v x e) ↔ F (datum v x e) = 0 := by
  constructor
  · intro read
    apply (q.zeroTest (G := {s | s ≠ 0}) (fun _ ne => ne) _).mp
    intro s hs
    rw [← gain h v x e i s]
    exact read i s hs
  · intro hz j s _
    rw [gain h v x e j s,hz,mul_zero]

def passes (d : Bank n) (B : Biv n) (V : VecRow n) (v : Patch n) :=
  ∀ x ∈ v.U, ∀ e,
    (∀ a b, silent (d.tensor v x e a b) (B a b) (datum v x e)) ∧
    ∀ a, silent (d.vector v x e a) (V a) (datum v x e)

theorem passes_iff (d : Bank n) {B : Biv n} {V : VecRow n} {H : ℝ}
    (h : Response H B V) (v : Patch n) : passes d B V v ↔ vacuum B V v := by
  obtain ⟨i⟩ := arm h
  exact forall_congr' fun x => forall_congr' fun _ => forall_congr' fun e =>
    and_congr (forall_congr' fun a => forall_congr' fun b =>
      silent_iff _ (h.bivector a b) i v x e)
      (forall_congr' fun a => silent_iff _ (h.vector a) i v x e)

def realizedBy (d : Bank n) (H : ℝ) (A : Set {v : Patch n // regular v}) :=
  ∃ B V, Response H B V ∧ A = {v | passes d B V v.val}

theorem realized_iff (d : Bank n) (H : ℝ) (A : Set {v : Patch n // regular v}) :
    realizedBy d H A ↔ Palomar.Cartan.realized H n A := by
  unfold realizedBy Palomar.Cartan.realized
  refine exists_congr fun B => exists_congr fun V => and_congr_right fun h => ?_
  simp only [passes_iff d h]

abbrev Banks := (k : ℕ) → Bank k

def acceptsBy (d : Banks) (H : ℝ) (v : Spacetime) :=
  (∃! A, realizedBy (d v.1) H A) ∧ regular v.2 ∧
    ∃ B V, Response H B V ∧ passes (d v.1) B V v.2

theorem accepts_iff (d : Banks) (H : ℝ) (v : Spacetime) :
    acceptsBy d H v ↔ Cartan.accepts H v := by
  unfold acceptsBy Cartan.accepts
  exact and_congr (existsUnique_congr (realized_iff _ H))
    (and_congr_right' (exists_congr fun _ => exists_congr fun _ =>
      and_congr_right fun h => passes_iff _ h _))

variable {L : Type u} {G : Type w}

def rows (d : Banks) (S : Consequence L G) (H : ℝ) (m : ℕ) (p : Mat × Mat)
    (C : Cov) (g : Geometry) :=
  (∃ j, m = j+3 ∧ g.patch.1 = j+1 ∧ acceptsBy d H g.patch ∧
    ∃ q : M j × M j, matchesScores (patterns S (j+3)) q ∧ HEq q p) ∧
  (Planar.mirror p ∧ Scalar.accepts C) ∧ Planar.measured H C g.coefficient ∧
    Planar.planes p C g.planes

theorem rows_iff (d : Banks) (S : Consequence L G) (H m p C g) :
    rows d S H m p C g ↔ relations S H m p C g := by
  simp only [rows,relations,Palomar.starts,accepts_iff]

def reported (d : Banks) (S : Consequence L G) (H m p C g)
    (r : ReportFor fieldAlgebra) (a : ProfileFor fieldAlgebra) :=
  rows d S H m p C g ∧ fits (normal H) r.1 ∧ ExtendsFor fieldAlgebra field r.1 r.2.1 a ∧
    ∀ u, r.2.2 u = r.2.1 (field u * star (field u))

def models (d : Banks) (S : Consequence L G) : Set Candidate :=
  {z | (∀ h : Cal, ∃ m p C g r a, reported d S h.val m p C g r a) ∧
    ∀ (h : Cal) m p C g r a, reported d S h.val m p C g r a ↔
      (z.1 h).covers m p C g r ∧ a = z.2 h}

/-- Extensional equality of the full sets, including all coverage and profile conditions. -/
theorem same (d : Banks) (S : Consequence L G) : models d S = Palomar.physicalModels S := by
  simp only [models,reported,Palomar.physicalModels,physicalModelsFor,geometricFor,rows_iff]

end
end Physics.ControlledVacuum

namespace Physics.RecordDynamics
open NormedSpace

/-- A genuine finite pulse. The argument works in a noncommutative algebra. -/
theorem quarter {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (K : A) (sq : K * K = -1) : exp ((Real.pi/2 : ℝ) • K) = K := by
  let z := fun t : ℝ => Real.cos t • (1 : A) - Real.sin t • K
  let f := fun t : ℝ => exp (t • K) * z t
  have h (t : ℝ) : HasDerivAt f 0 t := by
    have a : HasDerivAt z (-(K * z t)) t := by
      have d := ((Real.hasDerivAt_cos t).smul_const (1 : A)).sub
        ((Real.hasDerivAt_sin t).smul_const K)
      have e : -(K * z t) = -Real.sin t • (1 : A) - Real.cos t • K := by
        dsimp only [z]
        rw [mul_sub,mul_smul_comm,mul_smul_comm,mul_one,sq,smul_neg,sub_neg_eq_add,
          neg_add_rev,neg_smul,sub_eq_add_neg]
      rw [e]
      exact d
    have d := (hasDerivAt_exp_smul_const K t).fun_mul a
    simpa only [f,mul_neg,mul_assoc,add_neg_cancel] using d
  have e := is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt)
    (fun t => (h t).deriv) 0 (Real.pi/2)
  have h0 : (1 : A) = exp ((Real.pi/2 : ℝ) • K) * -K := by
    simpa [f,z] using e
  simpa only [one_mul,mul_assoc,neg_mul,sq,neg_neg,mul_one] using
    (congrArg (fun a : A => a * K) h0).symm

end Physics.RecordDynamics

namespace Physics.RecordDynamics
open NormedSpace
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- A sector intertwiner for the exponential, proved without a matrix representation. -/
theorem sector {B P K : A} (e : B * P = P * K) (s : ℝ) :
    exp (s • B) * P = P * exp (s • K) := by
  let f (t : ℝ) := exp (t • (-B)) * P * exp (t • K)
  have d (t : ℝ) : HasDerivAt f 0 t := by
    have h := ((hasDerivAt_exp_smul_const (-B) t).mul_const P).fun_mul
      (hasDerivAt_exp_smul_const' K t)
    rw [mul_neg,neg_mul,mul_assoc _ B P,e,neg_mul,mul_assoc,mul_assoc,mul_assoc] at h
    simpa only [f,neg_add_cancel,mul_assoc] using h
  have q := is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt)
    (fun t => (d t).deriv) 0 s
  have cancel : exp (s • B) * exp (s • (-B)) = 1 := by
    have ball (x : A) : x ∈ Metric.eball 0 (expSeries ℝ A).radius :=
      (expSeries_radius_eq_top ℝ A).symm ▸ edist_lt_top _ _
    rw [smul_neg, ← exp_add_of_commute_of_mem_ball (Commute.refl _).neg_right (ball _) (ball _),
      add_neg_cancel,exp_zero]
  simp only [f,zero_smul,exp_zero,one_mul,mul_one] at q
  exact (congrArg (exp (s • B) * ·) q).trans (by
    rw [← mul_assoc,← mul_assoc,cancel,one_mul])

/-- A controlled pulse is a single exponential of an internal product.
Its generator contains no classical decision about the controlling bit. -/
theorem controlled_turn {P K : A} (idp : P * P = P) (c : Commute P K)
    (sq : K * K = -1) :
    exp ((Real.pi/2 : ℝ) • (P * K)) = (1 - P) + P * K := by
  have a : P * K * P = P * K := by rw [mul_assoc,← c.eq,← mul_assoc,idp]
  have b : P * K * (1-P) = (1-P) * 0 := by rw [mul_sub,mul_one,a,sub_self,mul_zero]
  have u := sector a (Real.pi/2)
  have v := sector b (Real.pi/2)
  rw [quarter K sq] at u
  rw [smul_zero,exp_zero,mul_one] at v
  have w := congrArg₂ (· + ·) v u
  rwa [← mul_add,sub_add_cancel,mul_one] at w

end Physics.RecordDynamics

/-!
An occupation record in the public algebra. Time runs from the head to the
tail of the list. Observables propagate backwards. No comparison of events
occurs in this dynamics. The concrete implementation is in WeylRecorder.
-/

namespace Physics.RecordDynamics
open scoped ComplexOrder
open Palomar
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000

structure Device (A : Algebra) where
  N : ↥A
  K : ↥A
  proj : IsStarProjection N
  left : star K * K = 1
  right : K * star K = 1
  exchange : K * N = (1 - N) * K

namespace Device
variable {A : Algebra} (D : Device A) (α : FlowFor A) (φ : StateFor A)

/-- A property we will prove for the report and flow of every public model. -/
structure Ready : Prop where
  ordered : StarOrderedRing ↥A
  decomp : SelfAdjointDecompose ↥A
  unit : φ 1 = 1
  blank : φ D.N = 0
  stable : ∀ t, α t D.N = D.N

def kick (b : Bool) (X : ↥A) : ↥A := if b then D.K * X * star D.K else X

def run : List (Bool × ℝ) → ↥A → ↥A
  | [], X => X
  | (b,t) :: tail, X => D.kick b (α t (run tail X))

/-- This is the value of the *updated* functional on any future observable. -/
def after (l : List (Bool × ℝ)) (X : ↥A) : ℂ := φ (D.run α l X)

def side (b : Bool) : ↥A := if b then D.N else 1 - D.N

theorem side_proj (b : Bool) : IsStarProjection (D.side b) := by
  cases b
  · exact D.proj.one_sub
  · exact D.proj

theorem kick_mul (b : Bool) (X Y : ↥A) :
    D.kick b (X * Y) = D.kick b X * D.kick b Y := by
  cases b
  · rfl
  · simp only [kick, ite_true]
    rw [mul_assoc (D.K * X), ← mul_assoc (star D.K), ← mul_assoc (star D.K),
      D.left, one_mul]
    simp only [mul_assoc]

theorem run_mul (l : List (Bool × ℝ)) (X Y : ↥A) :
    D.run α l (X * Y) = D.run α l X * D.run α l Y := by
  induction l with
  | nil => rfl
  | cons k l ih =>
    obtain ⟨b,t⟩ := k
    rw [run,run,run,ih,map_mul,kick_mul]

theorem run_one (l : List (Bool × ℝ)) : D.run α l 1 = 1 := by
  induction l with
  | nil => rfl
  | cons k l ih =>
    obtain ⟨b,t⟩ := k
    cases b <;> simp [run,ih,kick,D.right]

theorem run_append (l r : List (Bool × ℝ)) (X : ↥A) :
    D.run α (l ++ r) X = D.run α l (D.run α r X) := by
  induction l with
  | nil => rfl
  | cons k l ih => obtain ⟨b,t⟩ := k; simp only [List.cons_append,run,ih]

theorem kick_side (b a : Bool) : D.kick b (D.side a) = D.side (b ^^ a) := by
  have flip : D.K * D.N * star D.K = 1 - D.N := by
    rw [D.exchange,mul_assoc,D.right,mul_one]
  cases b <;> cases a <;> simp [kick,side,mul_sub,sub_mul,D.right,flip]

end Device

def parity : List (Bool × ℝ) → Bool
  | [] => false
  | (b,_) :: tail => b ^^ parity tail

namespace Device
variable {A : Algebra} {D : Device A} {α : FlowFor A} {φ : StateFor A}

theorem Ready.propagate (h : D.Ready α φ) (l : List (Bool × ℝ)) (a : Bool) :
    D.run α l (D.side a) = D.side (parity l ^^ a) := by
  induction l with
  | nil => simp [run,parity]
  | cons k l ih =>
    obtain ⟨b,t⟩ := k
    have stable (c : Bool) : α t (D.side c) = D.side c := by
      cases c <;> simp [side,h.stable]
    rw [run,ih,stable,kick_side,parity,Bool.xor_assoc]

theorem Ready.reading (h : D.Ready α φ) (l : List (Bool × ℝ)) :
    D.after α φ l D.N = if parity l then 1 else 0 := by
  change φ (D.run α l (D.side true)) = _
  rw [h.propagate]
  cases parity l <;> simp [side,h.unit,h.blank]

/-- The branch of zero weight stays zero against *any* continuation.
The second identity says that the other branch retains the whole functional. -/
theorem Ready.continuation (h : D.Ready α φ) (l : List (Bool × ℝ)) (X : ↥A) :
    D.after α φ l (D.side (!parity l) * X) = 0 ∧
    D.after α φ l (D.side (parity l) * X) = D.after α φ l X := by
  let _ : StarOrderedRing ↥A := h.ordered
  let _ : SelfAdjointDecompose ↥A := h.decomp
  have z : φ (star D.N * D.N) = 0 := by
    rw [D.proj.isSelfAdjoint.star_eq,D.proj.isIdempotentElem.eq,h.blank]
  have left : φ (D.N * D.run α l X) = 0 := by
    simpa only [D.proj.isSelfAdjoint.star_eq] using
      FieldTheory.Vacuum.null_left φ D.N z (D.run α l X)
  unfold after
  rw [run_mul,run_mul,h.propagate,h.propagate]
  cases parity l <;> simp [side,sub_mul,map_sub,left]

theorem Ready.next (h : D.Ready α φ) (l : List (Bool × ℝ)) (b : Bool) (t : ℝ) :
    D.after α φ (l ++ [(b,t)]) D.N =
      if b then 1 - D.after α φ l D.N else D.after α φ l D.N := by
  have app : parity (l ++ [(b,t)]) = (parity l ^^ b) := by
    induction l with
    | nil => simp [parity]
    | cons k l ih =>
      obtain ⟨c,u⟩ := k
      rw [List.cons_append,parity,ih,parity,Bool.xor_assoc]
  rw [h.reading,app,h.reading]
  cases parity l <;> cases b <;> simp

theorem Ready.two (h : D.Ready α φ) (a b : Bool) (s t : ℝ) :
    D.after α φ [(a,s),(b,t)] D.N = if a = b then 0 else 1 := by
  rw [h.reading]
  cases a <;> cases b <;> simp [parity]

end Device
end
end Physics.RecordDynamics

/-! Copy a stored occupation to another pair of modes by a fixed interaction.
The source is never measured in order to select the next operation. -/

namespace Physics.RecordDynamics.Device
open scoped ComplexOrder
noncomputable section
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000

variable {A : Palomar.Algebra} (D E : Device A)

structure Separate : Prop where
  nn : Commute D.N E.N
  nk : Commute D.N E.K
  kn : Commute D.K E.N

def gate : ↥A := (1 - D.N) + D.N * E.K

private def mux (a b : ↥A) := (1 - D.N) * a + D.N * b

private theorem off_on : (1-D.N) * D.N = 0 := by
  rw [sub_mul,one_mul,D.proj.isIdempotentElem.eq,sub_self]

private theorem on_off : D.N * (1-D.N) = 0 := by
  rw [mul_sub,mul_one,D.proj.isIdempotentElem.eq,sub_self]

private theorem mux_mul {a b : ↥A} (ha : Commute D.N a) (hb : Commute D.N b)
    (c d : ↥A) : D.mux a b * D.mux c d = D.mux (a*c) (b*d) := by
  have sa : Commute a (1-D.N) := (Commute.one_right _).sub_right ha.symm
  have sb : Commute b (1-D.N) := (Commute.one_right _).sub_right hb.symm
  have r (u v x y : ↥A) (k : Commute x v) : u * x * (v * y) = u * v * (x*y) := by
    rw [mul_assoc,← mul_assoc x,k.eq,mul_assoc,mul_assoc]
  unfold mux
  rw [add_mul,mul_add,mul_add,r _ _ _ _ sa,r _ _ _ _ ha.symm,r _ _ _ _ sb,
    r _ _ _ _ hb.symm,D.off_on,D.on_off,D.proj.isIdempotentElem.eq,
    D.proj.one_sub.isIdempotentElem.eq,zero_mul,zero_mul,add_zero,zero_add]

private theorem mux_self (a : ↥A) : D.mux a a = a := by
  rw [mux,← add_mul,sub_add_cancel,one_mul]

private theorem gate_mux : D.gate E = D.mux 1 E.K := by rw [gate,mux,mul_one]

variable {D E}

theorem Separate.starCommute (c : D.Separate E) : Commute D.N (star E.K) := by
  unfold Commute SemiconjBy
  simpa only [star_mul,D.proj.isSelfAdjoint.star_eq] using congrArg star c.nk.symm.eq

private theorem Separate.gate_star (c : D.Separate E) :
    star (D.gate E) = D.mux 1 (star E.K) := by
  rw [gate,star_add,star_sub,star_one,star_mul,D.proj.isSelfAdjoint.star_eq,
    c.starCommute.symm.eq,mux,mul_one]

theorem Separate.unitary (c : D.Separate E) :
    star (D.gate E) * D.gate E = 1 ∧ D.gate E * star (D.gate E) = 1 := by
  rw [c.gate_star,gate_mux,mux_mul _ (Commute.one_right _) c.starCommute,
    mux_mul _ (Commute.one_right _) c.nk,E.left,E.right,one_mul,mux_self]
  exact ⟨rfl,rfl⟩

theorem Separate.target (c : D.Separate E) :
    D.gate E * E.N * star (D.gate E) =
      (1-D.N) * E.N + D.N * (1-E.N) := by
  have k : D.gate E * E.N = D.mux E.N (E.K * E.N) := by
    rw [gate_mux,← D.mux_self E.N, mux_mul _ (Commute.one_right _) c.nk,
      one_mul,mux_self]
  rw [k,c.gate_star,mux_mul _ c.nn (c.nk.mul_right c.nn),mul_one,
    E.exchange,mul_assoc,E.right,mul_one]
  rfl

theorem Separate.retain (c : D.Separate E) :
    D.gate E * D.N * star (D.gate E) = D.N := by
  have k : Commute D.N (D.gate E) :=
    ((Commute.one_right _).sub_right (Commute.refl _)).add_right
      ((Commute.refl _).mul_right c.nk)
  rw [← k.eq,mul_assoc,c.unitary.2,mul_one]

variable {α : Palomar.FlowFor A} {φ : Palomar.StateFor A}

theorem Separate.untouched (c : D.Separate E) (e : E.Ready α φ)
    (l : List (Bool × ℝ)) : D.run α l E.N = E.N := by
  induction l with
  | nil => rfl
  | cons k l ih =>
    obtain ⟨b,t⟩ := k
    rw [run,ih,e.stable]
    cases b
    · rfl
    · simp only [kick,ite_true]
      rw [c.kn.eq,mul_assoc,D.right,mul_one]

/-- After an arbitrary history, a fixed gate copies its parity to an initially
blank target. Both occupations are then stable for every further waiting time.
No outcome, event comparison, or classically selected gate occurs in the LHS. -/
theorem Separate.feedback (c : D.Separate E) (h : D.Ready α φ) (e : E.Ready α φ)
    (l : List (Bool × ℝ)) (t : ℝ) :
    D.after α φ l (D.gate E * α t E.N * star (D.gate E)) =
      (if parity l then 1 else 0) ∧
    D.after α φ l (D.gate E * α t D.N * star (D.gate E)) =
      (if parity l then 1 else 0) := by
  rw [e.stable,h.stable,c.retain,h.reading,c.target]
  have empty : D.after α φ l E.N = 0 := by rw [after,c.untouched e,e.blank]
  have inv : D.run α l (1-E.N) = 1-E.N := by
    clear empty
    induction l with
    | nil => rfl
    | cons k l ih =>
      obtain ⟨b,s⟩ := k
      rw [run,ih,map_sub,map_one,e.stable]
      cases b
      · rfl
      · simp only [kick,ite_true]
        rw [mul_sub,mul_one,sub_mul,c.kn.eq,mul_assoc,D.right,mul_one]
  have full : D.after α φ l (1-E.N) = 1 := by
    rw [after,inv,map_sub,h.unit,e.blank,sub_zero]
  have add (x y : ↥A) :
      D.after α φ l (x + y) = D.after α φ l x + D.after α φ l y := by
    unfold after
    have r : D.run α l (x+y) = D.run α l x + D.run α l y := by
      clear empty inv full
      induction l with
      | nil => rfl
      | cons k l ih =>
        obtain ⟨b,s⟩ := k
        rw [run,run,run,ih,map_add]
        cases b <;> simp [kick,mul_add,add_mul]
    rw [r,map_add]
  rw [add]
  have a := h.continuation l E.N
  have b := h.continuation l (1-E.N)
  cases q : parity l <;> simp [q,side,full,empty] at a b ⊢ <;> simp [a,b]

end
end Physics.RecordDynamics.Device

/-! A realization in the same algebra as the cascade. A write is an even
product of two Majorana operators, and the control is an occupation
projection in that algebra. No ancillary classical storage is introduced. -/

namespace Physics.WeylRecorder
noncomputable section
open RecordDynamics Equilibrium.Heat
open FieldTheory.Vacuum FieldTheory.Vacuum.WeylBasis FieldTheory.Vacuum.WeylOccupation
open FieldTheory.Vacuum.FieldEvolution
open scoped ComplexOrder
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

def majorana (i : Mode) := lower i + star (lower i)
def turn (i j : Mode) := majorana i * majorana j

theorem self (i : Mode) : star (majorana i) = majorana i := by
  simp [majorana,add_comm]

theorem twice (i : Mode) : majorana i * majorana i = 1 := by
  have a : star (lower i) * star (lower i) = 0 := by simpa using congrArg star (square i)
  rw [majorana,add_mul,mul_add,mul_add,square,a,zero_add,add_zero]
  exact mixed i

variable {i j k l : Mode}

theorem anti (h : i ≠ j) : majorana i * majorana j = -(majorana j * majorana i) := by
  have a : star (lower i) * star (lower j) = -(star (lower j) * star (lower i)) := by
    simpa using congrArg star (anticomm j i)
  have b : star (lower i) * lower j = -(lower j * star (lower i)) :=
    by rw [anticomm' h.symm,neg_neg]
  unfold majorana
  simp only [add_mul,mul_add]
  rw [a,b,anticomm i j,anticomm' h]
  abel

theorem skew (h : i ≠ j) : star (turn i j) = -turn i j := by
  rw [turn,star_mul,self,self,anti h.symm]

theorem squared (h : i ≠ j) : turn i j * turn i j = -1 := by
  rw [turn,mul_assoc,← mul_assoc (majorana j),anti h.symm,neg_mul,mul_assoc (majorana i),
    twice,mul_one,mul_neg,twice]

theorem external (h : i ≠ j) : Commute (Equilibrium.Heat.number i) (majorana j) := by
  have o : Commute (lower j) (Equilibrium.Heat.number i) := other h.symm true
  have s : Commute (Equilibrium.Heat.number i) (star (lower j)) := by
    unfold Commute SemiconjBy
    simpa only [star_mul,(number_proj i).isSelfAdjoint.star_eq] using congrArg star o.eq
  exact o.symm.add_right s

theorem switch (i : Mode) : majorana i * Equilibrium.Heat.number i = (1-Equilibrium.Heat.number i) * majorana i := by
  have z : Equilibrium.Heat.number i * lower i = 0 := by rw [Equilibrium.Heat.number,mul_assoc,square,mul_zero]
  have a : lower i * Equilibrium.Heat.number i = lower i := by
    rw [Equilibrium.Heat.number,← mul_assoc,eq_sub_of_add_eq (mixed i),sub_mul,one_mul,z,sub_zero]
  have b : star (lower i) * Equilibrium.Heat.number i = 0 := by
    simpa only [star_mul,star_zero,(number_proj i).isSelfAdjoint.star_eq] using congrArg star z
  have c : Equilibrium.Heat.number i * star (lower i) = star (lower i) := by
    simpa only [star_mul,(number_proj i).isSelfAdjoint.star_eq] using congrArg star a
  rw [majorana,add_mul,a,b,add_zero,sub_mul,one_mul,mul_add,z,c,zero_add,add_sub_cancel_right]

def memory (h : i ≠ j) : Device fieldAlgebra where
  N := Equilibrium.Heat.number i
  K := turn i j
  proj := number_proj i
  left := by rw [skew h,neg_mul,squared h,neg_neg]
  right := by rw [skew h,mul_neg,squared h,neg_neg]
  exchange := by
    rw [turn,mul_assoc,← (external h).eq,← mul_assoc,switch,mul_assoc]

theorem ready (h : i ≠ j) : (memory h).Ready fieldEvolution completedWeylState := by
  refine ⟨inferInstance,inferInstance,vacuumCyclic.1,?_,?_⟩
  · change completedWeylState (Equilibrium.Heat.number i) = 0
    simpa [Equilibrium.Heat.number] using vacuumCyclic.2 i (star (lower i))
  · intro t
    change fieldEvolution t (Equilibrium.Heat.number i) = Equilibrium.Heat.number i
    simpa [Equilibrium.Heat.number,Evolution.phase] using spectral_mul (spectral_star (lower_spectrum i))
      (lower_spectrum i) t

theorem separate (ij : i ≠ j) (kl : k ≠ l) (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) :
    (memory ij).Separate (memory kl) :=
  ⟨event_comm (number_proj i) true (other ik.symm true),
    (external ik).mul_right (external il),
    ((external ik.symm).mul_right (external jk.symm)).symm⟩

/-- A generator with its finite forward and backward exponential.
The multiplication by i uses the pulse convention of Equilibrium.Heat. -/
def Generated {A : Palomar.Algebra} (U : ↥A) : Prop :=
  ∃ B : ↥A, star B = B ∧
    NormedSpace.exp (((Real.pi/2 : ℝ) : ℂ) • (Complex.I • B)) = U ∧
    NormedSpace.exp (((Real.pi/2 : ℝ) : ℂ) • (-(Complex.I • B))) = star U

private theorem generated_of (K U : FieldAlgebra) (sa : star K = -K)
    (f : NormedSpace.exp ((Real.pi/2 : ℝ) • K) = U)
    (b : NormedSpace.exp ((Real.pi/2 : ℝ) • (-K)) = star U) : Generated U := by
  refine ⟨(-Complex.I) • K,?_,?_,?_⟩
  · simp [star_smul,sa]
  · rw [smul_smul Complex.I (-Complex.I), mul_neg, Complex.I_mul_I, neg_neg, one_smul,Complex.coe_smul]
    exact f
  · rw [smul_smul Complex.I (-Complex.I), mul_neg, Complex.I_mul_I, neg_neg, one_smul,Complex.coe_smul]
    exact b

theorem write_generated (ij : i ≠ j) : Generated (memory ij).K := by
  apply generated_of (turn i j) _ (skew ij) (quarter _ (squared ij))
  rw [skew ij]
  exact quarter _ (by rw [neg_mul_neg,squared ij])

theorem gate_generated (ij : i ≠ j) (kl : k ≠ l) (ik : i ≠ k) (il : i ≠ l) :
    Generated ((memory ij).gate (memory kl)) := by
  have c : Commute (Equilibrium.Heat.number i) (turn k l) := (external ik).mul_right (external il)
  have sa : star (Equilibrium.Heat.number i * turn k l) = -(Equilibrium.Heat.number i * turn k l) := by
    rw [star_mul,skew kl,(number_proj i).isSelfAdjoint.star_eq,neg_mul,← c.eq]
  have idp := (number_proj i).isIdempotentElem.eq
  apply generated_of (Equilibrium.Heat.number i * turn k l) _ sa (controlled_turn idp c (squared kl))
  change NormedSpace.exp ((Real.pi/2 : ℝ) • (-(Equilibrium.Heat.number i * turn k l))) =
    star (1-Equilibrium.Heat.number i + Equilibrium.Heat.number i * turn k l)
  rw [star_add,star_sub,star_one,(number_proj i).isSelfAdjoint.star_eq,sa,← mul_neg]
  exact controlled_turn idp c.neg_right (by rw [neg_mul_neg,squared kl])

end
end Physics.WeylRecorder

namespace Physics.WeylRecorder
open Equilibrium.Heat FieldTheory.Vacuum.WeylOccupation
open RecordDynamics

/-- In the occupation representation this is literally the project's pulse. -/
theorem as_pulse {U : FieldAlgebra} (h : Generated U) :
    ∃ B : FieldAlgebra, star B = B ∧ ∀ X : FieldAlgebra,
      pulse B X (Real.pi/2) = U * X * star U := by
  obtain ⟨B,hB,a,b⟩ := h
  refine ⟨B,hB,fun X => ?_⟩
  rw [Complex.coe_smul] at a b
  rw [pulse,a,b]

end Physics.WeylRecorder

/-!
An admitted patch can be restricted to any nonempty open subdomain while
retaining the report and profile. Two disjoint open regions can therefore
serve as domains for constant choices of two channels. This proves a fact
about the class of admissible domains. It does not postulate a dynamical
law that sends arrivals to a mode.
-/
namespace Physics.LocalRuns
open Palomar
noncomputable section

universe u w
variable {v : Spacetime}

/-- A partial assignment of two channels on an open restriction. -/
structure Port (v : Spacetime) where
  domain : Set (Point v.1)
  active : Set (Point v.1)
  domain_open : IsOpen domain
  domain_nonempty : domain.Nonempty
  inside : domain ⊆ v.2.U
  active_sub : active ⊆ domain
  active_open : IsOpen active
  inactive_open : IsOpen (domain \ active)

/-- Used only at arrivals in the domain. The argument is one event. -/
def fires (D : Port v) (x : Point v.1) : Bool := by
  classical
  exact decide (x ∈ D.active)

theorem fires_true (D : Port v) (x : Point v.1) :
    fires D x = true ↔ x ∈ D.active := by simp [fires]

theorem fires_false (D : Port v) (x : Point v.1) :
    fires D x = false ↔ x ∉ D.active := by simp [fires]

def channel (D : Port v) (b : Bool) : Set (Point v.1) :=
  {x | x ∈ D.domain ∧ fires D x = b}

theorem channel_open (D : Port v) (b : Bool) : IsOpen (channel D b) := by
  cases b
  · have e : channel D false = D.domain \ D.active := by
      ext x
      exact and_congr_right' (fires_false D x)
    rw [e]
    exact D.inactive_open
  · have e : channel D true = D.active := by
      ext x
      exact ⟨fun h => (fires_true D x).mp h.2,
        fun hx => ⟨D.active_sub hx, (fires_true D x).mpr hx⟩⟩
    rw [e]
    exact D.active_open

/-- All arrivals in a neighborhood take the same channel. -/
theorem locally_constant (D : Port v) {x : Point v.1} (hx : x ∈ D.domain) :
    ∃ W : Set (Point v.1), IsOpen W ∧ x ∈ W ∧ W ⊆ D.domain ∧
      ∀ y ∈ W, fires D y = fires D x :=
  ⟨channel D (fires D x), channel_open _ _, ⟨hx,rfl⟩, fun _ hy => hy.1, fun _ hy => hy.2⟩

/-- The class separates any two different arrivals, using constant choices
on disjoint open neighborhoods. No one assignment need separate all pairs. -/
theorem split {v : Spacetime} (hv : Cartan.regular v.2) {x y : Point v.1}
    (hx : x ∈ v.2.U) (hy : y ∈ v.2.U) (ne : x ≠ y) :
    ∃ D : Port v, x ∈ D.domain ∧ y ∈ D.domain ∧ fires D x = true ∧ fires D y = false := by
  obtain ⟨A,B,oa,ob,ha,hb,disj⟩ := t2_separation ne
  let W := v.2.U ∩ (A ∪ B)
  have wx : x ∈ W := ⟨hx, Or.inl ha⟩
  have wy : y ∈ W := ⟨hy, Or.inr hb⟩
  have inactive : W \ (v.2.U ∩ A) = v.2.U ∩ B := by
    ext z
    constructor
    · rintro ⟨⟨hz,h⟩,hn⟩
      exact ⟨hz,h.resolve_left fun hza => hn ⟨hz,hza⟩⟩
    · rintro ⟨hz,hzb⟩
      exact ⟨⟨hz,Or.inr hzb⟩,fun h => Set.disjoint_left.mp disj h.2 hzb⟩
  let D : Port v := {
    domain := W
    active := v.2.U ∩ A
    domain_open := hv.1.inter (oa.union ob)
    domain_nonempty := ⟨x,wx⟩
    inside := fun _ h => h.1
    active_sub := fun _ h => ⟨h.1, Or.inl h.2⟩
    active_open := hv.1.inter oa
    inactive_open := by rw [inactive]; exact hv.1.inter ob
  }
  exact ⟨D,wx,wy,(fires_true D x).mpr ⟨hx,ha⟩,
    (fires_false D y).mpr fun h => Set.disjoint_left.mp disj h.2 hb⟩

theorem agree_iff (hv : Cartan.regular v.2) {x y : Point v.1}
    (hx : x ∈ v.2.U) (hy : y ∈ v.2.U) :
    (∀ D : Port v, x ∈ D.domain → y ∈ D.domain → fires D x = fires D y) ↔ x = y := by
  constructor
  · intro h
    by_contra ne
    obtain ⟨D,a,b,c,d⟩ := split hv hx hy ne
    exact Bool.noConfusion (c.symm.trans ((h D a b).trans d))
  · rintro rfl D _ _
    rfl

def subpatch (v : Spacetime) (W : Set (Point v.1)) : Spacetime :=
  ⟨v.1, {v.2 with U := W}⟩

/-- The same Cartan response and uniqueness witness work on the restriction. -/
theorem accepts_open {H : ℝ} (h : Cartan.accepts H v) {W : Set (Point v.1)}
    (op : IsOpen W) (ne : W.Nonempty) (sub : W ⊆ v.2.U) :
    Cartan.accepts H (subpatch v W) := by
  obtain ⟨one,⟨_,_,a,b,c⟩,B,V,r,t⟩ := h
  exact ⟨one,⟨op,ne,fun x hx => a x (sub hx),fun x hx => b x (sub hx),
    fun x hx => c x (sub hx)⟩,B,V,r,fun x hx => t x (sub hx)⟩

theorem accepts_channel {H : ℝ} (h : Cartan.accepts H v) (D : Port v)
    (b : Bool) (ne : (channel D b).Nonempty) :
    Cartan.accepts H (subpatch v (channel D b)) :=
  accepts_open h (channel_open D b) ne fun _ hx => D.inside hx.1

def cut (g : Geometry) (D : Port g.patch) : Geometry :=
  {g with patch := subpatch g.patch D.domain}

variable {L : Type u} {G : Type w} {S : Consequence L G}
  {H : ℝ} {n : ℕ} {p : Mat × Mat} {C : Cov} {g : Geometry}

theorem restrict (r : relations S H n p C g) (D : Port g.patch) :
    relations S H n p C (cut g D) := by
  obtain ⟨⟨d,hn,hd,h,q⟩,rest⟩ := r
  exact ⟨⟨d,hn,hd,accepts_open h D.domain_open D.domain_nonempty D.inside,q⟩,rest⟩

theorem restrict_geometric {A : Palomar.Algebra} {F : FullSpinor → ↥A}
    {r : ReportFor A} {a : ProfileFor A} (h : geometricFor A F S H n p C g r a)
    (D : Port g.patch) : geometricFor A F S H n p C (cut g D) r a :=
  ⟨restrict h.1 D, h.2⟩

/-- A restriction lies in the very same physical model at the same scale
with the same report, including the same vacuum and velocity. -/
theorem restrict_covered {z : Candidate} {h : Cal} {r : ReportFor fieldAlgebra}
    (hz : z ∈ Palomar.physicalModels S) (hc : (z.1 h).covers n p C g r) (D : Port g.patch) :
    (z.1 h).covers n p C (cut g D) r := by
  have row := (hz.2 h n p C g r (z.2 h)).mpr ⟨hc,rfl⟩
  exact ((hz.2 h n p C (cut g D) r (z.2 h)).mp (restrict_geometric row D)).1

end
end Physics.LocalRuns

/-! Each arrival supplies only its own local control. The next register is
driven by the first register via an internal gate. A binary reader sees that
second occupation. We characterize exactly which families of controls suffice. -/

namespace Physics.ArrivalMemory
open RecordDynamics LocalRuns BinaryReaders Palomar
noncomputable section
universe u w
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000

variable {A : Palomar.Algebra} (D E : Device A) (α : FlowFor A) (φ : StateFor A)

def output (l : List (Bool × ℝ)) (r : ℝ) : ℝ :=
  (D.after α φ l (D.gate E * α r E.N * star (D.gate E))).re

variable {L : Type u} {G : Type w} (S : Consequence L G)

/-- A positive report must be a consistent inference, supported by the
actual readout of the *second* register. -/
def supports (q : Reader) (a r : ℝ) (l : List (Bool × ℝ)) (b : Bool) (w : G × L) :=
  S.CI w ∧ q.bit (a * output D E α φ l r) = b

variable {D E α φ S} {v : Spacetime}

theorem value (c : D.Separate E) (d : D.Ready α φ) (e : E.Ready α φ)
    (l : List (Bool × ℝ)) (r : ℝ) :
    output D E α φ l r = if parity l then 1 else 0 := by
  rw [output,(c.feedback d e l r).1]
  cases parity l <;> simp

/-- Once calibrated, every nonconstant reader has exactly one supported
answer at each consistent inference, for every history and delay. -/
theorem determined (c : D.Separate E) (d : D.Ready α φ) (e : E.Ready α φ)
    (q : Reader) {a : ℝ} (cal : q.bit a ≠ q.bit 0) {w : G × L} (hw : S.CI w)
    (l : List (Bool × ℝ)) (r : ℝ) :
    (∃! b, supports D E α φ S q a r l b w) ∧
    (supports D E α φ S q a r l (q.bit 0) w ↔ parity l = false) ∧
    (supports D E α φ S q a r l (q.bit a) w ↔ parity l = true) := by
  refine ⟨⟨_,⟨hw,rfl⟩,fun _ h => h.2.symm⟩,?_⟩
  simp only [supports,hw,true_and,value c d e]
  cases parity l <;> simp [cal,Ne.symm cal]

def commands (P : Port v) (x y : Point v.1) (s t : ℝ) : List (Bool × ℝ) :=
  [(fires P x,s),(fires P y,t)]

theorem pair_value (c : D.Separate E) (d : D.Ready α φ) (e : E.Ready α φ)
    (P : Port v) (x y : Point v.1) (s t r : ℝ) :
    output D E α φ (commands P x y s t) r =
      if fires P x = fires P y then 0 else 1 := by
  rw [value c d e]
  cases h : fires P x <;> cases k : fires P y <;> simp [commands,parity,h,k]

/-- An affirmative distinction is an actual report after two local interactions.
There is no coincidence bit among the inputs. -/
def seen (D E : Device A) (α : FlowFor A) (φ : StateFor A) (S : Consequence L G)
    (family : Set (Port v)) (q : Reader) (a s t r : ℝ) (x y : Point v.1) :=
  ∃ P ∈ family, x ∈ P.domain ∧ y ∈ P.domain ∧
    ∃ w, supports D E α φ S q a r (commands P x y s t) (q.bit a) w

/-- Exact criterion for *any* family, including blind and empty families.
There is no requirement on every member to separate every pair. -/
theorem criterion (c : D.Separate E) (d : D.Ready α φ) (e : E.Ready α φ)
    (family : Set (Port v)) (q : Reader) {a : ℝ} (cal : q.bit a ≠ q.bit 0)
    (s t r : ℝ) (x y : Point v.1) :
    seen D E α φ S family q a s t r x y ↔ S.MU ∧
      ∃ P ∈ family, x ∈ P.domain ∧ y ∈ P.domain ∧ fires P x ≠ fires P y := by
  constructor
  · rintro ⟨P,hP,hx,hy,w,hw,h⟩
    refine ⟨⟨w,hw⟩,P,hP,hx,hy,fun eq => cal ?_⟩
    rw [pair_value c d e,ite_eq_left eq,mul_zero] at h
    exact h.symm
  · rintro ⟨⟨w,hw⟩,P,hP,hx,hy,ne⟩
    exact ⟨P,hP,hx,hy,w,hw,by rw [pair_value c d e,ite_eq_right ne,mul_one]⟩

/-- Coincidence is exactly the lack of any positive distinction in the
full class. This is not the absence of a reading by a particular device. -/
theorem complete (c : D.Separate E) (d : D.Ready α φ) (e : E.Ready α φ)
    (m : S.MU) (hv : Cartan.regular v.2) (q : Reader) {a : ℝ} (cal : q.bit a ≠ q.bit 0)
    (s t r : ℝ) {x y : Point v.1} (hx : x ∈ v.2.U) (hy : y ∈ v.2.U) :
    seen D E α φ S (Set.univ : Set (Port v)) q a s t r x y ↔ x ≠ y := by
  rw [criterion c d e _ q cal,and_iff_right m]
  constructor
  · rintro ⟨P,_,_,_,ne⟩ h
    exact ne (congrArg (fires P) h)
  · intro ne
    obtain ⟨P,u,w,p,k⟩ := LocalRuns.split hv hx hy ne
    exact ⟨P,Set.mem_univ _,u,w,by rw [p,k]; decide⟩

/-- An operationally weaker sufficient hypothesis than access to all
assignments. It only asks for simultaneous local settings on disjoint
nonempty open pieces and does not refer to pairs of points. -/
def canCombine (F : Set (Port v)) :=
  ∀ U V : Set (Point v.1), IsOpen U → IsOpen V → U.Nonempty → V.Nonempty →
    U ⊆ v.2.U → V ⊆ v.2.U → Disjoint U V →
      ∃ P ∈ F, U ⊆ channel P true ∧ V ⊆ channel P false

theorem local_separation (c : D.Separate E) (d : D.Ready α φ) (e : E.Ready α φ)
    (m : S.MU) (hv : Cartan.regular v.2) (F : Set (Port v)) (hf : canCombine F)
    (q : Reader) {a : ℝ} (cal : q.bit a ≠ q.bit 0) (s t r : ℝ)
    {x y : Point v.1} (hx : x ∈ v.2.U) (hy : y ∈ v.2.U) :
    seen D E α φ S F q a s t r x y ↔ x ≠ y := by
  rw [criterion c d e _ q cal,and_iff_right m]
  constructor
  · rintro ⟨P,_,_,_,ne⟩ h
    exact ne (congrArg (fires P) h)
  · intro ne
    obtain ⟨P,u,w,p,k⟩ := LocalRuns.split hv hx hy ne
    have xy : Disjoint (channel P true) (channel P false) := by
      exact Set.disjoint_left.mpr fun _ hu hw => Bool.noConfusion (hu.2.symm.trans hw.2)
    obtain ⟨R,hr,h1,h2⟩ := hf _ _ (channel_open P true) (channel_open P false)
      ⟨x,u,p⟩ ⟨y,w,k⟩ (fun _ h => P.inside h.1) (fun _ h => P.inside h.1) xy
    obtain ⟨u',p'⟩ := h1 (show x ∈ channel P true from ⟨u,p⟩)
    obtain ⟨w',k'⟩ := h2 (show y ∈ channel P false from ⟨w,k⟩)
    exact ⟨R,hr,u',w',by rw [p',k']; decide⟩

/-- The field equations do not select an activation profile. The same domain,
geometry, and report admit a control with empty support. -/
def mute (P : Port v) : Port v :=
  { P with
    active := ∅
    active_sub := Set.empty_subset _
    active_open := isOpen_empty
    inactive_open := by simpa using P.domain_open }

theorem same_cut (g : Geometry) (P : Port g.patch) : cut g (mute P) = cut g P := rfl

theorem mute_zero (c : D.Separate E) (d : D.Ready α φ) (e : E.Ready α φ)
    (P : Port v) (x y : Point v.1) (s t r : ℝ) :
    output D E α φ (commands (mute P) x y s t) r = 0 := by
  rw [pair_value c d e]
  simp [fires,mute]

end
end Physics.ArrivalMemory

namespace Physics.PhysicalRecord
open RecordDynamics ArrivalMemory WeylRecorder LocalRuns BinaryReaders Palomar
open scoped ComplexOrder
noncomputable section
universe u v
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 170000

/-- Both the write and the transfer are generated by self-adjoint observables.
The transfer is fixed before the history is specified. -/
structure Apparatus (A : Palomar.Algebra) where
  first : Device A
  second : Device A
  separate : first.Separate second
  write : Generated first.K
  transfer : Generated (first.gate second)

namespace Apparatus
variable {A : Palomar.Algebra} (M : Apparatus A) (α : FlowFor A) (φ : StateFor A)
variable {L : Type u} {G : Type v} (S : Consequence L G)

def ready := M.first.Ready α φ ∧ M.second.Ready α φ

def answer (q : Reader) (a r : ℝ) (l : List (Bool × ℝ)) :=
  q.bit (a * output M.first M.second α φ l r)

/-- Extend the context by the actual control history. Only the measured
answer is valid. Neither event identities nor a correct-answer bit enter
this consequence relation. -/
def recorder (q : Reader) (a r : ℝ) :
    Consequence (L × Bool) (G × List (Bool × ℝ)) where
  consistent c := S.consistent c.1
  valid c p := S.valid c.1 p.1 ∧ M.answer α φ q a r c.2 = p.2

theorem reports (q : Reader) (a r : ℝ) (l : List (Bool × ℝ)) (b : Bool) (w : G × L) :
    (M.recorder α φ S q a r).CI ((w.1,l),(w.2,b)) ↔
      supports M.first M.second α φ S q a r l b w := by
  exact and_assoc.symm

theorem live (q : Reader) (a r : ℝ) :
    (M.recorder α φ S q a r).MU ↔ S.MU := by
  constructor
  · rintro ⟨⟨⟨g,_⟩,s,_⟩,h,k,_⟩
    exact ⟨(g,s),h,k⟩
  · rintro ⟨⟨g,s⟩,h,k⟩
    exact ⟨((g,[]),s,M.answer α φ q a r []),h,k,rfl⟩

variable {M α φ S}

theorem ready.successor (h : M.ready α φ) (q : Reader) {a : ℝ}
    (cal : q.bit a ≠ q.bit 0) {w : G × L} (hw : S.CI w)
    (l : List (Bool × ℝ)) (r t : ℝ) (b : Bool) :
    let pred := fun ls => (M.recorder α φ S q a r).CI ((w.1,ls),(w.2,q.bit a))
    (pred (l ++ [(b,t)]) ↔ if b then ¬ pred l else pred l) := by
  have eq (ls : List (Bool × ℝ)) :=
    (M.reports α φ S q a r ls (q.bit a) w).trans
      (determined M.separate h.1 h.2 q cal hw ls r).2.2
  have step : parity (l ++ [(b,t)]) = (parity l ^^ b) := by
    induction l with
    | nil => simp [parity]
    | cons k l ih =>
      obtain ⟨f,s⟩ := k
      rw [List.cons_append,parity,ih,parity,Bool.xor_assoc]
  dsimp only
  simp only [eq,step]
  cases b <;> cases parity l <;> simp

/-- The existential quantifier is over instruments. The order is uniform
in the time between interactions, the readout delay, and the final delay. -/
theorem ready.distinguishes (h : M.ready α φ) (m : S.MU) {v : Spacetime}
    (hv : Cartan.regular v.2) (q : Reader) {a : ℝ} (cal : q.bit a ≠ q.bit 0)
    {x y : Point v.1} (hx : x ∈ v.2.U) (hy : y ∈ v.2.U) :
    x ≠ y ↔ ∃ P : Port v, x ∈ P.domain ∧ y ∈ P.domain ∧
      ∃ w : G × L, S.CI w ∧ ∀ s t r : ℝ,
        (M.recorder α φ S q a r).CI ((w.1,commands P x y s t),(w.2,q.bit a)) ∧
        ¬(M.recorder α φ S q a r).CI ((w.1,commands P x y s t),(w.2,q.bit 0)) := by
  constructor
  · intro ne
    obtain ⟨P,u,v',p,k⟩ := LocalRuns.split hv hx hy ne
    obtain ⟨w,hw⟩ := m
    refine ⟨P,u,v',w,hw,fun s t r => ?_⟩
    rw [M.reports,M.reports]
    simp [supports,hw,pair_value M.separate h.1 h.2,p,k,cal]
  · rintro ⟨P,u,v',w,hw,yes⟩
    exact (ArrivalMemory.complete M.separate h.1 h.2 m hv q cal 1 1 1 hx hy).mp
      ⟨P,Set.mem_univ _,u,v',w,(M.reports _ _ _ _ _ _ _ _ _).mp (yes 1 1 1).1⟩

end Apparatus

open FieldTheory.Vacuum.WeylOccupation FieldTheory.Vacuum.FieldEvolution
open FieldTheory.Vacuum.WeylBasis

/-- Construct both devices in the actual Weyl vacuum. -/
theorem construct : ∃ M : Apparatus FieldTheory.Vacuum.WeylOccupation.fieldAlgebra,
    M.ready fieldEvolution completedWeylState := by
  obtain ⟨i,hi⟩ := Frequency.attained 0
  obtain ⟨j,hj⟩ := Frequency.attained 1
  obtain ⟨k,hk⟩ := Frequency.attained 2
  obtain ⟨l,hl⟩ := Frequency.attained 3
  norm_num at hi hj hk hl
  have ij : i ≠ j := by intro e; subst j; linarith
  have kl : k ≠ l := by intro e; subst l; linarith
  have ik : i ≠ k := by intro e; subst k; linarith
  have il : i ≠ l := by intro e; subst l; linarith
  have jk : j ≠ k := by intro e; subst k; linarith
  exact ⟨⟨memory ij,memory kl,separate ij kl ik il jk,write_generated ij,
    gate_generated ij kl ik il⟩,ready ij,ready kl⟩

end
end Physics.PhysicalRecord

/-! What is and is not selected by a public row. A class having only
constant settings can have every possible domain and both settings. -/
namespace Physics.ArrivalMemory
open RecordDynamics LocalRuns BinaryReaders Palomar
noncomputable section
universe u w
variable {v : Spacetime} {A : Palomar.Algebra} {D E : Device A}
  {α : FlowFor A} {φ : StateFor A} {L : Type u} {G : Type w} {S : Consequence L G}

def uniform (v : Spacetime) : Set (Port v) :=
  {P | ∃ b, ∀ x ∈ P.domain, fires P x = b}

def always (P : Port v) : Port v :=
  { P with
    active := P.domain
    active_sub := Set.Subset.rfl
    active_open := P.domain_open
    inactive_open := by simp }

theorem both (P : Port v) : mute P ∈ uniform v ∧ always P ∈ uniform v := by
  refine ⟨⟨false,fun x _ => ?_⟩,⟨true,fun x hx => ?_⟩⟩
  · simp [fires,mute]
  · exact (fires_true _ _).mpr hx

theorem blind (c : D.Separate E) (d : D.Ready α φ) (e : E.Ready α φ)
    (q : Reader) {a : ℝ} (cal : q.bit a ≠ q.bit 0)
    (s t r : ℝ) (x y : Point v.1) :
    ¬ seen D E α φ S (uniform v) q a s t r x y := by
  rw [criterion c d e _ q cal]
  rintro ⟨_,P,⟨_,h⟩,hx,hy,ne⟩
  exact ne ((h x hx).trans (h y hy).symm)

/-- Even access to every allowed domain with the same public report does
not decide whether the assignments can be combined on a single history. -/
def coversCuts (F : Set (Port v)) :=
  ∀ P : Port v, ∃ R ∈ F, R.domain = P.domain

theorem all_domains (v : Spacetime) : coversCuts (uniform v) :=
  fun P => ⟨always P,(both P).2,rfl⟩

theorem same_report {z : Candidate} {h : Cal} {rep : ReportFor fieldAlgebra}
    {n p C g} (hz : z ∈ Palomar.physicalModels S) (cov : (z.1 h).covers n p C g rep)
    (P : Port g.patch) :
    ∃ R ∈ uniform g.patch, cut g R = cut g P ∧
      (z.1 h).covers n p C (cut g R) rep :=
  ⟨always P,(both P).2,rfl,restrict_covered hz cov (always P)⟩

/-- These facts concern two different choices for the whole *available
family*. A blind member of the full class does not refute class separation. -/
theorem availability (c : D.Separate E) (d : D.Ready α φ) (e : E.Ready α φ)
    (m : S.MU) (hv : Cartan.regular v.2) (q : Reader) {a : ℝ} (cal : q.bit a ≠ q.bit 0)
    (s t r : ℝ) {x y : Point v.1} (hx : x ∈ v.2.U) (hy : y ∈ v.2.U) (ne : x ≠ y) :
    ∃ F K : Set (Port v), coversCuts F ∧ coversCuts K ∧
      seen D E α φ S F q a s t r x y ∧ ¬ seen D E α φ S K q a s t r x y :=
  ⟨Set.univ,uniform v,fun P => ⟨P,Set.mem_univ _,rfl⟩,all_domains v,
    (complete c d e m hv q cal s t r hx hy).mpr ne,blind c d e q cal s t r x y⟩

end
end Physics.ArrivalMemory

/-!
Transport to any pair of clock trials. The input to the apparatus consists
of arrivals, not equality. No assumptions about agreement of coordinates,
local control domains, or even point types are made across the two patches.
The existence clause is important. A missing arrival is never a miss.
-/
namespace Physics.ClockTransfer
open BinaryReaders LocalRuns ArrivalMemory PhysicalRecord Palomar
noncomputable section
universe u w

structure Trial (v : Spacetime) where
  arrives : Point v.1 → Prop
  target : Point v.1
  inside : target ∈ v.2.U
  lands : ∃ x, arrives x
  valid : ∀ x, arrives x → x ∈ v.2.U
  unique : ∀ x y, arrives x → arrives y → x = y

namespace Trial
variable {v : Spacetime} {A : Palomar.Algebra} (T : Trial v)
  (M : Apparatus A) (α : FlowFor A) (φ : StateFor A)
  {L : Type u} {G : Type w} (S : Consequence L G)

def meets := T.arrives T.target

/-- One local control and one consistent witness work at all delays, on
all realizations of this trial. No external outcome enters the definition. -/
def recorded (q : Reader) (a : ℝ) :=
  ∃ P : Port v, T.target ∈ P.domain ∧ ∃ w : G × L, S.CI w ∧
    ∀ x, T.arrives x → x ∈ P.domain ∧ ∀ s t r : ℝ,
      let R := M.recorder α φ S q a r
      R.CI ((w.1,commands P x T.target s t),(w.2,q.bit a)) ∧
      ¬R.CI ((w.1,commands P x T.target s t),(w.2,q.bit 0))

variable {M α φ S}

theorem recorded_iff (h : M.ready α φ) (m : S.MU) (hv : Cartan.regular v.2)
    (q : Reader) {a : ℝ} (cal : q.bit a ≠ q.bit 0) :
    T.recorded M α φ S q a ↔ ¬T.meets := by
  obtain ⟨x,hx⟩ := T.lands
  have key := h.distinguishes m hv q cal (T.valid x hx) T.inside
  constructor
  · rintro ⟨P,hy,w,hw,l⟩ k
    obtain ⟨u,r⟩ := l x hx
    exact (key.mpr ⟨P,u,hy,w,hw,r⟩) (T.unique _ _ hx k)
  · intro ne
    have n : x ≠ T.target := fun e => ne (show T.arrives T.target from e ▸ hx)
    obtain ⟨P,u,v',w,hw,k⟩ := key.mp n
    refine ⟨P,v',w,hw,fun y hy => ?_⟩
    rw [T.unique y x hy hx]
    exact ⟨u,k⟩

/-- Any earlier geometric theorem that produces a discrepancy of two
successful clock trials transfers to a discrepancy of possible records.
This result compares *classes* of experiments. It does not construct a
canonical identification of a detector across different spacetimes. -/
theorem transport {v' : Spacetime} (U : Trial v')
    {β : FlowFor A} {ψ : StateFor A}
    (h : M.ready α φ) (k : M.ready β ψ) (m : S.MU)
    (hv : Cartan.regular v.2) (hu : Cartan.regular v'.2)
    (q : Reader) (q' : Reader) :
    ∃ a a' : ℝ, q.bit a ≠ q.bit 0 ∧ q'.bit a' ≠ q'.bit 0 ∧
      ((T.recorded M α φ S q a ↔ U.recorded M β ψ S q' a') ↔ (T.meets ↔ U.meets)) := by
  obtain ⟨a,hq⟩ := q.calibration
  obtain ⟨a',hq'⟩ := q'.calibration
  refine ⟨a,a',hq,hq',?_⟩
  rw [T.recorded_iff h m hv q hq,U.recorded_iff k m hu q' hq']
  exact not_iff_not

end Trial
end
end Physics.ClockTransfer

/-!
# A coincidence record from the five-mode dynamics

A source and a receiver each use their own evaluation Gram operator. The pulse
strength and the waiting time are independent of both sites. There is no
coincidence test in the preparation or in the observable. Distinct sites have
different responses from coincident ones already at finite pulse strength.

Two spinor probes suffice for the entire event space of EightEvent. These
events are the normalized maximal null planes of the eight-mode system.
The observations are thermal expectations. No access to an infinitesimal
response is required. Identifying these events with the points of an
arbitrary spacetime patch would require a separate argument.

The last section replaces the variable pulse by a fixed finite protocol.
The two spectral projections of R each receive pulses of opposite sign.
Their differences reproduce the susceptibility exactly, so eight measured
means determine coincidence for every pair of events.
-/

open private Physics.Response.reduce Physics.Response.pulse_count Physics.Response.count_comm
  from Physics.Cascade.Response

namespace Physics.SiteResponse
noncomputable section
open Foundation.Root Equilibrium.Heat FieldTheory.Vacuum FieldTheory.Vacuum.FieldEvolution
open Gauge Matrix Filter
open scoped ComplexOrder Topology
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000

/-- Mean after a pulse at the source, read a quarter-period later at the receiver. -/
def expectation (p : Profile) (b : Temp) (z y : Pair) (s : ℝ) : ℂ :=
  p.family b (pulse (Response.count (R z)) (p.flow (Real.pi/2) (Response.count (-R y))) s)

/-- Only the real part of the mean is used by the inference. -/
def mean (p : Profile) (b : Temp) (z y : Pair) (s : ℝ) : ℝ :=
  (expectation p b z y s).re

/-- Both pulse generator and receiver are self-adjoint. -/
theorem observables (z y : Pair) :
    star (Response.count (R z)) = Response.count (R z) ∧
    star (Response.count (-R y)) = Response.count (-R y) := by
  simp [(Physics.physical.occupationResponse 1).adjoint, Gauge.R]

/-- Coefficient used only in the proof, obtained from the two gap bands. -/
def slope (b : Temp) (z y : Pair) : ℂ :=
  3 * (Response.contrast b : ℂ) * ((star y ⬝ᵥ z) + (star z ⬝ᵥ y))

private theorem blocks_trace (M N : Five) : (W * M * (1-W) * N).trace =
    ∑ i, ∑ j, w i * M i j * (1-w j) * N j i := by
  have e : 1 - W = diagonal (fun i => 1 - w i) := by
    rw [Gauge.fixed, ← Matrix.diagonal_one, Matrix.diagonal_sub]
  rw [e, Gauge.fixed]
  unfold Matrix.trace Matrix.diag
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- The two orders of the low/high block pairing both contribute. -/
private theorem cross (b : Temp) (M N : Five) :
    Complex.I * kernel fieldEvolution (state b.val)
      (Response.count M) (Response.count (-N)) (Real.pi/2) =
    (Response.contrast b : ℂ) *
      ((W * M * (1-W) * N).trace + (W * N * (1-W) * M).trace) := by
  have bands (i : Fin 5) :
      (Response.gap5 i = 5/2 ∧ w i = 0) ∨ (Response.gap5 i = 3/2 ∧ w i = 1) := by
    fin_cases i <;> norm_num [Response.gap5, Gauge.w]
  rw [Response.reduce Physics.physical.affine b.property, blocks_trace, blocks_trace,
    Finset.sum_comm (f := fun i j => w i * N i j * (1-w j) * M j i)]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rcases bands i with ⟨a,c⟩|⟨a,c⟩ <;> rcases bands j with ⟨d,e⟩|⟨d,e⟩ <;>
    norm_num [a,c,d,e, Matrix.neg_apply, Evolution.phase, Complex.exp_ofReal_mul_I,
      Response.contrast, Complex.exp_neg, Complex.inv_I] <;> ring_nf <;>
    simp [Complex.I_sq]
  ring

theorem susceptibility (b : Temp) {z y : Pair} (hz : unitPoint z) (hy : unitPoint y) :
    HasDerivAt (expectation resolved b z y) (slope b z y) 0 := by
  have d : HasDerivAt (expectation resolved b z y)
      (Complex.I * kernel fieldEvolution (state b.val)
        (Response.count (R z)) (Response.count (-R y)) (Real.pi/2)) 0 :=
    Equilibrium.Heat.observed (state b.val) (Response.count (R z))
      (fieldEvolution (Real.pi/2) (Response.count (-R y)))
  rw [cross] at d
  unfold slope
  rw [Physics.physical.position.relative hz hy, Physics.physical.position.relative hy hz]
  convert d using 1
  ring

private theorem unit {z : Pair} (hz : unitPoint z) : star z ⬝ᵥ z = 1 := by
  rw [dotProduct_comm]
  exact hz

/-- The deficit from the coincident response is precisely a positive constant
times the squared separation of the two unit pairs. -/
theorem deficit (b : Temp) {z y : Pair} (hz : unitPoint z) (hy : unitPoint y) :
    6 * (Response.contrast b : ℂ) - slope b z y =
      3 * (Response.contrast b : ℂ) * (star (z-y) ⬝ᵥ (z-y)) := by
  rw [slope, star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, unit hz, unit hy]
  ring

theorem full_iff (b : Temp) {z y : Pair} (hz : unitPoint z) (hy : unitPoint y) :
    slope b z y = 6 * (Response.contrast b : ℂ) ↔ z = y := by
  have pos := (determination.{0,0}.pulse.readings b hz).1
  have nz : 3 * (Response.contrast b : ℂ) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr pos.ne')
  rw [eq_comm, ← sub_eq_zero, deficit b hz hy, mul_eq_zero, or_iff_right nz,
    dotProduct_star_self_eq_zero, sub_eq_zero]

private theorem slope_real (b : Temp) (z y : Pair) : (slope b z y).im = 0 := by
  have e : star (star y ⬝ᵥ z) = star z ⬝ᵥ y := by
    simp [dotProduct, star_mul]
  rw [slope, ← e]
  simp
  right
  ring

theorem response (b : Temp) {z y : Pair} (hz : unitPoint z) (hy : unitPoint y) :
    HasDerivAt (mean resolved b z y) (slope b z y).re 0 :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (susceptibility b hz hy)

universe u v
variable {L : Type u} {G : Type v} {S : Consequence L G} {r : (ℝ → Trial) × AllScales}

/-- The source and receiver can both vary between the two trials. The same
control and delay suffice in both. The smallness bound can depend on the pair. -/
theorem separates (h : Entailment.run S r) (H : ℝ) (b : Temp)
    {x y z t : Pair} (hx : unitPoint x) (hy : unitPoint y)
    (hz : unitPoint z) (ht : unitPoint t) (hne : ¬ (x = y ↔ z = t)) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), mean (r.2.2 H) b x y s ≠ mean (r.2.2 H) b z t s := by
  rw [((Entailment.chain S r).mp h).2]
  have ne : (slope b x y).re ≠ (slope b z t).re := by
    intro he
    have e : slope b x y = slope b z t :=
      Complex.ext he ((slope_real b x y).trans (slope_real b z t).symm)
    apply hne
    rw [← full_iff b hx hy, ← full_iff b hz ht, e]
  have d := (response b hx hy).sub (response b hz ht)
  have ev : ∀ᶠ s in 𝓝[≠] (0 : ℝ), mean resolved b x y s - mean resolved b z t s ≠ 0 :=
    d.eventually_ne (sub_ne_zero.mpr ne)
  exact (ev.filter_mono (nhdsGT_le_nhdsNE 0)).mono fun _ a => sub_ne_zero.mp a

/-- An actual positive pulse below any prescribed bound separates the means. -/
theorem finite (h : Entailment.run S r) (H : ℝ) (b : Temp)
    {x y z t : Pair} (hx : unitPoint x) (hy : unitPoint y)
    (hz : unitPoint z) (ht : unitPoint t) (hne : ¬ (x = y ↔ z = t))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ s, 0 < s ∧ s < ε ∧ mean (r.2.2 H) b x y s ≠ mean (r.2.2 H) b z t s := by
  have ok := separates h H b hx hy hz ht hne
  obtain ⟨s, ⟨hs,hs'⟩, ne⟩ := ((show ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Set.Ioo 0 ε from
    (nhdsGT_basis 0).mem_of_mem hε).and ok).exists
  exact ⟨s,hs,hs',ne⟩

/-- Compare with a second trial using the receiver's own operator as source. -/
theorem coincidence (h : Entailment.run S r) (H : ℝ) (b : Temp)
    {x y : Pair} (hx : unitPoint x) (hy : unitPoint y) {ε : ℝ} (hε : 0 < ε) :
    (∀ s, 0 < s → s < ε → mean (r.2.2 H) b x y s = mean (r.2.2 H) b y y s) ↔ x = y := by
  constructor
  · intro same
    by_contra ne
    obtain ⟨s,hs,he,d⟩ := finite h H b hx hy hy hy (fun eq => ne (eq.mpr rfl)) hε
    exact d (same s hs he)
  · rintro rfl s _ _
    rfl

/-- The unitary representatives of the maximal null planes. -/
abbrev Event := {U : Two // Uᴴ * U = 1}

theorem canonical (X : EightEvent.Frame 2) (hn : EightEvent.Null X)
    (hi : Function.Injective X.mulVec) :
    ∃! U : Event, X = EightEvent.graph U.val * EightEvent.base X := by
  obtain ⟨U,⟨hu,e⟩,uniq⟩ := determination.{0,0}.events.events X hn hi
  exact ⟨⟨U,hu⟩,e,fun V hv => Subtype.ext (uniq _ ⟨V.property,hv⟩)⟩

/-- The two fixed inputs are spinor polarizations, not spacetime coordinates. -/
def channel (U : Event) (i : Fin 2) : Pair := U.val *ᵥ Pi.single i 1

theorem channel_unit (U : Event) (i : Fin 2) : unitPoint (channel U i) := by
  have h := congrFun (congrFun U.property i) i
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  rw [channel, Matrix.mulVec_single_one, unitPoint]
  simpa only [conjTranspose_apply, Matrix.col, Matrix.transpose_apply, mul_comm] using h

/-- The Gram operator is the one obtained by restricting the event plane. -/
theorem fromPlane (U : Event) (i : Fin 2) :
    let B := EightEvent.restrict (EightEvent.graph U.val)ᴴ (Pi.single i 1)
    R (channel U i) = Bᴴ * B := by
  dsimp only
  rw [determination.{0,0}.events.projection]
  rfl

theorem channels (U V : Event) :
    (∀ i, channel U i = channel V i) ↔ U = V :=
  ⟨fun h => Subtype.ext (Matrix.ext_of_mulVec_single h), fun e _ => e ▸ rfl⟩

/-- All events of the eight-mode sector. One member of the class suffices
for the chosen pair of trials. The two trials use exactly the same controls. -/
theorem event_separation (h : Entailment.run S r) (H : ℝ) (b : Temp)
    {A B C D : Event} (hne : ¬ (A = B ↔ C = D)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (i : Fin 2) (s : ℝ), 0 < s ∧ s < ε ∧
      mean (r.2.2 H) b (channel A i) (channel B i) s ≠
      mean (r.2.2 H) b (channel C i) (channel D i) s := by
  have found : ∃ i, ¬ (channel A i = channel B i ↔ channel C i = channel D i) := by
    by_contra missing
    apply hne
    rw [← channels, ← channels C D]
    exact forall_congr' fun i => Classical.byContradiction fun hn => missing ⟨i,hn⟩
  obtain ⟨i,hi⟩ := found
  exact ⟨i,finite h H b (channel_unit A i) (channel_unit B i)
    (channel_unit C i) (channel_unit D i) hi hε⟩

/-- The coincidence relation is recovered by comparison with the receiver's
self response across the class. A single trial need not be faithful. -/
theorem event_coincidence (h : Entailment.run S r) (H : ℝ) (b : Temp)
    (A B : Event) {ε : ℝ} (hε : 0 < ε) :
    (∀ i s, 0 < s → s < ε →
      mean (r.2.2 H) b (channel A i) (channel B i) s =
      mean (r.2.2 H) b (channel B i) (channel B i) s) ↔ A = B := by
  rw [← channels]
  exact forall_congr' fun i => coincidence h H b (channel_unit A i) (channel_unit B i) hε

/-- The neutral line and the full evaluation plane are projections. -/
private theorem neutral {z : Pair} (hz : unitPoint z) : N z * N z = N z ∧ (N z)ᴴ = N z := by
  have a := Physics.Gauge.facts.spectrum hz
  have rp : R z * P z = R z := by rw [R, Matrix.mul_assoc, a.support]
  have pr : P z * R z = R z := by
    simpa [R,a.hermitian] using congrArg conjTranspose rp
  have rr : R z * R z = (5:ℂ) • R z - (6:ℂ) • P z := by rw [P]; module
  have n : N z = (3:ℂ) • P z - R z := by rw [Physics.Gauge.facts.recoverR]; abel
  rw [n]
  constructor
  · simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      a.projection, rp, pr, rr]
    module
  · simp [a.hermitian, R]

private def counts : Five →ₗ[ℂ] FieldTheory.Vacuum.WeylOccupation.FieldAlgebra where
  toFun := Response.count
  map_add' := by intro X Y; simp [Response.count,add_smul,Finset.sum_add_distrib]
  map_smul' := by intro r X; simp [Response.count,Finset.smul_sum,smul_smul]

private theorem odd_orbit (A X : Five) :
    Connection.orbit A X (Real.pi/2) - Connection.orbit A X (-(Real.pi/2)) =
      (2 * Complex.I) • Connection.comm A X := by
  simp only [Connection.orbit, Connection.phase, Connection.comm, neg_neg,
    Complex.exp_ofReal_mul_I, Real.sin_neg, Real.cos_neg, Real.sin_pi_div_two,
    Real.cos_pi_div_two]
  simp only [Complex.ofReal_neg, Complex.ofReal_zero, Complex.ofReal_one,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  module

private theorem odd_pulse {A : Five} (ha : A*A=A) (X : Five) :
    pulse (Response.count A) (Response.count X) (Real.pi/2) -
    pulse (Response.count A) (Response.count X) (-(Real.pi/2)) =
    (2*Complex.I) • (Response.count A * Response.count X - Response.count X * Response.count A) := by
  rw [Response.pulse_count Physics.Affine.facts Physics.Connection.facts ha,
    Response.pulse_count Physics.Affine.facts Physics.Connection.facts ha,
    Response.count_comm Physics.Affine.facts]
  change counts _ - counts _ = _ • counts _
  rw [← map_sub, ← map_smul, odd_orbit]

/-- A matched pair of finite controls. Both trials keep the same delay. -/
def pairEffect (p : Profile) (b : Temp) (A Y : Five) : ℂ :=
  let sample := fun s => p.family b (pulse (Response.count A)
    (p.flow (Real.pi/2) (Response.count Y)) s)
  (sample (Real.pi/2) - sample (-(Real.pi/2))) / 2

private theorem exact_effect (b : Temp) {A : Five} (ha : A*A=A) (Y : Five) :
    pairEffect resolved b A Y = Complex.I * kernel fieldEvolution (state b.val)
      (Response.count A) (Response.count Y) (Real.pi/2) := by
  have t := Response.later Physics.Affine.facts Physics.Gauge.facts (1-Y) (Real.pi/2)
  rw [sub_sub_cancel] at t
  dsimp only [pairEffect, resolved, kernel]
  rw [← map_sub, t, odd_pulse ha, map_smul, smul_eq_mul]
  ring

private theorem combined (b : Temp) {z y : Pair} (hz : unitPoint z) (hy : unitPoint y) :
    3 * pairEffect resolved b (P z) (-R y) - pairEffect resolved b (N z) (-R y) =
      slope b z y := by
  rw [exact_effect b (Physics.Gauge.facts.spectrum hz).projection, exact_effect b (neutral hz).1]
  have e := cross b (R z) (R y)
  have r : Response.count (R z) = (3:ℂ) • Response.count (P z) - Response.count (N z) := by
    change counts (R z) = (3:ℂ) • counts (P z) - counts (N z)
    rw [Physics.Gauge.facts.recoverR, map_sub, map_smul]
  rw [r] at e
  unfold slope
  rw [(Physics.Position.facts Physics.Gauge.facts).relative hz hy,
    (Physics.Position.facts Physics.Gauge.facts).relative hy hz]
  simp only [kernel, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, map_sub,
    map_smul, smul_eq_mul] at e ⊢
  linear_combination e

/-- Four means per spinor. The source uses two spectral projections of R,
with both signs of the same pulse. The receiver never changes its delay. -/
def score (p : Profile) (b : Temp) (z y : Pair) : ℝ :=
  3 * (pairEffect p b (P z) (-R y)).re - (pairEffect p b (N z) (-R y)).re

theorem controls {z : Pair} (hz : unitPoint z) :
    star (Response.count (P z)) = Response.count (P z) ∧
    star (Response.count (N z)) = Response.count (N z) := by
  simp [(Response.facts Physics.Affine.facts Physics.Gauge.facts).adjoint,
    (Physics.Gauge.facts.spectrum hz).hermitian, (neutral hz).2]

theorem score_exact (b : Temp) {z y : Pair} (hz : unitPoint z) (hy : unitPoint y) :
    (score resolved b z y : ℂ) = slope b z y := by
  apply Complex.ext
  · rw [Complex.ofReal_re, ← combined b hz hy]
    simp [score]
  · rw [Complex.ofReal_im, slope_real]

theorem shortfall (b : Temp) {z y : Pair} (hz : unitPoint z) (hy : unitPoint y) :
    6 * Response.contrast b - score resolved b z y =
      3 * Response.contrast b * (star (z-y) ⬝ᵥ (z-y)).re := by
  have e := congrArg Complex.re (deficit b hz hy)
  rw [← score_exact b hz hy] at e
  simpa only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, mul_zero, add_zero,
    sub_zero] using e

private theorem maximum (b : Temp) {z y : Pair} (hz : unitPoint z) (hy : unitPoint y) :
    score resolved b z y ≤ 6 * Response.contrast b ∧
    (score resolved b z y = 6 * Response.contrast b ↔ z = y) := by
  constructor
  · rw [← sub_nonneg, shortfall b hz hy]
    have pos := ((Response.pulseFacts Physics.Affine.facts Physics.Gauge.facts
      Physics.Connection.facts).readings b hz).1
    exact mul_nonneg (mul_nonneg (by norm_num) pos.le)
      (Complex.nonneg_iff.mp (dotProduct_star_self_nonneg _)).1
  · rw [← full_iff b hz hy, ← score_exact b hz hy]
    norm_cast

/-- The same eight settings are used for every pair of events. -/
def fixed (p : Profile) (b : Temp) (A B : Event) : ℝ :=
  score p b (channel A 0) (channel B 0) + score p b (channel A 1) (channel B 1)

/-- This scalar attains its maximum exactly at coincidence. -/
theorem fixed_iff (h : Entailment.run S r) (H : ℝ) (b : Temp) (A B : Event) :
    fixed (r.2.2 H) b A B = 12 * Response.contrast b ↔ A = B := by
  rw [((Entailment.chain S r).mp h).2, ← channels]
  change fixed resolved b A B = _ ↔ _
  rw [fixed, show (∀ i, channel A i = channel B i) ↔
        channel A 0 = channel B 0 ∧ channel A 1 = channel B 1 from
      ⟨fun e => ⟨e 0,e 1⟩,fun e i => by fin_cases i; exact e.1; exact e.2⟩]
  obtain ⟨h₀,e₀⟩ := maximum b (channel_unit A 0) (channel_unit B 0)
  obtain ⟨h₁,e₁⟩ := maximum b (channel_unit A 1) (channel_unit B 1)
  rw [← e₀, ← e₁]
  constructor
  · intro e
    constructor <;> linarith
  · rintro ⟨a,c⟩
    rw [a,c]
    ring

theorem fixed_separates (h : Entailment.run S r) (H : ℝ) (b : Temp)
    {A B C D : Event} (hne : ¬ (A = B ↔ C = D)) :
    fixed (r.2.2 H) b A B ≠ fixed (r.2.2 H) b C D := by
  intro e
  apply hne
  rw [← fixed_iff h H b A B, ← fixed_iff h H b C D, e]

end
end Physics.SiteResponse

/-! Public statements. Quantifiers over controls, systems, scales, patches,
and readers are explicit so that class separation cannot be confused with
the requirement that each detector be faithful. -/

namespace Physics.ControlledVacuum
open Palomar
universe u v

theorem dimension (n : ℕ) (d : Bank n) (H : ℝ) :
    (∃! V, realizedBy d H V) ↔ n+1 = 4 := by
  exact (existsUnique_congr (realized_iff d H)).trans (Physics.vacuumDimension H n)

/-- The same unique law for all reader families, including families varying
between components, events and patches. -/
theorem universal :
    ∃! law : Palomar.Candidate, ∀ (d : Banks) (L : Type u) (G : Type v)
      (S : Palomar.Consequence L G) (z : Palomar.Candidate),
      z ∈ models d S ↔ S.MU ∧ z = law := by
  obtain ⟨law,ok,uniq⟩ := Physics.oneLaw.{u,v}
  refine ⟨law,?_,?_⟩
  · intro d L G S z
    rw [same,ok]
    exact and_congr_left' ⟨fun ⟨g,s,h⟩ => ⟨(g,s),h⟩,fun ⟨⟨g,s⟩,h⟩ => ⟨g,s,h⟩⟩
  · intro y hy
    let q : BinaryReaders.Reader := ⟨fun x => decide (x = 0),0,1,by norm_num⟩
    let d : Banks := fun _ => ⟨fun _ _ _ _ _ => q,fun _ _ _ _ => q⟩
    apply uniq
    intro L G S z
    rw [← same d,hy]
    exact and_congr_left' ⟨fun ⟨⟨g,s⟩,h⟩ => ⟨g,s,h⟩,fun ⟨g,s,h⟩ => ⟨(g,s),h⟩⟩

end Physics.ControlledVacuum

namespace Physics.PhysicalRecord
open BinaryReaders ControlledVacuum LocalRuns ArrivalMemory RecordDynamics
noncomputable section
universe u v
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000

private def simultaneous
    (d : Σ A : Palomar.Algebra, Palomar.FullSpinor → ↥A) : Prop :=
  ∃ M : Apparatus d.1, ∀ (L : Type u) (G : Type v) (S : Palomar.Consequence L G)
    (z : Palomar.CandidateFor d.1), z ∈ Palomar.physicalModelsFor d.1 d.2 S →
      ∀ h, M.ready (z.2 h).flow (z.1 h).report.2.1

/-- One apparatus in the public field algebra before the choice of system,
positive scale, geometry, reader or interaction history. -/
theorem common :
    ∃ M : Apparatus Palomar.fieldAlgebra, ∀ (L : Type u) (G : Type v)
      (S : Palomar.Consequence L G) (z : Palomar.Candidate), z ∈ Palomar.physicalModels S →
        ∀ h, M.ready (z.2 h).flow (z.1 h).report.2.1 := by
  change simultaneous.{u,v} ⟨Palomar.fieldAlgebra,Palomar.field⟩
  rw [Palomar.field_pair_eq]
  obtain ⟨M,hM⟩ := construct
  refine ⟨M,fun L G S z hz h => ?_⟩
  obtain ⟨y,hy,rfl⟩ := (Palomar.models_iff S z).mp hz
  obtain ⟨_,rfl⟩ := (Physics.exact_answer S.stock y).mp hy
  exact hM

variable {L : Type u} {G : Type v} {S : Palomar.Consequence L G}

/-- The process which consumes earlier records is itself a consequence
relation governed by the very same law, including with binary readers. -/
theorem closed {A : Palomar.Algebra} (M : Apparatus A)
    (α : Palomar.FlowFor A) (φ : Palomar.StateFor A)
    (d : Banks) (q : Reader) (a r : ℝ) :
    ControlledVacuum.models d (M.recorder α φ S q a r) = Palomar.physicalModels S := by
  obtain ⟨_,law,_⟩ := universal.{u,v}
  ext z
  rw [← same d S,law,law,M.live]

/-- A public solution and a consistent inference system have the same
domain of existence. No inference is asserted in the empty case. -/
theorem admits (d : Banks) (S : Palomar.Consequence L G) :
    S.MU ↔ ∃! z, z ∈ ControlledVacuum.models d S := by
  obtain ⟨z,h,_⟩ := universal.{u,v}
  refine ⟨fun m => ⟨z,(h d _ _ S z).mpr ⟨m,rfl⟩,
    fun w hw => ((h d _ _ S w).mp hw).2⟩,?_⟩
  rintro ⟨w,hw,_⟩
  exact ((h d _ _ S w).mp hw).1

/-- One record of distinct arrivals is enough. The same supported answer
persists at all delays. The opposite answer is excluded in that context.
There is no assertion that the physical clock launches every such pulse. -/
theorem public_separation :
    ∃ M : Apparatus Palomar.fieldAlgebra, ∀ (d : Banks) (L : Type u) (G : Type v)
      (S : Palomar.Consequence L G) (z : Palomar.Candidate), z ∈ ControlledVacuum.models d S →
      ∀ (h : Palomar.Cal) n p C g rep, (z.1 h).covers n p C g rep →
      ∀ q : Reader, ∃ a : ℝ, q.bit a ≠ q.bit 0 ∧
        ∀ x ∈ g.patch.2.U, ∀ y ∈ g.patch.2.U,
          (x ≠ y ↔ ∃ P : Port g.patch, (z.1 h).covers n p C (cut g P) rep ∧
            x ∈ P.domain ∧ y ∈ P.domain ∧ ∃ w : G × L, S.CI w ∧ ∀ s t r : ℝ,
              let T := M.recorder (z.2 h).flow (z.1 h).report.2.1 S q a r
              T.CI ((w.1,commands P x y s t),(w.2,q.bit a)) ∧
              ¬T.CI ((w.1,commands P x y s t),(w.2,q.bit 0))) := by
  obtain ⟨M,commonReady⟩ := common.{u,v}
  refine ⟨M,fun d L G S z hz h n p C g rep cov q => ?_⟩
  obtain ⟨a,ha⟩ := q.calibration
  refine ⟨a,ha,fun x hx y hy => ?_⟩
  obtain ⟨_,law,_⟩ := universal.{u,v}
  have m := ((law d _ _ S z).mp hz).1
  rw [same] at hz
  have ready := commonReady _ _ S z hz h
  have row := (hz.2 h n p C g rep (z.2 h)).mpr ⟨cov,rfl⟩
  obtain ⟨_,_,_,accept,_⟩ := row.1.1
  rw [ready.distinguishes m accept.2.1 q ha hx hy]
  exact exists_congr fun P => (and_iff_right (restrict_covered hz cov P)).symm

/-- Identify the repository's sound tests of the measured answer.
The singleton here fixes a chosen apparatus, with the choice of apparatus
outside this predicate. No test can distinguish histories it reads alike. -/
theorem sound_iff {A : Palomar.Algebra} (M : Apparatus A)
    {α : Palomar.FlowFor A} {φ : Palomar.StateFor A} (h : M.ready α φ) (m : S.MU)
    (q : Reader) {a : ℝ} (cal : q.bit a ≠ q.bit 0) (r : ℝ)
    (l k : List (Bool × ℝ)) :
    SoundDistinction.separatesAt S.CI (fun _ : Unit => True)
      (fun _ => M.answer α φ q a r) l k ↔ parity l ≠ parity k := by
  rw [SoundDistinction.accessible _ _ _ ((SoundDistinction.distinction_iff _).mpr m)]
  have diff : M.answer α φ q a r l ≠ M.answer α φ q a r k ↔ parity l ≠ parity k := by
    unfold Apparatus.answer
    rw [value M.separate h.1 h.2,value M.separate h.1 h.2]
    cases parity l <;> cases parity k <;> simp [cal,Ne.symm cal]
  rw [← diff]
  exact ⟨fun n eq => n (.step (r:=()) trivial eq),fun ne link => ne (SoundDistinction.single link)⟩

end
end Physics.PhysicalRecord

namespace Physics.SiteResponse
open BinaryReaders Equilibrium.Heat
noncomputable section
universe u v

variable {L : Type u} {G : Type v} {S : Foundation.Root.Consequence L G}
    {r : (ℝ → Trial) × AllScales}

/-- The baseline is itself a pulse experiment. -/
def residual (p : Profile) (b : Temp) (A B : Event) :=
  fixed p b B B - fixed p b A B

theorem residual_zero (h : Entailment.run S r) (H : ℝ) (b : Temp) (A B : Event) :
    residual (r.2.2 H) b A B = 0 ↔ A = B := by
  rw [residual,sub_eq_zero,(fixed_iff h H b B B).mpr rfl,eq_comm]
  exact fixed_iff h H b A B

/-- Exact coincidence testing using any nonconstant binary reader of the
difference signal. The gain is applied after the field means are combined. -/
theorem binary (h : Entailment.run S r) (H : ℝ) (b : Temp) (A B : Event)
    (q : Reader) :
    (∀ a : ℝ, a ≠ 0 → q.bit (a * residual (r.2.2 H) b A B) = q.bit 0) ↔ A = B := by
  exact (q.zeroTest (G := {a | a ≠ 0}) (fun _ ha => ha) _).trans
    (residual_zero h H b A B)

/-- If one trial is coincident and the other is not, one common nonzero gain
and one sound judgment distinguish them. No numerical derivative is an input. -/
theorem binary_witness (h : Entailment.run S r) (H : ℝ) (b : Temp) {A B C D : Event}
    (ne : ¬(A = B ↔ C = D)) (q : Reader) :
    ∃ a : ℝ, a ≠ 0 ∧
      SoundDistinction.separatesAt S.CI (fun _ : Unit => True)
        (fun _ (x : Event × Event) => q.bit (a * residual (r.2.2 H) b x.1 x.2))
        (A,B) (C,D) := by
  have someGain : ∃ a : ℝ, a ≠ 0 ∧
      q.bit (a * residual (r.2.2 H) b A B) ≠ q.bit (a * residual (r.2.2 H) b C D) := by
    by_contra! eq
    apply ne
    rw [← binary h H b A B q, ← binary h H b C D q]
    exact forall_congr' fun a => forall_congr' fun ha => by rw [eq a ha]
  obtain ⟨a,ha,neq⟩ := someGain
  refine ⟨a,ha,?_⟩
  have m : S.MU := ((Entailment.chain S r).mp h).1
  rw [SoundDistinction.accessible _ _ _ ((SoundDistinction.distinction_iff _).mpr m)]
  exact fun l => neq (SoundDistinction.single
    (g := fun x : Event × Event => q.bit (a * residual (r.2.2 H) b x.1 x.2))
    (x := (A,B)) (y := (C,D)) l)

end
end Physics.SiteResponse
