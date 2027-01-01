module

public import Physics.Dimension.Uniqueness
public import Physics.Inference.Records

@[expose] public section

section
namespace Dynamics.OneStructure
noncomputable section
open Single Single.Dimension MeasureTheory FieldTheory.Vacuum.PolynomialSymmetry

abbrev Waves (d : ℕ) := Lp ℂ 2 (roundMeasure (E := EuclideanSpace ℝ (Index d)))
abbrev Operator (d : ℕ) := Waves d →L[ℂ] Waves d
abbrev Start (h : Cal) (d : ℕ) :=
  (M d × M d) × Operator d × (reference h d).Field

theorem selected (h : Cal) (d : ℕ) (hd : Pass (reference h d)) : d = 2 :=
  Nat.add_right_cancel (show d+3 = 2+3 from (reference_dimension h d).mp hd)

def transport (h : Cal) (d : ℕ) (hd : Pass (reference h d)) : Start h d ≃ Start h 2 :=
  Equiv.cast (congrArg (Start h) (selected h d hd))

end
end Dynamics.OneStructure
end

section
namespace Dynamics.SolutionLaw
noncomputable section
open FrameBoost.Transport
open FieldTheory.Vacuum FieldTheory.Vacuum.ConcreteWeyl FieldTheory.Vacuum.WeylBasis FieldTheory.Vacuum.Evolution
open FieldTheory.Vacuum.WeylBridge FieldTheory.Vacuum.WeylOccupation
open Single
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

abbrev Curve := ℝ → Spinor
abbrev Velocity := strip → Spinor → Spinor

def solution (h : Cal) (u : Curve) : Prop :=
  let w := fun t => (1 / (h.val * Real.cos t)) ^ (-3/2 : ℝ)
  ∀ t : strip, ∃ du dv : Spinor,
    HasDerivAt u du t.val ∧ HasDerivAt (fun s => w s • u s) dv t.val ∧
    geometricCauchy (h.val * Real.cos t.val : ℝ) (h.val * Real.sin t.val : ℝ)
      (w t.val • u t.val) dv = 0

def fits (P : Curve → Prop) (F : Velocity) : Prop :=
  ∀ u, P u → ∀ t : strip, HasDerivAt u (F t (u t.val)) t.val

def reaches (P : Curve → Prop) : Prop :=
  ∀ (t : strip) (x : Spinor), ∃ u, P u ∧ u t.val = x

def weyl : Velocity := fun _ x => (-Complex.I) • dirac x

theorem transport (h : Cal) (u : Curve) :
    solution h u ↔ ∀ t : strip, HasDerivAt u (weyl t (u t.val)) t.val := by
  constructor
  · intro g t
    obtain ⟨a,b,du,dv,eq⟩ := g t
    obtain ⟨z,dz,e⟩ := deSitter_cauchy_equivalence h.property
      (Real.cos_pos_of_mem_Ioo t.property) du
    rw [dz.unique dv] at e
    have step : a = weyl t (u t.val) := by
      unfold weyl
      exact (eq_neg_of_add_eq_zero_left (e.mp eq)).trans (neg_smul Complex.I (dirac (u t.val))).symm
    rwa [← step]
  · intro g t
    obtain ⟨z,dz,e⟩ := deSitter_cauchy_equivalence h.property
      (Real.cos_pos_of_mem_Ioo t.property) (g t)
    refine ⟨_,_,g t,dz,e.mpr ?_⟩
    exact (congrArg (fun a => a + Complex.I • dirac (u t.val))
      (neg_smul Complex.I (dirac (u t.val)))).trans (neg_add_cancel _)

theorem through (τ : ℝ) (x : Spinor) :
    ∃ u : Curve, u τ = x ∧ ∀ t : ℝ, HasDerivAt u ((-Complex.I) • dirac (u t)) t := by
  have hx : x ∈ Submodule.span ℂ (Set.range coreMode) := by rw [coreMode_span]; trivial
  induction hx using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨k,rfl⟩ := h
    refine ⟨fun t => (phase (omega k) t * phase (omega k) (-τ)) • coreMode k,?_,?_⟩
    · change (phase (omega k) τ * phase (omega k) (-τ)) • coreMode k = _
      rw [← phase_add,add_neg_cancel,phase_zero]
      exact one_smul ℂ (coreMode k)
    · intro t
      rw [map_smul,coreMode_frequency,smul_smul,smul_smul]
      have a := (mode_derivative (omega k) t (phase (omega k) (-τ))).smul_const (coreMode k)
      convert a using 1
      congr 1
      ring
  | zero =>
    refine ⟨fun _ => 0,rfl,fun t => ?_⟩
    rw [map_zero,smul_zero (A:=Spinor) (-Complex.I)]
    exact hasDerivAt_const _ _
  | add x y _ _ a b =>
    obtain ⟨u,hu,du⟩ := a
    obtain ⟨v,hv,dv⟩ := b
    refine ⟨fun t => u t + v t,by simp only [hu,hv],fun t => ?_⟩
    rw [map_add,smul_add]
    exact (du t).add (dv t)
  | smul c x _ a =>
    obtain ⟨u,hu,du⟩ := a
    refine ⟨fun t => c • u t,by simp only [hu],fun t => ?_⟩
    rw [map_smul,smul_comm]
    exact (du t).const_smul c

theorem coverage (h : Cal) : reaches (solution h) := by
  intro t x
  obtain ⟨u,e,d⟩ := through t.val x
  exact ⟨u,(transport h u).mpr (fun s => d s.val),e⟩

theorem determined (h : Cal) (F : Velocity) :
    fits (solution h) F ↔ F = weyl := by
  constructor
  · intro pass
    funext t x
    obtain ⟨u,hu,rfl⟩ := coverage h t x
    exact (pass u hu t).unique ((transport h u).mp hu t)
  · rintro rfl u hu
    exact (transport h u).mp hu

abbrev FieldState := State FieldAlgebra
abbrev Report := Velocity × FieldState × (FullSpinor → ℂ)

end
end Dynamics.SolutionLaw
end

section
namespace Equilibrium
noncomputable section
open Single
open Dynamics.SolutionLaw
open FieldTheory.Vacuum FieldTheory.Vacuum.ConcreteWeyl FieldTheory.Vacuum.WeylBasis
open FieldTheory.Vacuum.ModeReadings FieldTheory.Vacuum.WeylOccupation
open scoped ComplexOrder
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

def reads (K : Set Mode) (φ : FieldState) : Prop :=
  φ 1 = 1 ∧ ∀ k ∈ K, φ (algebraMode k * star (algebraMode k)) =
    if 0 < omega k then 1 else 0

def passes (P : Curve → Prop) (K : Set Mode) (r : Report) : Prop :=
  fits P r.1 ∧ reads K r.2.1 ∧ ∀ u, r.2.2 u = r.2.1 (field u * star (field u))

theorem reads_iff (φ : FieldState) : reads Set.univ φ ↔ φ = completedWeylState := by
  have ok (k : Mode) : completedWeylState (algebraMode k * star (algebraMode k)) =
      if 0 < omega k then 1 else 0 := by
    simpa only [field_mode, eq_self, true_and] using Observables.SignedOccupation.signed_covariance k k
  simp only [reads, Set.mem_univ, forall_true_left]
  exact ⟨fun h => completed_weyl_determination.unique h ⟨GlobalOccupation.vacuumState_one,ok⟩,
    by rintro rfl; exact ⟨GlobalOccupation.vacuumState_one,ok⟩⟩

def answer : Report := (weyl, completedWeylState, fun u =>
  ∑' k, if 0 < omega k then ((‖completedBasis.repr u k‖ ^ 2 : ℝ) : ℂ) else 0)

theorem complete (h : Cal) (r : Report) :
    passes (solution h) Set.univ r ↔ r = answer := by
  obtain ⟨F,φ,w⟩ := r
  rw [passes, determined, reads_iff]
  constructor
  · rintro ⟨rfl,rfl,obs⟩
    exact Prod.ext rfl (Prod.ext rfl (funext fun u =>
      (obs u).trans (Observables.SignedOccupation.completed_reading u)))
  · intro e
    obtain ⟨rfl,rfl,rfl⟩ : F = weyl ∧ φ = completedWeylState ∧ w = _ :=
      ⟨congrArg Prod.fst e,congrArg (fun q : Report => q.2.1) e,congrArg (fun q : Report => q.2.2) e⟩
    exact ⟨rfl,rfl,fun u => (Observables.SignedOccupation.completed_reading u).symm⟩

@[ext] structure Law where
  labels : ℕ
  pair : Mat × Mat
  scalars : Set Cov
  coefficient : ℝ
  planes : Planes
  patches : Set Patch
  report : Report

def Law.covers (s : Law) (n : ℕ) (p : Mat × Mat) (C : Cov) (g : Geometry)
    (r : Report) : Prop :=
  n = s.labels ∧ p = s.pair ∧ C ∈ s.scalars ∧ g.coefficient = s.coefficient ∧
    g.planes = s.planes ∧ g.patch ∈ s.patches ∧ r = s.report

def selectedLaw (h : Cal) : Law :=
  ⟨5, ground, Observables.massiveCovariances 5, -(h.val ^ 2), standard,
   {v | einstein ground (-(h.val ^ 2)) v}, answer⟩

end
end Equilibrium
end
