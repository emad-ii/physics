module

public import Derivations.DustMotion
import Batteries.Tactic.OpenPrivate
import all Derivations.CommonCoupling
import all Derivations.StaticCylinder

@[expose] public section

/-! The unit round cylinder supports a pressureless Einstein source.
The curvature and connection come from the stereographic frame. Apply
the general geodesic theorem to this nonzero source at every event. -/

open private Physics.CommonCoupling.smooth from Derivations.CommonCoupling
open private Physics.StaticCylinder.axis_eq from Derivations.StaticCylinder

namespace Physics.StaticDust
noncomputable section
open FieldTheory.Cartan FieldTheory.Cartan.FieldVacuum FieldTheory.Cartan.Contractions
open FixedLambda DustMotion
open StaticCylinder (patch)
set_option maxHeartbeats 1000000

def rest : Velocity := fun i _ => if i = 0 then 1 else 0
def density : Point → ℝ := fun _ => 2

theorem unit (p : Point) : DustMotion.norm rest p = -1 := by
  norm_num [DustMotion.norm,Fin.sum_univ_four,sign,rest]

theorem smooth : Smooth patch := CommonCoupling.smooth

/-- The mixed curvature side is diagonal with entries Λ−3, Λ−1, Λ−1, Λ−1. -/
theorem components (p : Point) (l : ℝ) (i j : Idx) :
    Gravity.einsteinTensor patch 0 p i j + (if i = j then l else 0) =
      if i = j then l - (if i = 0 then 3 else 1) else 0 := by
  have d := StaticCylinder.realized p i j
  rw [Gravity.einsteinTensor,StaticCylinder.total,SpinOrbit.isotropic (StaticCylinder.unit p),
    Cylinder.components,Real.sq_sqrt (by norm_num)] at d
  rw [Gravity.einsteinTensor]
  split_ifs at * <;> linarith

/-- A comoving perfect fluid leaves a pressure freedom. Dust fixes it. -/
theorem fluid_iff (l ρ P : Point → ℝ) :
    Sourced patch l (fluid ρ P rest) ↔
      ∀ p, l p = 1 + P p ∧ ρ p = 2 - P p := by
  constructor
  · intro h p
    have t := h p (Set.mem_univ _) 0 0
    have s := h p (Set.mem_univ _) 1 1
    rw [components] at t s
    norm_num [fluid,dust,flux,sign,rest] at t s
    constructor <;> linarith
  · intro h p _ i j
    rw [components,(h p).1]
    simp only [fluid,dust,flux,rest,Pi.add_apply,sign,(h p).2]
    split_ifs <;> first | ring1 | grind

theorem sourced : Sourced patch (fun _ => 1) (dust density rest) := by
  simpa only [Sourced,fluid,Pi.add_apply,Pi.zero_apply,add_zero,ite_self,zero_add,dust,flux] using
    (fluid_iff (fun _ => 1) density 0).mpr (by intro p; norm_num [density])

/-- Even an event-dependent cosmological term cannot support the chart
in vacuum. The temporal and spatial entries require different values. -/
theorem no_vacuum (l : Point → ℝ) : ¬ Sourced patch l (fun _ _ _ => 0) := by
  intro h
  have t := h 0 (Set.mem_univ _) 0 0
  have s := h 0 (Set.mem_univ _) 1 1
  rw [components] at t s
  norm_num at t s
  linarith

theorem geodesic (p : Point) :
    transport patch density rest p = 0 ∧ ∀ j, acc patch rest p j = 0 :=
  DustMotion.geodesic smooth sourced (fun y _ => unit y)
    (fun _ _ => differentiableAt_const _) (fun _ _ _ => differentiableAt_const _)
    (Set.mem_univ _) (by norm_num [density])

/-- The comoving form is forced by the field equation. Initially the
density and cosmological term may both vary. Time orientation is free. -/
theorem rigidity {l ρ : Point → ℝ} {u : Velocity} (src : Sourced patch l (dust ρ u))
    (p : Point) (timelike : DustMotion.norm u p = -1) :
    l p = 1 ∧ ρ p = 2 ∧ (u 0 p = 1 ∨ u 0 p = -1) ∧ ∀ i, i ≠ 0 → u i p = 0 := by
  have eq := src p (Set.mem_univ _)
  simp only [components,dust,flux] at eq
  norm_num [DustMotion.norm,Fin.sum_univ_four,sign] at timelike
  have n : u 0 p ≠ 0 := by
    intro z
    rw [z] at timelike
    nlinarith [sq_nonneg (u 1 p),sq_nonneg (u 2 p),sq_nonneg (u 3 p)]
  have r : ρ p ≠ 0 := by
    intro z
    have t := eq 0 0
    have s := eq 1 1
    norm_num [z] at t s
    linarith
  have spatial (i : Idx) (hi : i ≠ 0) : u i p = 0 := by
    have m := eq 0 i
    simp only [sign,hi,Ne.symm hi,ite_false,one_mul] at m
    exact (mul_eq_zero.mp m.symm).resolve_left (mul_ne_zero r n)
  have s := eq 1 1
  have t := eq 0 0
  norm_num [sign,spatial 1 (by decide),spatial 2 (by decide),spatial 3 (by decide)] at timelike s t
  have dir : u 0 p = 1 ∨ u 0 p = -1 :=
    sq_eq_one_iff.mp (by nlinarith)
  refine ⟨by linarith,?_,dir,spatial⟩
  rcases dir with h|h <;> rw [h] at t <;> linarith

theorem future_iff (l ρ : Point → ℝ) (u : Velocity)
    (unitU : ∀ p, DustMotion.norm u p = -1) (future : ∀ p, 0 < u 0 p) :
    Sourced patch l (dust ρ u) ↔ l = (fun _ => 1) ∧ ρ = density ∧ u = rest := by
  constructor
  · intro h
    have e (p) := rigidity h p (unitU p)
    refine ⟨funext fun p => (e p).1,funext fun p => (e p).2.1,?_⟩
    funext i p
    rw [rest]
    split
    · subst i
      exact (e p).2.2.1.resolve_right (by linarith [future p])
    · exact (e p).2.2.2 i (by assumption)
  · rintro ⟨rfl,rfl,rfl⟩
    exact sourced

/-- The integral curves exist for every proper time and through every
event in the stereographic patch. -/
def line (p : Point) (t : ℝ) := p + t • (Pi.single 0 1 : Point)

private theorem tangent (q : Point) :
    patch.E q (fun i => rest i q) = (Pi.single 0 1 : Point) := by
  have e : (fun i => rest i q) = (Pi.single 0 1 : Point) := by
    funext i
    simp only [rest,Pi.single_apply]
  rw [e]
  change axis StaticCylinder.E 0 q = _
  rw [StaticCylinder.axis_eq]
  simp only [StaticCylinder.scale,ite_true,one_smul]

theorem worldline (p : Point) :
    line p 0 = p ∧ ∀ t, line p t ∈ patch.U ∧
      HasDerivAt (line p) (patch.E (line p t) (fun i => rest i (line p t))) t ∧
      ∀ j, acc patch rest (line p t) j = 0 := by
  refine ⟨by simp [line],fun t => ⟨Set.mem_univ _,?_,(geodesic _).2⟩⟩
  rw [tangent]
  exact (((hasDerivAt_id' t).smul_const (Pi.single 0 1 : Point)).const_add p).congr_deriv
    (by simp)

/-- For every future-directed normalized dust solution on this fixed
geometry there is exactly one flow line through each prescribed event.
The uniqueness concerns this velocity field, leaving other geodesics free. -/
theorem unique_worldline {l ρ : Point → ℝ} {u : Velocity}
    (unitU : ∀ p, DustMotion.norm u p = -1) (future : ∀ p, 0 < u 0 p)
    (src : Sourced patch l (dust ρ u)) (p : Point) :
    ∃! γ : ℝ → Point, γ 0 = p ∧ ∀ t, γ t ∈ patch.U ∧
      HasDerivAt γ (patch.E (γ t) (fun i => u i (γ t))) t ∧
      ∀ j, acc patch u (γ t) j = 0 := by
  obtain ⟨_,_,rfl⟩ := (future_iff l ρ u unitU future).mp src
  refine ⟨line p,worldline p,?_⟩
  rintro γ ⟨start,flow⟩
  have d (t : ℝ) : HasDerivAt (γ - line p) 0 t := by
    refine ((flow t).2.1.sub ((worldline p).2 t).2.1).congr_deriv ?_
    rw [tangent,tangent,sub_self]
  funext t
  have eq := is_const_of_deriv_eq_zero (f := γ - line p)
    (fun x => (d x).differentiableAt) (fun x => (d x).deriv) t 0
  simpa only [Pi.sub_apply,start,(worldline p).1,sub_self,sub_eq_zero] using eq

/-- An unconditional positive-density example for the dust motion theorem. -/
theorem joint :
    Smooth patch ∧ Sourced patch (fun _ => 1) (dust density rest) ∧
    ∀ p, 0 < density p ∧ DustMotion.norm rest p = -1 ∧ 0 < rest 0 p ∧
      transport patch density rest p = 0 ∧ (∀ j, acc patch rest p j = 0) ∧
      ∃! γ : ℝ → Point, γ 0 = p ∧ ∀ t, γ t ∈ patch.U ∧
        HasDerivAt γ (patch.E (γ t) (fun i => rest i (γ t))) t ∧
        ∀ j, acc patch rest (γ t) j = 0 := by
  have future (p : Point) : 0 < rest 0 p := by norm_num [rest]
  exact ⟨smooth,sourced,fun p => ⟨by norm_num [density],unit p,future p,
    (geodesic p).1,(geodesic p).2,unique_worldline unit future sourced p⟩⟩

end
end Physics.StaticDust
