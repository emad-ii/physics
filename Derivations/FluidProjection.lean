module

public import Derivations.BeatSpectrum
public import Mathlib.Analysis.Calculus.Deriv.Shift

@[expose] public section

/-! A projection test on the nonlinear vortex family. Subtracting the
velocity at the origin removes the homogeneous mode. The same relative
field then admits every possible value of one time derivative. -/
namespace Physics.FluidProjection
noncomputable section
open Transport (Space NavierStokes dx)
open Equilibrium.Round (decay)
open Foundation.Root Filter Topology
set_option maxHeartbeats 1700000

def flow (a V t : ℝ) (x : Space) : Space :=
  ![V + decay a t * Real.sin (x 0 - V*t) * Real.cos (x 1),
    -decay a t * Real.cos (x 0 - V*t) * Real.sin (x 1), 0]

def pressure (a V t : ℝ) (x : Space) :=
  (decay a t)^2/2 * (Real.cos (x 0 - V*t)^2 + Real.cos (x 1)^2)

def relative (u : Space → Space) := fun x => u x - u 0

private theorem ds (a V x t : ℝ) :
    deriv (fun s => decay a s * Real.sin (x - V*s)) t =
      -a * decay a t * Real.sin (x - V*t) + decay a t * (Real.cos (x - V*t) * (-V)) := by
  have h := ((hasDerivAt_id' t).const_mul V).const_sub x
  rw [mul_one] at h
  exact ((Equilibrium.Round.first a t).mul h.sin).deriv

private theorem dc (a V x t : ℝ) :
    deriv (fun s => decay a s * Real.cos (x - V*s)) t =
      -a * decay a t * Real.cos (x - V*t) + decay a t * (-Real.sin (x - V*t) * (-V)) := by
  have h := ((hasDerivAt_id' t).const_mul V).const_sub x
  rw [mul_one] at h
  exact ((Equilibrium.Round.first a t).mul h.cos).deriv

theorem solution (a V : ℝ) : NavierStokes (a/2) (flow a V) (pressure a V) := by
  refine ⟨?_,fun t => by unfold pressure; fun_prop,?_⟩
  · intro i
    fin_cases i <;> simp [flow,decay] <;> fun_prop
  intro t x
  constructor
  · simp [Fin.sum_univ_three,flow,dx,deriv_comp_sub_const]
  intro i
  fin_cases i <;> simp [Fin.sum_univ_three,flow,pressure,dx,ds,dc,deriv_comp_sub_const]
  · rw [deriv_comp_sub_const (fun u => Real.cos u ^ 2)]
    simp only [show ∀ u : ℝ, deriv (fun s => Real.cos s ^ 2) u = 2 * Real.cos u * (-Real.sin u) by intro u; simp]
    linear_combination (decay a t)^2 * Real.sin (x 0 - V*t) * Real.cos (x 0 - V*t) *
      Real.sin_sq_add_cos_sq (x 1)
  · linear_combination (decay a t)^2 * Real.sin (x 1) * Real.cos (x 1) *
      Real.sin_sq_add_cos_sq (x 0 - V*t)

theorem viscosity (a V ν : ℝ) :
    NavierStokes ν (flow a V) (pressure a V) ↔ ν = a/2 := by
  constructor
  · intro sol
    have h := (sol.2.2 0 ![Real.pi/2,0,0]).2 0
    simp [Fin.sum_univ_three,flow,pressure,dx,ds] at h
    norm_num [decay] at h
    linarith
  · rintro rfl
    exact solution a V

def probe (u : Space → Space) := relative u ![Real.pi,0,0] 0

theorem same (a V : ℝ) :
    relative (flow a V 0) = ResolvedTransport.vortex a 0 := by
  funext x i
  fin_cases i <;> simp [relative,flow,ResolvedTransport.vortex]

theorem speed (a V : ℝ) :
    HasDerivAt (fun t => probe (flow a V t)) (2*V) 0 := by
  have e (t : ℝ) : probe (flow a V t) = 2 * (decay a t * Real.sin (V*t)) := by
    simp [probe,relative,flow,Real.sin_pi_sub]
    ring
  simp_rw [e]
  have h := ((Equilibrium.Round.first a 0).mul ((hasDerivAt_id' (0:ℝ)).const_mul V).sin).const_mul 2
  simpa [decay] using! h

/-- Even one relative velocity derivative ranges over the entire real line.
Fixing the spatial frequency, viscosity, initial pressure and the entire
relative initial velocity field does not recover the erased homogeneous mode. -/
theorem drift_iff (a V w : ℝ) :
    HasDerivAt (fun t => probe (flow a V t)) w 0 ↔ V = w/2 := by
  constructor
  · intro d
    linarith [d.unique (speed a V)]
  · rintro rfl
    simpa only [show 2 * (w/2) = w by ring] using! speed a (w/2)

theorem no_closure (a : ℝ) :
    ¬ ∃ F : (Space → Space) → (Space → ℝ) → ℝ,
      ∀ u p, NavierStokes (a/2) u p →
      HasDerivAt (fun t => probe (u t)) (F (relative (u 0)) (p 0)) 0 := by
  rintro ⟨F,h⟩
  have test (V : ℝ) := (drift_iff a V _).mp (h _ _ (solution a V))
  have eq (V : ℝ) : pressure a V 0 = pressure a 0 0 := by funext x; simp [pressure]
  have u := test 0
  have v := test 1
  rw [same] at u v
  rw [eq 1] at v
  linarith

open FieldTheory.Vacuum.WeylBasis Equilibrium.Heat
open FieldTheory.Scalar.RoundBasis (eigenvalue)
open BeatSpectrum (ScalarMode matchesShell ratio)

universe u v
/-- For each scalar mode `m` the ratio of two CAR contrasts, with frequency gaps
`2*m.1+3` and `3`, has a limit with decay rate `eigenvalue m`. For every drift the
corresponding flow satisfies Navier–Stokes exactly at viscosity `eigenvalue m / 2`.
The initial relative flow is the same for all drifts. Each prescribed derivative
of the probe at time zero determines the drift uniquely. -/
theorem fromRun {L : Type u} {G : Type v} {S : Consequence L G}
    {y : (ℝ → Trial) × AllScales} (r : Entailment.run S y) (h : ℝ) (m : ScalarMode) :
    ∃ i j l : Mode, matchesShell m i j l ∧
      (∀ t : ℝ, 0 ≤ t → Tendsto (ratio y.2 h t i j l) atTop (𝓝 (decay (eigenvalue m) t))) ∧
      (∀ V ν : ℝ, NavierStokes ν (flow (eigenvalue m) V) (pressure (eigenvalue m) V) ↔
        ν = eigenvalue m / 2) ∧
      (∀ V, relative (flow (eigenvalue m) V 0) = ResolvedTransport.vortex (eigenvalue m) 0) ∧
      ∀ w : ℝ, ∃! V, HasDerivAt (fun t => probe (flow (eigenvalue m) V t)) w 0 := by
  obtain ⟨i,j,l,_,d,_,_,_,_,k,_⟩ := BeatSpectrum.spectrum r h m
  refine ⟨i,j,l,d,k,viscosity _,same _,?_⟩
  intro w
  exact ⟨w/2,(drift_iff ..).mpr rfl,fun _ hv => (drift_iff ..).mp hv⟩

end
end Physics.FluidProjection
