module

public import Determination

@[expose] public section

/-!
# Operators in a solution

The local Hamiltonian acts with opposite signs on observables
and densities. Pairing the density at reversed time with a fixed
observable in the unique hot trace gives the forward expectation.
Only the operand being differentiated needs finite mode support.
-/

namespace Physics.Operators
noncomputable section
open FieldTheory.Vacuum FieldTheory.Vacuum.WeylBasis FieldTheory.Vacuum.WeylOccupation
open FieldTheory.Vacuum.FieldEvolution Equilibrium.Heat Foundation.Root
open scoped ComplexOrder Topology
open Filter
local notation "A" => FieldAlgebra
local notation "St" => State FieldAlgebra
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000

/-- The fluctuation about the measured mean of a self-adjoint observable.
For a normalized state, `spread` below is the usual standard deviation. -/
def centered (φ : St) (X : A) : A := X - ((φ X).re : ℂ) • (1 : A)

def spread (φ : St) (X : A) : ℝ :=
  Real.sqrt ‖φ (star (centered φ X) * centered φ X)‖

/-- Robertson's inequality works on the whole field algebra. It even holds for
unnormalized positive functionals with the indicated choice of center. -/
theorem robertson (φ : St) {X Y : A} (hx : star X = X) (hy : star Y = Y) :
    ‖φ (X * Y - Y * X)‖ ≤ 2 * spread φ X * spread φ Y := by
  have sa (x : A) (h : star x = x) : star (centered φ x) = centered φ x := by
    simp only [centered, star_sub, star_smul, h, star_one, Complex.star_def, Complex.conj_ofReal]
  have comm : X * Y - Y * X =
      star (centered φ X) * centered φ Y - star (centered φ Y) * centered φ X := by
    rw [sa _ hx, sa _ hy]
    simp only [centered, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_one, one_mul]
    module
  rw [comm, map_sub]
  apply (norm_sub_le ..).trans
  apply (add_le_add (PositiveLinearMap.norm_map_star_mul_le φ _ _)
    (PositiveLinearMap.norm_map_star_mul_le φ _ _)).trans
  unfold spread
  exact le_of_eq (by ring)

universe u v
variable {L : Type u} {G : Type v} {S : Consequence L G}
  {y : (ℝ → Trial) × AllScales} {s : Finset Mode}

private theorem consequences (r : Entailment.run S y) : Consequences y.2 := by
  have e := ((Physics.determination.entailment S).complete y).mp r
  rw [e.2]
  exact Physics.determination.{0,0}.direct.physics _
    ((Physics.determination.{0,0}.direct.answer _).mpr rfl)

/-- Ehrenfest's equation for an explicitly time-independent observable. -/
theorem ehrenfest (r : Entailment.run S y) (h : ℝ) (φ : St) {X : A}
    (hx : X ∈ observables s) (t : ℝ) :
    HasDerivAt (fun u => φ ((y.2.2 h).flow u X))
      (Complex.I * φ (localH s * (y.2.2 h).flow t X -
        (y.2.2 h).flow t X * localH s)) t := by
  let f : A →L[ℂ] ℂ := ⟨φ.toLinearMap, map_continuous φ⟩
  have d := (f.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
    ((consequences r).generator h hx t)
  change HasDerivAt (fun u => φ ((y.2.2 h).flow u X))
    (φ (Complex.I • (localH s * (y.2.2 h).flow t X -
      (y.2.2 h).flow t X * localH s))) t at d
  rwa [map_smul, smul_eq_mul] at d

/-- The observable may have an explicit time dependence. Isometry controls
the moving difference quotient, so only its value at t needs finite support. -/
theorem ehrenfestMoving (r : Entailment.run S y) (h : ℝ) (φ : St) {X : ℝ → A}
    {t : ℝ} {V : A} (hx : X t ∈ observables s) (dx : HasDerivAt X V t) :
    let α := (y.2.2 h).flow
    HasDerivAt (fun u => φ (α u (X u)))
      (φ (α t V) + Complex.I * φ (localH s * α t (X t) - α t (X t) * localH s)) t := by
  let α := (y.2.2 h).flow
  have continuous : Continuous (fun u => α u V) := by
    unfold α
    rw [((Physics.determination.entailment S).complete y |>.mp r).2]
    exact continuous_orbit V
  have D : Tendsto (fun u => α u (slope X t u)) (𝓝[≠] t) (𝓝 (α t V)) := by
    apply (continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr_dist
    apply (tendsto_iff_dist_tendsto_zero.mp dx.tendsto_slope).congr'
    exact Eventually.of_forall fun u => by
      exact (dist_comm _ _).trans ((StarAlgEquiv.isometry (α u)).dist_eq _ _).symm
  have d : HasDerivAt (fun u => α u (X u))
      (α t V + Complex.I • (localH s * α t (X t) - α t (X t) * localH s)) t := by
    apply hasDerivAt_iff_tendsto_slope.mpr
    apply (D.add ((consequences r).generator h hx t).tendsto_slope).congr'
    refine Eventually.of_forall fun u => ?_
    change α u (slope X t u) + slope (fun v => α v (X t)) t u = _
    rw [slope_def_module, slope_def_module, slope_def_module]
    rw [← Complex.coe_smul, map_smul, map_sub, Complex.coe_smul, ← smul_add,
      sub_add_sub_cancel]
  let f : A →L[ℂ] ℂ := ⟨φ.toLinearMap, map_continuous φ⟩
  have e := (f.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t d
  change HasDerivAt (fun u => φ (α u (X u)))
    (φ (α t V + Complex.I • (localH s * α t (X t) - α t (X t) * localH s))) t at e
  rwa [map_add, map_smul, smul_eq_mul] at e

/-- Schrödinger-picture density evolution on any finite set of modes.
The operator equation holds for any initial element, including densities. -/
theorem vonNeumann (r : Entailment.run S y) (h : ℝ) {ρ : A}
    (hρ : ρ ∈ observables s) (t : ℝ) :
    HasDerivAt (fun u : ℝ => (y.2.2 h).flow (-u) ρ)
      ((-Complex.I) • (localH s * (y.2.2 h).flow (-t) ρ -
        (y.2.2 h).flow (-t) ρ * localH s)) t := by
  have d := ((consequences r).generator h hρ (-t)).scomp t
    (show HasDerivAt (fun u : ℝ => -u) (-1) t from (hasDerivAt_id' t).neg)
  simpa only [Function.comp_def, one_smul, neg_smul] using d

/-- Trace duality identifies the reversed orbit without a choice of basis. -/
theorem traceDual (r : Entailment.run S y) (h : ℝ) (τ : St) (tr : TraceLaw τ)
    (ρ X : A) (t : ℝ) :
    τ ((y.2.2 h).flow (-t) ρ * X) = τ (ρ * (y.2.2 h).flow t X) := by
  rw [((Physics.determination.entailment S).complete y |>.mp r).2, (trace_iff τ).mp tr]
  change state 0 (fieldEvolution (-t) ρ * X) = state 0 (ρ * fieldEvolution t X)
  have inv (x : A) : state 0 (fieldEvolution t x) = state 0 x := by
    apply tendsto_nhds_unique (hot _)
    exact (hot x).congr' (eventually_mem_nhdsWithin.mono fun _ hb => (fixed hb t x).symm)
  have z : fieldEvolution 0 ρ = ρ := by
    apply (fieldEvolution 0).injective
    change fieldEvolution 0 (fieldEvolution 0 ρ) = fieldEvolution 0 ρ
    rw [← fieldEvolution_add, add_zero]
  rw [← inv (fieldEvolution (-t) ρ * X), map_mul, ← fieldEvolution_add, add_neg_cancel, z]

end
end Physics.Operators
