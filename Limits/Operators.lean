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

/-- The anticommutator of the centered observables, evaluated in φ.
For normalized states this is twice the symmetrized covariance. -/
def covarianceSum (φ : St) (X Y : A) : ℂ :=
  φ (centered φ X * centered φ Y + centered φ Y * centered φ X)

private theorem parallelogram (a b : ℂ) (r : ℝ) (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) :
    ‖a - b‖ ^ 2 + ‖a + b‖ ^ 2 ≤ (2 * r)^2 := by
  have eq : ‖a - b‖ ^ 2 + ‖a + b‖ ^ 2 = 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im]
    ring
  rw [eq]
  nlinarith [pow_le_pow_left₀ (norm_nonneg a) ha 2, pow_le_pow_left₀ (norm_nonneg b) hb 2]

/-- The Schrödinger–Robertson inequality holds on the full field algebra. -/
theorem schrodingerRobertson (φ : St) {X Y : A} (hx : star X = X) (hy : star Y = Y) :
    ‖φ (X * Y - Y * X)‖ ^ 2 + ‖covarianceSum φ X Y‖ ^ 2 ≤
      (2 * spread φ X * spread φ Y)^2 := by
  have sa (x : A) (h : star x = x) : star (centered φ x) = centered φ x := by
    simp only [centered, star_sub, star_smul, h, star_one, Complex.star_def, Complex.conj_ofReal]
  have comm : X * Y - Y * X =
      centered φ X * centered φ Y - centered φ Y * centered φ X := by
    simp only [centered, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_one, one_mul]
    module
  have a := PositiveLinearMap.norm_map_star_mul_le φ (centered φ X) (centered φ Y)
  have b := PositiveLinearMap.norm_map_star_mul_le φ (centered φ Y) (centered φ X)
  rw [sa X hx, sa Y hy] at a b
  rw [comm, covarianceSum, map_sub, map_add, mul_assoc]
  apply parallelogram
  · simpa only [spread, sa X hx, sa Y hy] using a
  · rw [mul_comm (spread φ X)]
    simpa only [spread, sa X hx, sa Y hy] using b

/-- Dropping the nonnegative covariance term gives Robertson's inequality. -/
theorem robertson (φ : St) {X Y : A} (hx : star X = X) (hy : star Y = Y) :
    ‖φ (X * Y - Y * X)‖ ≤ 2 * spread φ X * spread φ Y := by
  have bound := schrodingerRobertson φ hx hy
  have pos : 0 ≤ 2 * spread φ X * spread φ Y := by unfold spread; positivity
  nlinarith [sq_nonneg ‖covarianceSum φ X Y‖]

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

/-- Rate of change of the expectation under the recovered flow.
The energy covariance and the rate share the same uncertainty bound. -/
theorem expectationRate (r : Entailment.run S y) (h : ℝ) (φ : St) {X : A}
    (hx : X ∈ observables s) (hs : star X = X) (t : ℝ) :
    ‖deriv (fun u => φ ((y.2.2 h).flow u X)) t‖ ^ 2 +
      ‖covarianceSum φ (localH s) ((y.2.2 h).flow t X)‖ ^ 2 ≤
      (2 * spread φ (localH s) * spread φ ((y.2.2 h).flow t X)) ^ 2 := by
  rw [(ehrenfest r h φ hx t).deriv, norm_mul, Complex.norm_I, one_mul]
  apply schrodingerRobertson φ (local_star s)
  rw [← map_star, hs]

/-- The law fixes the rate bound on every finite set of modes. -/
def RateBound (z : AllScales) : Prop :=
  ∀ (h : ℝ) (φ : St) (s : Finset Mode) (X : A), X ∈ observables s → star X = X →
    ∀ t : ℝ, ‖deriv (fun u => φ ((z.2 h).flow u X)) t‖ ^ 2 +
      ‖covarianceSum φ (localH s) ((z.2 h).flow t X)‖ ^ 2 ≤
      (2 * spread φ (localH s) * spread φ ((z.2 h).flow t X)) ^ 2

theorem rateBound (r : Entailment.run S y) : RateBound y.2 :=
  fun h φ _ _ hx hs t => expectationRate r h φ hx hs t

end
end Physics.Operators
