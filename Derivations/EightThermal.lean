module

public import Derivations.ThermalGauge

@[expose] public section

/- The law's eight normalized fields. The exchange and KMS equations
give the two eigenvalues of their correlation. -/
namespace Physics.ThermalEight
noncomputable section
open FieldTheory.Vacuum FieldTheory.Vacuum.WeylOccupation FieldTheory.Vacuum.WeylBasis
open FieldTheory.Vacuum.ModeReadings FieldTheory.Vacuum.ConcreteWeyl
open FieldTheory.Vacuum.FieldEvolution FieldTheory.Vacuum.GlobalOccupation
open Equilibrium.Heat EightCurrent
open scoped Matrix Topology
universe u v
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000

def gap (i : Fin 8) := |frequency i|

theorem negative (i : Fin 8) : frequency i = -gap i := by
  fin_cases i <;> norm_num [gap,EightCurrent.frequency]

theorem exchange (i j : Fin 8) :
    Affine.allModes i * star (Affine.allModes j) + star (Affine.allModes j) * Affine.allModes i =
      if i=j then 1 else 0 := by
  simpa [letter,Affine.lower] using Affine.facts.fermions (true,i) (false,j)

theorem moves (i : Fin 8) : Eigen fieldEvolution (Affine.allModes i) (-gap i) := by
  rw [←negative]
  have e := determination.{0,0}.eightCurrent.eigen i
  intro t
  let f := embed ((‖FrameBoost.ev 1‖:ℂ)⁻¹ • Affine.eight i)
  have k : physicalEvolution t f = Evolution.phase (frequency i) t • f := by
    apply completedBasis.repr.injective
    have a : completedBasis.repr (physicalEvolution t f) =
        Evolution.act omega t (completedBasis.repr f) := completedBasis.repr.apply_symm_apply _
    rw [a,map_smul]
    apply lp.ext
    funext j
    rw [Evolution.act_apply]
    change _ = Evolution.phase (frequency i) t * (completedBasis.repr f) j
    by_cases w : omega j = frequency i
    · rw [w]
    rw [HilbertBasis.repr_apply_apply]
    simp only [f,map_smul,inner_smul_right (𝕜:=ℂ),Affine.orth j e w,mul_zero]
  apply Subtype.ext
  change (fieldEvolution t ⟨physicalField f,physicalField_mem f⟩ : Operators) =
    Evolution.phase (frequency i) t • physicalField f
  rw [implements_physicalEvolution,k,map_smul]

def correlation (p : Profile) (b : Temp) : Eight := fun i j =>
  p.family b (Affine.allModes i * star (Affine.allModes j))

theorem entry (b : Temp) (i j : Fin 8) :
    correlation resolved b i j = if i=j then (Response.occ b.val (gap i) : ℂ) else 0 := by
  change state b.val (Affine.allModes i * star (Affine.allModes j)) = _
  have h := (tested b.property).2 _ _ (moves i) (star (Affine.allModes j))
  rw [show star (Affine.allModes j) * Affine.allModes i =
    (if i=j then 1 else 0) - Affine.allModes i * star (Affine.allModes j) from
      eq_sub_of_add_eq' (exchange i j),map_sub,rate,mul_neg,neg_neg] at h
  have nz : ((1+Real.exp (b.val*gap i) : ℝ):ℂ) ≠ 0 := by
    exact_mod_cast (show 1+Real.exp (b.val*gap i) ≠ 0 by positivity)
  split
  · next e =>
    rw [ite_eq_left e,(tested b.property).1] at h
    rw [Response.occ,Complex.ofReal_div]
    apply (eq_div_iff nz).mpr
    rw [Complex.ofReal_add,Complex.ofReal_one]
    linear_combination -h
  · next e =>
    rw [ite_eq_right e,map_zero] at h
    exact (mul_eq_zero.mp (show ((1+Real.exp (b.val*gap i) : ℝ):ℂ) *
        state b.val (Affine.allModes i * star (Affine.allModes j)) = 0 by
      rw [Complex.ofReal_add,Complex.ofReal_one]
      linear_combination -h)).resolve_left nz

end
end Physics.ThermalEight
