module

public import Limits.SeparatedEvents

@[expose] public section

namespace Physics.EventPairs
noncomputable section
open EightCurrent Matrix
open FieldTheory.Vacuum FieldTheory.Vacuum.ConcreteWeyl FieldTheory.Vacuum.Geometry
open Complex (I)
open scoped ComplexOrder
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 140000

open Physics.Affine (Fibre Six RealFour samples first second chart)

def separate : Signal ≃ Fibre × Six where
  toFun v := (![v 3,v 4],![v 0,v 5,v 1,v 6,v 2,v 7])
  invFun p := ![p.2 0,p.2 2,p.2 4,p.1 0,p.1 1,p.2 1,p.2 3,p.2 5]
  left_inv v := by funext i; fin_cases i <;> rfl
  right_inv p := by
    refine Prod.ext ?_ ?_ <;> funext i <;> fin_cases i <;> rfl

def phase (t : ℝ) : Signal ≃ Signal where
  toFun v i := Evolution.phase (frequency i) t * v i
  invFun v i := (Evolution.phase (frequency i) t)⁻¹ * v i
  left_inv v := by funext i; simp [Evolution.phase]
  right_inv v := by funext i; simp [Evolution.phase]

def atTime (t : ℝ) (x : Fin 4 → Site) : Fin 4 → Columns := fun i => waves t (x i)
def delta (x : Fin 4 → Site) : Fin 3 → RealFour :=
  fun i k => (x i.succ).val k - (x 0).val k

theorem evaluate (v : Signal) (x : Site) :
    waves 0 x *ᵥ v = Affine.value (separate v).1 (first (separate v).2)
      (second (separate v).2) (chart x.val) := by
  rw [determination.{0,0}.eightCurrent.waves]
  simp only [Evolution.phase_zero,one_smul,Complex.ofReal_zero,zero_mul,Complex.exp_zero]
  funext i
  simp only [Affine.value,Pi.add_apply]
  fin_cases i <;> norm_num [T,separate,first,second,Affine.triplet,
    Matrix.mulVec,dotProduct,Fin.sum_univ_succ,Matrix.one_apply] <;> ring

theorem evolve (t : ℝ) (x : Site) (v : Signal) :
    waves t x *ᵥ v = waves 0 x *ᵥ phase t v := by
  funext i
  unfold Matrix.mulVec dotProduct
  apply Finset.sum_congr rfl
  intro k _
  change waves t x i k * v k = waves 0 x i k * (Evolution.phase (frequency k) t * v k)
  rw [waves,waves,Evolution.phase_zero,one_mul,mul_assoc,mul_left_comm]

def split (p : Fin 4 → Fibre) := (p 0, fun i : Fin 3 => p i.succ)

theorem split_inj : Function.Injective split := by
  intro x y h
  funext i
  cases i using Fin.cases with
  | zero => exact congrArg Prod.fst h
  | succ k => exact congrFun (congrArg Prod.snd h) k

theorem factor (t : ℝ) (x : Fin 4 → Site) (v : Signal) :
    split (field (atTime t x) v) =
      samples first second (chart (x 0).val) (chart ∘ delta x) (separate (phase t v)) := by
  have e (i : Fin 3) : chart (x 0).val + (chart ∘ delta x) i = chart (x i.succ).val := by
    funext k
    fin_cases k <;> simp [chart,delta] <;> ring
  refine Prod.ext ?_ ?_
  · exact (evolve ..).trans (evaluate ..)
  · funext i
    simp only [split,field,atTime,samples,e]
    exact (evolve ..).trans (evaluate ..)

/-- Arbitrary four sites and arbitrary common time. The determinant criterion
of Affine.Sampling holds for the full matrix of two-point correlations. -/
theorem four (t : ℝ) (x : Fin 4 → Site) :
    Function.Injective (links (atTime t x)) ↔ LinearIndependent ℝ (delta x) := by
  rw [complete,←(Affine.facts.sampling.2.2 (delta x)).2 (chart (x 0).val)]
  let p := (phase t).trans separate
  constructor
  · intro inj a b h
    apply p.symm.injective
    apply inj
    apply split_inj
    rw [factor,factor]
    change samples _ _ _ _ (p (p.symm a)) = samples _ _ _ _ (p (p.symm b))
    rwa [p.apply_symm_apply,p.apply_symm_apply]
  · intro inj a b h
    apply (phase t).injective
    apply separate.injective
    apply inj
    rw [←factor,←factor,h]

end
end Physics.EventPairs
