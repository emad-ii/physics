module

public import Limits.EventSampling

@[expose] public section

namespace Physics.EventPairs
noncomputable section
open EightCurrent Matrix
open FieldTheory.Vacuum FieldTheory.Vacuum.ConcreteWeyl FieldTheory.Vacuum.Geometry
open Complex (I)
open scoped ComplexOrder
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 140000

def axes (i : Fin 4) : Site :=
  ⟨EuclideanSpace.single i 1, mem_sphere_zero_iff_norm.mpr (by simp)⟩

theorem independent : LinearIndependent ℝ (delta axes) := by
  rw [Fintype.linearIndependent_iff]
  intro c h i
  have e := congrFun h i.succ
  simpa [Finset.sum_apply,delta,axes,PiLp.single_apply] using e

/-- The four positions alone suffice for correlations, in any one slice. -/
theorem least (t : ℝ) : IsLeast { n : ℕ | ∃ x : Fin n → Site,
    Function.Injective (links (fun i => waves t (x i))) } 4 := by
  refine ⟨⟨axes,(four t axes).mpr independent⟩,?_⟩
  rintro n ⟨x,h⟩
  exact lower_bound h

/-- At deficient rank there is a nonzero positive rank-one matrix whose
entire two-site kernel on the array is zero. -/
theorem missing (t : ℝ) (x : Fin 4 → Site) (h : ¬ LinearIndependent ℝ (delta x)) :
    ∃ v : Signal, v ≠ 0 ∧ (vecMulVec v (star v)).PosSemidef ∧
      vecMulVec v (star v) ≠ (0 : Eight) ∧ links (atTime t x) (vecMulVec v (star v)) = 0 := by
  exact unseen (fun k => h ((four t x).mp (complete.mpr k)))

end
end Physics.EventPairs
