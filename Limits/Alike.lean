module

public import Derivations.Corollaries
public import Mathlib.LinearAlgebra.Matrix.PosDef

@[expose] public section

namespace Physics.Alike
noncomputable section
open Dynamics.OneStructure Dynamics.Opening BinaryComparison FieldTheory.Foundation
open scoped Matrix
variable {d : ℕ}

/-- Reflection in the zero-sum hyperplane along the metric normal G⁻¹1.
For symmetric G, this normal pairs with x to give the sum of x. -/
def metricMirror (G : M d) (x : Index d → ℝ) : Index d → ℝ :=
  let v := G⁻¹ *ᵥ (1 : Index d → ℝ)
  fun i => x i - (2 * (∑ j, x j) / (∑ j, v j)) * v i

/-- Only the normal line matters. The algebraic criterion works even without symmetry. -/
theorem metricMirror_iff (G : M d) (unit : IsUnit G.det)
    (nz : (∑ i, (G⁻¹ *ᵥ (1 : Index d → ℝ)) i) ≠ 0) :
    metricMirror G = theta ↔ ∃ l : ℝ, G *ᵥ (1 : Index d → ℝ) = l • (1 : Index d → ℝ) := by
  let v := G⁻¹ *ᵥ (1 : Index d → ℝ)
  let n : ℝ := (d+3 : ℕ)
  have hn : n ≠ 0 := by unfold n; positivity
  have sum : (∑ _i : Index d, (1:ℝ)) = n := by simp [Index,n]
  have gv : G *ᵥ v = 1 := by
    unfold v
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv G unit,Matrix.one_mulVec]
  constructor
  · intro h
    have line : (1 : Index d → ℝ) = (n / ∑ j, v j) • v := by
      funext i
      have e := congrFun (congrFun h 1) i
      simp only [metricMirror,theta,mean,Pi.one_apply,sum] at e
      change 1 - 2*n/(∑ j, v j)*v i = 1 - 2*(n/n) at e
      rw [div_self hn] at e
      change (1 : ℝ) = n / (∑ j, v j) * v i
      linear_combination e/2
    exact ⟨_,(congrArg (G *ᵥ ·) line).trans (by rw [Matrix.mulVec_smul,gv])⟩
  · rintro ⟨l,hl⟩
    have line : l • v = 1 := by
      unfold v
      rw [← Matrix.mulVec_smul,← hl,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul G unit,
        Matrix.one_mulVec]
    have coord (i) : l * v i = 1 := congrFun line i
    have total : l * ∑ i, v i = n := by rw [Finset.mul_sum]; simp_rw [coord]; exact sum
    funext x i
    change x i - 2*(∑ j, x j)/(∑ j, v j)*v i = x i - 2*((∑ j, x j)/n)
    change (∑ j, v j) ≠ 0 at nz
    field_simp
    linear_combination 2*(∑ j, x j)*(v i*total - (∑ j, v j)*coord i)

end
end Physics.Alike
