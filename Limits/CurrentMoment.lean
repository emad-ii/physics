module

public import Limits.PureSharp

@[expose] public section

/- The first moment of the magnitudes of the eight frequencies orders
a positive fibre whenever that fibre contains a pure matrix. -/
namespace Physics.CurrentPurity
noncomputable section
open EightCurrent Matrix
open scoped ComplexOrder
open EventPairs (Signal)
open Complex (I)
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 140000

variable {a c : V} {b : B} {D : Three}


def moment (M : Eight) : ℝ := ∑ j, |frequency j| * (M j j).re

theorem moment_sub (M N : Eight) : moment (M - N) = moment M - moment N := by
  simp [moment,mul_sub,Finset.sum_sub_distrib]

theorem increment (D : Three) : moment (K D) = 2 * D.trace.re := by
  norm_num [moment,frequency,K,low,Matrix.trace,Fin.sum_univ_succ]
  ring

def Same (M N : Eight) : Prop :=
  ∀ j, observe M (FourteenEvents.phase j) (FourteenEvents.point (FourteenEvents.quad j)) =
       observe N (FourteenEvents.phase j) (FourteenEvents.point (FourteenEvents.quad j))

theorem readings (M N : Eight) : Same M N ↔ silent (M - N) := by
  rw [FourteenEvents.fourteen]
  unfold Same observe
  simp only [Matrix.mul_sub,Matrix.sub_mul,sub_eq_zero]

theorem strict {M : Eight} (h : Alternative a b c M) :
    moment (outer (assemble8 a b c)) < moment M := by
  obtain ⟨D,e,_⟩ := (silent_iff _).mp h.2.1
  have nz : D ≠ 0 := by
    rintro rfl
    rw [show K 0 = 0 from map_zero invisibleMap] at e
    exact h.2.2 (sub_eq_zero.mp e)
  have p := h.1
  rw [sub_eq_iff_eq_add'.mp e] at p
  rw [←sub_pos,←moment_sub,e,increment]
  exact mul_pos (by norm_num) (displacement p nz).1

theorem minimum (w : Signal) {M : Eight} (p : M.PosSemidef) (h : Same M (outer w)) :
    moment M ≤ moment (outer w) ↔ M = outer w := by
  obtain ⟨a,b,c,rfl⟩ := split w
  exact ⟨fun l => by_contra fun k => (strict ⟨p,(readings _ _).mp h,k⟩).not_ge l,
    fun e => le_of_eq (congrArg moment e)⟩

theorem pure (w v : Signal) : Same (outer w) (outer v) ↔ outer w = outer v := by
  constructor
  · intro h
    rcases le_total (moment (outer w)) (moment (outer v)) with a|a
    · exact (minimum v (posSemidef_vecMulVec_self_star w) h).mp a
    · exact ((minimum w (posSemidef_vecMulVec_self_star v) (fun j => (h j).symm)).mp a).symm
  · intro e
    rw [e]
    exact fun _ => rfl

theorem mixed (w : Signal) (M : Eight) (p : M.PosSemidef) :
    Same M (outer w) ∧ moment M = moment (outer w) ↔ M = outer w := by
  refine ⟨fun h => (minimum w p h.1).mp h.2.le,?_⟩
  rintro rfl
  exact ⟨fun _ => rfl,rfl⟩

end
end Physics.CurrentPurity
