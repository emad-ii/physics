module

public import Derivations.NullInverse
import Batteries.Tactic.OpenPrivate
import all Derivations.TraceResponse

@[expose] public section

/-! The nine scalar measurements determine the full trace-free source. On a curvature array the
lightlike tests miss precisely the metric multiple. The scalar trace fixes that last number. -/
open private Physics.TraceResponse.sym Physics.TraceResponse.shift from Derivations.TraceResponse
namespace Physics.NullData
noncomputable section
open TraceResponse EightCurrent
open FieldTheory.Cartan FieldTheory.Cartan.Contractions
open scoped Matrix
set_option maxHeartbeats 1600000

theorem separate (d : EightCurrent.Facts) {T U : Tensor}
    (t : TraceResponse.Stress T) (u : TraceResponse.Stress U) :
    (∀ a, flux T (direction a) = flux U (direction a)) ↔ T = U := by
  constructor
  · intro h
    obtain ⟨M,⟨m,v⟩,_⟩ := (Physics.Stress.characterization d _).mpr t
    obtain ⟨N,⟨_,w⟩,_⟩ := (Physics.Stress.characterization d _).mpr u
    have identical : M = N := by
      apply (complete d _ _).mp
      constructor
      · rw [d.physical]
        intro r hr z hz
        have j := (d.physical _).mp v.1 r hr z hz
        have k := (d.physical _).mp w.1 r hr z hz
        simp only [observe,Matrix.mul_sub,Matrix.sub_mul] at *
        exact sub_eq_zero.mpr (j.trans k.symm)
      · funext a
        change sample M _ = sample N _
        rw [light d v,light d w,h]
    subst N
    exact (Physics.Stress.real_slice d M m v.1).unique v w
  · rintro rfl _
    rfl

theorem blind (T : Tensor) (k : ℝ) {n : Space} (h : n ⬝ᵥ n = 1) :
    flux (fun i j => T i j - k * lorentzMetric i j) n = flux T n := by
  simp [dotProduct,Fin.sum_univ_three] at h
  norm_num [flux,ray,lorentzMetric,FieldTheory.Cartan.lorentzSign,Fin.sum_univ_succ]
  linear_combination -k*h

def remove (T : Tensor) : Tensor := fun i j => T i j - tr T / 4 * lorentzMetric i j

theorem residual (d : EightCurrent.Facts) {T U : Tensor}
    (t : ∀ i j, T i j = T j i) (u : ∀ i j, U i j = U j i) :
    (∀ a, flux T (direction a) = flux U (direction a)) ↔
    ∀ i j, T i j - U i j = (tr T - tr U)/4 * lorentzMetric i j := by
  have ok (V : Tensor) (v : ∀ i j, V i j = V j i) : TraceResponse.Stress (remove V) := by
    constructor
    · intro i j
      rw [remove,remove,v i j,Physics.TraceResponse.sym i j]
    · unfold remove
      rw [Physics.TraceResponse.shift]
      ring
  have eq := separate d (ok _ t) (ok _ u)
  simp only [show ∀ V : Tensor, ∀ a, flux (remove V) (direction a) =
    flux V (direction a) from fun V a => blind V _ (unit a)] at eq
  constructor
  · intro x i j
    have h := congrFun (congrFun (eq.mp x) i) j
    unfold remove at h
    linear_combination h
  · intro x
    apply eq.mpr
    funext i j
    unfold remove
    linear_combination x i j

/-- A test for the full sourced equation on any array with symmetric
Ricci contraction. The right side consists of one scalar and nine
two-event samples. No field equation is a premise. -/
theorem einstein (d : EightCurrent.Facts) (H : ℝ) (R : Curvature)
    (s : ∀ i j, curvatureRicci R i j = curvatureRicci R j i)
    {M : Eight} {T : Tensor} (t : Physics.Stress.Reads M T) :
    response H R = T ↔ tr (curvatureRicci R) = 12*H^2 ∧
      ∀ a, (flux (curvatureRicci R) (direction a):ℂ) = read M a := by
  have p := Physics.Stress.necessary d t
  have q : TraceResponse.Stress T := (Physics.Stress.characterization d _).mp
    (Physics.Stress.unique d T p.1 p.2)
  have e (a) : read M a = (flux T (direction a):ℂ) := light d t _
  simp only [e,Complex.ofReal_inj]
  rw [residual d s q.1,q.2]
  have form : response H R = fun i j => curvatureRicci R i j -
      (tr (curvatureRicci R)/2 - 3*H^2)*lorentzMetric i j := by
    funext i j
    unfold response reverseTrace
    ring
  rw [form]
  constructor
  · intro u
    have h := congrArg tr u
    rw [Physics.TraceResponse.shift,q.2] at h
    have j : tr (curvatureRicci R) = 12*H^2 := by linarith
    refine ⟨j,fun i k => ?_⟩
    have b := congrFun (congrFun u i) k
    rw [j] at b
    rw [j]
    linear_combination b
  rintro ⟨h,k⟩
  funext i j
  have a := k i j
  rw [h] at a ⊢
  linear_combination a

end
end Physics.NullData
