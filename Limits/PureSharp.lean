module

public import Limits.PureAlternatives

@[expose] public section

/- Missing entries preserve the total probability. For each lower weight
there is a pure state which admits a distinct normalized positive alternative. -/
namespace Physics.CurrentPurity
noncomputable section
open EightCurrent Matrix
open scoped ComplexOrder
open EventPairs (Signal)
open Complex (I)
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 140000

variable {a c : V} {b : B} {D : Three}


theorem trace_pure : (outer (assemble8 a b c)).trace = ((high a c + size b:ℝ):ℂ) := by
  rw [outer,trace_vecMulVec,dotProduct_comm]
  change amp _ _ = _
  rw [amp_blocks,size_cast,size_cast,size_cast,high]
  push_cast
  ring

theorem normalized {M : Eight} (norm : high a c + size b = 1)
    (eq : silent (M - outer (assemble8 a b c))) : M.trace = 1 := by
  obtain ⟨D,e,_⟩ := (silent_iff _).mp eq
  rw [sub_eq_iff_eq_add'.mp e,Matrix.trace_add,trace_pure,norm,
    determination.{0,0}.eightCurrent.reduction.trace_K]
  simp

theorem sharp (s : ℝ) (hn : 0 ≤ s) (hs : s < 1/3) :
    ∃ (a : V) (b : B) (c : V) (M : Eight),
      high a c = s ∧ high a c + size b = 1 ∧ M.trace = 1 ∧ Alternative a b c M := by
  let b : B := ![(Real.sqrt (1-s):ℂ),0]
  have hb : size b = 1-s := by
    have p : 0 < 1-s := by linarith
    simp [b,size,amp,dotProduct,Fin.sum_univ_succ,←pow_two]
    rw [←Complex.ofReal_pow,Real.sq_sqrt p.le,Complex.ofReal_re]
  let u : ℂ := (Real.sqrt (s/(2*(1-s)^2)):ℂ)
  let a := u • direction b
  have hp : 0 < 2*(1-s)^2 := by
    have : 0 < 1-s := by linarith
    positivity
  have h : high a 0 = s := by
    rw [high, show size (0 : V) = 0 by simp [size],add_zero,size_scale,length,hb]
    rw [show Complex.normSq u = s/(2*(1-s)^2) by
      simp [u, Complex.normSq_ofReal,←pow_two,Real.sq_sqrt (div_nonneg hn hp.le)]]
    exact div_mul_cancel₀ _ hp.ne'
  have n : high a 0 + size b = 1 := by rw [h,hb];ring
  obtain ⟨M,r⟩ := (exists_iff n).mpr ⟨h ▸ hs,⟨u,rfl⟩,⟨0,by simp⟩⟩
  exact ⟨a,b,0,M,h,n,normalized n r.2.1,r⟩

end
end Physics.CurrentPurity
