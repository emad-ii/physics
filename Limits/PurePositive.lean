module

public import Limits.PureBlocks

@[expose] public section

namespace Physics.CurrentPurity
noncomputable section
open EightCurrent Matrix
open scoped ComplexOrder
open EventPairs (Signal)
open Complex (I)
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 140000
variable {a c : V} {b : B} {D : Three}


@[simp] theorem amp_zero {n} (x : Fin n → ℂ) : amp x 0 = 0 := by simp [amp]
@[simp] theorem form_zero {n} (M : Matrix (Fin n) (Fin n) ℂ) : form M 0 = 0 := by
  simp [form]
@[simp] theorem exp_zero {n} (M : Matrix (Fin n) (Fin n) ℂ) : expectation M 0 = 0 := by
  simp [expectation]

theorem repeated (p : (outer (assemble8 a b c) + K D).PosSemidef) : D.PosSemidef := by
  have herm : (K D).IsHermitian := by
    simpa only [outer,add_sub_cancel_left] using p.1.sub (posSemidef_vecMulVec_self_star (assemble8 a b c)).1
  have d : D.IsHermitian := by
    have e : (K D).submatrix (fun i : Fin 3 => i.natAdd 5) (fun i : Fin 3 => i.natAdd 5) = D := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    exact e ▸ herm.submatrix (fun i : Fin 3 => i.natAdd 5)
  apply PosSemidef.of_dotProduct_mulVec_nonneg d
  intro x
  change 0 ≤ form D x
  have pos (u v : ℂ) (cancel : u * amp a x + v * amp c x = 0)
      (nz : 0 < Complex.normSq u + Complex.normSq v) : 0 ≤ form D x := by
    have h : 0 ≤ form (outer (assemble8 a b c) + K D) (assemble8 (u • x) 0 (v • x)) :=
      p.dotProduct_mulVec_nonneg _
    rw [perturbed,amp_smul,amp_smul,amp_zero,add_zero,cancel,map_zero,Complex.ofReal_zero,
      zero_add,form_zero,add_zero,form_smul,form_smul,←add_mul,←Complex.ofReal_add,
      Complex.nonneg_iff,Complex.re_ofReal_mul,Complex.im_ofReal_mul] at h
    exact Complex.nonneg_iff.mpr ⟨nonneg_of_mul_nonneg_right h.1 nz,
      ((mul_eq_zero.mp h.2.symm).resolve_left nz.ne').symm⟩
  by_cases ha : amp a x = 0
  · exact pos 1 0 (by simp [ha]) (by simp)
  · apply pos (amp c x) (-amp a x) (by ring)
    exact add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (Complex.normSq_pos.mpr (neg_ne_zero.mpr ha))

theorem square_bounds (p : D.PosSemidef) (x : V) :
    expectation D x ≤ D.trace.re * size x := by
  let u : V := ![star (x 1),-star (x 0),0]
  let v : V := ![star (x 2),0,-star (x 0)]
  let w : V := ![0,star (x 2),-star (x 1)]
  have e : form D x + form D u + form D v + form D w = D.trace * amp x x := by
    simp [form,amp,u,v,w,Matrix.mulVec,dotProduct,Matrix.trace,Fin.sum_univ_succ]
    ring
  have r (y : V) : 0 ≤ (form D y).re := (Complex.nonneg_iff.mp (p.dotProduct_mulVec_nonneg y)).1
  rw [size_cast] at e
  have t := congrArg Complex.re e
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] at t
  unfold expectation
  linarith [r u,r v,r w]

theorem orthogonal (b : B) : amp b (Affine.mate b) = 0 := by
  simp [amp,Affine.mate,dotProduct,Fin.sum_univ_two,mul_comm]

theorem parallel_bound (p : (outer (assemble8 a b c) + K D).PosSemidef) :
    expectation (low D) b ≤ -2*D.trace.re*size b := by
  have nn := test p 0 (Affine.mate b) 0
  simp only [amp_zero,zero_add,add_zero,orthogonal,map_zero,exp_zero] at nn
  have e : form (low D) b + form (low D) (Affine.mate b) = (low D).trace * amp b b := by
    simp [form,amp,Matrix.trace_fin_two,Affine.mate,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
    ring
  rw [middle_trace,size_cast] at e
  have t := congrArg Complex.re e
  norm_num [Complex.mul_re] at t
  unfold expectation at *
  linarith

end
end Physics.CurrentPurity
