module

public import Formulation
import Mathlib.Tactic.NoncommRing

@[expose] public section

/-! The law's spinor equation on a frame with any brackets. -/

namespace Physics.AnySpacetime
noncomputable section
open Palomar Palomar.Spin Matrix
set_option maxHeartbeats 4000000
/-- Brackets of a frame, lowered, in any spacetime. -/
abbrev Br := Tetrad → Tetrad → Tetrad → ℂ
def lift (B : Br) (a : Tetrad) : W :=
  (-1/8 : ℂ) • ∑ b, ∑ c, (B a b c - B b c a + B c a b) • (gUp b * gUp c).toBlocks₁₁
/-- The law's spin term is this lift at the brackets of the round expanding space. -/
theorem law (ρ v : ℂ) : leftLift ρ v = lift (loweredBracket ρ v) := rfl
def S : Tetrad → W := Sum.elim (fun _ => 1) spatialBlock
def η : Tetrad → ℂ := Sum.elim (fun _ => -1) (fun _ => 1)
def conn (B : Br) : W := ∑ a, S a * lift B a
def trace (B : Br) (a : Tetrad) : ℂ := ∑ b, η b * B a b b
def skew (B : Br) : Prop := ∀ a b c, B a b c = -B b a c
def grad (g : Tetrad → ℂ) : W := ∑ a, g a • S a

theorem sb0 : spatialBlock 0 = !![-1,0;0,1] := by
  rw [← Matrix.ext_iff]; simp [Fin.forall_fin_two, spatialBlock, clifford]
theorem sb1 : spatialBlock 1 = !![0,Complex.I;-Complex.I,0] := by
  rw [← Matrix.ext_iff]; simp [Fin.forall_fin_two, spatialBlock, clifford]
theorem sb2 : spatialBlock 2 = !![0,-1;-1,0] := by
  rw [← Matrix.ext_iff]; simp [Fin.forall_fin_two, spatialBlock, clifford]
theorem products : ∀ b c : Tetrad, (gUp b * gUp c).toBlocks₁₁ =
    Sum.elim (fun _ => Sum.elim (fun _ => -1) (fun j => -spatialBlock j) c)
      (fun i => Sum.elim (fun _ => spatialBlock i) (fun j => spatialBlock i * spatialBlock j) c) b := by
  rintro (_|i) (_|j) <;> simp [gUp, fromBlocks_multiply]
/-- Conformal covariance: rescaling the frame shifts the connection term by exactly 3/2 of the gradient. -/
theorem shift (B : Br) (g : Tetrad → ℂ) (w : ℂ) :
    conn (fun a b c => w * (B a b c - (g a * (if b = c then η b else 0) - g b * (if a = c then η a else 0)))) =
      w • (conn B + (3/2 : ℂ) • grad g) := by
  unfold conn lift grad
  simp only [products, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, Fin.sum_univ_three, S, η,
    Sum.elim_inl, Sum.elim_inr, sb0, sb1, sb2, PUnit.default_eq_unit]
  rw [← Matrix.ext_iff]
  simp only [Fin.forall_fin_two, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply,
    Matrix.neg_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul]
  simp
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> ring_nf <;> (try simp only [Complex.I_sq]) <;> ring1

/-- The equation at a point: d a is the derivative of the field along frame direction a. -/
def weyl (B : Br) (d : Tetrad → Fin 2 → ℂ) (ψ : Fin 2 → ℂ) : Fin 2 → ℂ :=
  ∑ a, S a *ᵥ (d a + lift B a *ᵥ ψ)
theorem weyl_eq (B d ψ) : weyl B d ψ = ∑ a, S a *ᵥ d a + conn B *ᵥ ψ := by
  simp only [weyl, conn, mulVec_add, Finset.sum_add_distrib, mulVec_mulVec, Matrix.sum_mulVec]
/-- The algebra at one point behind `CurvedField.conformal`. Here w is the factor on the frame,
g minus its logarithmic slope, and c the weight w^(3/2). -/
theorem conformal (B : Br) (g : Tetrad → ℂ) (w c : ℂ) (d : Tetrad → Fin 2 → ℂ) (ψ : Fin 2 → ℂ) :
    weyl (fun a b e => w * (B a b e - (g a * (if b = e then η b else 0) - g b * (if a = e then η a else 0))))
      (fun a => w • (c • d a - (3/2 * g a * c) • ψ)) (c • ψ) = (w * c) • weyl B d ψ := by
  rw [weyl_eq, weyl_eq, shift, grad]
  simp only [mulVec_smul, mulVec_sub, smul_mulVec, add_mulVec, Matrix.sum_mulVec, Finset.smul_sum, smul_add, smul_sub,
    Finset.sum_sub_distrib, smul_smul]
  have : ∀ a, (w * (3/2 * g a * c)) • (S a *ᵥ ψ) = (c * (w * (3/2 * g a))) • (S a *ᵥ ψ) := fun a => by ring_nf
  simp only [this]
  have : ∀ x : Fin 2 → ℂ, (c * w) • x = (w * c) • x := fun x => by rw [mul_comm]
  simp only [this]
  abel

/-- The whole connection term is minus half the trace, plus the axial part. -/
def axial (B : Br) : Tetrad → ℂ :=
  Sum.elim (fun _ => B (.inr 0) (.inr 1) (.inr 2) + B (.inr 1) (.inr 2) (.inr 0) + B (.inr 2) (.inr 0) (.inr 1))
    (fun i => ![B (.inl ()) (.inr 1) (.inr 2) + B (.inr 1) (.inr 2) (.inl ()) + B (.inr 2) (.inl ()) (.inr 1),
      B (.inl ()) (.inr 2) (.inr 0) + B (.inr 2) (.inr 0) (.inl ()) + B (.inr 0) (.inl ()) (.inr 2),
      B (.inl ()) (.inr 0) (.inr 1) + B (.inr 0) (.inr 1) (.inl ()) + B (.inr 1) (.inl ()) (.inr 0)] i)
theorem split (B : Br) (sk : skew B) :
    conn B = (-1/2 : ℂ) • grad (trace B) + (-Complex.I/4) • grad (axial B) := by
  have z (a c) : B a a c = 0 := by have := sk a a c; linear_combination this/2
  have s10 (i c) : B (.inr i) (.inl ()) c = -B (.inl ()) (.inr i) c := sk _ _ _
  have s1 (c) : B (.inr 1) (.inr 0) c = -B (.inr 0) (.inr 1) c := sk _ _ _
  have s2 (c) : B (.inr 2) (.inr 0) c = -B (.inr 0) (.inr 2) c := sk _ _ _
  have s3 (c) : B (.inr 2) (.inr 1) c = -B (.inr 1) (.inr 2) c := sk _ _ _
  unfold conn lift grad trace axial
  simp only [products, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, Fin.sum_univ_three, S, η,
    Sum.elim_inl, Sum.elim_inr, sb0, sb1, sb2, PUnit.default_eq_unit]
  rw [← Matrix.ext_iff]
  simp only [Fin.forall_fin_two, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply,
    Matrix.neg_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul]
  simp
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [z, s10, s1, s2, s3] <;> ring_nf <;> (try simp only [Complex.I_sq]) <;> ring1

end
end Physics.AnySpacetime
