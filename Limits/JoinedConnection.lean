module

public import Formulation

@[expose] public section

/-! Frame and connection as one connection on dimension + 1 labels, in every dimension. -/

namespace Physics.JoinedConnection
noncomputable section
open Palomar Matrix
set_option maxHeartbeats 2000000
variable {n : ℕ}
abbrev Lab (n : ℕ) := Fin (n+1) ⊕ Unit
abbrev Big (n : ℕ) := Matrix (Lab n) (Lab n) ℝ
def raw (E : Frame n) (x : Point n) (i j a : Fin (n+1)) : ℝ :=
  ((E x).symm (fderiv ℝ (Cartan.axis E j) x (Cartan.axis E i x) - fderiv ℝ (Cartan.axis E i) x (Cartan.axis E j x))) a
/-- The single connection: the spin connection in the corner and H times the frame on the edge. -/
def joined (H : ℝ) (Γ : Connection n) (x : Point n) (i : Fin (n+1)) : Big n :=
  Matrix.fromBlocks (Matrix.of fun a b => Cartan.sign a * Γ x i b a) (Matrix.of fun a _ => if a = i then H else 0)
    (Matrix.of fun _ b => if b = i then -H * Cartan.sign b else 0) 0
/-- Its curvature in the moving frame. -/
def strength (H : ℝ) (E : Frame n) (Γ : Connection n) (x : Point n) (i j : Fin (n+1)) : Big n :=
  Matrix.of (fun a b => Cartan.along E i (fun y => joined H Γ y j a b) x - Cartan.along E j (fun y => joined H Γ y i a b) x) +
    joined H Γ x i * joined H Γ x j - joined H Γ x j * joined H Γ x i - ∑ k, raw E x i j k • joined H Γ x k
theorem sq (a : Fin (n+1)) : Cartan.sign a * Cartan.sign a = 1 := by unfold Cartan.sign; split <;> norm_num
theorem raw_eq (E : Frame n) (x i j a) : Cartan.bracket E x i j a = Cartan.sign a * raw E x i j a := rfl
theorem edge (H : ℝ) (E : Frame n) (Γ : Connection n) (x i j a) :
    strength H E Γ x i j (.inl a) (.inr ()) = H * Cartan.torsion E Γ x a i j := by
  simp only [strength, joined, Matrix.add_apply, Matrix.sub_apply, Matrix.of_apply, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply,
    Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₂, Finset.univ_unique, Finset.sum_singleton,
    Matrix.zero_apply, mul_zero, add_zero, mul_ite, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true, smul_eq_mul, Cartan.along]
  have k (c : ℝ) (v : Point n) : fderiv ℝ (fun _ : Point n => c) x v = 0 := by rw [fderiv_const_apply]; rfl
  simp only [k, sub_self, zero_add, Cartan.torsion, raw_eq]
  linear_combination (H * raw E x i j a) * (sq a)
theorem corner (H : ℝ) (E : Frame n) (Γ : Connection n) (x i j a b)
    (d : ∀ i b a, DifferentiableAt ℝ (fun y => Γ y i b a) x) :
    strength H E Γ x i j (.inl a) (.inl b) =
      Cartan.sign a * (Cartan.curvature E Γ x a b i j - Cartan.reference H a b i j) := by
  have along (k l : Fin (n+1)) : Cartan.along E k (fun y => Cartan.sign a * Γ y l b a) x =
      Cartan.sign a * Cartan.along E k (fun y => Γ y l b a) x := by
    unfold Cartan.along
    rw [fderiv_const_mul (d l b a)]; rfl
  simp only [strength, joined, Matrix.add_apply, Matrix.sub_apply, Matrix.of_apply, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply,
    Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, Finset.univ_unique, Finset.sum_singleton,
    smul_eq_mul, along, Cartan.curvature, Cartan.reference, Cartan.metric, raw_eq]
  have e : Cartan.sign a * ∑ k, Cartan.sign k * (Γ x j b k * Γ x i k a - Γ x i b k * Γ x j k a - Cartan.sign k * raw E x i j k * Γ x k b a) =
      ∑ k, Cartan.sign a * Γ x i k a * (Cartan.sign k * Γ x j b k) - ∑ k, Cartan.sign a * Γ x j k a * (Cartan.sign k * Γ x i b k)
        - ∑ k, raw E x i j k * (Cartan.sign a * Γ x k b a) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    linear_combination (-Cartan.sign a * raw E x i j k * Γ x k b a) * sq k
  have s := sq a
  have g : (if a = i then H else 0) * (if b = j then -H * Cartan.sign b else 0) - (if a = j then H else 0) * (if b = i then -H * Cartan.sign b else 0) =
      -(Cartan.sign a * (H^2 * ((if a = i then Cartan.sign a else 0) * (if b = j then Cartan.sign b else 0) -
        (if a = j then Cartan.sign a else 0) * (if b = i then Cartan.sign b else 0)))) := by
    split_ifs <;> first | ring1 | (linear_combination (exp := 1) (H^2*Cartan.sign b)*s) | (linear_combination (exp := 1) (-H^2*Cartan.sign b)*s)
  linear_combination g - e
/-- The last row for an arbitrary connection. -/
theorem lastRow (H : ℝ) (E : Frame n) (Γ : Connection n) (x i j b) :
    strength H E Γ x i j (.inr ()) (.inl b) =
      H * (Γ x i b j - Γ x j b i + Cartan.bracket E x i j b) := by
  simp only [strength, joined, Matrix.add_apply, Matrix.sub_apply, Matrix.of_apply,
    Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, Fintype.sum_sum_type,
    fromBlocks_apply₁₁, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Finset.univ_unique,
    Finset.sum_singleton, Matrix.zero_apply, zero_mul, mul_zero, add_zero, ite_self, ite_mul, mul_ite,
    Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true, smul_eq_mul, Cartan.along]
  have k (c : ℝ) (v : Point n) : fderiv ℝ (fun _ : Point n => c) x v = 0 := by
    rw [fderiv_const_apply]; rfl
  simp only [k, sub_self, zero_add, raw_eq]
  linear_combination H * Γ x i b j * sq j - H * Γ x j b i * sq i

theorem lastEntry (H : ℝ) (E : Frame n) (Γ : Connection n) (x i j) :
    strength H E Γ x i j (.inr ()) (.inr ()) = 0 := by
  simp only [strength, joined, Matrix.add_apply, Matrix.sub_apply, Matrix.of_apply,
    Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, Fintype.sum_sum_type,
    fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Finset.univ_unique,
    Finset.sum_singleton, Matrix.zero_apply, mul_zero, add_zero, ite_mul,
    smul_eq_mul]
  by_cases e : i = j
  · subst j; simp
  simp [e,Ne.symm e,Cartan.along]

/-- For nonzero H the frame rows alone detect torsion and the curvature residual. -/
theorem frameRows {H : ℝ} (h : H ≠ 0) (E : Frame n) (Γ : Connection n) (x)
    (d : ∀ i b a, DifferentiableAt ℝ (fun y => Γ y i b a) x) :
    (∀ i j a b, strength H E Γ x i j (.inl a) b = 0) ↔
      Cartan.torsion E Γ x = 0 ∧ Cartan.curvature E Γ x = Cartan.reference H := by
  have nz (a : Fin (n+1)) : Cartan.sign a ≠ 0 := by unfold Cartan.sign; split <;> norm_num
  constructor
  · intro f
    refine ⟨?_, ?_⟩
    · funext a i j
      have := f i j a (.inr ())
      rw [edge] at this
      exact (mul_eq_zero.mp this).resolve_left h
    · funext a b i j
      have := f i j a (.inl b)
      rw [corner H E Γ x i j a b d] at this
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (nz a))
  · rintro ⟨t, c⟩ i j a (b|⟨⟩)
    · rw [corner H E Γ x i j a b d, c, sub_self, mul_zero]
    · rw [edge, t]; simp

/-- Skewness of the lowered connection determines the last row.
    At zero scale the frame term vanishes, leaving exactly the curvature equation. -/
theorem flat (H : ℝ) (E : Frame n) (Γ : Connection n) (x : Point n)
    (d : ∀ i b a, DifferentiableAt ℝ (fun y => Γ y i b a) x)
    (sk : ∀ i j k, Γ x i j k = -Γ x i k j) :
    (∀ i j, strength H E Γ x i j = 0) ↔
      (H = 0 ∨ Cartan.torsion E Γ x = 0) ∧
      Cartan.curvature E Γ x = Cartan.reference H := by
  constructor
  · intro f
    by_cases h : H = 0
    · refine ⟨Or.inl h, ?_⟩
      funext a b i j
      have e := corner H E Γ x i j a b d
      rw [f, Matrix.zero_apply, eq_comm] at e
      exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (by unfold Cartan.sign; split <;> norm_num))
    have t := (frameRows h E Γ x d).mp (by intros; rw [f, Matrix.zero_apply])
    exact ⟨Or.inr t.1, t.2⟩
  rintro ⟨t,c⟩ i j
  ext (a|⟨⟩) (b|⟨⟩)
  · rw [corner H E Γ x i j a b d,c,sub_self,mul_zero]; rfl
  · rw [edge]
    rcases t with h | h
    · rw [h,zero_mul]; rfl
    rw [h]; simp
  · rw [lastRow]
    rcases t with h | h
    · rw [h,zero_mul]; rfl
    have u := congrFun (congrFun (congrFun h b) i) j
    change Cartan.sign b * (Γ x i j b - Γ x j i b - Cartan.bracket E x i j b) = 0 at u
    have e := (mul_eq_zero.mp u).resolve_left (by unfold Cartan.sign; split <;> norm_num)
    rw [Matrix.zero_apply,sk i b j,sk j b i]
    linear_combination -H * e
  · exact lastEntry _ _ _ _ _ _

/-- Labels whose rotations are filled exactly by frame and connection: one more than the dimension. -/
theorem labels {N m : ℕ} (hm : 0 < m) : N*(N-1) = 2*m + m*(m-1) ↔ N = m+1 := by
  constructor
  · intro e
    obtain ⟨k, rfl⟩ : ∃ k, m = k+1 := ⟨m-1, by omega⟩
    rcases N with _|N
    · simp only [Nat.add_sub_cancel, zero_mul] at e; omega
    simp only [Nat.add_sub_cancel] at e ⊢
    nlinarith [e, lt_trichotomy N (k+1)]
  · rintro rfl
    obtain ⟨k, rfl⟩ : ∃ k, m = k+1 := ⟨m-1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring

end
end Physics.JoinedConnection
