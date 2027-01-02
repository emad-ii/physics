module

public import Formulation
public import Mathlib.Analysis.SpecialFunctions.Arsinh

@[expose] public section

/-! What the ten rotations leave unchanged, and where they carry one label. -/

namespace Physics.FromRotations
noncomputable section
open Palomar Matrix
abbrev M5 := Matrix (Fin 5) (Fin 5) ℝ
/-- The ten rotations of five labels. -/
def R (i j : Fin 5) : M5 := Matrix.single i j 1 - Matrix.single j i 1
def br (A B : M5) := A * B - B * A
theorem R_skew (i j) : R i j = -R j i := by unfold R; abel
theorem R_self (i) : R i i = 0 := by unfold R; abel
theorem turn {a b c : Fin 5} (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c) : br (R a b) (R b c) = R a c := by
  unfold br R
  simp only [sub_mul, mul_sub, Matrix.single_mul_single_same, mul_one, Matrix.single_mul_single_of_ne, ne_eq, ab, bc, ac, ab.symm, bc.symm, ac.symm,
    not_false_eq_true]
  abel
theorem apart {a b c d : Fin 5} (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) : br (R a b) (R c d) = 0 := by
  unfold br R
  simp only [sub_mul, mul_sub, Matrix.single_mul_single_of_ne, ne_eq, ac, ad, bc, bd, ac.symm, ad.symm, bc.symm, bd.symm, not_false_eq_true]
  abel
/-- A pairing of rotations that every rotation leaves unchanged. -/
def Invariant (Q : M5 →ₗ[ℝ] M5 →ₗ[ℝ] ℝ) : Prop :=
  ∀ a b i j k l, Q (br (R a b) (R i j)) (R k l) + Q (R i j) (br (R a b) (R k l)) = 0
/-- There is only one, up to size: the sum of squares. -/
theorem only (Q : M5 →ₗ[ℝ] M5 →ₗ[ℝ] ℝ) (h : Invariant Q) :
    ∃ q : ℝ, ∀ i j k l, i ≠ j → k ≠ l →
      Q (R i j) (R k l) = if i = k ∧ j = l then q else if i = l ∧ j = k then -q else 0 := by
  have fl (i j) (X : M5) : Q (R i j) X = -Q (R j i) X := by rw [R_skew, map_neg, LinearMap.neg_apply]
  have fr (i j) (X : M5) : Q X (R i j) = -Q X (R j i) := by rw [R_skew, map_neg]
  have step {a b c : Fin 5} (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c) : Q (R a c) (R a c) = Q (R b c) (R b c) := by
    have e := h a b b c a c
    rw [turn ab bc ac, show br (R a b) (R a c) = -R b c from by
      rw [show br (R a b) (R a c) = -br (R b a) (R a c) from by rw [R_skew a b]; unfold br; simp only [neg_mul, mul_neg]; abel, turn ab.symm ac bc],
      map_neg] at e
    linarith
  have share {a b c : Fin 5} (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c) : Q (R a c) (R b c) = -Q (R b c) (R a c) := by
    have e := h a b b c b c
    rw [turn ab bc ac] at e
    linarith
  have zero2 {a b c : Fin 5} (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c) : Q (R a c) (R b c) = 0 := by
    obtain ⟨e, ea, eb, ec⟩ : ∃ e : Fin 5, e ≠ a ∧ e ≠ b ∧ e ≠ c := by revert a b c; decide
    have k := h a e e c b c
    rw [turn ea.symm ec ac, apart ab ac eb ec, map_zero, add_zero] at k
    exact k
  have zero4 {a c d e : Fin 5} (ac : a ≠ c) (ad : a ≠ d) (ae : a ≠ e) (cd : c ≠ d) (ce : c ≠ e) (de : d ≠ e) :
      Q (R a c) (R d e) = 0 := by
    obtain ⟨b, ba, bc, bd, be⟩ : ∃ b : Fin 5, b ≠ a ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e := by
      clear step share zero2 fl fr h; revert a c d e; decide
    have k := h a b b c d e
    rw [turn ba.symm bc ac, apart ad ae bd be, map_zero, add_zero] at k
    exact k
  have all {i j : Fin 5} (ij : i ≠ j) : Q (R i j) (R i j) = Q (R 0 1) (R 0 1) := by
    have sw {a b : Fin 5} : Q (R a b) (R a b) = Q (R b a) (R b a) := by rw [fl, fr, neg_neg]
    have col {a b c : Fin 5} (ac : a ≠ c) (bc : b ≠ c) : Q (R a c) (R a c) = Q (R b c) (R b c) := by
      by_cases ab : a = b
      · rw [ab]
      · exact step ab bc ac
    by_cases j1 : j = 1
    · subst j1; exact col ij (by decide)
    · by_cases i1 : i = 1
      · subst i1; rw [sw]; exact col (Ne.symm ij) (by decide)
      · rw [col ij (Ne.symm j1), sw, col j1 (show (0:Fin 5) ≠ 1 by decide)]
  refine ⟨Q (R 0 1) (R 0 1), fun i j k l ij kl => ?_⟩
  by_cases ik : i = k
  · subst ik
    by_cases jl : j = l
    · subst jl; rw [ite_eq_left ⟨rfl, rfl⟩, all ij]
    · rw [ite_eq_right (by simp [jl]), ite_eq_right (by rintro ⟨e, -⟩; exact kl e), fl, fr, neg_neg]
      exact zero2 jl (Ne.symm kl) (Ne.symm ij)
  · by_cases il : i = l
    · subst il
      by_cases jk : j = k
      · subst jk; rw [ite_eq_right (by simp [ij]), ite_eq_left ⟨rfl, rfl⟩, fr, all ij]
      · rw [ite_eq_right (by simp [ik]), ite_eq_right (by simp [jk]), fl]
        rw [zero2 jk (Ne.symm ik) (Ne.symm ij), neg_zero]
    · by_cases jk : j = k
      · subst jk; rw [ite_eq_right (by simp [ik]), ite_eq_right (by simp [il]), fr, zero2 il kl.symm ij, neg_zero]
      · by_cases jl : j = l
        · subst jl; rw [ite_eq_right (by simp [ik]), ite_eq_right (by simp [il])]; exact zero2 ik kl ij
        · rw [ite_eq_right (by simp [ik]), ite_eq_right (by simp [il])]; exact zero4 ij ik il jk jl kl
/-- No first-order part survives. -/
theorem no_first (c : M5 →ₗ[ℝ] ℝ) (h : ∀ a b i j, c (br (R a b) (R i j)) = 0) (i j) : c (R i j) = 0 := by
  by_cases ij : i = j
  · rw [ij, R_self, map_zero]
  · obtain ⟨b, bi, bj⟩ : ∃ b : Fin 5, b ≠ i ∧ b ≠ j := by revert i j; decide
    rw [← turn bi.symm bj ij]; exact h ..

/-- The public scalar operator is this sum of squares: for any choice of coefficients the rotations leave unchanged,
the second-order operator they build is one number times the law's operator. -/
theorem operator (Q : M5 →ₗ[ℝ] M5 →ₗ[ℝ] ℝ) (h : Invariant Q) : ∃ q : ℝ, ∀ (f : Space → ℂ) (x : Space),
    (1/4 : ℂ) * ∑ i, ∑ j, ∑ k, ∑ l, (Q (R i j) (R k l) : ℂ) * Scalar.angular i j (Scalar.angular k l f) x =
      (q : ℂ) * Scalar.laplace f x := by
  obtain ⟨q, e⟩ := only Q h
  refine ⟨-q, fun f x => ?_⟩
  have diag (i : Fin 5) (g : Space → ℂ) : Scalar.angular i i g = fun _ => 0 := by
    funext y
    have : (EuclideanSpace.equiv Ix ℝ).symm (fun a => (if a = i then y i else 0) - (if a = i then y i else 0)) = 0 := by
      simp only [sub_self]; exact map_zero _
    unfold Scalar.angular; rw [this, map_zero]
  have swap (i j : Fin 5) (g : Space → ℂ) : Scalar.angular j i g = fun y => -Scalar.angular i j g y := by
    funext y
    unfold Scalar.angular
    rw [← map_neg, ← map_neg]; congr 2; funext a; simp only [Pi.neg_apply]; ring
  have neg (i j : Fin 5) (g : Space → ℂ) : Scalar.angular i j (fun y => -g y) x = -Scalar.angular i j g x := by
    unfold Scalar.angular; rw [fderiv_fun_neg]; rfl
  have t (i j k l : Fin 5) : (Q (R i j) (R k l) : ℂ) * Scalar.angular i j (Scalar.angular k l f) x =
      (if k = i then if l = j then (q:ℂ) * Scalar.angular i j (Scalar.angular i j f) x else 0 else 0) +
      (if k = j then if l = i then (q:ℂ) * Scalar.angular i j (Scalar.angular i j f) x else 0 else 0) := by
    by_cases ij : i = j
    · subst ij
      have z (g : Space → ℂ) : Scalar.angular i i g x = 0 := congrFun (diag i g) x
      simp [z]
    by_cases kl : k = l
    · subst kl; rw [diag k]
      have z : Scalar.angular i j (fun _ => (0:ℂ)) x = 0 := by unfold Scalar.angular; rw [fderiv_const_apply]; rfl
      rw [z, mul_zero]
      by_cases a : k = i
      · subst a; simp [ij]
      · simp [a]
    rw [e i j k l ij kl]
    by_cases a : k = i
    · subst a
      have : ¬ k = j := ij
      by_cases b : l = j
      · subst b; simp [ij]
      · simp [b, Ne.symm b, this, kl]
    · by_cases b : k = j
      · subst b
        by_cases c : l = i
        · subst c; simp [a, Ne.symm a, swap l k f, neg]
        · simp [a, Ne.symm a, c, Ne.symm c]
      · simp [a, Ne.symm a, b, Ne.symm b]
  simp only [t, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  unfold Scalar.laplace
  simp only [← Finset.mul_sum]
  push_cast; ring

abbrev M4 := Matrix (Fin 4) (Fin 4) ℝ
def η : M4 := Matrix.diagonal ![-1,1,1,1]
def boost : M4 := !![5/4,3/4,0,0; 3/4,5/4,0,0; 0,0,1,0; 0,0,0,1]
def cycle : M4 := !![1,0,0,0; 0,0,0,1; 0,1,0,0; 0,0,1,0]
def half : M4 := !![1,0,0,0; 0,-1,0,0; 0,0,-1,0; 0,0,0,1]
theorem proper : boostᵀ * η * boost = η ∧ cycleᵀ * η * cycle = η ∧ halfᵀ * η * half = η := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [boost, cycle, half, η, Matrix.mul_apply, Fin.sum_univ_four, Matrix.diagonal] <;> norm_num
/-- One boost and two spatial rotations suffice to force an invariant tensor to be a multiple of the metric. -/
theorem cold (T : M4) (b : boostᵀ * T * boost = T) (c : cycleᵀ * T * cycle = T) (h : halfᵀ * T * half = T) :
    T = T 1 1 • η := by
  have e (A : M4) (p : Aᵀ * T * A = T) (i j) : ∑ k, ∑ l, A l i * T l k * A k j = T i j := by
    have := congrFun (congrFun p i) j
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul] using this
  have h01 := e half h 0 1; have h02 := e half h 0 2; have h10 := e half h 1 0; have h20 := e half h 2 0
  have h13 := e half h 1 3; have h23 := e half h 2 3; have h31 := e half h 3 1; have h32 := e half h 3 2
  have c11 := e cycle c 1 1; have c22 := e cycle c 2 2; have c01 := e cycle c 0 1; have c02 := e cycle c 0 2; have c03 := e cycle c 0 3
  have c10 := e cycle c 1 0; have c20 := e cycle c 2 0; have c30 := e cycle c 3 0
  have c12 := e cycle c 1 2; have c21 := e cycle c 2 1; have c13 := e cycle c 1 3; have c31 := e cycle c 3 1
  have c23 := e cycle c 2 3; have c32 := e cycle c 3 2
  have b00 := e boost b 0 0; have b01 := e boost b 0 1
  simp [half, cycle, boost, Fin.sum_univ_four] at *
  ext i j
  fin_cases i <;> fin_cases j <;> simp [η, Matrix.diagonal] <;> linarith

abbrev V5 := Fin 5 → ℝ
def spin (i j : Fin 5) (t : ℝ) (v : V5) : V5 := fun k =>
  if k = i then Real.cos t * v i - Real.sin t * v j else if k = j then Real.sin t * v i + Real.cos t * v j else v k
def push (t : ℝ) (v : V5) : V5 := fun k =>
  if k = 0 then Real.cosh t * v 0 + Real.sinh t * v 1 else if k = 1 then Real.sinh t * v 0 + Real.cosh t * v 1 else v k
theorem polar (x y : ℝ) : ∃ r t, 0 ≤ r ∧ r^2 = x^2+y^2 ∧ x = r * Real.cos t ∧ y = r * Real.sin t := by
  let z : ℂ := ⟨x,y⟩
  refine ⟨‖z‖, z.arg, norm_nonneg _, ?_, ?_, ?_⟩
  · rw [← Complex.normSq_eq_norm_sq, Complex.normSq_mk]; ring
  · exact (Complex.norm_mul_cos_arg z).symm
  · exact (Complex.norm_mul_sin_arg z).symm
/-- The plane flows carry one label to every point of the unit hyperboloid. -/
theorem orbit (x : V5) (h : -x 0^2 + x 1^2 + x 2^2 + x 3^2 + x 4^2 = 1) :
    ∃ t a b c, x = spin 3 4 c (spin 2 3 b (spin 1 2 a (push t (Pi.single 1 1)))) := by
  obtain ⟨r, c, r0, r2, c3, c4⟩ := polar (x 3) (x 4)
  obtain ⟨s, b, s0, s2, b2, b3⟩ := polar (x 2) r
  obtain ⟨q, a, q0, q2, a1, a2⟩ := polar (x 1) s
  have qc : q = Real.cosh (Real.arsinh (x 0)) := by
    rw [Real.cosh_arsinh]
    exact (Real.sqrt_eq_iff_mul_self_eq (by positivity) q0).mpr (by nlinarith) |>.symm
  refine ⟨Real.arsinh (x 0), a, b, c, ?_⟩
  funext k
  fin_cases k <;> simp [spin, push, Real.sinh_arsinh, ← qc]
  · linear_combination a1
  · linear_combination b2 + Real.cos b * a2
  · linear_combination c3 + Real.cos c * b3 + Real.cos c * Real.sin b * a2
  · linear_combination c4 + Real.sin c * b3 + Real.sin c * Real.sin b * a2

end
end Physics.FromRotations
