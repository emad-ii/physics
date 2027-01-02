module

public import Determination
import Mathlib.Tactic.NoncommRing

@[expose] public section

/-! The stress of the law's spinor field in each full shell of modes. -/

namespace Physics.WarmField
noncomputable section
open FieldTheory.Vacuum FieldTheory.Vacuum.ConcreteWeyl FieldTheory.Vacuum.WeylBasis
open FieldTheory.Vacuum.Geometry
set_option maxHeartbeats 2000000
abbrev Op := Module.End ℂ Spinor
def C (k : Fin 3) : Op := pauli (clifford k)
def D (k : Fin 3) : Op := deriv k
/-- Turning space and spin together. -/
def J (k : Fin 3) : Op := D k + C k
/-- The covariant derivative of the spinor on the three-sphere. -/
def nab (k : Fin 3) : Op := D k + (1/2 : ℂ) • C k
/-- The stress operator: push along i carried along j. -/
def T (i j : Fin 3) : Op := (1/2 : ℂ) • (C i * nab j + C j * nab i)
theorem cliff : C 0 * C 1 = C 2 ∧ C 1 * C 2 = C 0 ∧ C 2 * C 0 = C 1 ∧ C 1 * C 0 = -C 2 ∧ C 2 * C 1 = -C 0 ∧ C 0 * C 2 = -C 1 ∧
    C 0 * C 0 = -1 ∧ C 1 * C 1 = -1 ∧ C 2 * C 2 = -1 := by
  obtain ⟨aa,bb,cc,ab,bc,ca,ba,cb,ac⟩ := spin_clifford_table
  have pb {M N K : Matrix (Fin 2) (Fin 2) ℂ} (h : M*N = K) : pauli M * pauli N = pauli K := by rw [← pauli_mul,h]
  have n {M N K : Matrix (Fin 2) (Fin 2) ℂ} (h : M*N = -K) : pauli M * pauli N = -pauli K := by rw [pb h, pauli_neg]
  have o {M N : Matrix (Fin 2) (Fin 2) ℂ} (h : M*N = -1) : pauli M * pauli N = -1 := by rw [n h, pauli_one]
  exact ⟨pb ab, pb bc, pb ca, n ba, n cb, n ac, o aa, o bb, o cc⟩
theorem cd (i j : Fin 3) : D i * C j = C j * D i := deriv_commute_pauli i (clifford j)
theorem skewC (k) (x y : Spinor) : inner ℂ (C k x) y = -inner ℂ x (C k y) := pauli_skew _ (clifford_skew k) x y
theorem skewJ (k) (x y : Spinor) : inner ℂ (J k x) y = -inner ℂ x (J k y) := by
  have a := deriv_skew k x y
  have b := skewC k x y
  change inner ℂ (deriv k x + C k x) y = -inner ℂ x (deriv k y + C k y)
  rw [inner_add_left (𝕜 := ℂ) (E := Spinor), inner_add_right (𝕜 := ℂ) (E := Spinor), a, b]; ring
theorem dirac_eq : (dirac : Op) = C 0 * D 0 + C 1 * D 1 + C 2 * D 2 - (3/2 : ℂ) • 1 := rfl
private theorem ring_turn {R : Type*} [Ring R] (A B E x y z : R) (ab : A*B = E) (ba : B*A = -E) (ea : E*A = B) (ae : A*E = -B)
    (xa : x*A = A*x) (xb : x*B = B*x) (xe : x*E = E*x) (ya : y*A = A*y) (za : z*A = A*z)
    (xy : x*y = y*x + 2*z) (xz : x*z = z*x - 2*y) :
    (x + A) * (A*x + B*y + E*z) = (A*x + B*y + E*z) * (x + A) := by
  have e1 : x*(A*x + B*y + E*z) = A*x*x + B*y*x + E*z*x + 2*(B*z) - 2*(E*y) := by
    calc _ = x*A*x + x*B*y + x*E*z := by noncomm_ring
      _ = A*x*x + B*(x*y) + E*(x*z) := by rw [xa, xb, xe]; noncomm_ring
      _ = _ := by rw [xy, xz]; noncomm_ring
  have e2 : A*(A*x + B*y + E*z) = A*A*x + E*y - B*z := by
    calc _ = A*A*x + A*B*y + A*E*z := by noncomm_ring
      _ = _ := by rw [ab, ae]; noncomm_ring
  have e3 : (A*x + B*y + E*z)*A = A*A*x - E*y + B*z := by
    calc _ = A*(x*A) + B*(y*A) + E*(z*A) := by noncomm_ring
      _ = A*A*x + B*A*y + E*A*z := by rw [xa, ya, za]; noncomm_ring
      _ = _ := by rw [ba, ea]; noncomm_ring
  rw [add_mul, e1, e2, mul_add, e3]; noncomm_ring
/-- The turns commute with the law's own spinor operator. -/
theorem commutes (k) : J k * dirac = dirac * J k := by
  obtain ⟨xy,yz,zx⟩ := deriv_brackets
  change D 0 * D 1 - D 1 * D 0 = 2 * D 2 at xy
  change D 1 * D 2 - D 2 * D 1 = 2 * D 0 at yz
  change D 2 * D 0 - D 0 * D 2 = 2 * D 1 at zx
  obtain ⟨c01,c12,c20,c10,c21,c02,-,-,-⟩ := cliff
  have fin {X Y : Op} (h : X * Y = Y * X) : X * (Y - (3/2 : ℂ) • 1) = (Y - (3/2 : ℂ) • 1) * X := by
    rw [mul_sub, sub_mul, h, mul_smul_comm, smul_mul_assoc, one_mul, mul_one]
  rw [dirac_eq]
  refine fin ?_
  have p (a b : Op) (c : Op) (h : a - b = c) : a = b + c := by rw [← h]; abel
  match k with
  | 0 =>
    exact ring_turn (C 0) (C 1) (C 2) (D 0) (D 1) (D 2) c01 c10 c20 c02 (cd _ _) (cd _ _) (cd _ _) (cd _ _) (cd _ _)
      (p _ _ _ xy) (by rw [p _ _ _ zx]; abel)
  | 1 =>
    have h := ring_turn (C 1) (C 2) (C 0) (D 1) (D 2) (D 0) c12 c21 c01 c10 (cd _ _) (cd _ _) (cd _ _) (cd _ _) (cd _ _)
      (p _ _ _ yz) (by rw [p _ _ _ xy]; abel)
    rwa [show C 1 * D 1 + C 2 * D 2 + C 0 * D 0 = C 0 * D 0 + C 1 * D 1 + C 2 * D 2 from by abel] at h
  | 2 =>
    have h := ring_turn (C 2) (C 0) (C 1) (D 2) (D 0) (D 1) c20 c02 c12 c21 (cd _ _) (cd _ _) (cd _ _) (cd _ _) (cd _ _)
      (p _ _ _ zx) (by rw [p _ _ _ yz]; abel)
    rwa [show C 2 * D 2 + C 0 * D 0 + C 1 * D 1 = C 0 * D 0 + C 1 * D 1 + C 2 * D 2 from by abel] at h
/-- The turns rotate the spin and the derivative as vectors. -/
theorem turnC : J 0 * C 1 - C 1 * J 0 = 2 * C 2 ∧ J 1 * C 2 - C 2 * J 1 = 2 * C 0 ∧ J 2 * C 0 - C 0 * J 2 = 2 * C 1 ∧
    J 0 * C 2 - C 2 * J 0 = -(2 * C 1) ∧ J 1 * C 0 - C 0 * J 1 = -(2 * C 2) ∧ J 2 * C 1 - C 1 * J 2 = -(2 * C 0) ∧
    (∀ k, J k * C k - C k * J k = 0) := by
  obtain ⟨c01,c12,c20,c10,c21,c02,-,-,-⟩ := cliff
  have h (i j) (X : Op) (e : C i * C j - C j * C i = X) : J i * C j - C j * J i = X := by
    unfold J; rw [add_mul, mul_add, cd, ← e]; abel
  refine ⟨h _ _ _ ?_, h _ _ _ ?_, h _ _ _ ?_, h _ _ _ ?_, h _ _ _ ?_, h _ _ _ ?_, fun k => h _ _ _ (sub_self _)⟩ <;>
    simp only [c01,c12,c20,c10,c21,c02] <;> noncomm_ring
theorem turnN : J 0 * nab 1 - nab 1 * J 0 = 2 * nab 2 ∧ J 1 * nab 2 - nab 2 * J 1 = 2 * nab 0 ∧ J 2 * nab 0 - nab 0 * J 2 = 2 * nab 1 ∧
    J 0 * nab 2 - nab 2 * J 0 = -(2 * nab 1) ∧ J 1 * nab 0 - nab 0 * J 1 = -(2 * nab 2) ∧ J 2 * nab 1 - nab 1 * J 2 = -(2 * nab 0) ∧
    (∀ k, J k * nab k - nab k * J k = 0) := by
  obtain ⟨xy,yz,zx⟩ := deriv_brackets
  change D 0 * D 1 - D 1 * D 0 = 2 * D 2 at xy
  change D 1 * D 2 - D 2 * D 1 = 2 * D 0 at yz
  change D 2 * D 0 - D 0 * D 2 = 2 * D 1 at zx
  obtain ⟨a,b,c,d,e,f,g⟩ := turnC
  have h (i j) : J i * nab j - nab j * J i = (D i * D j - D j * D i) + (1/2 : ℂ) • (J i * C j - C j * J i) := by
    unfold nab
    rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_sub]
    have : J i * D j - D j * J i = D i * D j - D j * D i := by unfold J; rw [add_mul, mul_add, cd]; abel
    rw [← this]; abel
  have two (X : Op) : (2 : Op) * X = (2:ℂ) • X := by rw [two_mul, two_smul]
  have v {A B X : Op} (q : A - B = X) : B - A = -X := by rw [← q]; abel
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun k => ?_⟩
  · rw [h, xy, a]; unfold nab; simp only [two]; module
  · rw [h, yz, b]; unfold nab; simp only [two]; module
  · rw [h, zx, c]; unfold nab; simp only [two]; module
  · rw [h, v zx, d]; unfold nab; simp only [two]; module
  · rw [h, v xy, e]; unfold nab; simp only [two]; module
  · rw [h, v yz, f]; unfold nab; simp only [two]; module
  · rw [h, g, sub_self, smul_zero, add_zero]
/-- The trace of the stress is the energy. -/
theorem tr_T : T 0 0 + T 1 1 + T 2 2 = dirac := by
  obtain ⟨-,-,-,-,-,-,a,b,c⟩ := cliff
  have h (i) (e : C i * C i = -1) : T i i = C i * D i - (1/2 : ℂ) • 1 := by
    unfold T nab
    rw [mul_add, mul_smul_comm, e]
    module
  rw [h 0 a, h 1 b, h 2 c, dirac_eq]
  module

/-- One shell: the modes of one layer with one frequency. -/
def shell (n : ℕ) (ν : ℝ) : Finset (Fin (Module.finrank ℂ (layer piece n))) := Finset.univ.filter fun i => omega ⟨n,i⟩ = ν
/-- Adding an operator's mean over the modes of a shell, one each. -/
def sumOver (n : ℕ) (ν : ℝ) (A : Op) : ℂ := ∑ i ∈ shell n ν, inner ℂ (coreMode ⟨n,i⟩) (A (coreMode ⟨n,i⟩))
theorem expand {n : ℕ} {ν : ℝ} {x : Spinor} (hx : x ∈ layer piece n) (e : dirac x = (ν:ℂ) • x) :
    x = ∑ i ∈ shell n ν, inner ℂ (coreMode ⟨n,i⟩) x • coreMode ⟨n,i⟩ := by
  let b := layerBasis piece dirac dirac_symmetric (fun n _ h => dirac_preserves n h) n
  have full : x = ∑ i, inner ℂ (coreMode ⟨n,i⟩) x • coreMode ⟨n,i⟩ := by
    have h := congrArg Subtype.val (b.sum_repr' ⟨x,hx⟩)
    rw [Submodule.coe_sum] at h
    exact h.symm
  refine full.trans (Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_).symm
  have ne : omega ⟨n,i⟩ ≠ ν := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have s := dirac_symmetric (coreMode ⟨n,i⟩) x
  rw [coreMode_frequency, e, inner_smul_left (𝕜 := ℂ) (E := Spinor), inner_smul_right (𝕜 := ℂ) (E := Spinor), Complex.conj_ofReal] at s
  have z : inner ℂ (coreMode ⟨n,i⟩) x = 0 := by
    have : ((omega ⟨n,i⟩ : ℂ) - ν) * inner ℂ (coreMode ⟨n,i⟩) x = 0 := by linear_combination s
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr (by exact_mod_cast ne))
  rw [z]; exact zero_smul ℂ (coreMode ⟨n,i⟩)
theorem J_layer (k) {n : ℕ} {x : Spinor} (hx : x ∈ layer piece n) : J k x ∈ layer piece n := by
  let K : Op := Complex.I • J k
  have sym : LinearMap.IsSymmetric (𝕜 := ℂ) (E := Spinor) K := fun x y => by
    change inner ℂ (Complex.I • J k x) y = inner ℂ x (Complex.I • J k y)
    rw [inner_smul_left (𝕜 := ℂ) (E := Spinor), inner_smul_right (𝕜 := ℂ) (E := Spinor), skewJ, Complex.conj_I]; ring
  have inv : ∀ n x, x ∈ piece n → K x ∈ piece n := fun n x h =>
    (piece n).smul_mem _ ((piece n).add_mem (deriv_preserves k n h) (pauli_preserves _ n h))
  have h := (layer piece n).smul_mem (-Complex.I) (layer_preserves piece K sym inv n x hx)
  change -Complex.I • Complex.I • J k x ∈ _ at h
  rwa [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul] at h
/-- Turning cannot change a sum over a full shell. -/
theorem balance (k) (n : ℕ) (ν : ℝ) (A : Op) : sumOver n ν (J k * A - A * J k) = 0 := by
  have ex (i) (hi : i ∈ shell n ν) : J k (coreMode ⟨n,i⟩) =
      ∑ l ∈ shell n ν, inner ℂ (coreMode ⟨n,l⟩) (J k (coreMode ⟨n,i⟩)) • coreMode ⟨n,l⟩ := by
    refine expand (J_layer k (Physics.Frequency.inLayer ⟨n,i⟩)) ?_
    have c := LinearMap.congr_fun (commutes k) (coreMode ⟨n,i⟩)
    change J k (dirac _) = dirac (J k _) at c
    rw [← c, coreMode_frequency, (Finset.mem_filter.mp hi).2, map_smul]
  unfold sumOver
  have t (i) (hi : i ∈ shell n ν) : inner ℂ (coreMode ⟨n,i⟩) ((J k * A - A * J k) (coreMode ⟨n,i⟩)) =
      (∑ l ∈ shell n ν, inner ℂ (coreMode ⟨n,i⟩) (J k (coreMode ⟨n,l⟩)) * inner ℂ (coreMode ⟨n,l⟩) (A (coreMode ⟨n,i⟩))) -
      ∑ l ∈ shell n ν, inner ℂ (coreMode ⟨n,l⟩) (J k (coreMode ⟨n,i⟩)) * inner ℂ (coreMode ⟨n,i⟩) (A (coreMode ⟨n,l⟩)) := by
    change inner ℂ _ (J k (A _) - A (J k _)) = _
    rw [inner_sub_right (𝕜 := ℂ) (E := Spinor)]
    congr 1
    · have s := skewJ k (coreMode ⟨n,i⟩) (A (coreMode ⟨n,i⟩))
      rw [show inner ℂ (coreMode ⟨n,i⟩) (J k (A (coreMode ⟨n,i⟩))) = -inner ℂ (J k (coreMode ⟨n,i⟩)) (A (coreMode ⟨n,i⟩)) from by rw [s, neg_neg]]
      conv_lhs => rw [ex i hi]
      rw [sum_inner (𝕜 := ℂ) (E := Spinor), ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [inner_smul_left (𝕜 := ℂ) (E := Spinor), inner_conj_symm (𝕜 := ℂ) (E := Spinor), skewJ]; ring
    · conv_lhs => rw [ex i hi]
      rw [map_sum, inner_sum (𝕜 := ℂ) (E := Spinor)]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_smul, inner_smul_right (𝕜 := ℂ) (E := Spinor)]
  rw [Finset.sum_congr rfl t, Finset.sum_sub_distrib, Finset.sum_comm, sub_self]

theorem sumOver_add (n ν) (A B : Op) : sumOver n ν (A + B) = sumOver n ν A + sumOver n ν B := by
  unfold sumOver; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => inner_add_right (𝕜 := ℂ) (E := Spinor) _ _ _
theorem sumOver_smul (n ν) (c : ℂ) (A : Op) : sumOver n ν (c • A) = c * sumOver n ν A := by
  unfold sumOver; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => inner_smul_right (𝕜 := ℂ) (E := Spinor) _ _ _
theorem turned (k) (n ν) {A B : Op} {c : ℂ} (hc : c ≠ 0) (h : J k * A - A * J k = c • B) : sumOver n ν B = 0 := by
  have b := balance k n ν A
  rw [h, sumOver_smul] at b
  exact (mul_eq_zero.mp b).resolve_left hc
theorem two (X : Op) : (2 : Op) * X = (2:ℂ) • X := by rw [two_mul, two_smul]
/-- No full shell carries any net momentum or net flow. -/
theorem no_flow (n ν k) : sumOver n ν (C k) = 0 ∧ sumOver n ν (nab k) = 0 := by
  obtain ⟨a,b,c,-⟩ := turnC
  obtain ⟨a',b',c',-⟩ := turnN
  have t : (2:ℂ) ≠ 0 := two_ne_zero
  match k with
  | 0 => exact ⟨turned 1 n ν t (by rw [b, two]), turned 1 n ν t (by rw [b', two])⟩
  | 1 => exact ⟨turned 2 n ν t (by rw [c, two]), turned 2 n ν t (by rw [c', two])⟩
  | 2 => exact ⟨turned 0 n ν t (by rw [a, two]), turned 0 n ν t (by rw [a', two])⟩
theorem leib (k : Fin 3) (A B X Y : Op) (a : J k * A - A * J k = X) (b : J k * B - B * J k = Y) :
    J k * (A * B) - (A * B) * J k = X * B + A * Y := by rw [← a, ← b]; noncomm_ring
/-- Every full shell pushes equally in every direction, and the push is a third of its energy. -/
theorem isotropic (n ν) (i j : Fin 3) : sumOver n ν (T i j) = if i = j then sumOver n ν dirac / 3 else 0 := by
  obtain ⟨c0,c1,c2,d0,d1,d2,cz⟩ := turnC
  obtain ⟨n0,n1,n2,m0,m1,m2,nz⟩ := turnN
  have sym (i j) : T i j = T j i := by unfold T; rw [add_comm]
  have t : (2:ℂ) ≠ 0 := two_ne_zero
  have zz {A B : Op} : (2 : Op) * A * B = (2:ℂ) • (A * B) := by rw [two, smul_mul_assoc]
  have zy {A B : Op} : A * ((2 : Op) * B) = (2:ℂ) • (A * B) := by rw [two, mul_smul_comm]
  have o12 : sumOver n ν (T 1 2) = 0 := by
    refine turned 0 n ν (A := C 1 * nab 1) (c := 4) (by norm_num) ?_
    rw [leib 0 _ _ _ _ c0 n0]; unfold T; rw [zz, zy]; module
  have o20 : sumOver n ν (T 2 0) = 0 := by
    refine turned 1 n ν (A := C 2 * nab 2) (c := 4) (by norm_num) ?_
    rw [leib 1 _ _ _ _ c1 n1]; unfold T; rw [zz, zy]; module
  have o01 : sumOver n ν (T 0 1) = 0 := by
    refine turned 2 n ν (A := C 0 * nab 0) (c := 4) (by norm_num) ?_
    rw [leib 2 _ _ _ _ c2 n2]; unfold T; rw [zz, zy]; module
  have e12 : sumOver n ν (T 2 2) = sumOver n ν (T 1 1) := by
    have h : sumOver n ν (T 2 2 + (-1:ℂ) • T 1 1) = 0 := by
      refine turned 0 n ν (A := C 1 * nab 2) (c := 2) t ?_
      rw [leib 0 _ _ _ _ c0 m0]; unfold T; rw [zz, mul_neg, zy]; module
    rw [sumOver_add, sumOver_smul] at h; linear_combination h
  have e20 : sumOver n ν (T 0 0) = sumOver n ν (T 2 2) := by
    have h : sumOver n ν (T 0 0 + (-1:ℂ) • T 2 2) = 0 := by
      refine turned 1 n ν (A := C 2 * nab 0) (c := 2) t ?_
      rw [leib 1 _ _ _ _ c1 m1]; unfold T; rw [zz, mul_neg, zy]; module
    rw [sumOver_add, sumOver_smul] at h; linear_combination h
  have all : sumOver n ν (T 0 0) + sumOver n ν (T 1 1) + sumOver n ν (T 2 2) = sumOver n ν dirac := by
    rw [← sumOver_add, ← sumOver_add, tr_T]
  have a0 : sumOver n ν (T 0 0) = sumOver n ν dirac / 3 := by linear_combination (1/3 : ℂ) * all + (1/3:ℂ) * e12 + (2/3:ℂ) * e20
  have a1 : sumOver n ν (T 1 1) = sumOver n ν dirac / 3 := by linear_combination (1/3 : ℂ) * all - (2/3:ℂ) * e12 - (1/3:ℂ) * e20
  have a2 : sumOver n ν (T 2 2) = sumOver n ν dirac / 3 := by linear_combination (1/3 : ℂ) * all + (1/3:ℂ) * e12 - (1/3:ℂ) * e20
  match i, j with
  | 0, 0 => exact a0
  | 1, 1 => exact a1
  | 2, 2 => exact a2
  | 0, 1 => exact o01
  | 1, 0 => exact (congrArg _ (sym 1 0)).trans o01
  | 1, 2 => exact o12
  | 2, 1 => exact (congrArg _ (sym 2 1)).trans o12
  | 2, 0 => exact o20
  | 0, 2 => exact (congrArg _ (sym 0 2)).trans o20
/-- The same for the whole layer with any weight that depends only on the frequency, so for every thermal state. -/
theorem weighted (n : ℕ) (w : ℝ → ℝ) (i j : Fin 3) :
    ∑ m, (w (omega ⟨n,m⟩) : ℂ) * inner ℂ (coreMode ⟨n,m⟩) (T i j (coreMode ⟨n,m⟩)) =
      if i = j then ((∑ m, w (omega ⟨n,m⟩) * omega ⟨n,m⟩ : ℝ) : ℂ) / 3 else 0 := by
  have group (A : Op) : ∑ m, (w (omega ⟨n,m⟩) : ℂ) * inner ℂ (coreMode ⟨n,m⟩) (A (coreMode ⟨n,m⟩)) =
      ∑ ν ∈ Finset.univ.image fun m => omega (⟨n,m⟩ : Mode), (w ν : ℂ) * sumOver n ν A := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.image fun m => omega (⟨n,m⟩ : Mode))
      (fun m _ => Finset.mem_image_of_mem _ (Finset.mem_univ m))]
    refine Finset.sum_congr rfl fun ν _ => ?_
    unfold sumOver shell
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun m hm => by rw [(Finset.mem_filter.mp hm).2]
  have en : ((∑ m, w (omega ⟨n,m⟩) * omega ⟨n,m⟩ : ℝ) : ℂ) =
      ∑ m, (w (omega ⟨n,m⟩) : ℂ) * inner ℂ (coreMode ⟨n,m⟩) (dirac (coreMode ⟨n,m⟩)) := by
    push_cast
    refine Finset.sum_congr rfl fun m _ => ?_
    have u : inner ℂ (coreMode ⟨n,m⟩) (coreMode ⟨n,m⟩) = (1:ℂ) := by
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (E := Spinor), orthonormal_coreMode.1]; simp
    rw [coreMode_frequency, inner_smul_right (𝕜 := ℂ) (E := Spinor), u, mul_one]
  rw [en, group, group]
  simp only [isotropic]
  split_ifs
  · rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by ring
  · simp

/-! The same at every point of space. -/
open PolynomialDensity PolynomialSymmetry MvPolynomial MeasureTheory
/-- The rotations of the three-sphere that leave the law's frame unchanged. -/
def right (c : Fin 3 → ℝ) : E →ₗ[ℝ] E :=
  let e := EuclideanSpace.equiv (Fin 4) ℝ
  e.symm.toLinearEquiv.toLinearMap.comp (({
    toFun := fun x => ![-(c 0*x 1) - c 1*x 2 - c 2*x 3, c 0*x 0 + c 1*x 3 - c 2*x 2, -(c 0*x 3) + c 1*x 0 + c 2*x 1, c 0*x 2 - c 1*x 1 + c 2*x 0]
    map_add' := by intro x y; ext i; fin_cases i <;> simp <;> ring
    map_smul' := by intro r x; ext i; fin_cases i <;> simp <;> ring } : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)).comp e.toLinearEquiv.toLinearMap)
theorem right_apply (c) (x : E) (i : Fin 4) : (right c x) i =
    (![-(c 0*x 1) - c 1*x 2 - c 2*x 3, c 0*x 0 + c 1*x 3 - c 2*x 2, -(c 0*x 3) + c 1*x 0 + c 2*x 1, c 0*x 2 - c 1*x 1 + c 2*x 0] : Fin 4 → ℝ) i := rfl
def unit3 (c : Fin 3 → ℝ) : Prop := c 0^2 + c 1^2 + c 2^2 = 1
theorem right_sq {c} (h : unit3 c) (x : E) : right c (right c x) = -x := by
  unfold unit3 at h
  ext i
  change right c (right c x) i = -(x i)
  rw [right_apply]
  simp only [right_apply]
  fin_cases i <;> simp
  · linear_combination (-x 0) * h
  · linear_combination (-x 1) * h
  · linear_combination (-x 2) * h
  · linear_combination (-x 3) * h
theorem norm4 (x : E) : ‖x‖^2 = x 0^2 + x 1^2 + x 2^2 + x 3^2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp
theorem right_norm {c} (h : unit3 c) (x : E) : ‖right c x‖ = ‖x‖ := by
  unfold unit3 at h
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm4, norm4]; simp only [right_apply]; simp
  linear_combination (x 0^2 + x 1^2 + x 2^2 + x 3^2) * h
theorem right_orth (c) (x : E) : inner ℝ x (right c x) = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_four]; simp only [right_apply]; simp; ring
theorem right_axis (c k) (x : E) : right c (axis k x) = axis k (right c x) := by
  ext i
  rw [right_apply, axis_apply]
  simp only [axis_apply, right_apply]
  fin_cases k <;> fin_cases i <;> simp [axisTable, roundX, roundY, roundZ] <;> ring
def field (T : E →ₗ[ℝ] E) : Derivation ℂ P P := ∑ i : Fin 4, ∑ j : Fin 4, (ambientCoeffs T i j • X j : P) • pderiv i
theorem field_apply (T : E →ₗ[ℝ] E) (p : P) : field T p = linearField (ambientCoeffs T) p := by
  change ((field T : P →ₗ[ℂ] P) p) = _
  simp only [field, Derivation.coe_sum_linearMap, LinearMap.sum_apply, Derivation.coeFn_coe, Derivation.smul_apply, smul_eq_mul, linearField,
    LinearMap.smul_apply, coordDeriv, LinearMap.coe_mk, AddHom.coe_mk, smul_mul_assoc]
theorem field_X (T : E →ₗ[ℝ] E) (i : Fin 4) : field T (X i) = ∑ j, ambientCoeffs T i j • X j := by
  rw [field_apply]
  simp only [linearField, LinearMap.sum_apply, LinearMap.smul_apply, coordDeriv, LinearMap.coe_mk, AddHom.coe_mk]
  calc _ = ∑ a : Fin 4, if a = i then (∑ b : Fin 4, ambientCoeffs T a b • X b) else 0 := by
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases ha : a = i
        · simp [ha, pderiv_X]
        · simp [ha, Ne.symm ha, pderiv_X]
    _ = _ := by simp
def Rs (c : Fin 3 → ℝ) : Scalar →ₗ[ℂ] Scalar := roundGenerator μ (right c) fun x _ => right_orth c x
abbrev res : P →ₗ[ℂ] Scalar := (evalL2 μ (roundCoord ℂ 4 1)).rangeRestrict
theorem comm_scalar (c k) (x : Scalar) : Rs c (axisD k x) = axisD k (Rs c x) := by
  obtain ⟨p, hp⟩ := x.property
  have hx : x = res p := Subtype.ext hp.symm
  have key : ⁅field (right c), field (axis k)⁆ = 0 := by
    apply MvPolynomial.derivation_ext
    intro i
    rw [Derivation.commutator_apply]
    simp only [field_X, map_sum, Derivation.map_smul, Derivation.zero_apply]
    have r (i j : Fin 4) : ambientCoeffs (right c) i j = ((right c (EuclideanSpace.single j 1)) i : ℂ) := rfl
    have a (i j : Fin 4) : ambientCoeffs (axis k) i j = (axisTable k (Pi.single j 1) i : ℂ) := rfl
    simp only [r, a, right_apply, Fin.sum_univ_four]
    fin_cases k <;> fin_cases i <;> simp [axisTable, roundX, roundY, roundZ, sub_eq_add_neg] <;> module
  rw [hx]; unfold Rs axisD
  rw [roundGenerator_eval, roundGenerator_eval, roundGenerator_eval, roundGenerator_eval, ← field_apply, ← field_apply, ← field_apply, ← field_apply]
  have := congrArg (fun D : Derivation ℂ P P => D p) key
  rw [Derivation.commutator_apply, Derivation.zero_apply, sub_eq_zero] at this
  rw [this]
def G (c : Fin 3 → ℝ) : Op := fromPair ((Rs c).prodMap (Rs c))
theorem unpack_G (c) (x : Spinor) : unpack (G c x) = (Rs c (unpack x).1, Rs c (unpack x).2) := by simp [G, fromPair]
theorem G_D (c k) : G c * D k = D k * G c := by
  ext x
  apply unpack.injective
  change unpack (G c (deriv k x)) = unpack (deriv k (G c x))
  rw [unpack_G, unpack_deriv, unpack_deriv, unpack_G]; simp only [comm_scalar]
theorem G_C (c k) : G c * C k = C k * G c := by
  ext x
  apply unpack.injective
  change unpack (G c (pauli _ x)) = unpack (pauli _ (G c x))
  rw [unpack_G, unpack_pauli, unpack_pauli, unpack_G]; simp only [map_add, map_smul]
theorem skewG {c} (h : unit3 c) (x y : Spinor) : inner ℂ (G c x) y = -inner ℂ x (G c y) := by
  have s (f g : Scalar) : inner ℂ (Rs c f) g = -inner ℂ f (Rs c g) :=
    quaternion_roundGenerator_skew _ (right_sq h) (right_norm h) (right_orth c) f g
  rw [spinor_inner, spinor_inner, unpack_G, unpack_G]; simp only [s]; ring
theorem G_layer {c} (h : unit3 c) {n : ℕ} {x : Spinor} (hx : x ∈ layer piece n) : G c x ∈ layer piece n := by
  let K : Op := Complex.I • G c
  have sym : LinearMap.IsSymmetric (𝕜 := ℂ) (E := Spinor) K := fun x y => by
    change inner ℂ (Complex.I • G c x) y = inner ℂ x (Complex.I • G c y)
    rw [inner_smul_left (𝕜 := ℂ) (E := Spinor), inner_smul_right (𝕜 := ℂ) (E := Spinor), skewG h, Complex.conj_I]; ring
  have inv : ∀ n x, x ∈ piece n → K x ∈ piece n := fun n x hx => by
    refine (piece n).smul_mem _ ((mem_piece n _).mpr ?_)
    obtain ⟨a, b⟩ := (mem_piece n x).mp hx
    rw [unpack_G]
    exact ⟨roundGenerator_preserves_corePiece μ _ _ n _ a, roundGenerator_preserves_corePiece μ _ _ n _ b⟩
  have h := (layer piece n).smul_mem (-Complex.I) (layer_preserves piece K sym inv n x hx)
  change -Complex.I • Complex.I • G c x ∈ _ at h
  rwa [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul] at h
theorem G_dirac (c) : G c * dirac = dirac * G c := by
  have m (k) : G c * (C k * D k) = (C k * D k) * G c := by rw [← mul_assoc, G_C, mul_assoc, G_D, mul_assoc]
  rw [dirac_eq]; simp only [mul_sub, mul_add, sub_mul, add_mul, m, mul_smul_comm, smul_mul_assoc, one_mul, mul_one]

/-- The value of a polynomial field at a point of the sphere. -/
def poly (u : Scalar) : P := Classical.choose u.property
theorem poly_eq (u : Scalar) : res (poly u) = u := Subtype.ext (Classical.choose_spec u.property)
def at_ (p : P) (y : E) : ℂ := MvPolynomial.eval (fun j => (y j : ℂ)) p
theorem same {p q : P} (h : res p = res q) {y : E} (hy : ‖y‖ = 1) : at_ p y = at_ q y := by
  have c : PolynomialDensity.eval (roundCoord ℂ 4 1) p = PolynomialDensity.eval (roundCoord ℂ 4 1) q :=
    (ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ) μ) (congrArg Subtype.val h)
  have := congrArg (fun f : C(Round 4 1, ℂ) => f ⟨y, mem_sphere_zero_iff_norm.mpr hy⟩) c
  simp only [eval_apply] at this
  exact this
def val (u : Scalar) (y : E) : ℂ := at_ (poly u) y
theorem val_add {y : E} (hy : ‖y‖ = 1) (u v : Scalar) : val (u+v) y = val u y + val v y := by
  have h : res (poly (u+v)) = res (poly u + poly v) := by rw [map_add, poly_eq, poly_eq, poly_eq]
  rw [val, same h hy]; exact map_add _ _ _
theorem val_smul {y : E} (hy : ‖y‖ = 1) (c : ℂ) (u : Scalar) : val (c • u) y = c * val u y := by
  have h : res (poly (c • u)) = res (c • poly u) := by rw [map_smul, poly_eq, poly_eq]
  rw [val, same h hy]; exact MvPolynomial.smul_eval _ _ _
/-- The great circle followed by one of these rotations. -/
def circle (c : Fin 3 → ℝ) (x : E) (t : ℝ) : E := Real.cos t • x + Real.sin t • right c x
theorem circle_norm {c} (h : unit3 c) {x : E} (hx : ‖x‖ = 1) (t) : ‖circle c x t‖ = 1 := by
  have a : ‖circle c x t‖^2 = 1 := by
    unfold circle
    rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right, right_orth, right_norm h, hx]
    simp only [mul_one, mul_zero, add_zero, Real.norm_eq_abs, sq_abs]; exact Real.cos_sq_add_sin_sq t
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [a, one_pow])
theorem circle_d {c} (h : unit3 c) (x : E) (t : ℝ) (i : Fin 4) :
    HasDerivAt (fun s => ((circle c x s i : ℝ) : ℂ)) ((right c (circle c x t) i : ℝ) : ℂ) t := by
  have e : right c (circle c x t) i = -Real.sin t * x i + Real.cos t * right c x i := by
    unfold circle; rw [map_add, map_smul, map_smul, right_sq h]
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]; ring
  rw [e]
  have d := ((Real.hasDerivAt_cos t).mul_const (x i)).fun_add ((Real.hasDerivAt_sin t).mul_const (right c x i))
  exact d.ofReal_comp
theorem val_d {c} (h : unit3 c) {x : E} (hx : ‖x‖ = 1) (u : Scalar) (t : ℝ) :
    HasDerivAt (fun s => val u (circle c x s)) (val (Rs c u) (circle c x t)) t := by
  have d := hasDerivAt_eval_curve (poly u) (circle_d h x t)
  refine d.congr_deriv ?_
  have r : Rs c u = res (linearField (ambientCoeffs (right c)) (poly u)) := by
    conv_lhs => rw [← poly_eq u]
    exact roundGenerator_eval μ _ _ _
  have e : val (Rs c u) (circle c x t) = at_ (linearField (ambientCoeffs (right c)) (poly u)) (circle c x t) :=
    same (by rw [poly_eq, r]) (circle_norm h hx t)
  rw [e, at_, linearField_eval]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  exact (ambientCoeffs_apply (right c) (circle c x t) i).symm
open scoped ComplexConjugate
/-- The mean of an operator over a full shell, read at one point. -/
def pair (x y : Spinor) (p : E) : ℂ := conj (val (unpack x).1 p) * val (unpack y).1 p + conj (val (unpack x).2 p) * val (unpack y).2 p
def here (n : ℕ) (ν : ℝ) (A : Op) (p : E) : ℂ := ∑ i ∈ shell n ν, pair (coreMode ⟨n,i⟩) (A (coreMode ⟨n,i⟩)) p
theorem val_sum {y : E} (hy : ‖y‖ = 1) {ι : Type} (s : Finset ι) (f : ι → Scalar) : val (∑ i ∈ s, f i) y = ∑ i ∈ s, val (f i) y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have := val_smul hy 0 (0 : Scalar)
    rw [zero_mul, smul_zero] at this; simpa using this
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, val_add hy, ih]
theorem pair_left {p : E} (hp : ‖p‖ = 1) {ι : Type} (s : Finset ι) (c : ι → ℂ) (f : ι → Spinor) (y : Spinor) :
    pair (∑ i ∈ s, c i • f i) y p = ∑ i ∈ s, conj (c i) * pair (f i) y p := by
  unfold pair
  rw [map_sum, Prod.fst_sum, Prod.snd_sum, val_sum hp, val_sum hp]
  simp only [map_smul, Prod.smul_fst, Prod.smul_snd, val_smul hp, map_sum, map_mul, Finset.sum_mul, mul_add, Finset.sum_add_distrib, mul_assoc]
theorem pair_right {p : E} (hp : ‖p‖ = 1) {ι : Type} (s : Finset ι) (c : ι → ℂ) (f : ι → Spinor) (y : Spinor) :
    pair y (∑ i ∈ s, c i • f i) p = ∑ i ∈ s, c i * pair y (f i) p := by
  unfold pair
  rw [map_sum, Prod.fst_sum, Prod.snd_sum, val_sum hp, val_sum hp]
  simp only [map_smul, Prod.smul_fst, Prod.smul_snd, val_smul hp, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring
theorem pair_d {c} (h : unit3 c) {x : E} (hx : ‖x‖ = 1) (u v : Spinor) (t : ℝ) :
    HasDerivAt (fun s => pair u v (circle c x s)) (pair (G c u) v (circle c x t) + pair u (G c v) (circle c x t)) t := by
  have cj (z : Scalar) : HasDerivAt (fun s => conj (val z (circle c x s))) (conj (val (Rs c z) (circle c x t))) t :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (val_d h hx z t)
  have a := (cj (unpack u).1).fun_mul (val_d h hx (unpack v).1 t)
  have b := (cj (unpack u).2).fun_mul (val_d h hx (unpack v).2 t)
  refine (a.fun_add b).congr_deriv ?_
  unfold pair
  rw [unpack_G, unpack_G]
  ring
theorem G_expand {c} (h : unit3 c) {n ν i} (hi : i ∈ shell n ν) : G c (coreMode ⟨n,i⟩) =
    ∑ l ∈ shell n ν, inner ℂ (coreMode ⟨n,l⟩) (G c (coreMode ⟨n,i⟩)) • coreMode ⟨n,l⟩ := by
  refine expand (G_layer h (Physics.Frequency.inLayer ⟨n,i⟩)) ?_
  have e := LinearMap.congr_fun (G_dirac c) (coreMode ⟨n,i⟩)
  change G c (dirac _) = dirac (G c _) at e
  rw [← e, coreMode_frequency, (Finset.mem_filter.mp hi).2, map_smul]
/-- Along the circle the mean of a full shell does not change. -/
theorem still {c} (h : unit3 c) {x : E} (hx : ‖x‖ = 1) (n ν) {A : Op} (com : G c * A = A * G c) (t : ℝ) :
    HasDerivAt (fun s => here n ν A (circle c x s)) 0 t := by
  have d := HasDerivAt.fun_sum (u := shell n ν) fun i _ => pair_d h hx (coreMode ⟨n,i⟩) (A (coreMode ⟨n,i⟩)) t
  refine d.congr_deriv ?_
  have hp := circle_norm h hx t
  generalize circle c x t = p at hp
  rw [Finset.sum_add_distrib]
  have l (i) (hi : i ∈ shell n ν) : pair (G c (coreMode ⟨n,i⟩)) (A (coreMode ⟨n,i⟩)) p =
      ∑ l ∈ shell n ν, -(inner ℂ (coreMode ⟨n,i⟩) (G c (coreMode ⟨n,l⟩)) * pair (coreMode ⟨n,l⟩) (A (coreMode ⟨n,i⟩)) p) := by
    conv_lhs => rw [G_expand h hi]
    rw [pair_left hp]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [inner_conj_symm (𝕜 := ℂ) (E := Spinor), skewG h]; ring
  have r (i) (hi : i ∈ shell n ν) : pair (coreMode ⟨n,i⟩) (G c (A (coreMode ⟨n,i⟩))) p =
      ∑ l ∈ shell n ν, inner ℂ (coreMode ⟨n,l⟩) (G c (coreMode ⟨n,i⟩)) * pair (coreMode ⟨n,i⟩) (A (coreMode ⟨n,l⟩)) p := by
    have e := LinearMap.congr_fun com (coreMode ⟨n,i⟩)
    change G c (A _) = A (G c _) at e
    rw [e]
    conv_lhs => rw [G_expand h hi]
    rw [map_sum]; simp only [map_smul]; exact pair_right hp _ _ _ _
  rw [Finset.sum_congr rfl l, Finset.sum_congr rfl r, Finset.sum_comm (s := shell n ν) (t := shell n ν), ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun l _ => by ring
/-- Any two points of space are joined by such a circle. -/
theorem join {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : ∃ c, unit3 c ∧ ∃ t, circle c x t = y := by
  have nx := norm4 x; have ny := norm4 y; rw [hx] at nx; rw [hy] at ny
  let d : ℝ := x 0*y 0 + x 1*y 1 + x 2*y 2 + x 3*y 3
  let a0 : ℝ := -(x 1*y 0) + x 0*y 1 - x 3*y 2 + x 2*y 3
  let a1 : ℝ := -(x 2*y 0) + x 3*y 1 + x 0*y 2 - x 1*y 3
  let a2 : ℝ := -(x 3*y 0) - x 2*y 1 + x 1*y 2 + x 0*y 3
  have tot : d^2 + (a0^2+a1^2+a2^2) = 1 := by
    have : d^2 + (a0^2+a1^2+a2^2) = (x 0^2+x 1^2+x 2^2+x 3^2)*(y 0^2+y 1^2+y 2^2+y 3^2) := by
      change (x 0*y 0 + x 1*y 1 + x 2*y 2 + x 3*y 3)^2 + ((-(x 1*y 0) + x 0*y 1 - x 3*y 2 + x 2*y 3)^2 +
        (-(x 2*y 0) + x 3*y 1 + x 0*y 2 - x 1*y 3)^2 + (-(x 3*y 0) - x 2*y 1 + x 1*y 2 + x 0*y 3)^2) = _
      ring
    rw [this, ← nx, ← ny]; norm_num
  let s := Real.sqrt (a0^2+a1^2+a2^2)
  have s2 : s^2 = a0^2+a1^2+a2^2 := Real.sq_sqrt (by positivity)
  obtain ⟨c, hc, h0, h1, h2⟩ : ∃ c : Fin 3 → ℝ, unit3 c ∧ s*c 0 = a0 ∧ s*c 1 = a1 ∧ s*c 2 = a2 := by
    by_cases hs : s = 0
    · have z : a0^2+a1^2+a2^2 = 0 := by rw [← s2, hs]; norm_num
      have z0 : a0 = 0 := by nlinarith [sq_nonneg a0, sq_nonneg a1, sq_nonneg a2]
      have z1 : a1 = 0 := by nlinarith [sq_nonneg a0, sq_nonneg a1, sq_nonneg a2]
      have z2 : a2 = 0 := by nlinarith [sq_nonneg a0, sq_nonneg a1, sq_nonneg a2]
      exact ⟨![1,0,0], by simp [unit3], by rw [hs, z0, zero_mul], by rw [hs, z1, zero_mul], by rw [hs, z2, zero_mul]⟩
    · refine ⟨![a0/s, a1/s, a2/s], ?_, ?_, ?_, ?_⟩
      · change (a0/s)^2 + (a1/s)^2 + (a2/s)^2 = 1
        field_simp; exact s2.symm
      all_goals simp; field_simp
  let z : ℂ := ⟨d, s⟩
  have nz : ‖z‖ = 1 := by
    have : ‖z‖^2 = 1 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_mk, ← tot, ← s2]; ring
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [this, one_pow])
  have co : Real.cos z.arg = d := by have := Complex.norm_mul_cos_arg z; rwa [nz, one_mul] at this
  have si : Real.sin z.arg = s := by have := Complex.norm_mul_sin_arg z; rwa [nz, one_mul] at this
  refine ⟨c, hc, z.arg, ?_⟩
  ext i
  change Real.cos z.arg * x i + Real.sin z.arg * right c x i = y i
  rw [co, si, right_apply]
  have e : ∀ k : Fin 4, y k = y k * (x 0^2+x 1^2+x 2^2+x 3^2) := fun k => by rw [← nx]; ring
  fin_cases i <;> simp <;> [rw [e 0]; rw [e 1]; rw [e 2]; rw [e 3]]
  · linear_combination (exp := 1) (-x 1)*h0 - x 2*h1 - x 3*h2
  · linear_combination (exp := 1) (x 0)*h0 + x 3*h1 - x 2*h2
  · linear_combination (exp := 1) (-x 3)*h0 + x 0*h1 + x 1*h2
  · linear_combination (exp := 1) (x 2)*h0 - x 1*h1 + x 0*h2
/-- The mean energy, flow and stress of a full shell are the same at every point of space. -/
theorem uniform (n ν) {A : Op} (com : ∀ c, G c * A = A * G c) {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    here n ν A x = here n ν A y := by
  obtain ⟨c, hc, t, e⟩ := join hx hy
  have k := is_const_of_deriv_eq_zero (fun s => (still hc hx n ν (com c) s).differentiableAt)
    (fun s => (still hc hx n ν (com c) s).deriv) 0 t
  rw [e] at k
  rw [← k]; congr 1; simp [circle]
theorem G_T (c i j) : G c * T i j = T i j * G c := by
  have n (k) : G c * nab k = nab k * G c := by unfold nab; rw [mul_add, add_mul, G_D, mul_smul_comm, smul_mul_assoc, G_C]
  have m (i j) : G c * (C i * nab j) = (C i * nab j) * G c := by rw [← mul_assoc, G_C, mul_assoc, n, mul_assoc]
  unfold T; rw [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, m, m]
/-- The mean over all of space is the integral of its values at the points. -/
theorem total (x y : Spinor) : inner ℂ x y = ∫ p : Round 4 1, pair x y p.val ∂μ := by
  have one (u v : Scalar) : inner ℂ u v = ∫ p : Round 4 1, conj (val u p.val) * val v p.val ∂μ := by
    have eu : (u : Lp ℂ 2 μ) = ContinuousMap.toLp 2 μ ℂ (PolynomialDensity.eval (roundCoord ℂ 4 1) (poly u)) := (Classical.choose_spec u.property).symm
    have ev : (v : Lp ℂ 2 μ) = ContinuousMap.toLp 2 μ ℂ (PolynomialDensity.eval (roundCoord ℂ 4 1) (poly v)) := (Classical.choose_spec v.property).symm
    change inner ℂ (u : Lp ℂ 2 μ) (v : Lp ℂ 2 μ) = _
    rw [eu, ev, ContinuousMap.inner_toLp]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    dsimp only
    rw [eval_apply, eval_apply, mul_comm]; rfl
  have int (u v : Scalar) : Integrable (fun p : Round 4 1 => conj (val u p.val) * val v p.val) μ := by
    have c (z : Scalar) : Continuous fun p : Round 4 1 => val z p.val := by
      have : (fun p : Round 4 1 => val z p.val) = PolynomialDensity.eval (roundCoord ℂ 4 1) (poly z) := by
        funext p; rw [eval_apply]; rfl
      rw [this]; exact ContinuousMap.continuous _
    exact ((Complex.continuous_conj.comp (c u)).mul (c v)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [spinor_inner, one, one, ← integral_add (int _ _) (int _ _)]; rfl
theorem spread (n ν) {A : Op} (com : ∀ c, G c * A = A * G c) {x : E} (hx : ‖x‖ = 1) :
    sumOver n ν A = (μ.real Set.univ : ℂ) * here n ν A x := by
  have c (p : Round 4 1) : here n ν A p.val = here n ν A x := uniform n ν com (mem_sphere_zero_iff_norm.mp p.property) hx
  have int (i) : Integrable (fun p : Round 4 1 => pair (coreMode ⟨n,i⟩) (A (coreMode ⟨n,i⟩)) p.val) μ := by
    have c (z : Scalar) : Continuous fun p : Round 4 1 => val z p.val := by
      have : (fun p : Round 4 1 => val z p.val) = PolynomialDensity.eval (roundCoord ℂ 4 1) (poly z) := by
        funext p; rw [eval_apply]; rfl
      rw [this]; exact ContinuousMap.continuous _
    have k : Continuous (fun p : Round 4 1 => pair (coreMode ⟨n,i⟩) (A (coreMode ⟨n,i⟩)) p.val) :=
      ((Complex.continuous_conj.comp (c _)).mul (c _)).add ((Complex.continuous_conj.comp (c _)).mul (c _))
    exact k.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold sumOver
  simp only [total]
  rw [← integral_finsetSum _ fun i _ => int i]
  have : (fun p : Round 4 1 => ∑ i ∈ shell n ν, pair (coreMode ⟨n,i⟩) (A (coreMode ⟨n,i⟩)) p.val) = fun _ => here n ν A x := funext c
  rw [this, integral_const, Complex.real_smul]
/-- At every point of space a full shell pushes equally in every direction, by a third of its energy there. -/
theorem everywhere (n ν i j) {x : E} (hx : ‖x‖ = 1) :
    here n ν (T i j) x = if i = j then here n ν dirac x / 3 else 0 := by
  have v : (μ.real Set.univ : ℂ) ≠ 0 := by
    have : 0 < μ.real Set.univ := ENNReal.toReal_pos (isOpen_univ.measure_pos μ ⟨⟨x, mem_sphere_zero_iff_norm.mpr hx⟩, trivial⟩).ne' (measure_ne_top μ _)
    exact_mod_cast this.ne'
  apply mul_left_cancel₀ v
  rw [← spread n ν (fun c => G_T c i j) hx, isotropic, spread n ν G_dirac hx]
  split_ifs <;> ring

end
end Physics.WarmField
