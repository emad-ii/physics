module

public import Limits.ThreeLinks

@[expose] public section

/- Quadratic forms on the two repeated triplets and the middle doublet
of the eight-dimensional current kernel. -/
namespace Physics.CurrentPurity
noncomputable section
open EightCurrent Matrix
open scoped ComplexOrder
open EventPairs (Signal)
open Complex (I)
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 140000


abbrev V := Fin 3 → ℂ
abbrev B := Fin 2 → ℂ
def assemble8 (a : V) (b : B) (c : V) : Signal :=
  ![a 0,a 1,a 2,b 0,b 1,c 0,c 1,c 2]

variable {n : ℕ}
def amp (x y : Fin n → ℂ) := star x ⬝ᵥ y
def size (x : Fin n → ℂ) := (amp x x).re
def outer (x : Fin n → ℂ) := vecMulVec x (star x)
def form (M : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) := amp x (M *ᵥ x)
def expectation (M : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) := (form M x).re

theorem re_of_nonneg {z : ℂ} (p : 0 ≤ z) : (z.re:ℂ) = z :=
  Complex.ext rfl (Complex.nonneg_iff.mp p).2

theorem size_cast (x : Fin n → ℂ) : amp x x = (size x : ℂ) :=
  (re_of_nonneg (dotProduct_star_self_nonneg _)).symm

theorem size_nn (x : Fin n → ℂ) : 0 ≤ size x :=
  (Complex.nonneg_iff.mp (dotProduct_star_self_nonneg _)).1

theorem outer_mul (v x : Fin n → ℂ) : outer v *ᵥ x = amp v x • v := by
  rw [outer,vecMulVec_mulVec]
  funext i
  exact mul_comm _ _

theorem outer_form (v x : Fin n → ℂ) :
    form (outer v) x = (Complex.normSq (amp v x) : ℂ) := by
  unfold form
  rw [outer_mul]
  change star x ⬝ᵥ (amp v x • v) = _
  rw [dotProduct_smul,smul_eq_mul,Matrix.star_dotProduct x v]
  exact Complex.mul_conj _

theorem amp_smul (x y : Fin n → ℂ) (k : ℂ) : amp x (k • y) = k * amp x y :=
  dotProduct_smul ..

theorem form_smul (M : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) (k : ℂ) :
    form M (k • x) = (Complex.normSq k : ℂ) * form M x := by
  unfold form amp
  rw [Matrix.mulVec_smul,star_smul,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,smul_eq_mul,←mul_assoc,Complex.star_def,←Complex.normSq_eq_conj_mul_self]

theorem form_real (M : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) (k : ℝ) :
    expectation M ((k:ℂ) • x) = k^2 * expectation M x := by
  rw [expectation,form_smul,Complex.normSq_ofReal,Complex.re_ofReal_mul,expectation,sq]

theorem amp_blocks (a x : V) (b y : B) (c z : V) :
    amp (assemble8 a b c) (assemble8 x y z) = amp a x + amp b y + amp c z := by
  simp [amp,assemble8,dotProduct,Fin.sum_univ_succ]
  ring

theorem K_blocks (D : Three) (x : V) (y : B) (z : V) :
    K D *ᵥ assemble8 x y z = assemble8 (D *ᵥ x) (low D *ᵥ y) (D *ᵥ z) := by
  funext i
  fin_cases i <;> simp [K,assemble8,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]

theorem K_form (D : Three) (x : V) (y : B) (z : V) :
    form (K D) (assemble8 x y z) = form D x + form (low D) y + form D z := by
  rw [form,K_blocks,amp_blocks];rfl

theorem perturbed (a : V) (b : B) (c : V) (D : Three)
    (x : V) (y : B) (z : V) :
    form (outer (assemble8 a b c) + K D) (assemble8 x y z) =
      (Complex.normSq (amp a x + amp b y + amp c z) : ℂ) +
        (form D x + form (low D) y + form D z) := by
  have h (M N : Eight) (v : Signal) : form (M+N) v = form M v + form N v := by
    simp [form,amp,Matrix.add_mulVec,dotProduct_add]
  rw [h,outer_form,amp_blocks,K_form]

variable {a c : V} {b : B} {D : Three}

theorem test (p : (outer (assemble8 a b c) + K D).PosSemidef) (x : V) (y : B) (z : V) :
    0 ≤ Complex.normSq (amp a x + amp b y + amp c z) +
        (expectation D x + expectation (low D) y + expectation D z) := by
  have h : 0 ≤ form (outer (assemble8 a b c) + K D) (assemble8 x y z) :=
    p.dotProduct_mulVec_nonneg _
  rw [perturbed,Complex.nonneg_iff] at h
  simpa only [expectation,Complex.add_re,Complex.ofReal_re] using h.1

theorem middle_trace (D : Three) : (low D).trace = -2*D.trace := by
  simp [low,Matrix.trace_fin_two]
  ring

end
end Physics.CurrentPurity
