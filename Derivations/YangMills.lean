module

public import Physics.Spinor.Weyl

@[expose] public section

/-! A homogeneous Yang–Mills sector of the round Weyl frame, Aᵢ = a γᵢ in temporal gauge. The
spatial bracket of the frame is [Xⱼ,Xₖ] = 2 Xᵢ in cyclic order, so on spatially constant
coefficients the magnetic curvature is [Aⱼ,Aₖ] - 2 Aᵢ, and the covariant curl includes both
connection terms. Among the static solutions of the form a γᵢ the spin lift is the only one with
nonzero curvature. -/
namespace Physics.RoundGauge
open FieldTheory.Vacuum FieldTheory.Vacuum.Geometry
open ConcreteWeyl WeylBridge
open scoped Matrix
noncomputable section

abbrev M := Matrix (Fin 2) (Fin 2) ℂ
abbrev Triple := Fin 3 → M

def frame (a : ℂ) : Triple := fun i => a • clifford i

def spin : Triple := fun i => leftLift 1 0 (s i)

def bracket (x y : M) := x*y - y*x
def cross (A B : Triple) (i : Fin 3) := bracket (A (i+1)) (B (i+2))
def magnetic (A : Triple) : Triple := fun i => cross A A i - (2:ℂ) • A i

def covCurl (A B : Triple) : Triple :=
  fun i => cross A B i + cross B A i - (2:ℂ) • B i

def gauss (A V : Triple) := ∑ i, bracket (A i) (V i)

/-- V and W are the first two temporal derivatives of A. -/
def vacuum (A V W : Triple) : Prop :=
  gauss A V = 0 ∧ W + covCurl A (magnetic A) = 0

theorem actual : spin = frame (1/2) := by
  funext i
  simp only [spin, leftLift_space, KoszulFrame.lift_half_clifford, smul_smul,
    zero_div, zero_smul, add_zero]
  change ((1:ℂ)/8*4) • clifford i = (1/2 : ℂ) • clifford i
  norm_num

theorem special (i : Fin 3) : (spin i)ᴴ = -spin i ∧ (spin i).trace = 0 := by
  rw [actual]
  constructor
  · ext j k
    simp [frame, Matrix.conjTranspose_apply, clifford_skew]
  · fin_cases i <;> simp [frame, Matrix.trace, Matrix.diag, Fin.sum_univ_two,
      clifford,spinA,spinB,spinC]

private theorem cyclic (i : Fin 3) :
    bracket (clifford (i+1)) (clifford (i+2)) = (2:ℂ) • clifford i := by
  obtain ⟨_,_,_,ab,bc,ca,ba,cb,ac⟩ := spin_clifford_table
  fin_cases i <;> simp [bracket,clifford,ab,bc,ca,ba,cb,ac,
    show (1:Fin 3)+2=0 by decide,show (2:Fin 3)+1=0 by decide,
    show (2:Fin 3)+2=1 by decide, two_smul,sub_neg_eq_add]

theorem cross_frame (a b : ℂ) (i : Fin 3) :
    cross (frame a) (frame b) i = (2*a*b) • clifford i := by
  unfold cross frame
  have e := cyclic i
  unfold bracket at *
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_comm b a, ← smul_sub, e]
  module

theorem curvature (a : ℂ) : magnetic (frame a) = frame (2*a*(a-1)) := by
  funext i
  rw [magnetic, cross_frame]
  unfold frame
  module

theorem curl_frame (a b : ℂ) : covCurl (frame a) (frame b) = frame ((4*a-2)*b) := by
  funext i
  rw [covCurl, cross_frame, cross_frame]
  unfold frame
  module

private theorem frame_zero (a : ℂ) : frame a = 0 ↔ a = 0 := by
  constructor
  · intro h
    simpa [frame,clifford,spinB] using congrArg (fun f : Triple => f 1 0 1) h
  · rintro rfl
    funext i; simp [frame]

theorem constraint (a v : ℂ) : gauss (frame a) (frame v) = 0 := by
  unfold gauss
  apply Finset.sum_eq_zero
  intro i _
  simp [bracket,frame,smul_smul,mul_comm v a]

theorem reduction (a v w : ℂ) :
    vacuum (frame a) (frame v) (frame w) ↔ w + 4*a*(a-1)*(2*a-1) = 0 := by
  rw [vacuum, and_iff_right (constraint a v), curvature, curl_frame]
  have e (x y : ℂ) : frame x + frame y = frame (x+y) := by
    funext i; simp [frame,add_smul]
  rw [e, frame_zero, show (4*a-2)*(2*a*(a-1)) = 4*a*(a-1)*(2*a-1) by ring]

theorem static (a : ℂ) :
    vacuum (frame a) 0 0 ↔ a = 0 ∨ a = 1 ∨ a = 1/2 := by
  rw [← (frame_zero 0).mpr rfl, reduction]
  have e : 2*a-1 = 0 ↔ a = 1/2 := by
    constructor
    · intro h; linear_combination h/2
    · intro h; linear_combination 2*h
  simp [mul_eq_zero,sub_eq_zero, show 2*a = 1 ↔ a = 1/2 by rwa [← sub_eq_zero], or_assoc]

theorem distinguished (a : ℂ) :
    vacuum (frame a) 0 0 ∧ magnetic (frame a) ≠ 0 ↔ frame a = spin := by
  have inj : Function.Injective frame := by
    intro x y h
    simpa [frame,clifford,spinB] using congrArg (fun f : Triple => f 1 0 1) h
  rw [static,curvature,Ne,frame_zero,actual,inj.eq_iff]
  constructor
  · rintro ⟨h,ne⟩
    rcases h with rfl|rfl|h
    · exact (ne (by ring)).elim
    · exact (ne (by ring)).elim
    · exact h
  · rintro rfl
    exact ⟨Or.inr (Or.inr rfl),by norm_num⟩

/-- The covariant Laplacian on spatially constant doublets. -/
def lap (A : Triple) : M := ∑ i, A i * A i

theorem lap_frame (a : ℂ) : lap (frame a) = (-3*a^2) • (1:M) := by
  obtain ⟨aa,bb,cc,_⟩ := spin_clifford_table
  simp only [lap, Fin.sum_univ_three,frame,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  simp [clifford,aa,bb,cc]; module

/-- A test doublet on the spin background. The static unit-norm field equation
for a quartic potential fixes only the sum of the two coefficients. -/
theorem unit_probe (μ quartic : ℂ) :
    -lap spin + (μ+quartic) • (1:M) = 0 ↔ μ+quartic = -3/4 := by
  rw [actual,lap_frame,← neg_smul,← add_smul,smul_eq_zero,or_iff_left one_ne_zero]
  constructor <;> intro h <;> linear_combination h

end
end Physics.RoundGauge
