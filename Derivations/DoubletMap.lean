module

public import Derivations.MassivePair

@[expose] public section

/-! `insert A z` is the Kronecker product of a column map `A` with the event chart of the doublet
`z`. When `Aᴴ * A = 2`, the relative product `(insert A EightPulse.origin)ᴴ * insert A z` recovers
`z` (`recover`), while the diagonal Gram matrix `(insert A z)ᴴ * insert A z` depends only on
`Higgs.size z` (`forget`). -/
namespace Physics.DoubletMap
noncomputable section
open Gauge (Pair Two unitPoint)
open SignedMass
open Pairing (Input Output)
open scoped Matrix Kronecker
set_option maxHeartbeats 1300000

abbrev Map := Matrix (Output × Fin 2) (Input × Fin 2) ℂ
abbrev Square := Matrix (Input × Fin 2) (Input × Fin 2) ℂ

def Q (z : Pair) := EightEvent.chart 1 z
def insert (A : V) (z : Pair) : Map := A ⊗ₖ Q z

theorem composition (z w : Pair) : Q (SpinOrbit.rotate z w) = Q z * Q w := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Q,EightEvent.chart,SpinOrbit.rotate,Affine.mate,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

theorem origin : Q EightPulse.origin = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Q,EightEvent.chart,EightPulse.origin]

theorem real (c : ℝ) (z : Pair) : Q (c • z) = (c:ℂ) • Q z := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Q,EightEvent.chart,Complex.real_smul]

theorem phase (A : V) (c : ℂ) (z : Pair) :
    insert A (c • z) = insert A z *
      ((1:F) ⊗ₖ Matrix.diagonal ![c,star c]) := by
  have e : Q (c • z) = Q z * Matrix.diagonal ![c,star c] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Q,EightEvent.chart,Matrix.mul_diagonal] <;> ring
  rw [insert,insert,e,← Matrix.mul_kronecker_mul,Matrix.mul_one]

theorem gram (z : Pair) : (Q z)ᴴ * Q z = (Higgs.size z:ℂ) • (1:Two) := by
  have e : (Higgs.size z:ℂ) = z 0 * star (z 0) + z 1 * star (z 1) := by
    rw [Higgs.size,Complex.ofReal_add,Complex.star_def,Complex.mul_conj,Complex.mul_conj]
  rw [e]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Q,EightEvent.chart,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

/-- A real homogeneous extension takes the value A
⊗ I at the pole and intertwines the spin rotations
with their action on the second tensor factor. -/
def Extends (A : V) (Y : Pair → Map) : Prop :=
  Y EightPulse.origin = A ⊗ₖ (1:Two) ∧
  (∀ c : ℝ, ∀ z, Y (c • z) = (c:ℂ) • Y z) ∧
  ∀ z, unitPoint z → ∀ w, Y (SpinOrbit.rotate z w) =
    ((1 : Matrix Output Output ℂ) ⊗ₖ Q z) * Y w

private theorem polar (z : Pair) : ∃ r : ℝ, ∃ w, unitPoint w ∧ z = r • w := by
  have pos : 0 ≤ Higgs.size z := add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  rcases pos.eq_or_lt with zero | p
  · have a := Complex.normSq_nonneg (z 0)
    have b := Complex.normSq_nonneg (z 1)
    unfold Higgs.size at zero
    refine ⟨0,EightPulse.origin,determination.{0,0}.tomography.points.1,?_⟩
    rw [zero_smul]
    funext i
    fin_cases i <;> change _ = (0:ℂ) <;> apply Complex.normSq_eq_zero.mp <;> dsimp <;> linarith
  let r := Real.sqrt (Higgs.size z)
  have nr : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 p).ne'
  have sq : (r:ℂ)^2 = (Higgs.size z:ℂ) := by exact_mod_cast Real.sq_sqrt pos
  refine ⟨r,(fun i => z i / r),?_,?_⟩
  · simp only [unitPoint,Fin.sum_univ_two,Complex.star_def,map_div₀,Complex.conj_ofReal]
    field_simp
    simp only [sq,Higgs.size,Complex.ofReal_add,Complex.mul_conj]
  · funext i
    simp [Complex.real_smul]
    field_simp

theorem unique (A : V) (Y : Pair → Map) : Extends A Y ↔ Y = insert A := by
  constructor
  · rintro ⟨p,h,g⟩
    funext z
    obtain ⟨r,w,hw,rfl⟩ := polar z
    have e : SpinOrbit.rotate w EightPulse.origin = w := by
      simp [SpinOrbit.rotate,EightPulse.origin]
    have t := g w hw EightPulse.origin
    rw [e,p,← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one] at t
    rw [h,t,insert,real,Matrix.kronecker_smul]
  · rintro rfl
    refine ⟨by rw [insert,origin],?_,?_⟩
    · intro c z
      rw [insert,insert,real,Matrix.kronecker_smul]
    intro z _ w
    rw [insert,insert,composition,← Matrix.mul_kronecker_mul,Matrix.one_mul]

variable {A : V} (h : Aᴴ * A = (2:ℂ) • (1:F))
include h

theorem product (z w : Pair) :
    (insert A z)ᴴ * insert A w = (2:ℂ) • ((1:F) ⊗ₖ ((Q z)ᴴ * Q w)) := by
  rw [insert,insert,Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,h,
    Matrix.smul_kronecker]

theorem diagonal (z : Pair) :
    (insert A z)ᴴ * insert A z = (2*(Higgs.size z:ℂ)) • (1:Square) := by
  rw [product h,gram,Matrix.kronecker_smul,Matrix.one_kronecker_one,smul_smul]

theorem recover (z : Pair) (i : Fin 2) (a : Input) :
    ((insert A EightPulse.origin)ᴴ * insert A z) (a,i) (a,0) / 2 = z i := by
  rw [product h,origin,Matrix.conjTranspose_one,Matrix.one_mul]
  fin_cases i <;> simp [Q,EightEvent.chart]

theorem forget (z w : Pair) :
    (insert A z)ᴴ * insert A z = (insert A w)ᴴ * insert A w ↔ Higgs.size z = Higgs.size w := by
  rw [diagonal h,diagonal h,smul_left_inj (one_ne_zero : (1:Square) ≠ 0),
    mul_right_inj' (by norm_num : (2:ℂ) ≠ 0),Complex.ofReal_inj]

theorem quartic (z : Pair) :
    ((insert A z)ᴴ * insert A z - (2:ℂ) • (1:Square))^2 =
    (16*(BeforeProjection.energy z:ℂ)) • (1:Square) := by
  rw [diagonal h,← sub_smul,pow_two,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,smul_smul]
  congr 1
  unfold BeforeProjection.energy
  push_cast
  ring

omit h in
theorem actual {L : Type*} {G : Type*} {S : Foundation.Root.Consequence L G}
    {y : (ℝ → Trial) × AllScales} (r : Entailment.run S y) (H : ℝ)
    {i j : Fin 3} (ne : i ≠ j) :
    (paired i j 2)ᴴ * paired i j 2 = (2:ℂ) • (1:F) := by
  obtain ⟨_,⟨_,_,_,_,all⟩,_⟩ := SignedMass.fromRun r H
  exact (all i j ne).2.2.2.2.2.2.1

end
end Physics.DoubletMap
