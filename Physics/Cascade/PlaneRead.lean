module

public import Physics.Frame.Configuration

@[expose] public section

namespace Physics.PlaneRead
noncomputable section
open FieldTheory.Vacuum.Geometry FieldTheory.Vacuum.ConcreteWeyl
open FieldTheory.Vacuum.PolynomialSymmetry FieldTheory.Vacuum.PolynomialDensity
open Dynamics.SolutionLaw
open scoped Matrix

abbrev V := Fin 4 → ℝ
abbrev M := Matrix (Fin 4) (Fin 4) ℝ

/-- Use only the skew spatial blocks of slots (0,1), (0,2), (0,3). -/
def trim (P : Single.Planes) (a : Fin 3) : M := fun i j =>
  (P 0 a.succ i.succ j.succ - P 0 a.succ j.succ i.succ) / 2

def nxt (a : Fin 3) : Fin 3 := ![1,2,0] a

/-- Cyclic commutator of the other two ordered planes. -/
def B (P : Single.Planes) (a : Fin 3) : M :=
  trim P (nxt a) * trim P (nxt (nxt a)) - trim P (nxt (nxt a)) * trim P (nxt a)

/-- The left block determines both the moving frame and the Clifford action. -/
def H (P : Single.Planes) (a : Fin 3) : M := trim P a + B P a

private theorem trim_skew (P : Single.Planes) (a : Fin 3) :
    (trim P a)ᵀ = -(trim P a) := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, trim]
  ring

private theorem H_skew (P : Single.Planes) (a : Fin 3) :
    (H P a)ᵀ = -(H P a) := by
  simp only [H, B, Matrix.transpose_add, Matrix.transpose_sub,
    Matrix.transpose_mul, trim_skew, neg_mul_neg]
  abel

theorem entry (a : Fin 3) (x : V) (i : Fin 4) :
    (trim Single.standard a *ᵥ x) i =
      (if i = 0 then x a.succ else 0) - (if i = a.succ then x 0 else 0) := by
  have t (j : Fin 4) : trim Single.standard a i j =
      (if i = 0 ∧ j = a.succ then (1 : ℝ) else 0) -
      (if i = a.succ ∧ j = 0 then (1 : ℝ) else 0) := by
    simp only [trim, Single.standardEntry, and_comm]
    ring
  simp only [Matrix.mulVec, dotProduct, t]
  by_cases hi : i = 0 <;> by_cases hj : i = a.succ <;>
    simp [hi, hj, Ne.symm (Fin.succ_ne_zero a), ite_mul, Finset.sum_ite_eq']

private theorem axes (a : Fin 3) (x : V) :
    H Single.standard a *ᵥ x = -axisTable a x := by
  simp only [H, B, Matrix.add_mulVec, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec]
  funext i
  simp only [Pi.add_apply, Pi.sub_apply, entry]
  fin_cases a <;> fin_cases i <;>
    norm_num [nxt, axisTable, roundX, roundY, roundZ]

/-- Complex columns of the left chart, read on the real representatives of the two complex basis vectors. -/
def columns (T : M) : Matrix (Fin 2) (Fin 2) ℂ := fun i j =>
  let x := T *ᵥ (if j = 0 then ![1,0,0,0] else ![0,0,1,0])
  ![(⟨x 0,-x 1⟩ : ℂ),(⟨x 2,-x 3⟩ : ℂ)] i

def symbol (P : Single.Planes) (a : Fin 3) := columns (H P a)
def phaseRead (P : Single.Planes) : ℂ := columns (trim P 0 - B P 0) 0 0

private theorem symbol_eq (a : Fin 3) : symbol Single.standard a = clifford a := by
  ext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [symbol, columns, axes, axisTable, roundX, roundY, roundZ, clifford, spinA, spinB, spinC]

private theorem phaseRead_eq : phaseRead Single.standard = Complex.I := by
  apply Complex.ext <;>
    simp [phaseRead, columns, B, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, entry, nxt]

/-- The opposite sign is used on the coordinate vector field. -/
def frame (P : Single.Planes) (a : Fin 3) : E →ₗ[ℝ] E :=
  let e := EuclideanSpace.equiv (Fin 4) ℝ
  e.symm.toLinearEquiv.toLinearMap.comp
    ((Matrix.toLin' (-H P a)).comp e.toLinearEquiv.toLinearMap)

private theorem frame_eq (a : Fin 3) : frame Single.standard a = axis a := by
  apply LinearMap.ext
  intro x
  ext i
  change ((-H Single.standard a) *ᵥ (fun k => x k)) i = axis a x i
  rw [Matrix.neg_mulVec, axes, neg_neg, axis_apply]

/-- Tangency holds for arbitrary planes P, with no use of the
three standard rotations. -/
theorem tangent (P : Single.Planes) (a : Fin 3) (x : E) :
    inner ℝ x (frame P a x) = 0 := by
  let N := -H P a
  let v : V := fun i => x i
  have sk : Nᵀ = -N := by simp only [N, Matrix.transpose_neg, H_skew]
  have h := Matrix.dotProduct_transpose_mulVec N v v
  rw [sk, Matrix.neg_mulVec, dotProduct_neg] at h
  simp only [PiLp.inner_apply, RCLike.inner_apply]
  change (N *ᵥ v) ⬝ᵥ v = 0
  rw [dotProduct_comm]
  linarith

def scalarDerivative (P : Single.Planes) (a : Fin 3) : Scalar →ₗ[ℂ] Scalar :=
  roundGenerator μ (frame P a) fun x _ => tangent P a x

def differential (P : Single.Planes) (a : Fin 3) : Spinor →ₗ[ℂ] Spinor :=
  fromPair ((scalarDerivative P a).prodMap (scalarDerivative P a))

private theorem scalar_eq (a : Fin 3) : scalarDerivative Single.standard a = axisD a := by
  unfold scalarDerivative axisD
  congr 1
  exact frame_eq a

abbrev Fibre := Matrix (Fin 2) (Fin 2) ℂ
def fb (X Y : Fibre) : Fibre := X * Y - Y * X

/-- The ratio of traces gives the spin connection coefficient. -/
def rate (P : Single.Planes) (i : Fin 3) : ℂ :=
  let j := nxt i
  let Z := symbol P (nxt j)
  Matrix.trace (Z * Z) / Matrix.trace (fb (symbol P i) (symbol P j) * Z)

private theorem rate_half (i : Fin 3) : rate Single.standard i = 1 / 2 := by
  have q (X Y Z : Fibre) (a : X * Y = Z) (b : Y * X = -Z) (c : Z * Z = -1) :
      Matrix.trace (Z * Z) / Matrix.trace (fb X Y * Z) = 1 / 2 := by
    rw [fb, a, b, sub_mul, neg_mul, c]
    simp only [Matrix.trace_sub, Matrix.trace_neg, Matrix.trace_one]
    norm_num
  obtain ⟨aa,bb,cc,ab,bc,ca,ba,cb,ac⟩ := spin_clifford_table
  simp only [rate, symbol_eq]
  fin_cases i
  · exact q _ _ _ ab ba cc
  · exact q _ _ _ bc cb aa
  · exact q _ _ _ ca ac bb

def piece (P : Single.Planes) (a : Fin 3) (x : Spinor) : Spinor :=
  pauli (symbol P a) (differential P a x + rate P a • pauli (symbol P a) x)

def generator (P : Single.Planes) (x : Spinor) : Spinor := ∑ a, piece P a x

/-- Conformal evolution, with phase supplied by the complementary block. -/
def read (P : Single.Planes) : Velocity := fun _ x => (-phaseRead P) • generator P x

private theorem piece_eq (a : Fin 3) (x : Spinor) :
    piece Single.standard a x = principal a x - (1/2 : ℂ) • x := by
  have sq : clifford a * clifford a = -1 := by
    obtain ⟨aa,bb,cc,_⟩ := spin_clifford_table
    fin_cases a <;> simp [clifford, aa, bb, cc]
  have g : pauli (clifford a) (pauli (clifford a) x) = -x := by
    change (pauli (clifford a) * pauli (clifford a)) x = -x
    rw [← pauli_mul, sq, pauli_neg, pauli_one, LinearMap.neg_apply, Module.End.one_apply]
  simp only [piece, symbol_eq, rate_half, differential, scalar_eq, map_add, map_smul, g, smul_neg,
    sub_eq_add_neg, principal, FieldTheory.Vacuum.ConcreteWeyl.deriv, LinearMap.comp_apply]

theorem direct : generator Single.standard = dirac := by
  funext x
  simp only [generator, Fin.sum_univ_three, piece_eq, dirac, LinearMap.sub_apply,
    LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply]
  module

theorem read_standard : read Single.standard = weyl := by
  unfold read
  rw [phaseRead_eq, direct]
  rfl

end
end Physics.PlaneRead
