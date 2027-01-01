module

public import Derivations.Horizons
public import Derivations.SpinOrbit

@[expose] public section

/-! No preferred radial direction is passed to the inverse. Only the
electric curvature block in the observer's spatial frame is used. -/

namespace Physics.TidalOrbit
noncomputable section
open FieldTheory.Cartan FieldTheory.Cartan.Contractions Gravity Horizons
open scoped Matrix Real
set_option maxHeartbeats 1100000

abbrev Spatial := Matrix (Fin 3) (Fin 3) ℝ

def electric (R : Curvature) : Spatial := fun i j => - R 0 i.succ 0 j.succ

def rotate (U A : Spatial) := Uᵀ * A * U

def mean (A : Spatial) := A.trace / 3
def shear (A : Spatial) := A - mean A • (1:Spatial)
def density (A : Spatial) := (shear A ^ 3).trace / (shear A ^ 2).trace
def angular (A : Spatial) := mean A + 2*density A

theorem invariant {U : Spatial} (u : U * Uᵀ = 1) (A : Spatial) :
    mean (rotate U A) = mean A ∧
    ∀ n : ℕ, (shear (rotate U A) ^ n).trace = (shear A ^ n).trace := by
  have tr (M) : (rotate U M).trace = M.trace := by
    rw [rotate,Matrix.trace_mul_cycle,u,Matrix.one_mul]
  have m : mean (rotate U A) = mean A := by rw [mean,tr,mean]
  have inv := mul_eq_one_comm.mp u
  have e : shear (rotate U A) = rotate U (shear A) := by
    rw [shear,m,shear,rotate,rotate,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,
      Matrix.mul_one,Matrix.smul_mul,inv]
  refine ⟨m,fun n => ?_⟩
  have p (k : ℕ) : rotate U (shear A) ^ k = rotate U (shear A ^ k) := by
    induction k with
    | zero => rw [pow_zero,pow_zero,rotate,Matrix.mul_one,inv]
    | succ k ih =>
      rw [pow_succ,ih,pow_succ,rotate,rotate,rotate,
        ← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ U Uᵀ,u,Matrix.mul_one,
        Matrix.mul_assoc Uᵀ]
  rw [e,p,tr]

theorem radial (H r M : ℝ) :
    electric (tidal H r M) =
      (H^2-M/r^3) • (1:Spatial) + (3*(M/r^3)) • Matrix.single 0 0 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [electric,tidal,Gravity.radial,lorentzMetric,FieldTheory.Cartan.lorentzSign,
      Matrix.single_apply]
  ring

theorem moments {U : Spatial} (u : U * Uᵀ = 1) (H r M : ℝ) :
    let A := rotate U (electric (tidal H r M))
    mean A = H^2 ∧ (shear A ^ 2).trace = 6*(M/r^3)^2 ∧
      (shear A ^ 3).trace = 6*(M/r^3)^3 := by
  dsimp only
  obtain ⟨a,b⟩ := invariant u (electric (tidal H r M))
  rw [a,b,b,radial]
  generalize M / r ^ 3 = q
  have m : mean ((H^2-q) • (1:Spatial) + (3*q) • Matrix.single 0 0 1) = H^2 := by
    norm_num [mean,Matrix.trace,Fin.sum_univ_three,Matrix.single_apply]
    ring
  have s : shear ((H^2-q) • (1:Spatial) + (3*q) • Matrix.single 0 0 1) =
      Matrix.diagonal ![2*q,-q,-q] := by
    rw [shear,m]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.single_apply,Matrix.diagonal_apply]
    ring
  rw [s]
  refine ⟨m,?_,?_⟩ <;>
    norm_num [pow_succ,Matrix.diagonal_mul_diagonal,Matrix.trace,Fin.sum_univ_three] <;> ring

/-- The cubic trace retains the sign. At zero mass both traces vanish
and the totalized quotient gives zero. -/
theorem recover {U : Spatial} (u : U * Uᵀ = 1) {r : ℝ} (hr : 0 < r) (H M : ℝ) :
    let A := rotate U (electric (tidal H r M))
    density A = M/r^3 ∧ density A * r^3 = M ∧ angular A = H^2 + 2*M/r^3 := by
  intro A
  obtain ⟨a,b,c⟩ := moments u H r M
  have d : density A = M/r^3 := by
    rw [density,c,b]
    by_cases e : M = 0
    · simp [e]
    field_simp
  rw [angular,d,a]
  exact ⟨rfl,div_mul_cancel₀ _ (by positivity),by ring⟩

theorem horizon {U : Spatial} (u : U * Uᵀ = 1) {r : ℝ} (hr : 0 < r) (H : ℝ) :
    let A := rotate U (electric (tidal H r (horizonMass H r)))
    let radius := (Real.sqrt (angular A))⁻¹
    radius = r ∧ density A * radius^3 = horizonMass H r ∧ π / angular A = area r / 4 := by
  intro A radius
  obtain ⟨_,b,c⟩ := recover u hr H (horizonMass H r)
  have f : angular A = (r^2)⁻¹ := by rw [c,horizonMass]; field_simp; ring
  have d : radius = r := by unfold radius; rw [f,Real.sqrt_inv,Real.sqrt_sq hr.le,inv_inv]
  rw [d,f]
  exact ⟨rfl,b,by rw [area,div_inv_eq_mul]; ring⟩

/-- The spatial matrix whose rows are the three vectors of the spin triad at z. At a unit spinor it
is orthogonal, and by `spin` the rank-one term of the rotated tidal block is then 3M/r³ times the
dyad of the first row. -/
def frame (z : Gauge.Pair) : Spatial := SpinOrbit.B z

theorem orthogonal {z : Gauge.Pair} (hz : Gauge.unitPoint z) :
    frame z * (frame z)ᵀ = 1 := by
  ext a b
  rw [Matrix.one_apply]
  exact SpinOrbit.orthonormal hz a b

theorem spin {z : Gauge.Pair} (hz : Gauge.unitPoint z) (H r M : ℝ) (i j : Fin 3) :
    rotate (frame z) (electric (tidal H r M)) i j =
      (if i = j then H^2-M/r^3 else 0) +
        3*(M/r^3)*(SpinOrbit.B z 0 i * SpinOrbit.B z 0 j) := by
  have v := mul_eq_one_comm.mp (orthogonal hz)
  rw [radial,rotate,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.mul_one,
    Matrix.smul_mul,v,Matrix.mul_smul,Matrix.smul_mul,Matrix.add_apply,
    Matrix.smul_apply,Matrix.smul_apply,Matrix.one_apply]
  have e : ((frame z)ᵀ * (Matrix.single 0 0 1 : Spatial) * frame z) i j =
      SpinOrbit.B z 0 i * SpinOrbit.B z 0 j := by
    simp [Matrix.mul_apply,Matrix.single_apply,Fin.sum_univ_three]
    rfl
  rw [e]
  simp

end
end Physics.TidalOrbit
