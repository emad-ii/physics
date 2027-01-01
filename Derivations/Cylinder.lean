module

public import Derivations.YangMills
public import Derivations.Gravity

@[expose] public section

/-! The static spin lift and the Einstein response. In the orthonormal frame
at radius r with fibre metric −Re tr(XY)/2, the equation with the Yang–Mills
stress holds exactly when H²r² = 1/2 and κ = 4r², for r > 0. -/
namespace Physics.Cylinder
noncomputable section
open RoundGauge Gravity FieldTheory.Cartan FieldTheory.Cartan.Contractions
open FieldTheory.Vacuum.Geometry FieldTheory.Vacuum.ConcreteWeyl

def gram (i j : Fin 3) := -((magnetic spin i * magnetic spin j).trace).re / 2

theorem spin_gram (i j : Fin 3) : gram i j = if i = j then 1/4 else 0 := by
  obtain ⟨aa,bb,cc,ab,bc,ca,ba,cb,ac⟩ := spin_clifford_table
  rw [gram,actual,curvature]
  simp only [frame,Matrix.smul_mul,Matrix.mul_smul,Matrix.trace_smul]
  fin_cases i <;> fin_cases j <;>
    norm_num [clifford,aa,bb,cc,ab,bc,ca,ba,cb,ac,Matrix.trace_neg,Matrix.trace_one,
      show spinA.trace = 0 by simp [spinA,Matrix.trace,Matrix.diag,Fin.sum_univ_two],
      show spinB.trace = 0 by simp [spinB,Matrix.trace,Matrix.diag,Fin.sum_univ_two],
      show spinC.trace = 0 by simp [spinC,Matrix.trace,Matrix.diag,Fin.sum_univ_two]]

/-- Curvature scales as 1/r², hence a fourth power in the energy. -/
def density (r : ℝ) := (∑ i, gram i i) / (2*r^4)

def stress (r : ℝ) : Idx → Idx → ℝ :=
  Fin.cases (Fin.cases (-density r) (fun _ => 0))
    (fun i => Fin.cases 0 fun j => (if i = j then density r else 0) - gram i j/r^4)

theorem components (r : ℝ) (i j : Idx) :
    stress r i j = if i = j then (if i = 0 then -3 else 1)/(8*r^4) else 0 := by
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [stress, density, spin_gram, div_eq_mul_inv, eq_comm (a := (0 : Fin 4))] <;>
    (try split_ifs) <;> ring

theorem traceless (r : ℝ) : ∑ i, stress r i i = 0 := by
  norm_num [Fin.sum_univ_four, components, div_eq_mul_inv]
  ring

/-- At a point where the curvature has the static FLRW form with k=+1 and radius r > 0, the Einstein
tensor with cosmological term 3H² equals κ times `stress r` exactly when H²r² = 1/2 and κ = 4r². -/
theorem cylinder {r : ℝ} (hr : 0 < r) {v : Single.Patch} {x : FieldVacuum.Point}
    (shape : FieldVacuum.curvature v.E v.Γ x = flrw r 0 0 1)
    (H κ : ℝ) :
    (∀ i j, einsteinTensor v H x i j = κ * stress r i j) ↔
      H^2*r^2 = 1/2 ∧ κ = 4*r^2 := by
  have ric (i j : Idx) :
      mixedRicci (FieldVacuum.curvature v.E v.Γ x) i j =
        if i = j ∧ i ≠ 0 then 2/r^2 else 0 := by
    rw [shape,flrw,mixedRicci,trace_radial]
    fin_cases i <;> fin_cases j <;>
      norm_num [sign,lorentzMetric,FieldTheory.Cartan.lorentzSign] <;> ring
  have sc : scalarCurvature v x = 6/r^2 := by
    norm_num [scalarCurvature,Fin.sum_univ_four,ric]
    ring
  simp only [einsteinTensor,ric,sc,components]
  constructor
  · intro h
    have a := h 0 0
    have b := h 1 1
    norm_num at a b
    field_simp at a b
    constructor
    · apply mul_left_cancel₀ (show r^2 ≠ 0 by positivity)
      linarith
    · linarith
  · rintro ⟨h,rfl⟩ i j
    by_cases eq : i = j
    · subst j
      by_cases e : i = 0 <;> simp [e] <;> field_simp <;> nlinarith
    · simp [eq]

end
end Physics.Cylinder
