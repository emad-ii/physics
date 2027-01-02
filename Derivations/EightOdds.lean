module

public import Derivations.EightCharge

@[expose] public section

/- A single determinant identity works for every subfamily of the
eight original modes. The factors for five and eight follow by summing
their already determined frequency magnitudes. -/
namespace Physics.ThermalEight
noncomputable section
open FieldTheory.Vacuum FieldTheory.Vacuum.WeylOccupation FieldTheory.Vacuum.WeylBasis
open FieldTheory.Vacuum.ModeReadings FieldTheory.Vacuum.ConcreteWeyl
open FieldTheory.Vacuum.FieldEvolution FieldTheory.Vacuum.GlobalOccupation
open Equilibrium.Heat EightCurrent
open scoped Matrix Topology
universe u v
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000

open Matrix

def odds {n} (M : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  Real.log (((1-M).det / M.det).re)

theorem subfamily {n : ℕ} (ι : Fin n ↪ Fin 8) (b : Temp) :
    let C := (correlation resolved b).submatrix ι ι
    C.det ≠ 0 ∧ odds C = b.val * ∑ i, gap (ι i) := by
  let p : Fin n → ℂ := fun i => Response.occ b.val (gap (ι i))
  have form : (correlation resolved b).submatrix ι ι = Matrix.diagonal p := by
    ext i j
    simp [entry,p,Matrix.diagonal_apply]
  have nz : ∏ i, p i ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    apply Complex.ofReal_ne_zero.mpr
    unfold Response.occ
    positivity
  have eq : ∏ i, (1-p i) = (Real.exp (b.val * ∑ i, gap (ι i)) : ℂ) * ∏ i, p i := by
    rw [Finset.mul_sum, Real.exp_sum, Complex.ofReal_prod, ←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    have prob : 1 - Response.occ b.val (gap (ι i)) =
        Real.exp (b.val*gap (ι i)) * Response.occ b.val (gap (ι i)) := by
      unfold Response.occ
      field_simp
      ring
    simpa only [Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_mul] using
      congrArg Complex.ofReal prob
  have sub : 1 - Matrix.diagonal p = Matrix.diagonal (fun i => 1 - p i) := by
    rw [← Matrix.diagonal_sub (fun _ => 1) p,Matrix.diagonal_one]
  dsimp only
  rw [form,odds,sub,Matrix.det_diagonal,Matrix.det_diagonal,eq,mul_div_cancel_right₀ _ nz,
    Complex.ofReal_re,Real.log_exp]
  exact ⟨nz,rfl⟩

theorem eight (b : Temp) :
    (correlation resolved b).det ≠ 0 ∧ odds (correlation resolved b) = 18*b.val := by
  have w := subfamily (Function.Embedding.refl (Fin 8)) b
  have s : ∑ i, gap i = 18 := by norm_num [gap,EightCurrent.frequency,Fin.sum_univ_succ]
  change (correlation resolved b).det ≠ 0 ∧ odds (correlation resolved b) = b.val * ∑ i, gap i at w
  rw [s,mul_comm] at w
  exact w

theorem marked (b : Temp) :
    (ThermalGauge.correlation resolved b).det ≠ 0 ∧
      odds (ThermalGauge.correlation resolved b) = 21*b.val/2 := by
  let e : Fin 5 ↪ Fin 8 := ⟨Fin.castAdd 3, by intro i j h; exact Fin.ext (congrArg (fun k : Fin 8 => k.val) h)⟩
  have w := subfamily e b
  have s : ∑ i, gap (e i) = 21/2 := by
    norm_num [e,gap,EightCurrent.frequency,Fin.sum_univ_succ,Fin.castAdd,Fin.castLE]
  change (five (correlation resolved b)).det ≠ 0 ∧
    odds (five (correlation resolved b)) = b.val * ∑ i, gap (e i) at w
  rw [s,restriction] at w
  exact ⟨w.1, w.2.trans (by ring)⟩

theorem ratio (b : Temp) :
    odds (correlation resolved b) / odds (ThermalGauge.correlation resolved b) = 12/7 := by
  have p : 0 < b.val := b.property
  rw [(eight b).2,(marked b).2]
  apply (div_eq_iff (by positivity : 21 * b.val / 2 ≠ 0)).mpr
  ring

end
end Physics.ThermalEight
