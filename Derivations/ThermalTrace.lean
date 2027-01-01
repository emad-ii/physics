module

public import Derivations.HiddenAlgebra
public import Derivations.TraceReading
import Batteries.Tactic.OpenPrivate
import all Physics.Cascade.Affine

@[expose] public section

/-! Measure the signed energy of the block hidden from the currents using the thermal family.
Compare with the displacement measurement after the CAR and KMS calculation. -/
open private Physics.Affine.exchange8 from Physics.Cascade.Affine

namespace Physics.ThermalTrace
noncomputable section
open EightCurrent HiddenAlgebra MatterDuality TraceResponse Foundation.Root
open FieldTheory.Vacuum FieldTheory.Vacuum.WeylOccupation Equilibrium.Heat
open FieldTheory.Cartan FieldTheory.Cartan.Contractions
open FieldTheory.Cartan.FieldVacuum (curvature Point)
open Physics.Affine (allModes)
open Single
open scoped Matrix
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 180000
universe u v
variable {L : Type u} {G : Type v} {S : Consequence L G} {y : (ℝ → Trial) × AllScales}

private theorem base (r : Entailment.run S y) : Consequences y.2 := by
  rw [((determination.entailment S).complete y |>.mp r).2]
  exact determination.{0,0}.direct.physics _ ((determination.{0,0}.direct.answer _).mpr rfl)

def occupation (g b : ℝ) := (1 + Real.exp (b*g))⁻¹

def contrast (b : ℝ) := occupation (3/2) b - occupation (5/2) b

theorem positive (b : Temp) : 0 < contrast b.val := by
  have h : 0 < b.val := b.property
  unfold contrast occupation
  apply sub_pos.mpr
  rw [← one_div,← one_div]
  apply one_div_lt_one_div_of_lt (by positivity)
  gcongr; linarith

theorem pair (r : Entailment.run S y) (h : ℝ) (b : Temp) (i j : Fin 8) :
    (y.2.2 h).family b (allModes i * star (allModes j)) =
      if i = j then (occupation (-frequency i) b.val : ℂ) else 0 := by
  have bal := kms_implies b.property (((base r).states h b _).mpr rfl)
  have cycle := bal.2 (allModes i) (frequency i) (fun t => letter r h t i) (star (allModes j))
  have ex := congrArg ((y.2.2 h).family b) (Physics.Affine.exchange8 i j).2
  rw [map_add,cycle,← one_add_mul] at ex
  have nz : 1 + rate b.val (frequency i) ≠ 0 := by
    unfold rate
    exact_mod_cast (show 1 + Real.exp (-(b.val * frequency i)) ≠ 0 by positivity)
  apply mul_left_cancel₀ nz
  rw [ex]
  split
  · rw [bal.1,occupation,mul_neg,Complex.ofReal_inv,Complex.ofReal_add,Complex.ofReal_one]
    exact (mul_inv_cancel₀ nz).symm
  simp

theorem diagonal (r : Entailment.run S y) (h : ℝ) (b : Temp) (M : Eight) :
    (y.2.2 h).family b (quadratic M) =
      ∑ i, M i i * (occupation (-frequency i) b.val : ℂ) := by
  simp [quadratic,map_sum,map_smul,pair r,mul_ite]

theorem expectation (r : Entailment.run S y) (h t : ℝ) (b : Temp) (D : Three) :
    (y.2.2 h).family b ((y.2.2 h).flow t (quadratic (K D))) =
      (contrast b.val:ℂ) * Moments.energy (K D) := by
  rw [stationary r,diagonal r,Moments.lost_energy]
  norm_num [Fin.sum_univ_succ,K,low,frequency,Matrix.trace,contrast]
  ring

def reading (z : AllScales) (h t : ℝ) (b : Temp) (M : Eight) :=
  ((z.2 h).family b ((z.2 h).flow t (quadratic M))).re / contrast b.val

theorem read (r : Entailment.run S y) (h t : ℝ) (b : Temp) (D : Three) :
    reading y.2 h t b (K D) = (Moments.energy (K D)).re := by
  rw [reading,expectation r,Complex.re_ofReal_mul]
  exact mul_div_cancel_left₀ _ (positive b).ne'

/-- Every input curvature, even before algebraic symmetries or field equations.
The time-time contraction is the one remaining coordinate. -/
theorem reconstruction (r : Entailment.run S y) (h t H : ℝ) (b : Temp) (R : Curvature) :
    let e := reading y.2 h t b (recover R)
    tr (curvatureRicci R) = 4*(e - curvatureRicci R 0 0) ∧
    tr (response H R) = 12*H^2 - 4*(e - curvatureRicci R 0 0) := by
  dsimp only
  have k : reading y.2 h t b (recover R) = TraceReading.energy (data R) :=
    (read r h t b _).trans (TraceReading.block R)
  rw [k,TraceReading.response_trace,TraceReading.scalar]
  exact ⟨rfl,rfl⟩

theorem sample (r : Entailment.run S y) (h t : ℝ) (b : Temp) {p : Patch} {x : Point}
    {C : Cov} {k : ℝ} {q : ℝ × Planes}
    (hc : C ∈ Observables.massiveCovariances 5) (s : Meeting.sample p x C k q) :
    let R := curvature p.E p.Γ x
    let e := reading y.2 h t b (recover R)
    scalarCurvature p x = 4*e - 12*q.1 ∧ tr (response k R) = -4*e := by
  dsimp only
  rw [recover,read r]
  exact TraceReading.sample hc s


open Filter Topology

private theorem fermiSlope (g : ℝ) : HasDerivAt (occupation g) (-g/4) 0 := by
  have d := ((((hasDerivAt_id' (0:ℝ)).mul_const g).exp).const_add 1)
  convert d.inv (by norm_num) using 1
  · rfl
  norm_num

/-- A limit of the given positive-temperature states. The scale label
and the flow time may both vary along the sequence. -/
theorem hot (r : Entailment.run S y) (h t : ℕ → ℝ) (b : ℕ → Temp)
    (lim : Tendsto (fun n => (b n).val) atTop (𝓝 0)) (D : Three) :
    Tendsto (fun n => ((y.2.2 (h n)).family (b n)
      ((y.2.2 (h n)).flow (t n) (quadratic (K D)))).re / (b n).val) atTop
        (𝓝 ((Moments.energy (K D)).re / 4)) := by
  have p : Tendsto (fun n => (b n).val) atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨lim,Eventually.of_forall (fun n => (b n).property)⟩
  have slope : HasDerivAt contrast (1/4) 0 := by
    convert (fermiSlope (3/2)).sub (fermiSlope (5/2)) using 1
    · rfl
    norm_num
  have c := (slope.tendsto_slope_zero_right.comp p).mul_const (Moments.energy (K D)).re
  have z : contrast 0 = 0 := by simp [contrast,occupation]
  simp only [Function.comp_def,zero_add,z,sub_zero,smul_eq_mul] at c
  simp only [expectation r,Complex.re_ofReal_mul]
  convert c using 2
  · rename_i n
    ring
  · ring

end
end Physics.ThermalTrace
