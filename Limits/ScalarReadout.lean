module

public import Limits.ContrastBounds

@[expose] public section

namespace Physics.ScalarMixture
noncomputable section
open MeasureTheory RadialComparison Comparison
open FieldTheory.Scalar.RoundBasis FieldTheory.Scalar.RoundClosed
open FieldTheory.Scalar.RoundSpectrum FieldTheory.Scalar.RoundEigenvalues
universe u v w
variable {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) (m : Ω → ℝ)
variable {A : Type v} {G : Type w} {S : Foundation.Root.Consequence A G}
  {y : (ℝ → Trial) × AllScales}
set_option maxHeartbeats 1500000

/-- The observed calibration at high spectral levels is total spectral weight. -/
theorem tail_weight [IsFiniteMeasure μ] (pos : ∀ᵐ ω ∂μ, 0 < m ω)
    (p : 0 < response μ m 0) :
    Filter.Tendsto (fun n : ℕ => L n * response μ m (L n)) Filter.atTop
      (nhds (μ.real Set.univ)) := by
  have high : Filter.Tendsto L Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ)) ?_ tendsto_natCast_atTop_atTop
    intro n
    norm_num only [L,lambda, Nat.cast_ofNat]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have i : Integrable (fun ω => (m ω + 0)⁻¹) μ := Integrable.of_integral_ne_zero p.ne'
  have meas : AEStronglyMeasurable m μ := by
    apply i.aestronglyMeasurable.inv₀.congr
    filter_upwards with ω
    change ((m ω + 0)⁻¹)⁻¹ = m ω
    simp
  let F : ℕ → Ω → ℝ := fun n ω => L n * (m ω + L n)⁻¹
  have mf (n : ℕ) : AEStronglyMeasurable (F n) μ :=
    (meas.add_const _).inv₀.const_mul _
  have bound (n : ℕ) : ∀ᵐ ω ∂μ, ‖F n ω‖ ≤ (1:ℝ) := by
    filter_upwards [pos] with ω hx
    have hn : 0 ≤ L n := by
      norm_num only [L,lambda, Nat.cast_ofNat]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    unfold F
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity),← div_eq_mul_inv,
      div_le_one (by positivity)]
    linarith
  have lim : ∀ᵐ ω ∂μ, Filter.Tendsto (fun n => F n ω) Filter.atTop (nhds 1) := by
    filter_upwards [pos] with ω hx
    have a : Filter.Tendsto (fun n => m ω + L n) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_mono (f := L) (fun n => le_add_of_nonneg_left hx.le) high
    have b := (tendsto_const_nhds (x := m ω)).mul (tendsto_inv_atTop_zero.comp a)
    have c := (tendsto_const_nhds (x := (1:ℝ))).sub b
    rw [mul_zero,sub_zero] at c
    apply c.congr'
    filter_upwards [high.eventually (Filter.eventually_ge_atTop 0)] with n hn
    change 1 - m ω * (m ω + L n)⁻¹ = L n * (m ω + L n)⁻¹
    field_simp
    ring
  have hc := tendsto_integral_of_dominated_convergence (μ := μ) (F := F)
    (f := fun _ => (1:ℝ)) (fun _ => 1) mf (integrable_const _) bound lim
  simpa [F,integral_const_mul,response] using hc

theorem unit_weight [IsFiniteMeasure μ] (pos : ∀ᵐ ω ∂μ, 0 < m ω)
    (p : 0 < response μ m 0) :
    Filter.Tendsto (fun n : ℕ => L n * response μ m (L n)) Filter.atTop (nhds 1) ↔
      IsProbabilityMeasure μ := by
  have h := tail_weight μ m pos p
  constructor
  · intro e
    have a := tendsto_nhds_unique h e
    constructor
    change (μ Set.univ).toReal = 1 at a
    simpa only [ENNReal.ofReal_toReal (measure_ne_top μ Set.univ),ENNReal.ofReal_one]
      using congrArg ENNReal.ofReal a
  · intro i
    simpa using h

end
end Physics.ScalarMixture
