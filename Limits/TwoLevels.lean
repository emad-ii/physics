module

public import Limits.ThreeLevels

@[expose] public section

/- Two spectral levels for mixtures with unit total weight. The variable m is
   the shift in the inverse covariance (the square of the gap). -/
namespace Physics.ScalarMixture
noncomputable section
open MeasureTheory
universe i
variable {Ω : Type i} [MeasurableSpace Ω] (μ : Measure Ω) (m : Ω → ℝ)
  [IsProbabilityMeasure μ] {s u v : ℝ}
set_option maxHeartbeats 1500000

def detector (s u v x : ℝ) := (v-u) + (s+u)^2 * (x+u)⁻¹ - (s+v)^2 * (x+v)⁻¹

def contrast (s u v : ℝ) :=
  (v-u) + (s+u)^2 * response μ m u - (s+v)^2 * response μ m v

theorem detector_square {x : ℝ} (hx : 0 < x) (hu : 0 ≤ u) (uv : u < v) :
    detector s u v x = (v-u)*(x-s)^2 / ((x+u)*(x+v)) := by
  have hv := hu.trans_lt uv
  unfold detector
  field_simp
  ring

theorem measured (s : ℝ) (pu : 0 < response μ m u) (pv : 0 < response μ m v) :
    Integrable (fun ω => detector s u v (m ω)) μ ∧
      contrast μ m s u v = ∫ ω, detector s u v (m ω) ∂μ := by
  have a := (Integrable.of_integral_ne_zero pu.ne').const_mul ((s+u)^2)
  have b := (Integrable.of_integral_ne_zero pv.ne').const_mul ((s+v)^2)
  have c : Integrable (fun _ : Ω => v-u) μ := integrable_const _
  refine ⟨(c.add a).sub b,?_⟩
  have h := integral_sub (c.add a) b
  simp only [Pi.add_apply] at h
  unfold detector
  rw [h, integral_add c a, integral_const_mul, integral_const_mul]
  simp [contrast, response]

/-- A linear combination of two readings detects every departure from a prescribed
    gap, including continuous mixtures. -/
theorem two_levels (pos : ∀ᵐ ω ∂μ, 0 < m ω) (s : ℝ) (hu : 0 ≤ u) (uv : u < v)
    (pu : 0 < response μ m u) (pv : 0 < response μ m v) :
    0 ≤ contrast μ m s u v ∧
      (contrast μ m s u v = 0 ↔ ∀ᵐ ω ∂μ, m ω = s) := by
  have hv := hu.trans_lt uv
  have hd := sub_pos.mpr uv
  obtain ⟨i,h⟩ := measured μ m s pu pv
  have nn : 0 ≤ᵐ[μ] (fun ω => detector s u v (m ω)) := by
    filter_upwards [pos] with ω hx
    change 0 ≤ detector s u v (m ω)
    rw [detector_square hx hu uv]
    positivity
  rw [h]
  refine ⟨integral_nonneg_of_ae nn,?_⟩
  rw [integral_eq_zero_iff_of_nonneg_ae nn i]
  refine Filter.eventually_congr ?_
  filter_upwards [pos] with ω hx
  change detector s u v (m ω) = 0 ↔ _
  rw [detector_square hx hu uv, div_eq_zero_iff, or_iff_left (by positivity),
    mul_eq_zero, or_iff_right hd.ne', sq_eq_zero_iff, sub_eq_zero]

theorem measured_constant (h : ∀ᵐ ω ∂μ, m ω = s) (t : ℝ) :
    response μ m t = (s+t)⁻¹ := by
  unfold response
  calc
    _ = ∫ _ : Ω, (s+t)⁻¹ ∂μ := integral_congr_ae (h.mono fun _ e =>
      congrArg (fun x : ℝ => (x+t)⁻¹) e)
    _ = _ := by simp

theorem single_iff (pos : ∀ᵐ ω ∂μ, 0 < m ω) (hs : 0 < s) (hu : 0 ≤ u) (uv : u < v) :
    (response μ m u = (s+u)⁻¹ ∧ response μ m v = (s+v)⁻¹) ↔ ∀ᵐ ω ∂μ, m ω = s := by
  constructor
  · rintro ⟨a,b⟩
    have hv := hu.trans_lt uv
    apply (two_levels μ m pos s hu uv (a.symm ▸ by positivity) (b.symm ▸ by positivity)).2.mp
    rw [contrast,a,b]
    field_simp
    ring
  · intro h
    exact ⟨measured_constant μ m h _,measured_constant μ m h _⟩

end
end Physics.ScalarMixture
