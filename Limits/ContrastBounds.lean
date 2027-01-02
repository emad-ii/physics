module

public import Limits.TwoLevels

@[expose] public section

/- Stability at the upper energy level, including when the lower level is zero. -/
namespace Physics.ScalarMixture
noncomputable section
open MeasureTheory
universe i
variable {Ω : Type i} [MeasurableSpace Ω] (μ : Measure Ω) (m : Ω → ℝ)
  [IsProbabilityMeasure μ] {s u v : ℝ}
set_option maxHeartbeats 1500000

theorem point_bound {x : ℝ} (hs : 0 < s) (hx : 0 < x) (hu : 0 ≤ u) (uv : u < v) :
    (v-u)*(s+v)^2 * ((x+v)⁻¹-(s+v)⁻¹)^2 ≤ detector s u v x := by
  have hv := hu.trans_lt uv
  have hd := sub_pos.mpr uv
  have h : detector s u v x - (v-u)*(s+v)^2 * ((x+v)⁻¹-(s+v)⁻¹)^2 =
      (v-u)^2*(x-s)^2/((x+u)*(x+v)^2) := by
    rw [detector_square hx hu uv]
    field_simp
    ring
  exact sub_nonneg.mp (h.symm ▸ by positivity)

theorem response_spread (pos : ∀ᵐ ω ∂μ, 0 < m ω) (hs : 0 < s)
    (hu : 0 ≤ u) (uv : u < v)
    (pu : 0 < response μ m u) (pv : 0 < response μ m v) :
    Integrable (fun ω => ((m ω+v)⁻¹-(s+v)⁻¹)^2) μ ∧
    (v-u)*(s+v)^2 * (∫ ω, ((m ω+v)⁻¹-(s+v)⁻¹)^2 ∂μ) ≤ contrast μ m s u v := by
  obtain ⟨j,h⟩ := measured μ m s pu pv
  have i : Integrable (fun ω => (m ω+v)⁻¹) μ := Integrable.of_integral_ne_zero pv.ne'
  let f : Ω → ℝ := fun ω => ((m ω+v)⁻¹-(s+v)⁻¹)^2
  have mf : AEStronglyMeasurable f μ := by
    have g := (i.aestronglyMeasurable.sub (aestronglyMeasurable_const (b := (s+v)⁻¹)))
    simpa only [f,sq,Pi.mul_apply, Pi.sub_apply] using
      (show AEStronglyMeasurable (fun ω => ((m ω+v)⁻¹-(s+v)⁻¹)*((m ω+v)⁻¹-(s+v)⁻¹)) μ from g.mul g)
  have hd := sub_pos.mpr uv
  have hv := hu.trans_lt uv
  let k := (v-u)*(s+v)^2
  have hk : 0 < k := by unfold k; positivity
  have bound : (fun ω => k * f ω) ≤ᵐ[μ] (fun ω => detector s u v (m ω)) :=
    pos.mono fun _ hx => point_bound hs hx hu uv
  have int : Integrable (fun ω => k * f ω) μ := by
    apply j.mono' (mf.const_mul _)
    filter_upwards [bound] with ω hx
    rw [Real.norm_eq_abs,abs_of_nonneg (by unfold f; positivity)]
    exact hx
  constructor
  · change Integrable f μ
    convert int.const_mul k⁻¹ using 1
    ext ω
    simp [hk.ne']
  · rw [h,← integral_const_mul]
    exact integral_mono_ae int j bound

/-- Absolute errors in the two observed coefficients control the
    mean-square discrepancy of individual responses. -/
theorem stable (pos : ∀ᵐ ω ∂μ, 0 < m ω) (hs : 0 < s)
    (hu : 0 ≤ u) (uv : u < v) {ε δ : ℝ}
    (pu : 0 < response μ m u) (pv : 0 < response μ m v)
    (eu : |response μ m u - (s+u)⁻¹| ≤ ε) (ev : |response μ m v - (s+v)⁻¹| ≤ δ) :
    (v-u)*(s+v)^2 * (∫ ω, ((m ω+v)⁻¹-(s+v)⁻¹)^2 ∂μ) ≤
      (s+u)^2*ε + (s+v)^2*δ := by
  refine (response_spread μ m pos hs hu uv pu pv).2.trans ?_
  have hv := hu.trans_lt uv
  have h : (v-u)+(s+u)^2*(s+u)⁻¹-(s+v)^2*(s+v)⁻¹ = 0 := by
    field_simp
    ring
  have a := mul_le_mul_of_nonneg_left (abs_le.mp eu).2 (sq_nonneg (s+u))
  have b := mul_le_mul_of_nonneg_left (abs_le.mp ev).1 (sq_nonneg (s+v))
  unfold contrast
  linarith only [h,a,b]

theorem at_zero (pos : ∀ᵐ ω ∂μ, 0 < m ω) (hv : 0 < v)
    (p : 0 < response μ m 0) (q : 0 < response μ m v) :
    response μ m v ≤ ((response μ m 0)⁻¹ + v)⁻¹ ∧
    (response μ m v = ((response μ m 0)⁻¹ + v)⁻¹ ↔
      ∀ᵐ ω ∂μ, m ω = (response μ m 0)⁻¹) := by
  let a := (response μ m 0)⁻¹
  have ha : 0 < a := inv_pos.mpr p
  have hr : response μ m 0 = a⁻¹ := (inv_inv _).symm
  have id : contrast μ m a 0 v =
      (a+v)^2 * ((a+v)⁻¹ - response μ m v) := by
    rw [contrast,hr]
    field_simp
    ring
  obtain ⟨nn,e⟩ := two_levels μ m pos a le_rfl hv p q
  rw [id] at nn e
  refine ⟨sub_nonneg.mp (nonneg_of_mul_nonneg_right nn (by positivity)),?_⟩
  rw [mul_eq_zero,or_iff_right (by positivity),sub_eq_zero,eq_comm] at e
  exact e

end
end Physics.ScalarMixture
