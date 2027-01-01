module

public import Derivations.ResolvedTransport

@[expose] public section

/-! Two clocks for the same flow. The flow returns after 4π, so any fixed function of the flow that
approaches a limit was constant all along. The proper time of an observer in free fall covers less
than one turn. Decay on that clock comes from measuring the periodic flow through the scale factor. -/
namespace Physics.Settling
noncomputable section
open Foundation.Root
open Filter Topology
universe u v
variable {L : Type u} {G : Type v} {S : Consequence L G} {y : (ℝ → Trial) × AllScales}

/-- A fixed function of the entire flow that converges as flow time grows equals its limit at every
time. Its values may lie in any Hausdorff space, with no monotonicity assumption. -/
theorem settles (r : Entailment.run S y) (h : ℝ) {V : Type} [TopologicalSpace V] [T2Space V]
    (F : (FieldTheory.Vacuum.WeylOccupation.FieldAlgebra ≃⋆ₐ[ℂ]
      FieldTheory.Vacuum.WeylOccupation.FieldAlgebra) → V) {l : V}
    (lim : Tendsto (fun t => F ((y.2.2 h).flow t)) atTop (𝓝 l)) (t : ℝ) :
    F ((y.2.2 h).flow t) = l := by
  have c : Consequences y.2 := by
    rw [((determination.entailment S).complete y |>.mp r).2]
    exact determination.{0,0}.direct.physics _ ((determination.{0,0}.direct.answer _).mpr rfl)
  have per : Function.Periodic (fun s => F ((y.2.2 h).flow s)) (4*Real.pi) :=
    fun s => congrArg F (c.period h s)
  have far : Tendsto (fun n : ℕ => t + n * (4*Real.pi)) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity))
  have same : (fun s => F ((y.2.2 h).flow s)) ∘ (fun n : ℕ => t + n * (4*Real.pi)) =
      fun _ => F ((y.2.2 h).flow t) := by
    funext n
    exact (per.nat_mul n) t
  have a := lim.comp far
  rw [same] at a
  exact tendsto_nhds_unique tendsto_const_nhds a

/-- The angle of the flow at proper time τ of the central observer. -/
def angle (H τ : ℝ) : ℝ := Real.arctan (Real.sinh (H*τ))

theorem clock (H τ : ℝ) : Real.cos (angle H τ) = (Real.cosh (H*τ))⁻¹ ∧
    Real.sin (angle H τ) = Real.sinh (H*τ) * (Real.cosh (H*τ))⁻¹ := by
  have r : Real.sqrt (1+Real.sinh (H*τ)^2) = Real.cosh (H*τ) := by
    rw [show 1+Real.sinh (H*τ)^2 = Real.cosh (H*τ)^2 by rw [Real.cosh_sq]; ring,
      Real.sqrt_sq (Real.cosh_pos _).le]
  constructor
  · rw [angle,Real.cos_arctan,r,one_div]
  · rw [angle,Real.sin_arctan,r,div_eq_mul_inv]

/-- Every proper time lands in the strip where the Weyl equation of the solution holds, and the
scale factor of `conformal` there is cosh Hτ / H. -/
theorem scale (H τ : ℝ) : ∃ m : angle H τ ∈ FrameBoost.Transport.strip,
    conformal H ⟨angle H τ,m⟩ = Real.cosh (H*τ) / H := by
  refine ⟨Real.arctan_mem_Ioo _,?_⟩
  rw [conformal,(clock H τ).1]
  simp [div_eq_mul_inv,mul_comm]

/-- Proper time adds up the scale factor along the angle, dτ = dη/(H cos η).
Only one clock starting at the central slice does so. -/
theorem proper (H : ℝ) (η : ℝ → ℝ) :
    (η 0 = 0 ∧ ∀ τ, HasDerivAt η (H*Real.cos (η τ)) τ) ↔ η = angle H := by
  have zero : angle H 0 = 0 := by simp [angle]
  have d (τ : ℝ) : HasDerivAt (angle H) (H*Real.cos (angle H τ)) τ := by
    have h := (((hasDerivAt_id' τ).const_mul H).sinh).arctan
    convert! h using 1
    rw [(clock H τ).1,show 1+Real.sinh (H*τ)^2 = Real.cosh (H*τ)^2 by rw [Real.cosh_sq]; ring]
    have p := (Real.cosh_pos (H*τ)).ne'
    field_simp
  constructor
  · rintro ⟨start,h⟩
    let B : ℝ → ℝ := fun t => Real.cosh (H*t) - Real.sin (η t)*Real.sinh (H*t)
    have pos (t : ℝ) : 0 < B t := by
      have p := Real.cosh_pos (H*t)
      have q := Real.cosh_sq (H*t)
      have l := Real.sin_sq_add_cos_sq (η t)
      nlinarith [sq_nonneg (Real.sin (η t)*Real.cosh (H*t)-Real.sinh (H*t)),
        sq_nonneg (Real.cos (η t)*Real.sinh (H*t)),sq_nonneg (B t),Real.abs_sin_le_one (η t),
        sq_nonneg (Real.sin (η t)-Real.sinh (H*t)/Real.cosh (H*t))]
    have dB (t : ℝ) : HasDerivAt B (-(H*Real.sin (η t))*B t) t := by
      have c := ((hasDerivAt_id' t).const_mul H).cosh
      have s := ((hasDerivAt_id' t).const_mul H).sinh
      convert! c.sub ((h t).sin.mul s) using 1
      simp only [B]
      linear_combination (H*Real.sinh (H*t))*Real.sin_sq_add_cos_sq (η t)
    have ratio (t : ℝ) : HasDerivAt (fun t => Real.cos (η t) / B t) 0 t := by
      convert! (h t).cos.div (dB t) (pos t).ne' using 1
      field_simp
      ring
    have key (t : ℝ) : Real.cos (η t) = B t := by
      have e := is_const_of_deriv_eq_zero (fun x => (ratio x).differentiableAt)
        (fun x => (ratio x).deriv) t 0
      simp only [B,start,mul_zero,Real.cosh_zero,Real.sinh_zero,Real.cos_zero,sub_zero,div_one] at e
      exact (div_eq_one_iff_eq (pos t).ne').mp e
    have same (t : ℝ) : Real.cos (η t) = Real.cos (angle H t) := by
      have p := (Real.cosh_pos (H*t)).ne'
      have k := key t
      simp only [B] at k
      have z : Real.sin (η t)*Real.cosh (H*t)-Real.sinh (H*t) = 0 := by
        refine pow_eq_zero_iff two_ne_zero |>.mp ?_
        linear_combination Real.sin_sq_add_cos_sq (η t) -
          (Real.cos (η t)+Real.cosh (H*t)-Real.sin (η t)*Real.sinh (H*t))*k +
          (Real.sin (η t)^2-1)*Real.cosh_sq (H*t)
      rw [(clock H t).1,k]
      field_simp
      linear_combination Real.cosh_sq (H*t) - Real.sinh (H*t)*z
    funext t
    have flat (x : ℝ) : HasDerivAt (fun x => η x - angle H x) 0 x := by
      convert! (h x).sub (d x) using 1
      rw [same,sub_self]
    have e := is_const_of_deriv_eq_zero (fun x => (flat x).differentiableAt)
      (fun x => (flat x).deriv) t 0
    simp only [start,zero,sub_self] at e
    exact sub_eq_zero.mp e
  · rintro rfl
    exact ⟨zero,d⟩

/-- One geometric interval in the two clocks. On the left it is periodic in the
flow angle, on the right it grows with proper time. The scale factors at the
two ends make up the whole difference. No collision law enters. -/
theorem interval (H a b : ℝ) :
    Real.sin ((angle H a-angle H b)/2)^2 / (Real.cos (angle H a)*Real.cos (angle H b)) =
      Real.sinh (H*(a-b)/2)^2 := by
  have p := (Real.cosh_pos (H*a)).ne'
  have q := (Real.cosh_pos (H*b)).ne'
  have s := Real.cosh_two_mul (H*(a-b)/2)
  rw [show 2*(H*(a-b)/2) = H*a-H*b by ring,Real.cosh_sub,Real.cosh_sq] at s
  rw [Real.sin_sq_eq_half_sub,show 2*((angle H a-angle H b)/2) = angle H a-angle H b by ring,
    Real.cos_sub,(clock H a).1,(clock H b).1,(clock H a).2,(clock H b).2]
  field_simp
  linear_combination s

end
end Physics.Settling
