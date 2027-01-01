module

public import Derivations.MassTrace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-! Active mass in areal radius. The time component fixes the exterior
Kottler parameter once the interior is regular and the boundary is matched.
The mass integral and proper-volume integral have different weights. -/
namespace Physics.ActiveMass
noncomputable section
open TraceResponse FieldTheory.Cartan FieldTheory.Cartan.Contractions
open Limits.Spherical MeasureTheory
set_option maxHeartbeats 1200000

def enclosed (H : ℝ) (F : ℝ → ℝ) (r : ℝ) := r * (1-F r-H^2*r^2)/2
def shell (κ : ℝ) (ρ : ℝ → ℝ) (r : ℝ) := κ*ρ r*r^2/2

theorem time {r : ℝ} (hr : 0 < r) (A F u d H : ℝ) :
    response H (Gravity.staticShape A r F u d) 0 0 =
      (1-F-r*u)/r^2 - 3*H^2 := by
  norm_num [response,reverseTrace,tr,Gravity.staticShape,Gravity.trace_radial,
    Fin.sum_univ_four,sign,lorentzMetric,FieldTheory.Cartan.lorentzSign]
  field_simp
  ring

variable {r R H κ M : ℝ} {F ρ : ℝ → ℝ}

theorem rate (hr : 0 < r) (dF : DifferentiableAt ℝ F r) (A d : ℝ) :
    response H (Gravity.staticShape A r (F r) (deriv F r) d) 0 0 = κ*ρ r ↔
    HasDerivAt (enclosed H F) (shell κ ρ r) r := by
  have h : HasDerivAt (enclosed H F) ((1-F r-r*deriv F r-3*H^2*r^2)/2) r := by
    refine (((hasDerivAt_id' r).mul (((hasDerivAt_const r (1:ℝ)).sub dF.hasDerivAt).sub
      (((hasDerivAt_id' r).pow 2).const_mul (H^2)))).div_const 2).congr_deriv ?_
    simp only [Pi.pow_apply,Pi.sub_apply]
    ring
  rw [time hr]
  unfold shell
  constructor
  · intro a
    apply h.congr_deriv
    field_simp at a ⊢
    linarith
  · intro a
    have e := h.unique a
    field_simp
    linarith

theorem boundary (hr : 0 < r) :
    F r = f H M r ↔ enclosed H F r = M := by
  unfold f enclosed
  field_simp
  constructor <;> intro h <;> linarith

/-- Given the 00 component of the field equation, matching the radial
coefficient determines one and only one exterior mass. This is a boundary
reading. It does not by itself give all junction conditions. -/
theorem exterior (hR : 0 < R) (c : ContinuousOn F (Set.Icc 0 R))
    (d : DifferentiableOn ℝ F (Set.Ioo 0 R))
    (i : IntervalIntegrable (shell κ ρ) volume 0 R) (A δ : ℝ → ℝ)
    (eq : ∀ r ∈ Set.Ioo 0 R,
      response H (Gravity.staticShape (A r) r (F r) (deriv F r) (δ r)) 0 0 = κ*ρ r) :
    F R = f H M R ↔ M = ∫ r in (0:ℝ)..R, shell κ ρ r := by
  have ce : ContinuousOn (enclosed H F) (Set.Icc 0 R) := by
    unfold enclosed
    fun_prop
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR.le ce
    (fun r hr => (rate hr.1 (d.differentiableAt (isOpen_Ioo.mem_nhds hr)) (A r) (δ r)).mp
      (eq r hr)) i
  rw [boundary hR,e,show enclosed H F 0 = 0 by simp [enclosed],sub_zero,eq_comm]

/-- In geometrized units κ/2 already absorbs the solid angle and the
conversion from energy to length. The static proper volume brings in
an additional factor 1/√F. -/
theorem binding (hR : 0 < R) (c : ContinuousOn F (Set.Icc 0 R))
    (hs : ContinuousOn (shell κ ρ) (Set.Icc 0 R))
    (pos : ∀ r ∈ Set.Icc 0 R, 0 < F r)
    (lt : ∀ r ∈ Set.Ioc 0 R, F r < 1 ∧ 0 < shell κ ρ r)
    (mass : M = ∫ r in (0:ℝ)..R, shell κ ρ r) :
    M < ∫ r in (0:ℝ)..R, shell κ ρ r / Real.sqrt (F r) := by
  let w (r : ℝ) := shell κ ρ r / Real.sqrt (F r)
  have cw : ContinuousOn w (Set.Icc 0 R) :=
    hs.div c.sqrt (fun r hr => (Real.sqrt_pos.mpr (pos r hr)).ne')
  have h (r : ℝ) (hr : r ∈ Set.Ioc 0 R) : 0 < w r - shell κ ρ r := by
    have h₀ := pos r ⟨hr.1.le,hr.2⟩
    have h₁ : Real.sqrt (F r) < 1 := by
      nlinarith [Real.sq_sqrt h₀.le,(lt r hr).1]
    rw [sub_pos]
    exact (lt_div_iff₀ (Real.sqrt_pos.mpr h₀)).mpr
      (mul_lt_of_lt_one_right (lt r hr).2 h₁)
  have h' := intervalIntegral.integral_pos hR (cw.sub hs) (fun r hr => (h r hr).le)
    ⟨R,⟨hR.le,le_rfl⟩,h R ⟨hR,le_rfl⟩⟩
  rw [← Set.uIcc_of_le hR.le] at cw hs
  simp only [Pi.sub_apply] at h'
  rw [intervalIntegral.integral_sub cw.intervalIntegrable hs.intervalIntegrable,sub_pos] at h'
  rw [mass]
  exact h'

/-- Round static dust has density 2 with unit coefficient and Λ = 1.
The interior lapse squared is constant, with its time normalization chosen
to match the exterior at R. The radial coefficient is F = 1-r². -/
def inside (r : ℝ) := 1-r^2

theorem round {H r : ℝ} (hH : H^2 = 1/3) (hr : 0 < r) (lt : r < 1) :
    response H (Gravity.staticShape 0 r (inside r) (deriv inside r) (r/inside r)) =
      MassTrace.fluid 1 2 0 := by
  have hf : 0 < inside r := by unfold inside; nlinarith
  have d : deriv inside r = -2*r := by
    refine (((hasDerivAt_id' r).pow 2).const_sub 1).deriv.trans ?_
    ring
  have e : Gravity.staticShape 0 r (inside r) (deriv inside r) (r/inside r) =
      Gravity.flrw 1 0 0 1 := by
    rw [d,Gravity.staticShape,Gravity.flrw]
    congr 1
    · norm_num
    · field_simp
      ring
    · field_simp
      ring
    · unfold inside
      field_simp
      ring
  rw [e,MassTrace.friedmann,hH]
  norm_num

/-- A concrete boundary with nonzero binding correction. The exterior
coefficient and its slope match the normalized time coefficient and its
slope there. Its radial coefficient equals the interior one there. -/
theorem surface (hH : H^2 = 1/3) (hR : 0 < R) (lt : R < 1) :
    (∀ M, inside R = f H M R ↔ M = R^3/3) ∧
    HasDerivAt (f H (R^3/3)) 0 R ∧
    R^3/3 < ∫ r in (0:ℝ)..R, r^2 / Real.sqrt (inside r) := by
  have eq (M : ℝ) : inside R = f H M R ↔ M = R^3/3 := by
    rw [boundary hR,enclosed,hH,inside]
    constructor <;> intro e <;> linarith
  refine ⟨eq,?_,?_⟩
  · refine ((((hasDerivAt_const R (1:ℝ)).sub ((hasDerivAt_const R (2*(R^3/3))).div
      (hasDerivAt_id' R) hR.ne')).sub (((hasDerivAt_id' R).pow 2).const_mul (H^2)))).congr_deriv ?_
    rw [hH]
    field_simp
    ring
  · have cs : Continuous (shell 1 (fun _ => 2)) := by unfold shell; fun_prop
    have ci : ContinuousOn inside (Set.Icc 0 R) := by unfold inside; fun_prop
    have mass : R^3/3 = ∫ r in (0:ℝ)..R, shell 1 (fun _ => 2) r := by
      refine (exterior hR ci (by unfold inside; fun_prop) (cs.intervalIntegrable _ _)
        (fun _ => 0) (fun r => r/inside r) ?_).mp ((eq _).mpr rfl)
      intro r hr
      rw [round hH hr.1 (hr.2.trans lt)]
      rfl
    have est := binding hR ci cs.continuousOn (fun r hr => by
      unfold inside
      nlinarith [hr.1,hr.2]) (fun r hr => by
      unfold inside shell
      constructor <;> nlinarith [sq_pos_of_pos hr.1]) mass
    simpa only [shell,one_mul,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] using est

end
end Physics.ActiveMass
