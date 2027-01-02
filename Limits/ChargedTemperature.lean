module

public import Limits.ChargedRegion

@[expose] public section

namespace Physics.HorizonPair
noncomputable section
open Gravity Limits.Spherical
open scoped Real Topology
open Filter
set_option maxHeartbeats 1500000
variable {H M q a b r : ℝ}

/-- Radial derivative at a root. -/
def slope (H q r : ℝ) := (1-3*H^2*r^2-q^2/r^2)/r

/-- The same static time normalization at both ends. In neutral
geometry this is exactly the magnitude of the existing signed reading. -/
def reading (H q r : ℝ) := |slope H q r| / (4*π)

theorem neutral (H r : ℝ) : reading H 0 r = |signedTemperature H r| := by
  rw [reading,slope,signedTemperature,zero_pow (by decide : (2:ℕ) ≠ 0),zero_div,sub_zero,
    abs_div,abs_div,abs_mul,abs_of_pos (show 0 < 4*π by positivity)]
  simp only [div_eq_mul_inv,mul_inv_rev,mul_assoc]

/-- For a root of the analytic coefficient, the reading is the standard
surface-gravity expression |f'|/(4π) in the common radial convention. -/
theorem rate (hr : 0 < r) (h : radial H M q r = 0) :
    HasDerivAt (radial H M q) (slope H q r) r := by
  have z := (clears hr).mp h
  have d := hasDerivAt_id' r
  have p := ((hasDerivAt_const r (1:ℝ)).sub
    ((hasDerivAt_const r (2*M)).div d hr.ne')).sub ((d.pow 2).const_mul (H^2))
  refine (p.add ((hasDerivAt_const r (q^2)).div (d.pow 2) (pow_ne_zero 2 hr.ne'))).congr_deriv ?_
  simp only [Pi.pow_apply,slope,show (2:ℕ)-1=1 by decide,pow_one,Nat.cast_ofNat]
  field_simp
  linarith

theorem Roots.slopes (z : Roots H M q a b) :
    slope H q a = (b-a)*factor H a b a/a^2 ∧
    slope H q b = -(b-a)*factor H a b b/b^2 := by
  have ha := z.ha
  have hb := z.hb
  constructor <;> rw [slope,z.data.2] <;> unfold factor flux <;> field_simp <;> ring

theorem Region.orientation (z : Region H M q a b) :
    0 ≤ slope H q a ∧ slope H q b < 0 := by
  rw [z.slopes.1,z.slopes.2]
  have d := sub_pos.mpr z.ab
  exact ⟨div_nonneg (mul_nonneg d.le z.inner) (sq_nonneg _),
    div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr d) z.outer)
      (sq_pos_of_pos z.hb)⟩

def test (H a b : ℝ) := H^2*(a+b)^2-1
def residual (H a b : ℝ) := H^2*(a^2+b^2)^2-(b-a)^2
def multiplier (a b : ℝ) := (b-a)^2*(a+b)/(4*π*a^2*b^2)

theorem Roots.mass_charge (z : Roots H M q a b) :
    4*(M^2-q^2) = test H a b * residual H a b := by
  rw [z.data.1,z.data.2]
  unfold mass flux test residual
  ring

theorem Region.residual_pos (z : Region H M q a b) : 0 < residual H a b := by
  have ha := z.ha
  have hb := z.hb
  have h : 0 < b^2 + 2*a*b - a^2 := by nlinarith [z.ab]
  have id : residual H a b = (b-a)^2*factor H a b a +
      2*H^2*a^2*(b^2+2*a*b-a^2) := by unfold factor residual;ring
  rw [id]
  have hp := sq_pos_of_ne_zero z.nonflat
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) z.inner) (by positivity)

theorem Region.imbalance (z : Region H M q a b) :
    reading H q a - reading H q b = multiplier a b * test H a b := by
  have ha := z.ha
  have hb := z.hb
  rw [reading,reading,abs_of_nonneg z.orientation.1,abs_of_neg z.orientation.2,
    z.slopes.1,z.slopes.2]
  unfold factor multiplier test
  field_simp
  ring

theorem Roots.multiplier_pos (z : Roots H M q a b) : 0 < multiplier a b := by
  have ha := z.ha
  have hb := z.hb
  have d := sub_pos.mpr z.ab
  unfold multiplier
  positivity

theorem Region.difference (z : Region H M q a b) :
    (reading H q a - reading H q b)*residual H a b =
      4*multiplier a b*(M^2-q^2) := by
  rw [z.imbalance,mul_assoc,z.mass_charge.symm]
  ring

/-- In a single static region the charge-to-mass ratio controls the
ordering, including the case with zero inner derivative. -/
theorem Region.order (z : Region H M q a b) :
    (reading H q b < reading H q a ↔ |q| < M) ∧
    (reading H q a = reading H q b ↔ M = |q|) ∧
    (reading H q a < reading H q b ↔ M < |q|) := by
  let m := multiplier a b
  have k : 0 < 4*m*(M+|q|) :=
    mul_pos (mul_pos (by norm_num) z.multiplier_pos)
      (add_pos_of_pos_of_nonneg z.mass_pos (abs_nonneg q))
  have d : (reading H q a - reading H q b) * residual H a b =
      (M-|q|) * (4*m*(M+|q|)) := by
    rw [z.difference]
    unfold m
    rw [←sq_abs q]
    ring
  have t : reading H q a - reading H q b =
      (M-|q|) * (4*m*(M+|q|)/residual H a b) := by
    rw [←mul_div_assoc,eq_div_iff z.residual_pos.ne']
    exact d
  have kt := div_pos k z.residual_pos
  constructor
  · rw [← sub_pos,t,mul_pos_iff_of_pos_right kt,sub_pos]
  constructor
  · rw [←sub_eq_zero,t,mul_eq_zero,or_iff_left kt.ne',sub_eq_zero]
  · rw [←sub_neg,t]
    constructor
    · intro g
      by_contra! e
      exact g.not_ge (mul_nonneg (sub_nonneg.mpr e) kt.le)
    · intro g
      exact mul_neg_of_neg_of_pos (sub_neg.mpr g) kt

end
end Physics.HorizonPair
