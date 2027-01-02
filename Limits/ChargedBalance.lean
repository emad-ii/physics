module

public import Limits.ChargedTemperature

@[expose] public section

namespace Physics.HorizonPair
noncomputable section
open Gravity Limits.Spherical
open scoped Real Topology
open Filter
set_option maxHeartbeats 1500000
variable {H M q a b r : ℝ}

theorem Region.balance (z : Region H M q a b) :
    reading H q a = reading H q b ↔ |H| * (a+b) = 1 := by
  rw [←sub_eq_zero,z.imbalance,mul_eq_zero,or_iff_right z.multiplier_pos.ne',test,sub_eq_zero]
  have h : 0 < |H| * (a+b) := mul_pos (abs_pos.mpr z.nonflat) (add_pos z.ha z.hb)
  rw [←sq_abs H,←mul_pow]
  constructor <;> intro e <;> nlinarith

/-- A parametrization by the two radii. Either sign of q is possible. -/
theorem balanced_iff (ha : 0 < a) (ab : a < b) :
    Region H M q a b ∧ reading H q a = reading H q b ↔
    |H| * (a+b) = 1 ∧ M = a*b/(a+b) ∧ |q| = a*b/(a+b) := by
  have hb := ha.trans ab
  have d := add_pos ha hb
  have helper (h : |H| * (a+b) = 1) : H^2 = 1/(a+b)^2 := by
    have e := congrArg (fun x : ℝ => x^2) h
    rw [mul_pow,sq_abs,one_pow] at e
    exact (eq_div_iff (sq_pos_of_pos d).ne').mpr e
  have me (h : |H| * (a+b) = 1) : mass H a b = a*b/(a+b) := by
    rw [mass,helper h]
    field_simp
    ring
  constructor
  · rintro ⟨z,e⟩
    have h := z.balance.mp e
    have m := z.data.1.trans (me h)
    exact ⟨h,m,(z.order.2.1.mp e).symm.trans m⟩
  · rintro ⟨h,m,t⟩
    have roots : Roots H M q a b := by
      refine (roots_iff ha ab).mpr ⟨m.trans (me h).symm,?_⟩
      rw [←sq_abs q,t,flux,helper h]
      field_simp
      ring
    have ok : Region H M q a b := by
      apply (region_iff roots).mpr
      rw [factor,helper h]
      field_simp
      nlinarith
    exact ⟨ok,ok.balance.mpr h⟩

theorem Region.common (z : Region H M q a b) (e : reading H q a = reading H q b) :
    reading H q a = (b-a)/(2*π*(a+b)^2) ∧ 0 < reading H q b := by
  have d := add_pos z.ha z.hb
  have h : H^2 = 1/(a+b)^2 := by
    rw [←sq_abs H,(eq_div_iff d.ne').mpr (z.balance.mp e),div_pow,one_pow]
  constructor
  · have ha := z.ha
    rw [reading,abs_of_nonneg z.orientation.1,z.slopes.1,factor,h]
    field_simp
    ring
  · exact div_pos (abs_pos.mpr z.orientation.2.ne) (by positivity)

/-- Every ordered positive pair occurs as the ends of a balanced
coefficient. This is an algebraic realization of the radial profile. -/
theorem realize (ha : 0 < a) (ab : a < b) :
    let H := (a+b)⁻¹
    let M := a*b/(a+b)
    Region H M M a b ∧ reading H M a = reading H M b := by
  have hb := ha.trans ab
  exact (balanced_iff ha ab).mpr
    ⟨by rw [abs_of_pos (by positivity : 0 < (a+b)⁻¹),inv_mul_cancel₀ (by positivity)],
      rfl,abs_of_pos (by positivity)⟩

/-- The static interval is essential. Equal mass and charge at two
other roots can give unequal absolute slopes. -/
theorem other_pair :
    Roots (1/5) (6/5) (6/5) 1 2 ∧
    ¬ Region (1/5) (6/5) (6/5) 1 2 ∧
    reading (1/5) (6/5) 1 ≠ reading (1/5) (6/5) 2 := by
  have h : Roots (1/5) (6/5) (6/5) 1 2 := by
    rw [roots_iff (by norm_num) (by norm_num)]
    norm_num [mass,flux]
  refine ⟨h,?_,?_⟩
  · rw [region_iff h]
    norm_num [factor]
  · rw [reading,reading,ne_eq,div_left_inj' (by positivity : (4:ℝ)*π ≠ 0)]
    norm_num [slope]

/-- Compare both temperatures using the SAME inverse-temperature
coordinate of the law. No identification of a quantum state on an entire
two-horizon extension is used. -/
theorem Region.one_mode (z : Region H M q a b)
    (ha : 0 < reading H q a) (hb : 0 < reading H q b)
    {Z : AllScales} (physics : Consequences Z) (h : ℝ) (i : FieldTheory.Vacuum.WeylBasis.Mode) :
    let b₁ : Equilibrium.Heat.Temp := ⟨(reading H q a)⁻¹,inv_pos.mpr ha⟩
    let b₂ : Equilibrium.Heat.Temp := ⟨(reading H q b)⁻¹,inv_pos.mpr hb⟩
    (Z.2 h).family b₁ (Equilibrium.Heat.number i) =
      (Z.2 h).family b₂ (Equilibrium.Heat.number i) ↔ M = |q| := by
  intro b₁ b₂
  rw [(physics.temperature h i).eq_iff,Subtype.ext_iff]
  exact inv_inj.trans z.order.2.1

end
end Physics.HorizonPair
