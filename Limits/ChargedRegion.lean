module

public import Limits.Gravity

@[expose] public section

namespace Physics.HorizonPair
noncomputable section
open Gravity Limits.Spherical
open scoped Real Topology
open Filter
set_option maxHeartbeats 1500000
variable {H M q a b r : ℝ}

/-- Analytic radial coefficient from the electrovac comparison, extended
to its positive roots. The Einstein and Gauss laws are used on the open
static interval. -/
def radial (H M q r : ℝ) := f H M r + q^2/r^2

structure Roots (H M q a b : ℝ) : Prop where
  ha : 0 < a
  ab : a < b
  first : radial H M q a = 0
  last : radial H M q b = 0

/-- The pair bounds one connected, positive static interval. -/
structure Region (H M q a b : ℝ) : Prop extends Roots H M q a b where
  inside : ∀ r ∈ Set.Ioo a b, 0 < radial H M q r

def mass (H a b : ℝ) := (a+b)*(1-H^2*(a^2+b^2))/2
def flux (H a b : ℝ) := a*b*(1-H^2*(a^2+a*b+b^2))
def factor (H a b r : ℝ) := H^2*(r^2+(a+b)*r+(a^2+a*b+b^2))-1

theorem Roots.hb (z : Roots H M q a b) : 0 < b := z.ha.trans z.ab

theorem clears (hr : 0 < r) :
    radial H M q r = 0 ↔ r^2 - 2*M*r - H^2*r^4 + q^2 = 0 := by
  unfold radial f
  field_simp
  constructor <;> intro h <;> linarith

/-- With the curvature scale fixed, the two radii recover the mass
and exactly the squared charge. -/
theorem roots_iff (ha : 0 < a) (ab : a < b) :
    Roots H M q a b ↔ M = mass H a b ∧ q^2 = flux H a b := by
  have hb := ha.trans ab
  constructor
  · intro z
    have x := (clears ha).mp z.first
    have y := (clears hb).mp z.last
    have m : M = mass H a b := by
      apply (mul_right_cancel₀ (show b-a ≠ 0 from (sub_pos.mpr ab).ne'))
      unfold mass
      linear_combination (x-y)/2
    refine ⟨m,?_⟩
    rw [m] at x
    unfold mass at x
    unfold flux
    linear_combination x
  · rintro ⟨m,e⟩
    refine ⟨ha,ab,(clears ha).mpr ?_,(clears hb).mpr ?_⟩ <;>
      rw [m,e] <;> unfold mass flux <;> ring

theorem Roots.data (z : Roots H M q a b) : M = mass H a b ∧ q^2 = flux H a b :=
  (roots_iff z.ha z.ab).mp z

theorem Roots.poly (z : Roots H M q a b) (hr : 0 < r) :
    r^2 * radial H M q r = (r-a)*(b-r)*factor H a b r := by
  rw [radial,f,z.data.1,z.data.2]
  unfold mass flux factor
  field_simp
  ring

theorem Roots.mass_pos (z : Roots H M q a b) : 0 < M := by
  have ha := z.ha
  have hb := z.hb
  have t : 0 ≤ 1-H^2*(a^2+a*b+b^2) := by
    apply nonneg_of_mul_nonneg_right _ (mul_pos ha hb)
    rw [←flux,←z.data.2]
    exact sq_nonneg q
  have p : 0 < 1-H^2*(a^2+b^2) := by
    by_cases e : H = 0
    · simp [e]
    · linarith [mul_pos (sq_pos_of_ne_zero e) (mul_pos ha hb)]
  rw [z.data.1,mass]
  exact div_pos (mul_pos (add_pos ha hb) p) (by norm_num)

theorem rise (ha : 0 < a) (ab : a < b) (h : 0 ≤ factor H a b a) (ar : a < r) :
    0 < factor H a b r := by
  have e : H ≠ 0 := by rintro rfl;norm_num [factor] at h
  have inc : 0 < H^2 * (r-a)*(r+2*a+b) := by
    have dr := sub_pos.mpr ar
    have hr := ha.trans ar
    have hb := ha.trans ab
    exact mul_pos (mul_pos (sq_pos_of_ne_zero e) dr) (by positivity)
  unfold factor at *
  linarith

/-- Testing the sign everywhere between the roots reduces to a
single endpoint inequality. It includes the double inner root. -/
theorem region_iff (z : Roots H M q a b) :
    Region H M q a b ↔ 0 ≤ factor H a b a := by
  constructor
  · intro p
    have c : Continuous (factor H a b) := by unfold factor;fun_prop
    apply ge_of_tendsto (c.continuousWithinAt (s := Set.Ioi a)).tendsto
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds z.ab)] with x u v
    have lo : a < x := u
    have hi : x < b := v
    have hx := z.ha.trans lo
    have w := mul_pos (sq_pos_of_pos hx) (p.inside x ⟨lo,hi⟩)
    rw [z.poly hx] at w
    exact (pos_of_mul_pos_right w (mul_pos (sub_pos.mpr lo) (sub_pos.mpr hi)).le).le
  · intro p
    refine ⟨z,fun x h => ?_⟩
    have hx := z.ha.trans h.1
    apply pos_of_mul_pos_right _ (sq_nonneg x)
    rw [z.poly hx]
    exact mul_pos (mul_pos (sub_pos.mpr h.1) (sub_pos.mpr h.2)) (rise z.ha z.ab p h.1)

theorem Region.inner (z : Region H M q a b) : 0 ≤ factor H a b a :=
  (region_iff z.toRoots).mp z

theorem Region.outer (z : Region H M q a b) : 0 < factor H a b b :=
  rise z.ha z.ab z.inner z.ab

theorem Region.nonflat (z : Region H M q a b) : H ≠ 0 := by
  intro h
  have e := z.inner
  norm_num [factor,h] at e

end
end Physics.HorizonPair
