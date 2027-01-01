module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! Inverse closed FLRW problem. The source is specified independently
of the unknown geometry. Write b = a'/a, z = 1/a², and L = Λ².
The equations determine how z varies with q for a moving, active signal. -/

namespace Physics.SourceEvolution
noncomputable section
set_option maxHeartbeats 1600000

/-- The two independent equations in the mixed tensor, in variables b,z.
The kinematic equation for z uses positive spatial curvature. -/
structure Closed (b z q : ℝ → ℝ) (L A B : ℝ) : Prop where
  pos : ∀ t, 0 < z t
  dz : ∀ t, HasDerivAt z (-2*b t*z t) t
  db : ∀ t, HasDerivAt b (L - (A*q t + B*q t^2)/2 - b t^2) t
  energy : ∀ t, b t^2 + z t = L + (A*q t + B*q t^2)/2

variable {b z q : ℝ → ℝ} {m L A B : ℝ}

/-- Differentiating the first integral gives a constraint valid even
at zeros of the intensity for signed coefficients. -/
theorem constraint (sol : Closed b z q L A B) (pos : ∀ t, 0 < q t)
    (dq : ∀ t, HasDerivAt q (-m*q t*(1-q t)) t) (t : ℝ) :
    4*(A+B*q t)*b t = m*(1-q t)*(A+2*B*q t) := by
  have d := ((sol.db t).pow 2).add (sol.dz t)
  have e := (((dq t).const_mul A).add (((dq t).pow 2).const_mul B)).div_const 2
  have eq : (fun s => b s^2 + z s) = fun s => L + (A*q s + B*q s^2)/2 :=
    funext sol.energy
  change HasDerivAt (fun s => b s^2 + z s) _ t at d
  rw [eq] at d
  have c := d.unique (e.const_add L)
  apply mul_left_cancel₀ (pos t).ne'
  linear_combination -2*c - 4*b t * sol.energy t

private theorem interpolate (c₀ c₁ c₂ c₃ c₄ : ℝ)
    (p : ∀ x : ℝ, 0 < x → x < 1 →
      c₀ + c₁*x + c₂*x^2 + c₃*x^3 + c₄*x^4 = 0) :
    c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 ∧ c₄ = 0 := by
  have a := p (1/6) (by norm_num) (by norm_num)
  have b := p (2/6) (by norm_num) (by norm_num)
  have c := p (3/6) (by norm_num) (by norm_num)
  have d := p (4/6) (by norm_num) (by norm_num)
  have e := p (5/6) (by norm_num) (by norm_num)
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination 5*a - 10*b + 10*c - 5*d + e
  · linear_combination -77/2*a + 107*b - 117*c + 61*d - 25/2*e
  · linear_combination 213/2*a - 354*b + 441*c - 246*d + 105/2*e
  · linear_combination 54*a - 216*b + 324*c - 216*d + 54*e

private theorem coefficients (sol : Closed b z q L A B) (pos : ∀ t, 0 < q t)
    (dq : ∀ t, HasDerivAt q (-m*q t*(1-q t)) t)
    (rangeQ : ∀ x : ℝ, 0 < x → x < 1 → ∃ t, q t = x) :
    -A^2*(16*L-m^2) = 0 ∧
    2*A*(4*A^2 + A*m^2 - 16*B*L) = 0 ∧
    24*A^2*B - 3*A^2*m^2 + 12*A*B*m^2 - 16*B^2*L + 4*B^2*m^2 = 0 ∧
    4*B^2*(2*B-m^2) = 0 := by
  apply interpolate _ _ _ (12*A*B*(2*B-m^2))
  intro x hx ux
  obtain ⟨t,rfl⟩ := rangeQ x hx ux
  have d := ((((dq t).const_mul B).const_add A).const_mul 4).mul (sol.db t)
  have e := (((dq t).const_sub 1).const_mul m).mul (((dq t).const_mul (2*B)).const_add A)
  have f : (fun s => 4*(A+B*q s)*b s) = fun s => m*(1-q s)*(A+2*B*q s) :=
    funext (constraint sol pos dq)
  change HasDerivAt (fun s => 4*(A+B*q s)*b s) _ t at d
  rw [f] at d
  have g := d.unique e
  linear_combination -4*(A+B*q t)*g +
    (4*B*(-m*q t*(1-q t)) - 4*(A+B*q t)*b t - m*(1-q t)*(A+2*B*q t)) *
      constraint sol pos dq t

/-- The second algebraic branch would have zero sectional curvature
of the spatial slices at the midpoint. Positivity of z excludes it. -/
private theorem parameters (sol : Closed b z q L A B) (pos : ∀ t, 0 < q t)
    (dq : ∀ t, HasDerivAt q (-m*q t*(1-q t)) t)
    (rangeQ : ∀ x : ℝ, 0 < x → x < 1 → ∃ t, q t = x)
    (moving : m ≠ 0) (active : A ≠ 0 ∨ B ≠ 0) :
    A = 0 ∧ B = m^2/2 ∧ L = m^2/4 := by
  obtain ⟨c₀,c₁,c₂,c₄⟩ := coefficients sol pos dq rangeQ
  have m2 := pow_ne_zero 2 moving
  have bn : B ≠ 0 := by
    intro e
    have an := active.resolve_right (not_not.mpr e)
    rw [e] at c₂
    have s : A^2*m^2 = 0 := by linarith
    exact mul_ne_zero (pow_ne_zero 2 an) m2 s
  have be : B = m^2/2 := by
    have e := (mul_eq_zero.mp c₄).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 bn))
    linarith
  rw [be] at c₁ c₂
  have ae : A = 0 := by
    by_contra n
    have l : L = m^2/16 := by
      have e := (mul_eq_zero.mp c₀).resolve_left (neg_ne_zero.mpr (pow_ne_zero 2 n))
      linarith
    rw [l] at c₁ c₂
    have u : A*((2*A+m^2)*(4*A-m^2)) = 0 := by linear_combination c₁
    have v : m^2*((2*A+m^2)*(6*A+m^2)) = 0 := by linear_combination 4/3*c₂
    have w : 2*A+m^2 = 0 := by
      by_contra f
      have i := (mul_eq_zero.mp ((mul_eq_zero.mp u).resolve_left n)).resolve_left f
      have j := (mul_eq_zero.mp ((mul_eq_zero.mp v).resolve_left m2)).resolve_left f
      exact m2 (by linarith)
    obtain ⟨t,ht⟩ := rangeQ (1/2) (by norm_num) (by norm_num)
    have e := sol.energy t
    rw [ht,be,l] at e
    linarith [sq_nonneg (b t),sol.pos t]
  rw [ae] at c₂
  have s : (m^2)^2*(m^2-4*L) = 0 := by linear_combination c₂
  have f := (mul_eq_zero.mp s).resolve_left (pow_ne_zero 2 m2)
  exact ⟨ae,be,by linarith⟩

/-- In normalized positive curvature, the entire scale and expansion
rate are fixed by an independently given moving source in this span.
At least one of the two coefficients must be nonzero. -/
theorem recover (sol : Closed b z q L A B) (pos : ∀ t, 0 < q t)
    (dq : ∀ t, HasDerivAt q (-m*q t*(1-q t)) t)
    (rangeQ : ∀ x : ℝ, 0 < x → x < 1 → ∃ t, q t = x)
    (moving : m ≠ 0) (active : A ≠ 0 ∨ B ≠ 0) :
    A = 0 ∧ B = m^2/2 ∧ L = m^2/4 ∧
      ∀ t, b t = m/2*(1-q t) ∧ z t = m^2/2*q t := by
  obtain ⟨ae,be,le⟩ := parameters sol pos dq rangeQ moving active
  refine ⟨ae,be,le,fun t => ?_⟩
  have c := constraint sol pos dq t
  have e := sol.energy t
  rw [ae,be] at c
  rw [ae,be,le] at e
  have h : b t = m/2*(1-q t) := by
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 moving) (pos t).ne')
    linear_combination c/2
  rw [h] at e
  exact ⟨h,by linear_combination e⟩

/-- Conversion from the two curvature coefficients of an otherwise
arbitrary positive, twice differentiable radius. -/
theorem of_radius {a u w : ℝ → ℝ} (ha : ∀ t, 0 < a t)
    (da : ∀ t, HasDerivAt a (u t) t) (du : ∀ t, HasDerivAt u (w t) t)
    (eq : ∀ t, w t / a t = L - (A*q t + B*q t^2)/2 ∧
      (u t / a t)^2 + (a t)⁻¹^2 = L + (A*q t + B*q t^2)/2) :
    Closed (fun t => u t / a t) (fun t => (a t)⁻¹^2) q L A B := by
  refine ⟨fun t => pow_pos (inv_pos.mpr (ha t)) _,?_,?_,fun t => (eq t).2⟩
  · intro t
    have n := (ha t).ne'
    convert ((da t).inv n).pow 2 using 1
    simp only [Pi.inv_apply,div_eq_mul_inv,← inv_pow]
    ring
  · intro t
    have n := (ha t).ne'
    rw [← (eq t).1]
    convert (du t).div (da t) n using 1
    field_simp

end
end Physics.SourceEvolution
