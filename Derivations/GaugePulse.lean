module

public import Derivations.ExpandingCylinder
public import Derivations.BeforeProjection
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

@[expose] public section

/-! A nonstationary homogeneous Yang–Mills connection with the exact same stress as the static spin
lift. Time is cylinder time up to `same_stress`. From `clock` on it is the proper time of the chart
`ExpandingCylinder.patch`. The solution tests how much information the quadratic stress retains. -/
namespace Physics.GaugePulse
noncomputable section
open scoped Matrix.Norms.Elementwise
open RoundGauge FieldTheory.Vacuum.ConcreteWeyl FieldTheory.Vacuum.Geometry
set_option maxHeartbeats 1200000

def sech (A k t : ℝ) := A / Real.cosh (k*t)
def velocity (A k t : ℝ) := -k * sech A k t * Real.tanh (k*t)

theorem dsech (A k t : ℝ) :
    HasDerivAt (sech A k) (velocity A k t) t := by
  have n := Real.cosh_pos (k*t)
  have d := ((hasDerivAt_id' t).const_mul k).cosh
  convert (hasDerivAt_const t A).div d n.ne' using 1
  · rfl
  unfold velocity sech
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp
  ring

theorem dvelocity (A k t : ℝ) :
    HasDerivAt (velocity A k) (k^2 * sech A k t * (1 - 2 / Real.cosh (k*t)^2)) t := by
  have n := Real.cosh_pos (k*t)
  have d := (hasDerivAt_id' t).const_mul k
  have tanh : HasDerivAt (fun s => Real.tanh (k*s)) (k/Real.cosh (k*t)^2) t := by
    simp only [Real.tanh_eq_sinh_div_cosh]
    convert d.sinh.div d.cosh n.ne' using 1
    linear_combination -(k/Real.cosh (k*t)^2) * Real.cosh_sq_sub_sinh_sq (k*t)
  convert ((dsech A k t).const_mul (-k)).mul tanh using 1
  · rfl
  unfold velocity
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp
  linear_combination k^2 * sech A k t * Real.cosh_sq_sub_sinh_sq (k*t)

theorem kinetic (A k t : ℝ) :
    velocity A k t ^ 2 = k^2 * sech A k t ^ 2 * (1 - 1 / Real.cosh (k*t)^2) := by
  have n := Real.cosh_pos (k*t)
  unfold velocity
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp
  linear_combination -(k^2 * sech A k t ^ 2) * Real.cosh_sq_sub_sinh_sq (k*t)

def φ := sech (Real.sqrt 2) (Real.sqrt 2)
def v := velocity (Real.sqrt 2) (Real.sqrt 2)
def a (t : ℝ) := (1 + φ t) / 2
def e (t : ℝ) := v t / 2
def b (t : ℝ) := (φ t^2 - 1) / 2
def w (t : ℝ) := -φ t * (φ t^2 - 1)

theorem dφ (t : ℝ) : HasDerivAt φ (v t) t := dsech _ _ _

theorem dv (t : ℝ) : HasDerivAt v (-2 * φ t * (φ t^2 - 1)) t := by
  have d := dvelocity (Real.sqrt 2) (Real.sqrt 2) t
  rw [Real.sq_sqrt (by norm_num)] at d
  convert d using 1
  · rfl
  unfold φ sech
  rw [div_pow,Real.sq_sqrt (by norm_num)]
  ring

theorem energy (t : ℝ) : v t^2 + (φ t^2 - 1)^2 = 1 := by
  rw [v,kinetic,Real.sq_sqrt (by norm_num)]
  unfold φ sech
  rw [div_pow,Real.sq_sqrt (by norm_num)]
  ring

theorem magnetic_energy (t : ℝ) :
    b t ^ 2 = BeforeProjection.energy (Higgs.neutral (φ t)) := by
  simp [BeforeProjection.energy,Higgs.size,Higgs.neutral,Complex.normSq_apply,b,pow_two]
  ring

theorem da (t : ℝ) : HasDerivAt a (e t) t := ((dφ t).const_add 1).div_const 2

theorem de (t : ℝ) : HasDerivAt e (w t) t := by
  convert (dv t).div_const 2 using 1
  · rfl
  unfold w
  ring

theorem db (t : ℝ) : HasDerivAt b (2*φ t*e t) t := by
  convert (((dφ t).pow 2).sub_const 1).div_const 2 using 1
  · rfl
  unfold e
  ring

def A (t : ℝ) := frame (a t)
def V (t : ℝ) := frame (e t)
def W (t : ℝ) := frame (w t)

private theorem lift {f : ℝ → ℝ} {x t : ℝ} (d : HasDerivAt f x t) :
    HasDerivAt (fun s => frame (f s)) (frame x) t := by
  have l (y : ℝ) : frame y = y • frame 1 := by
    funext i
    simp [frame]
  simp only [l]
  exact d.smul_const (frame 1)

theorem dA (t : ℝ) : HasDerivAt A (V t) t := lift (da t)
theorem dV (t : ℝ) : HasDerivAt V (W t) t := lift (de t)

theorem solves (t : ℝ) : vacuum (A t) (V t) (W t) := by
  rw [A,V,W,reduction]
  unfold w a
  push_cast
  ring

theorem spatial (t : ℝ) : magnetic (A t) = frame (b t) := by
  rw [A,curvature]
  congr 1
  unfold a b
  push_cast
  ring

/-- At time 0 the magnetic part of the curvature of this connection differs from that of the static
spin lift. The two have equal stress by `same_stress`. -/
theorem distinct : magnetic (A 0) ≠ magnetic spin := by
  rw [spatial,actual,curvature]
  intro eq
  have eq' : b 0 = -(1/2:ℝ) := by
    have hs := congrArg (fun T : Triple => T 1 0 1) eq
    norm_num [frame,clifford,spinB] at hs
    apply Complex.ofReal_injective
    push_cast
    exact hs
  norm_num [b,φ,sech] at eq'

theorem moving (t : ℝ) (ht : t ≠ 0) : V t ≠ 0 := by
  have n : e t ≠ 0 := by
    have s := Real.sinh_ne_zero.mpr (mul_ne_zero (show Real.sqrt 2 ≠ 0 by positivity) ht)
    have c := Real.cosh_pos (Real.sqrt 2*t)
    unfold e v velocity sech
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by simp) (by positivity))
      (div_ne_zero s c.ne')) (by norm_num)
  intro eq
  have hs := congrArg (fun T : Triple => T 1 0 1) eq
  simp [V,frame,clifford,spinB] at hs
  exact n hs

def inner (X Y : M) := -((X * Y).trace).re / 2

theorem pair (x y : ℝ) (i j : Fin 3) :
    inner (frame x i) (frame y j) = 4*x*y * Cylinder.gram i j := by
  rw [inner,Cylinder.gram,actual,curvature]
  simp only [frame,Matrix.smul_mul,Matrix.mul_smul,Matrix.trace_smul]
  norm_num [Complex.mul_re,Complex.mul_im]
  ring

def gram (t : ℝ) (i j : Fin 3) :=
  inner (V t i) (V t j) + inner (magnetic (A t) i) (magnetic (A t) j)

def poynting (t : ℝ) (i : Fin 3) :=
  inner (V t (i+1)) (magnetic (A t) (i+2)) - inner (V t (i+2)) (magnetic (A t) (i+1))

theorem same_gram (t : ℝ) (i j : Fin 3) : gram t i j = Cylinder.gram i j := by
  rw [gram,spatial,V,pair,pair]
  unfold e b
  linear_combination Cylinder.gram i j * energy t

theorem no_flux (t : ℝ) (i : Fin 3) : poynting t i = 0 := by
  rw [poynting,spatial,V,pair,pair,Cylinder.spin_gram,Cylinder.spin_gram]
  have ne : i+1 ≠ i+2 := by fin_cases i <;> decide
  simp [ne,Ne.symm ne]

open FieldTheory.Cartan.Contractions

def density (r t : ℝ) := (∑ i, gram t i i) / (2*r^4)

def stress (r t : ℝ) : Idx → Idx → ℝ :=
  Fin.cases (Fin.cases (-density r t) (fun j => poynting t j / r^4))
    (fun i => Fin.cases (-poynting t i / r^4) fun j =>
      (if i = j then density r t else 0) - gram t i j/r^4)

theorem same_stress (r t : ℝ) : stress r t = Cylinder.stress r := by
  funext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [stress,Cylinder.stress,density,Cylinder.density,same_gram,no_flux]
open ExpandingCylinder (u h radius)
open FieldTheory.Cartan.FieldVacuum (Point)

/-- The cylinder clock expressed in proper time on the nonconstant chart. -/
def clock (m t : ℝ) := (Real.log (1-u m t) - Real.log (1+u m t))/m

theorem dclock {m : ℝ} (hm : m ≠ 0) (t : ℝ) :
    HasDerivAt (clock m) (u m t) t := by
  have x := ExpandingCylinder.upos m t
  have y := ExpandingCylinder.gap m t
  have n : 0 < 1-u m t := by nlinarith
  have z : 0 < 1+u m t := by positivity
  have d := ExpandingCylinder.du m t
  convert (((d.const_sub 1).log n.ne').sub ((d.const_add 1).log z.ne')).div_const m using 1
  · rfl
  unfold h
  field_simp
  ring

def potential (m : ℝ) := A ∘ clock m
def speed (m t : ℝ) := u m t • V (clock m t)

theorem changing {m : ℝ} (hm : m ≠ 0) (t : ℝ) : speed m t ≠ 0 := by
  have x := ExpandingCylinder.upos m t
  have y := ExpandingCylinder.gap m t
  have z : clock m t ≠ 0 := div_ne_zero
    (sub_ne_zero.mpr (Real.log_lt_log (by nlinarith) (by linarith)).ne) hm
  exact smul_ne_zero x.ne' (moving _ z)

theorem properTime {m : ℝ} (hm : m ≠ 0) (t : ℝ) :
    HasDerivAt (potential m) (speed m t) t ∧
    gauss (potential m t) (speed m t) = 0 ∧
    HasDerivAt (speed m) (-(h m t • speed m t) -
      u m t ^ 2 • covCurl (potential m t) (magnetic (potential m t))) t := by
  have d := dclock hm t
  refine ⟨(dA _).scomp t d,?_,?_⟩
  · have frame_scale (x y : ℝ) : x • frame y = frame (↑x * ↑y) := by
      funext i
      simp [frame,mul_smul]
    simp only [potential,speed,Function.comp_apply,A,V,frame_scale,constraint]
  · have eq := (solves (clock m t)).2
    have w' := eq_neg_of_add_eq_zero_left eq
    have g := (ExpandingCylinder.du m t).smul ((dV _).scomp t d)
    rw [w'] at g
    have z : -(h m t • speed m t) - u m t ^ 2 • covCurl (potential m t) (magnetic (potential m t)) =
        u m t • (u m t • -covCurl (A (clock m t)) (magnetic (A (clock m t)))) +
        (-h m t * u m t) • (V ∘ clock m) t := by
      simp only [speed,potential,Function.comp_apply]
      module
    rw [z]
    exact g

/-- The electric curvature has one spatial leg, the magnetic two. -/
def electric (m t : ℝ) (i : Fin 3) := u m t • speed m t i
def spatialField (m t : ℝ) (i : Fin 3) := u m t ^ 2 • magnetic (potential m t) i

private theorem scale (x : ℝ) (X Y : M) :
    inner (x • X) (x • Y) = x ^ 2 * inner X Y := by
  simp only [inner,Matrix.smul_mul,Matrix.mul_smul,Matrix.trace_smul,Complex.real_smul]
  simp
  ring

theorem measured (m t : ℝ) (i j : Fin 3) :
    inner (electric m t i) (electric m t j) +
      inner (spatialField m t i) (spatialField m t j) =
        Cylinder.gram i j / radius m t^4 ∧
    inner (electric m t i) (spatialField m t j) -
      inner (electric m t j) (spatialField m t i) = 0 := by
  have g (k : Fin 3) : electric m t k = u m t ^ 2 • V (clock m t) k := by
    simp [electric,speed,pow_two,smul_smul]
  simp only [g,spatialField,potential,Function.comp_apply,scale]
  constructor
  · rw [← mul_add,← gram,same_gram]
    unfold u
    ring
  · rw [spatial,V,pair,pair,Cylinder.spin_gram,Cylinder.spin_gram]
    simp [eq_comm]

theorem source (m : ℝ) (p : Point) (s : ℝ) (i j : Idx) :
    ExpandingCylinder.total m p i j = 4 * stress (radius m (p 0)) s i j := by
  rw [same_stress,ExpandingCylinder.components,Cylinder.components]
  unfold ExpandingCylinder.weight u
  split_ifs <;> ring

/-- At any point of the chart `ExpandingCylinder.patch` with rate m, the mixed Einstein tensor at
scale √(1/2), cosmological term included, equals four times the stress of the pulse in every
component exactly when m² = 2. The factor four is the triad normalization. -/
theorem coupled (m : ℝ) (p : Point) :
    (∀ i j, Gravity.einsteinTensor (ExpandingCylinder.patch m) (Real.sqrt (1/2)) p i j =
      4 * stress (radius m (p 0)) (clock m (p 0)) i j) ↔ m^2 = 2 := by
  simp only [← source]
  exact ExpandingCylinder.rate_iff m p

end
end Physics.GaugePulse
