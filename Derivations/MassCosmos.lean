module

public import Derivations.MassExchange
public import Derivations.MassTrace
public import Derivations.MassGeometry
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

@[expose] public section

/-! A closed homogeneous solution with energy exchange. The momentum is 3/2
in unit-radius coordinates. The scalar sets the proper chiral coupling.
The potential is engineered for this trajectory and is unbounded below at
large field. This is an existence test within the isotropic model. -/
namespace Physics.MassCosmos
noncomputable section
open MassGeometry MassWork MassExchange TraceResponse
open FieldTheory.Cartan FieldTheory.Cartan.Contractions
open FieldTheory.Cartan.FieldVacuum (curvature Point)
set_option maxHeartbeats 1500000

theorem first (t : ℝ) : speed t ^ 2 = radius t ^ 2 - 7/10 := by
  rw [speed,radius,mul_pow,mul_pow,Real.sq_sqrt (by norm_num),Real.cosh_sq]
  ring

def field (t : ℝ) := 2 / radius t
def velocity (t : ℝ) := -2 * speed t / radius t ^ 2
def potential (x : ℝ) := x^2 - 11 * x^4 / 160
def force (x : ℝ) := 2*x - 11*x^3 / 40
def phase (t : ℝ) := (5/2/Real.sqrt (7/10)) * Real.arctan (Real.sinh t)

theorem phase_rate (t : ℝ) : HasDerivAt phase (5/2/radius t) t := by
  refine ((Real.hasDerivAt_sinh t).arctan.const_mul _).congr_deriv ?_
  rw [radius,add_comm 1,← Real.cosh_sq]
  have := Real.cosh_pos t
  field_simp

def re (t : ℝ) := Real.cos (phase t) / Real.sqrt 5
def im (t : ℝ) := -Real.sin (phase t) / Real.sqrt 5
def state : Pair := ⟨fun t => 2 * re t, fun t => 2 * im t, re, im⟩

theorem moments (t : ℝ) : N state t = 1 ∧ X state t = 4/5 ∧ Z state t = 3/5 := by
  have u : re t ^ 2 + im t ^ 2 = 1/5 := by
    rw [re,im,div_pow,div_pow,neg_sq,Real.sq_sqrt (by norm_num),← add_div,
      Real.cos_sq_add_sin_sq]
  simp only [N,X,Z,state]
  constructor
  · linarith
  constructor <;> linarith

theorem evolves (t : ℝ) : Evolves state (3/2/radius t) (1*field t) t := by
  have dp := phase_rate t
  have dr : HasDerivAt re ((5/2/radius t) * im t) t := by
    refine (dp.cos.div_const _).congr_deriv ?_
    unfold im
    ring
  have di : HasDerivAt im (-(5/2/radius t) * re t) t := by
    refine (dp.sin.neg.div_const _).congr_deriv ?_
    unfold re
    ring
  refine ⟨(dr.const_mul 2).congr_deriv ?_,(di.const_mul 2).congr_deriv ?_,
    dr.congr_deriv ?_,di.congr_deriv ?_⟩ <;> simp only [state,field] <;> ring

theorem equations (t : ℝ) :
    HasDerivAt field (velocity t) t ∧
    HasDerivAt potential (force (field t)) (field t) ∧
    Driven state radius velocity 1 (speed t) (force (field t)) t := by
  have ht := pos t
  refine ⟨((hasDerivAt_const t (2:ℝ)).div (dr t) ht.ne').congr_deriv ?_,
    (((hasDerivAt_id' (field t)).pow 2).sub
      ((((hasDerivAt_id' (field t)).pow 4).const_mul 11).div_const 160)).congr_deriv ?_,
    (((ds t).const_mul (-2)).div ((dr t).pow 2) (pow_ne_zero 2 ht.ne')).congr_deriv ?_⟩
  · unfold velocity
    ring
  · unfold force
    ring
  · rw [(moments t).2.1]
    simp only [velocity,field,force,Pi.pow_apply]
    field_simp
    ring_nf
    rw [first]
    ring

theorem exchange (t : ℝ) :
    transfer state 1 radius velocity t = -8 * speed t / (5*radius t^5) ∧
    (transfer state 1 radius velocity t = 0 ↔ t = 0) := by
  have ht := pos t
  have e : transfer state 1 radius velocity t = -8 * speed t / (5*radius t^5) := by
    rw [transfer,(moments t).2.1,velocity]
    field_simp
    ring
  rw [e]
  simp [div_eq_zero_iff,speed,Real.sinh_eq_zero,ht.ne']

def densitySum (c d t : ℝ) := c * block state (3/2) 1 radius field t +
    d * scalar field velocity potential t

def pressureSum (c d t : ℝ) := c * pressure state (3/2) radius t +
    d * scalarPressure field velocity potential t

theorem totals (t : ℝ) : densitySum 1 1 t = 6/radius t^2 ∧
    pressureSum 1 1 t = -2/radius t^2 := by
  have ht := pos t
  simp only [densitySum,pressureSum,block,density,energy,pressure,scalar,scalarPressure,
    (moments t).2.1,(moments t).2.2,field,velocity,potential]
  constructor <;> field_simp <;> ring_nf <;> rw [first] <;> ring

def matched (H c d t : ℝ) : Prop :=
  response H (Gravity.flrw (radius t) (speed t) (radius t) 1) =
    MassTrace.fluid 1 (densitySum c d t) (pressureSum c d t)

theorem criterion (H c d t : ℝ) :
    matched H c d t ↔
      3*(1-H^2)*radius t^4 + (9/10-6*d)*radius t^2 = 5/2*(c-d) ∧
      (1-H^2)*radius t^4 = -17/30*(c-d) := by
  have ht := pos t
  rw [matched,MassTrace.friedmann,div_self ht.ne']
  simp only [densitySum,pressureSum,block,density,energy,pressure,scalar,scalarPressure,
    (moments t).2.1,(moments t).2.2,field,velocity,potential,div_pow,mul_pow,first]
  field_simp
  constructor <;> rintro ⟨f,g⟩ <;> constructor <;> linarith

theorem unique (H c d : ℝ) : (∀ t, matched H c d t) ↔
    H^2 = 1 ∧ c = 3/20 ∧ d = 3/20 := by
  constructor
  · intro h
    obtain ⟨f,g⟩ := (criterion H c d 0).mp (h 0)
    have k := ((criterion H c d 1).mp (h 1)).2
    have u : radius 0 ^ 2 = 7/10 := by
      rw [radius,Real.cosh_zero,mul_one,Real.sq_sqrt (by norm_num)]
    have v : 0 < speed 1 := mul_pos (by positivity) (Real.sinh_pos_iff.mpr one_pos)
    have r : radius 0 ^ 2 < radius 1 ^ 2 := by linarith [first 1,sq_pos_of_pos v]
    have s : radius 0 ^ 4 < radius 1 ^ 4 := by nlinarith [sq_nonneg (radius 0)]
    have one : 1-H^2 = 0 := by
      by_contra ne
      exact s.ne (mul_left_cancel₀ ne (g.trans k.symm))
    rw [one,mul_zero,zero_mul,u] at f
    rw [one,zero_mul] at g
    exact ⟨by linarith,by linarith,by linarith⟩
  · rintro ⟨h,rfl,rfl⟩ t
    rw [criterion,h]
    constructor <;> ring

/-- Use the Levi-Civita curvature computed from the frame at every event.
The two source coefficients are initially independent. -/
theorem einstein (H c d : ℝ) :
    (∀ p : Point, response H (curvature patch.E patch.Γ p) =
      MassTrace.fluid 1 (densitySum c d (p 0)) (pressureSum c d (p 0))) ↔
    H^2 = 1 ∧ c = 3/20 ∧ d = 3/20 := by
  have e (p : Point) : response H (curvature patch.E patch.Γ p) =
      response H (Gravity.flrw (radius (p 0)) (speed (p 0)) (radius (p 0)) 1) := by
    funext i j
    rw [response,response,shape]
  simp only [e]
  rw [← unique]
  exact ⟨fun h t => h (fun _ => t), fun h p => h (p 0)⟩

open FieldTheory.Vacuum FieldTheory.Vacuum.WeylBasis FieldTheory.Vacuum.ConcreteWeyl

/-- For the negative Weyl frequency, the two coordinates in the positive
momentum convention used above are exchanged. -/
def spin (k : Mode) (η : ℝ) :=
  (Evolution.phase (5/2) η * (↑(Real.sqrt 5):ℂ)⁻¹) • Dirac.data k 1 2

def clock (t : ℝ) := phase t / (5/2)

theorem clock_rate (t : ℝ) : HasDerivAt clock (1/radius t) t :=
  ((phase_rate t).div_const (5/2)).congr_deriv (by ring)

theorem spin_solves {k : Mode} (hk : omega k = -(3/2)) : Dirac.Solves 2 (spin k) := by
  have eigen : Mass.block 2 (Dirac.data k 1 2) = ((5/2:ℝ):ℂ) • Dirac.data k 1 2 := by
    let z := coreMode k
    change (dirac ((1:ℂ) • z) + ((2:ℝ):ℂ) • ((2:ℂ) • z),
      ((2:ℝ):ℂ) • ((1:ℂ) • z) - dirac ((2:ℂ) • z)) = _
    simp only [z,map_smul,coreMode_frequency,hk,Dirac.data]
    push_cast
    exact Prod.ext (by dsimp; module) (by dsimp; module)
  intro t
  refine ((Evolution.mode_derivative (5/2) t (↑(Real.sqrt 5):ℂ)⁻¹).smul_const
    (Dirac.data k 1 2)).congr_deriv ?_
  rw [spin,map_smul,eigen]
  module

theorem coordinates (k : Mode) :
    project k (spin k ∘ clock) = ⟨state.C,state.D,state.A,state.B⟩ := by
  have unit : inner ℂ (coreMode k) (coreMode k) = 1 := by
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (E := Spinor),orthonormal_coreMode.1 k]
    simp
  have eq (t : ℝ) : clock t * (5/2) = phase t := by rw [clock]; ring
  unfold project
  congr 1 <;> funext t <;>
    simp only [Function.comp_apply,spin,Dirac.data,Prod.smul_fst,Prod.smul_snd,
      inner_smul_right (𝕜 := ℂ) (E := Spinor),unit,mul_one,Evolution.phase,eq,state,re,im,
      ← div_eq_mul_inv] <;>
    simp only [Complex.mul_re,Complex.mul_im,Complex.div_ofReal_re,Complex.div_ofReal_im,
      Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,Complex.re_ofNat,Complex.im_ofNat,
      Real.cos_neg,Real.sin_neg] <;> ring

/-- The scalar, the two chiral amplitudes and the gravitational response on
one chart. The fermion comes from the original strong conformal equation. -/
theorem joint :
    (∃ k, omega k = -(3/2) ∧ Dirac.Solves 2 (spin k) ∧
      project k (spin k ∘ clock) = ⟨state.C,state.D,state.A,state.B⟩) ∧
    (∀ t, HasDerivAt clock (1/radius t) t ∧ N state t = 1 ∧
      Evolves state (3/2/radius t) (1*field t) t ∧
      HasDerivAt field (velocity t) t ∧
      HasDerivAt potential (force (field t)) (field t) ∧
      Driven state radius velocity 1 (speed t) (force (field t)) t) ∧
    Single.regular patch ∧
    (∀ p : Point, response 1 (curvature patch.E patch.Γ p) =
      MassTrace.fluid 1 (densitySum (3/20) (3/20) (p 0)) (pressureSum (3/20) (3/20) (p 0))) := by
  obtain ⟨k,hk⟩ := Frequency.attained 0
  norm_num at hk
  exact ⟨⟨k,hk,spin_solves hk,coordinates k⟩,
    fun t => ⟨clock_rate t,(moments t).1,evolves t,equations t⟩,
    MassGeometry.regular,(einstein _ _ _).mpr (by norm_num)⟩

end
end Physics.MassCosmos
