module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Let a Weyl momentum be k/a in proper time, with volume a³. These are hypotheses
for extending one chiral block to a changing radius. Keep both complex amplitudes,
including their relative phase. No instantaneous eigenstate assumption is needed. -/
namespace Physics.MassWork
noncomputable section
set_option maxHeartbeats 900000

/-- Real coordinates of the two amplitudes A + i B and C + i D. -/
structure Pair where
  A : ℝ → ℝ
  B : ℝ → ℝ
  C : ℝ → ℝ
  D : ℝ → ℝ

variable (w : Pair)

def N (t : ℝ) := w.A t ^ 2 + w.B t ^ 2 + w.C t ^ 2 + w.D t ^ 2
def X (t : ℝ) := 2 * (w.A t * w.C t + w.B t * w.D t)
def Y (t : ℝ) := 2 * (w.A t * w.D t - w.B t * w.C t)
def Z (t : ℝ) := w.A t ^ 2 + w.B t ^ 2 - w.C t ^ 2 - w.D t ^ 2

/-- The real and imaginary parts of i ψ' = ((p,m),(m,-p)) ψ at one time. -/
structure Evolves (p m t : ℝ) : Prop where
  leftRe : HasDerivAt w.A (p*w.B t + m*w.D t) t
  leftIm : HasDerivAt w.B (-p*w.A t - m*w.C t) t
  rightRe : HasDerivAt w.C (m*w.B t - p*w.D t) t
  rightIm : HasDerivAt w.D (-m*w.A t + p*w.C t) t

theorem sphere (t : ℝ) : X w t ^ 2 + Y w t ^ 2 + Z w t ^ 2 = N w t ^ 2 := by
  unfold X Y Z N
  ring

/-- The energy bound and its equality conditions in one sum of squares. -/
theorem deficit (p m t : ℝ) :
    (p^2+m^2)*N w t^2 - (p*Z w t + m*X w t)^2 =
      (p*X w t - m*Z w t)^2 + (p^2+m^2)*Y w t^2 := by
  rw [← sphere]
  ring

variable {w} {t p q u v : ℝ} {a m : ℝ → ℝ} {k : ℝ}

theorem moments (h : Evolves w p q t) :
    HasDerivAt (N w) 0 t ∧ HasDerivAt (X w) (-2*p*Y w t) t ∧
    HasDerivAt (Y w) (2*p*X w t - 2*q*Z w t) t ∧ HasDerivAt (Z w) (2*q*Y w t) t := by
  obtain ⟨A,B,C,D⟩ := h
  refine ⟨((((A.pow 2).add (B.pow 2)).add (C.pow 2)).add (D.pow 2)).congr_deriv ?_,
    (((A.mul C).add (B.mul D)).const_mul 2).congr_deriv ?_,
    (((A.mul D).sub (B.mul C)).const_mul 2).congr_deriv ?_,
    ((((A.pow 2).add (B.pow 2)).sub (C.pow 2)).sub (D.pow 2)).congr_deriv ?_⟩ <;>
    simp [X,Y,Z] <;> ring

def energy (w : Pair) (k : ℝ) (a m : ℝ → ℝ) (t : ℝ) :=
  k / a t * Z w t + m t * X w t

def density (w : Pair) (k : ℝ) (a m : ℝ → ℝ) (t : ℝ) :=
  energy w k a m t / a t ^ 3

theorem momentum_rate (k : ℝ) (ha : a t ≠ 0) (da : HasDerivAt a u t) :
    HasDerivAt (fun s => k / a s) (-(u/a t)*(k/a t)) t := by
  exact ((hasDerivAt_const t k).div da ha).congr_deriv (by field_simp; ring)

/-- The two terms involving the relative phase cancel. -/
theorem energy_rate (ha : a t ≠ 0) (da : HasDerivAt a u t) (dm : HasDerivAt m v t)
    (h : Evolves w (k/a t) (m t) t) :
    HasDerivAt (energy w k a m) (-(u/a t)*(k/a t)*Z w t + v*X w t) t := by
  obtain ⟨_,dx,_,dz⟩ := moments h
  exact (((momentum_rate k ha da).mul dz).add (dm.mul dx)).congr_deriv (by ring)

/-- Radiation-weighted energy changes exactly by the change of the conformal
coupling a m, times the real chiral overlap. -/
theorem work (ha : a t ≠ 0) (da : HasDerivAt a u t) (dm : HasDerivAt m v t)
    (h : Evolves w (k/a t) (m t) t) :
    HasDerivAt (fun s => a s * energy w k a m s) ((u*m t+a t*v)*X w t) t := by
  refine (da.mul (energy_rate ha da dm h)).congr_deriv ?_
  unfold energy
  field_simp
  ring

/-- Homogeneous conservation, with the pressure still unknown. -/
def Conserved (a : ℝ → ℝ) (u : ℝ) (ρ : ℝ → ℝ) (P t : ℝ) : Prop :=
  HasDerivAt ρ (-3*(u/a t)*(ρ t + P)) t

/-- Includes turning points. When u = 0 conservation need not select any pressure. -/
theorem trace_iff (ha : a t ≠ 0) (da : HasDerivAt a u t) (dm : HasDerivAt m v t)
    (h : Evolves w (k/a t) (m t) t) (P : ℝ) :
    Conserved a u (density w k a m) P t ↔
      u * a t ^ 3 * (density w k a m t - 3*P) = (u*m t + a t*v)*X w t := by
  have d : HasDerivAt (density w k a m)
      (((u*m t + a t*v)*X w t - 4*u*energy w k a m t) / a t^4) t := by
    refine ((energy_rate ha da dm h).div (da.pow 3) (pow_ne_zero 3 ha)).congr_deriv ?_
    simp only [Pi.pow_apply,energy]
    field_simp
    ring
  unfold Conserved
  rw [show ∀ z, HasDerivAt (density w k a m) z t ↔
        ((u*m t + a t*v)*X w t - 4*u*energy w k a m t) / a t^4 = z from
      fun _ => ⟨fun e => d.unique e, fun e => d.congr_deriv e⟩]
  unfold density
  field_simp
  constructor <;> intro e <;> linarith

/-- A fixed proper mass leaves a trace m X / a³ in the convention ρ − 3P. -/
theorem fixed (ha : a t ≠ 0) (da : HasDerivAt a u t) (hu : u ≠ 0)
    (dm : HasDerivAt m 0 t) (h : Evolves w (k/a t) (m t) t) (P : ℝ) :
    Conserved a u (density w k a m) P t ↔
      density w k a m t - 3*P = m t * X w t / a t^3 := by
  rw [trace_iff ha da dm h, mul_zero, add_zero, mul_assoc, mul_assoc]
  rw [mul_right_inj' hu,eq_div_iff (pow_ne_zero 3 ha),mul_comm (a t ^ 3)]

/-- A fixed conformal gap, even a nonzero one, gives radiation pressure. -/
theorem conformal (ha : a t ≠ 0) (da : HasDerivAt a u t) (hu : u ≠ 0)
    (dm : HasDerivAt m v t) (hc : u*m t + a t*v = 0)
    (h : Evolves w (k/a t) (m t) t) (P : ℝ) :
    Conserved a u (density w k a m) P t ↔ density w k a m t = 3*P := by
  rw [trace_iff ha da dm h,hc,zero_mul,mul_eq_zero,sub_eq_zero]
  exact or_iff_right (mul_ne_zero hu (pow_ne_zero 3 ha))

end
end Physics.MassWork
