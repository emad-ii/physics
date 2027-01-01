module

public import Derivations.MassExpansion
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

/-! A homogeneous canonical scalar supplies the proper mass gφ of one chiral
block. The volume and momentum scale as in MassWork. Keep its pressure at
fixed proper mass, so mass work is counted as transfer to the other sector.
The coupling, scalar kinetic normalization and potential are model inputs. -/

namespace Physics.MassExchange
noncomputable section
open MassWork
set_option maxHeartbeats 900000

def block (w : Pair) (k g : ℝ) (a φ : ℝ → ℝ) :=
  density w k a (fun s => g * φ s)

def scalar (φ v V : ℝ → ℝ) (t : ℝ) := v t ^ 2 / 2 + V (φ t)
def scalarPressure (φ v V : ℝ → ℝ) (t : ℝ) := v t ^ 2 / 2 - V (φ t)

def transfer (w : Pair) (g : ℝ) (a v : ℝ → ℝ) (t : ℝ) := g * v t * X w t / a t^3

/-- F is the derivative of the potential evaluated at the field value. -/
def Driven (w : Pair) (a v : ℝ → ℝ) (g u F t : ℝ) :=
  HasDerivAt v (-3*(u/a t)*v t - F - g*X w t/a t^3) t

variable {w : Pair} {a φ v V : ℝ → ℝ} {g k u F t : ℝ}

theorem block_rate (ha : 0 < a t) (da : HasDerivAt a u t) (dφ : HasDerivAt φ (v t) t)
    (e : Evolves w (k/a t) (g*φ t) t) :
    HasDerivAt (block w k g a φ)
      (-3*(u/a t)*(block w k g a φ t + pressure w k a t) + transfer w g a v t) t := by
  refine ((energy_rate ha.ne' da (dφ.const_mul g) e).div (da.pow 3)
    (pow_ne_zero 3 ha.ne')).congr_deriv ?_
  simp only [block,density,energy,pressure,Pi.pow_apply,transfer]
  field_simp
  ring

/-- With arbitrary field acceleration the scalar continuity residual is
the velocity times the scalar equation without the matter source. -/
theorem scalar_rate (a : ℝ → ℝ) (u : ℝ) {b : ℝ} (dφ : HasDerivAt φ (v t) t)
    (dv : HasDerivAt v b t) (dV : HasDerivAt V F (φ t)) :
    HasDerivAt (scalar φ v V)
      (-3*(u/a t)*(scalar φ v V t + scalarPressure φ v V t) +
        v t * (b + 3*(u/a t)*v t + F)) t := by
  refine (((dv.pow 2).div_const 2).add (dV.comp t dφ)).congr_deriv ?_
  simp only [scalar,scalarPressure]
  ring

/-- Total conservation recovers the source even at a turning radius.
An instant of zero scalar velocity cannot fix the acceleration. -/
theorem source_iff (ha : 0 < a t) (da : HasDerivAt a u t) (dφ : HasDerivAt φ (v t) t)
    (dv : DifferentiableAt ℝ v t) (dV : HasDerivAt V F (φ t))
    (e : Evolves w (k/a t) (g*φ t) t) :
    Conserved a u (fun s => block w k g a φ s + scalar φ v V s)
      (pressure w k a t + scalarPressure φ v V t) t ↔
      v t = 0 ∨ Driven w a v g u F t := by
  have h := (block_rate ha da dφ e).add (scalar_rate a u dφ dv.hasDerivAt dV)
  let b := -3*(u/a t)*v t - F - g*X w t/a t^3
  have eq : Driven w a v g u F t ↔ deriv v t = b :=
    ⟨fun d => dv.hasDerivAt.unique d,fun d => dv.hasDerivAt.congr_deriv d⟩
  rw [eq,← sub_eq_zero (a := deriv v t),← mul_eq_zero]
  unfold Conserved
  have diff : transfer w g a v t + v t * (deriv v t + 3*(u/a t)*v t + F) =
      v t * (deriv v t - b) := by unfold transfer b; ring
  rw [← diff]
  constructor
  · intro d
    linarith only [h.unique d]
  · intro d
    exact h.congr_deriv (by linarith only [d])

theorem conserved (ha : 0 < a t) (da : HasDerivAt a u t) (dφ : HasDerivAt φ (v t) t)
    (dv : Driven w a v g u F t) (dV : HasDerivAt V F (φ t))
    (e : Evolves w (k/a t) (g*φ t) t) :
    Conserved a u (fun s => block w k g a φ s + scalar φ v V s)
      (pressure w k a t + scalarPressure φ v V t) t :=
  (source_iff ha da dφ (HasDerivAt.differentiableAt dv) dV e).mpr (Or.inr dv)

/-- Weight both the density and pressure of each sector by its gravitational
coefficient. The coefficients are constants. -/
theorem weighted_iff (ha : 0 < a t) (da : HasDerivAt a u t) (dφ : HasDerivAt φ (v t) t)
    (dv : Driven w a v g u F t) (dV : HasDerivAt V F (φ t))
    (e : Evolves w (k/a t) (g*φ t) t) (c d : ℝ) :
    Conserved a u (fun s => c * block w k g a φ s + d * scalar φ v V s)
      (c * pressure w k a t + d * scalarPressure φ v V t) t ↔
      c = d ∨ transfer w g a v t = 0 := by
  have ds : HasDerivAt (scalar φ v V)
      (-3*(u/a t)*(scalar φ v V t + scalarPressure φ v V t) - transfer w g a v t) t := by
    refine (scalar_rate a u dφ dv dV).congr_deriv ?_
    unfold transfer
    ring
  have h := ((block_rate ha da dφ e).const_mul c).add (ds.const_mul d)
  rw [← sub_eq_zero (a := c),← mul_eq_zero]
  unfold Conserved
  constructor
  · intro z
    linarith only [h.unique z]
  · intro z
    exact h.congr_deriv (by linarith only [z])

theorem coupling (ha : 0 < a t) (da : HasDerivAt a u t) (dφ : HasDerivAt φ (v t) t)
    (dv : Driven w a v g u F t) (dV : HasDerivAt V F (φ t))
    (e : Evolves w (k/a t) (g*φ t) t) (j : transfer w g a v t ≠ 0) {c d : ℝ}
    (law : Conserved a u (fun s => c * block w k g a φ s + d * scalar φ v V s)
      (c * pressure w k a t + d * scalarPressure φ v V t) t) :
    c = d :=
  ((weighted_iff ha da dφ dv dV e c d).mp law).resolve_right j

/-- Given the acceleration equation, the coupled system propagates one
Friedmann constant. Its value remains initial data. -/
theorem friedmann {h F : ℝ → ℝ} (K κ : ℝ) (ha : ∀ t, 0 < a t)
    (da : ∀ t, HasDerivAt a (a t*h t) t)
    (dφ : ∀ t, HasDerivAt φ (v t) t) (dv : ∀ t, Driven w a v g (a t*h t) (F t) t)
    (dV : ∀ t, HasDerivAt V (F t) (φ t)) (e : ∀ t, Evolves w (k/a t) (g*φ t) t)
    (dh : ∀ t, HasDerivAt h (K/a t^2 - κ*((block w k g a φ t + scalar φ v V t) +
      (pressure w k a t + scalarPressure φ v V t))/2) t) (s t : ℝ) :
    h s^2 + K/a s^2 - κ*(block w k g a φ s + scalar φ v V s)/3 =
      h t^2 + K/a t^2 - κ*(block w k g a φ t + scalar φ v V t)/3 :=
  MassWork.friedmann (ρ := fun i => block w k g a φ i + scalar φ v V i)
    (P := fun i => pressure w k a i + scalarPressure φ v V i) K κ ha da dh
    (fun i => conserved (ha i) (da i) (dφ i) (dv i) (dV i) (e i)) s t

open Filter Topology in
/-- Conversely, a Friedmann constraint with a constant offset near an event
and the acceleration equation there force the same gravitational coupling
whenever the two sectors exchange energy. No division by h is needed. -/
theorem gravitating {h : ℝ → ℝ} {K L c d : ℝ}
    (ha : 0 < a t) (da : HasDerivAt a (a t*h t) t) (dφ : HasDerivAt φ (v t) t)
    (dv : Driven w a v g (a t*h t) F t) (dV : HasDerivAt V F (φ t))
    (e : Evolves w (k/a t) (g*φ t) t) (j : transfer w g a v t ≠ 0)
    (constraint : ∀ᶠ s in 𝓝 t, h s^2 + K/a s^2 =
      (c * block w k g a φ s + d * scalar φ v V s)/3 + L)
    (dh : HasDerivAt h (K/a t^2 - ((c * block w k g a φ t + d * scalar φ v V t) +
      (c * pressure w k a t + d * scalarPressure φ v V t))/2) t) :
    c = d := by
  apply coupling ha da dφ dv dV e j
  have eq : (fun s => c * block w k g a φ s + d * scalar φ v V s) =ᶠ[𝓝 t]
      (fun s => 3 * (h s^2 + K/a s^2 - L)) :=
    constraint.mono fun s hs => by dsimp; linarith only [hs]
  have rate := ((((dh.pow 2).add ((hasDerivAt_const t K).div
    (da.pow 2) (pow_ne_zero 2 ha.ne'))).sub_const L).const_mul 3)
  refine (rate.congr_of_eventuallyEq eq).congr_deriv ?_
  simp only [Pi.pow_apply]
  field_simp
  ring

/-! ### An expanding example

Use the positive half-line with prescribed radius a(t) = t. There is no
assumption of a Friedmann acceleration law for this example. The chiral
momentum is 3/(2t), the proper mass is 2/t and the energy is 5/(2t). -/
namespace Example

def field (t : ℝ) := 2 / t
def speed (t : ℝ) := -2 / t^2
def potential (x : ℝ) := 3 * x^4 / 80
def phase (t : ℝ) := 5 / 2 * Real.log t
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

theorem evolves (ht : 0 < t) : Evolves state (3/2/t) (1*field t) t := by
  have dp : HasDerivAt phase (5/2/t) t :=
    ((Real.hasDerivAt_log ht.ne').const_mul (5/2)).congr_deriv (by ring)
  have dr : HasDerivAt re ((5/2/t) * im t) t := by
    refine (dp.cos.div_const _).congr_deriv ?_
    unfold im
    ring
  have di : HasDerivAt im (-(5/2/t) * re t) t := by
    refine (dp.sin.neg.div_const _).congr_deriv ?_
    unfold re
    ring
  refine ⟨(dr.const_mul 2).congr_deriv ?_,(di.const_mul 2).congr_deriv ?_,
    dr.congr_deriv ?_,di.congr_deriv ?_⟩ <;> simp only [state,field] <;> ring

theorem equations (ht : 0 < t) :
    HasDerivAt field (speed t) t ∧
    HasDerivAt potential (3 * field t ^ 3 / 20) (field t) ∧
    Driven state id speed 1 1 (3 * field t ^ 3 / 20) t := by
  refine ⟨((hasDerivAt_const t (2:ℝ)).div (hasDerivAt_id' t) ht.ne').congr_deriv ?_,
    ((((hasDerivAt_id' (field t)).pow 4).const_mul 3).div_const 80).congr_deriv ?_,
    ((hasDerivAt_const t (-2:ℝ)).div ((hasDerivAt_id' t).pow 2)
      (pow_ne_zero 2 ht.ne')).congr_deriv ?_⟩
  · unfold speed
    ring
  · ring
  · rw [(moments t).2.1]
    simp only [id_eq,field,speed,Pi.pow_apply]
    field_simp
    ring

theorem current (ht : 0 < t) :
    transfer state 1 id speed t = -8/(5*t^5) ∧ transfer state 1 id speed t ≠ 0 := by
  have j : transfer state 1 id speed t = -8/(5*t^5) := by
    rw [transfer,(moments t).2.1]
    simp only [id_eq,speed]
    field_simp
    ring
  rw [j]
  exact ⟨rfl,div_ne_zero (by norm_num) (by positivity)⟩

theorem density_sum (ht : 0 < t) :
    block state (3/2) 1 id field t + scalar field speed potential t = 51/(10*t^4) := by
  simp only [block,density,energy,(moments t).2.1,(moments t).2.2,id_eq,scalar,field,speed,
    potential]
  field_simp
  ring

/-- The two evolving sectors give a nonvacuous test for all pairs of
constant gravitational coefficients throughout the positive half-line. -/
theorem test (ht : 0 < t) (c d : ℝ) :
    Conserved id 1
      (fun s => c * block state (3/2) 1 id field s + d * scalar field speed potential s)
      (c * pressure state (3/2) id t + d * scalarPressure field speed potential t) t ↔
      c = d := by
  obtain ⟨dφ,dV,dv⟩ := equations ht
  exact (weighted_iff (a := id) ht (hasDerivAt_id' t) dφ dv dV (evolves ht) c d).trans
    (or_iff_left (current ht).2)

end Example

end
end Physics.MassExchange
