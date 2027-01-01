module

public import Derivations.CollisionOrbit
import Batteries.Tactic.OpenPrivate
import all Derivations.CollisionOrbit

@[expose] public section

open private Physics.CollisionOrbit.gain from Derivations.CollisionOrbit

/-! Evolve the quartet under the determined flow. For four distinct modes
and a state fitting a nonnegative schedule, the zero-frequency projection of
the two-time response equals Pauli gain minus loss on shell and zero off shell. -/
namespace Physics.KineticFlow
noncomputable section
open FieldTheory.Vacuum FieldTheory.Vacuum.WeylBasis FieldTheory.Vacuum.WeylOccupation
open Equilibrium.Heat Foundation.Root
open ResolvedTransport (transition defect pauli)
open CollisionOrbit (D Four population oddsOf)
local notation "St" => State FieldAlgebra
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 160000

universe u v
variable {L : Type u} {G : Type v} {S : Consequence L G}
    {y : (ℝ → Trial) × AllScales} {i j k l : Mode}

private theorem base (r : Entailment.run S y) : Consequences y.2 := by
  rw [((determination.entailment S).complete y |>.mp r).2]
  exact determination.{0,0}.direct.physics _ ((determination.{0,0}.direct.answer _).mpr rfl)

def response (z : AllScales) (h : ℝ) (φ : St) (i j k l : Mode) :=
  let X := transition i j k l
  kernel (z.2 h).flow φ X (star X)

def projected (z : AllScales) (h : ℝ) (φ : St) (i j k l : Mode) : ℝ :=
  (∫ t in (0:ℝ)..(4*Real.pi), response z h φ i j k l t).re / (4*Real.pi)

/-- Including all correlations of the initial state. -/
theorem orbit (r : Entailment.run S y) (h : ℝ) (φ : St) (i j k l : Mode) (t : ℝ) :
    response y.2 h φ i j k l t =
      Evolution.phase (-defect i j k l) t * φ (D (transition i j k l)) := by
  have e := (ResolvedTransport.binary r h ⟨1,show (0:ℝ)<1 by norm_num⟩ i j k l).1 t
  unfold response kernel D
  rw [map_star,e,star_smul,Single.star_phase,mul_smul_comm,smul_mul_assoc,← smul_sub,
    map_smul,smul_eq_mul]

theorem motion (r : Entailment.run S y) (h : ℝ) (φ : St) (i j k l : Mode) (t : ℝ) :
    HasDerivAt (response y.2 h φ i j k l)
      ((defect i j k l : ℂ)*Complex.I * response y.2 h φ i j k l t) t := by
  rw [funext (orbit r h φ i j k l)]
  simpa only [Complex.ofReal_neg,neg_neg] using
    Evolution.mode_derivative (-defect i j k l) t (φ (D (transition i j k l)))

/-- One full period performs exact energy selection, without an infinite
time assumption or any choice of a collision rate. -/
theorem selection (r : Entailment.run S y) (h : ℝ) (φ : St) (i j k l : Mode) :
    projected y.2 h φ i j k l =
      if defect i j k l = 0 then (φ (D (transition i j k l))).re else 0 := by
  unfold projected
  split
  next z =>
    have p : 4*Real.pi ≠ 0 := by positivity
    simp only [orbit r,z, Evolution.phase,neg_zero,mul_zero,Complex.ofReal_zero,
      zero_mul,Complex.exp_zero,one_mul,intervalIntegral.integral_const,sub_zero,
      Complex.real_smul,Complex.re_ofReal_mul]
    field_simp
  next z =>
    let f := response y.2 h φ i j k l
    let w := (defect i j k l : ℂ) * Complex.I
    have a : w ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr z) Complex.I_ne_zero
    have p : f (4*Real.pi) = f 0 := by
      have b := (base r).period h 0
      rw [zero_add] at b
      simp only [f,response,kernel,b]
    have df (t : ℝ) : HasDerivAt f (w*f t) t := motion r h φ i j k l t
    have c : Continuous f := continuous_iff_continuousAt.mpr fun t => (df t).continuousAt
    have g : (∫ t in (0:ℝ)..(4*Real.pi), w*f t) = f (4*Real.pi) - f 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => df t)
        ((continuous_const.mul c).intervalIntegrable _ _)
    rw [intervalIntegral.integral_const_mul,p,sub_self] at g
    rw [(mul_eq_zero.mp g).resolve_left a,Complex.zero_re,zero_div]

/-- The schedule states are supplied by the solution. For these states the two four-point weights
factor, giving the exact nonlinear collision expression. -/
theorem on_shell (r : Entailment.run S y) (h : ℝ) {q : Mode → ℝ} {φ : St}
    (fit : Fits q φ) (pos : ∀ m, 0 ≤ q m) (d : Four i j k l) :
    projected y.2 h φ i j k l =
      if defect i j k l = 0 then pauli (population q) i j k l else 0 := by
  rw [selection r,Physics.CollisionOrbit.gain fit pos d,Complex.ofReal_re]

def Invariant (u : Mode → ℝ) : Prop :=
  ∀ i j k l, Four i j k l → defect i j k l = 0 → u i + u j = u k + u l

/-- Comparing any adjacent shells with two distant reference shells handles
degeneracies as well. No putative balance relation with a repeated index
is needed. -/
theorem invariants (r : Entailment.run S y) (u : Mode → ℝ) :
    Invariant u ↔ ∃ a b : ℝ, ∀ i, u i = a + b * gap i := by
  constructor
  · intro law
    have avail (n : ℕ) : ∃ k : Mode, gap k = (n:ℝ)+3/2 := by
      obtain ⟨k,hk⟩ := (base r).realized n
      exact ⟨k, by rw [gap,hk,abs_neg,abs_of_nonneg (by positivity)]⟩
    choose f hf using avail
    let b := u (f 1) - u (f 0)
    have step (n : ℕ) (x y : Mode) (hx : gap x = (n:ℝ)+3/2)
        (hy : gap y = (n:ℝ)+1+3/2) : u y - u x = b := by
      have ha := hf (n+3)
      have hb := hf (n+4)
      have hc := hf 0
      have hd := hf 1
      push_cast at ha hb hc hd
      have first : Four x (f (n+4)) y (f (n+3)) := by
        constructor <;> intro e <;> linarith [congrArg gap e]
      have next' : Four (f 0) (f (n+4)) (f 1) (f (n+3)) := by
        constructor <;> intro e <;> linarith [congrArg gap e, Nat.cast_nonneg (α:=ℝ) n]
      have v := law _ _ _ _ first (by unfold defect; linarith)
      have w := law _ _ _ _ next' (by unfold defect; linarith)
      unfold b
      linarith
    have prog (n : ℕ) : u (f n) = u (f 0) + b*n := by
      induction n with
      | zero => simp
      | succ n ih =>
        have p := step n (f n) (f (n+1)) (hf n) (by rw [hf]; push_cast; rfl)
        push_cast
        linarith
    refine ⟨u (f 0) - b*(3/2), b, ?_⟩
    intro i
    obtain ⟨n,hi,_⟩ := (base r).spectrum i
    have eq : gap i = (n:ℝ)+3/2 := hi
    have v := step n i (f (n+1)) eq (by rw [hf]; push_cast; rfl)
    have p := prog (n+1)
    push_cast at p
    rw [eq]
    linarith
  · rintro ⟨a,b,h⟩ i j k l _ w
    simp only [h]
    unfold defect at w
    linear_combination b*w

private theorem balanced (u : Mode → ℝ) (i j k l : Mode) :
    pauli (population (oddsOf u)) i j k l = 0 ↔ u i + u j = u k + u l := by
  have e : pauli (population (oddsOf u)) i j k l =
      (Real.exp (u k+u l) - Real.exp (u i+u j)) /
      ((1+Real.exp (u i))*(1+Real.exp (u j))*(1+Real.exp (u k))*(1+Real.exp (u l))) := by
    unfold pauli population oddsOf
    rw [Real.exp_add,Real.exp_add]
    field_simp
    ring
  rw [e,div_eq_zero_iff, or_iff_left (by positivity),sub_eq_zero,Real.exp_eq_exp,eq_comm]

/-- For finite log-odds schedules the free zero-frequency collision response
vanishes exactly on affine functions of the gap, with arbitrary intercept and slope. -/
theorem equilibrium (r : Entailment.run S y) (h : ℝ) (u : Mode → ℝ) :
    ∃! φ : St, Fits (oddsOf u) φ ∧
      ((∀ i j k l, Four i j k l → projected y.2 h φ i j k l = 0) ↔
        ∃ a b : ℝ, ∀ i, u i = a + b * gap i) := by
  have pos : ∀ i, 0 ≤ oddsOf u i := fun _ => (Real.exp_pos _).le
  obtain ⟨φ,fit,one⟩ := (base r).schedules _ pos
  refine ⟨φ,⟨fit,?_⟩,fun _ g => one _ g.1⟩
  rw [← invariants r]
  constructor
  · intro law i j k l d w
    have v := law i j k l d
    simp only [on_shell r h fit pos d,w,ite_true,balanced] at v
    exact v
  · intro law i j k l d
    rw [on_shell r h fit pos d]
    split
    next w => exact (balanced ..).mpr (law i j k l d w)
    next => rfl

/-- Pairing the projected response with the entropy gradient gives a
nonnegative number, strictly positive exactly when the response is nonzero. -/
theorem entropy_sign (r : Entailment.run S y) (h : ℝ) {u : Mode → ℝ} {φ : St}
    (fit : Fits (oddsOf u) φ) (d : Four i j k l) :
    let B := projected y.2 h φ i j k l
    let R := (u k + u l - (u i + u j))*B
    0 ≤ R ∧ (0 < R ↔ B ≠ 0) := by
  have pos : ∀ i, 0 ≤ oddsOf u i := fun _ => (Real.exp_pos _).le
  rw [on_shell r h fit pos d]
  split
  · exact (CollisionOrbit.entropy_rate u i j k l).2
  · simp

end
end Physics.KineticFlow
