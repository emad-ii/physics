module

public import Derivations.FluidProjection

@[expose] public section

/-! A single finite field observable evolves coherently throughout
the observation interval. Its autocorrelation in the unique hot
trace is a binomial sum of mode phases. The scaling limit gives a
spatial profile with no intermediate measurement of the observable. -/
namespace Physics.AdvectedFlow
noncomputable section
open FieldTheory.Vacuum FieldTheory.Vacuum.WeylBasis FieldTheory.Vacuum.WeylOccupation
open FieldTheory.Vacuum.FieldEvolution Equilibrium.Heat Foundation.Root Filter Topology
open FieldTheory.Scalar.RoundBasis (eigenvalue)
open BeatSpectrum (ScalarMode)
open Evolution (phase)
local notation "A" => FieldAlgebra
local notation "St" => State FieldAlgebra
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 150000

universe u v
variable {L : Type u} {G : Type v} {S : Consequence L G}
    {y : (ℝ → Trial) × AllScales} {τ : St} {n : ℕ}

private theorem base (r : Entailment.run S y) : Consequences y.2 := by
  rw [((determination.entailment S).complete y |>.mp r).2]
  exact determination.{0,0}.direct.physics _ ((determination.{0,0}.direct.answer _).mpr rfl)

def corr (z : AllScales) (h : ℝ) (τ : St) (X : A) (s : ℝ) :=
  2 * τ (star X * (z.2 h).flow s X)

def field (e : Fin n ↪ Mode) (k : (Fin n → Bool) → Mode) : A :=
  ∑ σ, block e σ * lower (k σ)

private theorem trace_pair (tr : TraceLaw τ) (i : Mode) (P : A)
    (co : Commute (lower i) P) :
    2 * τ (star (lower i) * (P * lower i)) = τ P := by
  have a := tr.2 (star (lower i)) (P * lower i)
  have b := tr.2 (star (lower i) * lower i) P
  have d := congrArg τ (congrArg (P * ·) (mixed i))
  rw [mul_add,mul_one,map_add] at d
  rw [two_mul,a,mul_assoc,← d]
  congr 1
  rw [Equilibrium.Heat.number,← b,mul_assoc (star _),co.eq,a,mul_assoc]

private theorem spectral (r : Entailment.run S y) (h s : ℝ) (i : Mode) :
    (y.2.2 h).flow s (lower i) = phase (gap i) s • lower i := by
  rw [((determination.entailment S).complete y |>.mp r).2]
  exact lower_spectrum i s

theorem carrier (r : Entailment.run S y) (tr : TraceLaw τ) (h s : ℝ) (i : Mode) :
    corr y.2 h τ (lower i) s = phase (gap i) s := by
  have a := trace_pair tr i 1 (Commute.one_right _)
  rw [one_mul,tr.1] at a
  rw [corr,spectral r,mul_smul_comm,map_smul,smul_eq_mul,mul_left_comm,a,mul_one]

/-- The tracial autocorrelation of the whole evolved observable. Orthogonal blocks separate the
branches and the solution itself fixes all their weights. -/
theorem autocorrelation (r : Entailment.run S y) (tr : TraceLaw τ) (h s : ℝ)
    (e : Fin n ↪ Mode) (k : (Fin n → Bool) → Mode) (sep : ∀ σ j, k σ ≠ e j) :
    corr y.2 h τ (field e k) s =
      ∑ σ, phase (gap (k σ)) s * (1/(2:ℂ)^n) := by
  have co (σ : Fin n → Bool) : Commute (lower (k σ)) (block e σ) := by
    unfold block
    induction Finset.univ.toList (α := Fin n) with
    | nil => exact Commute.one_right _
    | cons j js ih => exact ih.mul_right (other (sep σ j) _)
  have w (σ : Fin n → Bool) : τ (block e σ) = 1/(2:ℂ)^n := by
    have a := ((base r).extremes h e σ).2 τ tr
    have b : τ (block e σ) = (table τ e σ : ℂ) := by
      rw [(trace_iff τ).mp tr,table,factor,Complex.ofReal_re]
    rw [b,a,Fintype.card_fin]
    push_cast
    rfl
  unfold corr field
  rw [star_sum,map_sum,Finset.sum_mul,map_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.mul_sum,Finset.sum_eq_single σ]
  · rw [star_mul,(block_proj e σ).isSelfAdjoint.star_eq,map_mul ((y.2.2 h).flow s),
      ResolvedTransport.fixed_block r,spectral r,mul_smul_comm,mul_smul_comm,
      map_smul,smul_eq_mul,mul_left_comm,mul_assoc,← mul_assoc (block e σ),
      (block_proj e σ).isIdempotentElem.eq,trace_pair tr _ _ (co σ),w]
  · intro ρ _ ne
    rw [star_mul,(block_proj e σ).isSelfAdjoint.star_eq,map_mul ((y.2.2 h).flow s),
      ResolvedTransport.fixed_block r,mul_assoc,← mul_assoc (block e σ),
      disjoint e ne.symm,zero_mul,mul_zero]
  · simp

def Ladder (f : ℕ → Mode) : Prop := ∀ n, gap (f n) = (n:ℝ)+3/2

variable {f : ℕ → Mode}

theorem inj (h : Ladder f) : Function.Injective f := by
  intro i j eq
  have e := congrArg gap eq
  rw [h,h] at e
  exact_mod_cast add_right_cancel e

def selector (p : Ladder f) (n : ℕ) : Fin n ↪ Mode :=
  ⟨fun j => f j.val,fun _ _ he => Fin.ext (inj p he)⟩

def line (f : ℕ → Mode) (d : ℕ) (σ : Fin n → Bool) :=
  f (n + ∑ j, if σ j then 2*d else 0)

def band (p : Ladder f) (d n : ℕ) := field (selector p n) (line f d)

private theorem add (a b s : ℝ) : phase (a+b) s = phase a s * phase b s := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem half (a s : ℝ) :
    (1 + phase (2*a) s)/2 = phase a s * Real.cos (a*s) := by
  have d : phase a s * phase (-a) s = 1 := by rw [← add]; simp [phase]
  have e : phase a s + phase (-a) s = 2 * Real.cos (a*s) := by
    simp only [phase,Complex.exp_ofReal_mul_I,Real.cos_neg,Real.sin_neg,
      mul_neg,neg_neg,mul_comm s a]
    simp only [Complex.ofReal_neg]
    ring
  rw [two_mul,add,← d,show (Real.cos (a*s) : ℂ) = (phase a s + phase (-a) s)/2 by
    rw [e]; ring]
  ring

private theorem branch (p : Ladder f) (d : ℕ) (s : ℝ) (σ : Fin n → Bool) :
    phase (gap (line f d σ)) s =
    phase (n+3/2) s * ∏ j, phase (if σ j then 2*(d:ℝ) else 0) s := by
  rw [line,p,Nat.cast_add,add_right_comm,add,Nat.cast_sum]
  congr 1
  simp only [phase, Finset.mul_sum,← Finset.sum_neg_distrib,
    Complex.ofReal_sum,Finset.sum_mul,Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro j _
  split <;> push_cast <;> rfl

theorem band_corr (r : Entailment.run S y) (tr : TraceLaw τ) (h s : ℝ)
    (p : Ladder f) (d n : ℕ) :
    corr y.2 h τ (band p d n) s =
      phase (n+3/2) s * (phase d s * Real.cos (d*s))^n := by
  have o (σ : Fin n → Bool) (j : Fin n) : line f d σ ≠ selector p n j := by
    intro eq
    have u := inj p (show f (n + ∑ k, if σ k then 2*d else 0) = f j.val from eq)
    omega
  rw [band,autocorrelation r tr h s _ _ o,← Finset.sum_mul]
  simp_rw [branch p]
  rw [← Finset.mul_sum,← Fintype.prod_sum (κ := fun _ : Fin n => Bool)
    (fun _ b => phase (if b then 2*(d:ℝ) else 0) s)]
  have e : (∑ b : Bool, phase (if b then 2*(d:ℝ) else 0) s) =
      1 + phase (2*(d:ℝ)) s := by
    simp [show phase 0 s = 1 by simp [phase],add_comm]
  rw [e,Finset.prod_const,Finset.card_univ,Fintype.card_fin,← half,div_pow]
  ring

def envelope (z : AllScales) (h : ℝ) (τ : St) (p : Ladder f) (d : ℕ) (t : ℝ) (n : ℕ) :=
  ‖corr z h τ (band p d n) (Real.sqrt (2*(t/4)/n))‖

def multiplier (z : AllScales) (h : ℝ) (τ : St) (p : Ladder f) (m : ScalarMode)
    (t : ℝ) (n : ℕ) :=
  envelope z h τ p (2*m.1+3) t n / envelope z h τ p 3 t n

open RotatedTransport (delta contrast repeated distinct)
open BeatSpectrum (signal ratio matchesShell)

theorem envelope_eq (r : Entailment.run S y) (tr : TraceLaw τ) (h t : ℝ)
    (p : Ladder f) {i j : Mode} {d : ℕ} (pos : 0 < d) (w : delta i j = d) (n : ℕ) :
    envelope y.2 h τ p d t n = signal y.2 h t i j n := by
  have ne : i ≠ j := by
    intro e
    change gap j - gap i = d at w
    rw [e,sub_self] at w
    exact (Nat.cast_pos (α:=ℝ) |>.mpr pos).ne w
  rw [envelope,band_corr r tr,signal,repeated r _ _ ne,w,norm_smul,
    mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr (distinct ne)),norm_mul,
    Evolution.norm_phase,one_mul,norm_pow,norm_mul,Evolution.norm_phase,one_mul,
    Complex.norm_real,Complex.norm_real,norm_pow]

theorem multiplier_eq (r : Entailment.run S y) (tr : TraceLaw τ) (h t : ℝ)
    (p : Ladder f) {i j l : Mode} {m : ScalarMode} (w : matchesShell m i j l) (n : ℕ) :
    multiplier y.2 h τ p m t n = ratio y.2 h t i j l n := by
  unfold multiplier ratio
  rw [envelope_eq r tr h t p (by positivity) (i:=i) (j:=j) (by push_cast; exact w.1),
    envelope_eq r tr h t p (by positivity) (i:=i) (j:=l) (by push_cast; exact w.2)]

open Equilibrium.Round (decay heat)
open FieldTheory.Scalar.RoundClosed (coeff)

theorem diffusion (r : Entailment.run S y) (tr : TraceLaw τ) (h : ℝ) (p : Ladder f)
    (m : ScalarMode) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (multiplier y.2 h τ p m t) atTop (𝓝 (decay (eigenvalue m) t)) := by
  obtain ⟨i,j,l,_,w,_⟩ := BeatSpectrum.spectrum r h m
  rw [funext (multiplier_eq r tr h t p w)]
  exact (BeatSpectrum.ratio_limit r h ht w).2

/-- All scalar data at once, in squared coefficient error. -/
theorem all_modes (r : Entailment.run S y) (tr : TraceLaw τ) (h : ℝ) (p : Ladder f)
    {t : ℝ} (ht : 0 ≤ t) (g : Single.Field) :
    (∀ᶠ n in atTop, Summable (fun m => ‖(multiplier y.2 h τ p m t n : ℂ) * coeff g m -
          coeff (heat t g) m‖^2)) ∧
    Tendsto (fun n => ∑' m, ‖(multiplier y.2 h τ p m t n : ℂ) * coeff g m -
          coeff (heat t g) m‖^2) atTop (𝓝 0) := by
  obtain ⟨i,l,j,w,d⟩ := BeatSpectrum.all_modes r h
  simp_rw [fun m => multiplier_eq r tr h t p (w m)]
  exact d t ht g

def drift (z : AllScales) (h : ℝ) (τ : St) (i j : Mode) (t : ℝ) :=
  corr z h τ (lower i) t * star (corr z h τ (lower j) t)

def speed (z : AllScales) (h : ℝ) (τ : St) (i j : Mode) :=
  -(deriv (drift z h τ i j) 0).im

theorem drift_eq (r : Entailment.run S y) (tr : TraceLaw τ) (h : ℝ) (i j : Mode) (t : ℝ) :
    drift y.2 h τ i j t = phase (gap i - gap j) t := by
  rw [drift,carrier r tr,carrier r tr,Single.star_phase,← add,sub_eq_add_neg]

theorem speed_eq (r : Entailment.run S y) (tr : TraceLaw τ) (h : ℝ) (i j : Mode) :
    speed y.2 h τ i j = gap i - gap j := by
  have a := Evolution.mode_derivative (gap i-gap j) 0 1
  simp only [mul_one,Evolution.phase_zero] at a
  rw [speed,funext (drift_eq r tr h i j),a.deriv]
  simp

open Transport (Space NavierStokes)

/-- The unit wave-number factor `exp (x * I)` times `drift`, read at the unscaled time `t`. The
amplitude is not part of this definition: `velocity` and `pressure` take it from `multiplier`, which
is read in diffusive time. -/
def wave (z : AllScales) (h : ℝ) (τ : St) (i j : Mode) (t x : ℝ) :=
  Complex.exp (x * Complex.I) * drift z h τ i j t

def velocity (z : AllScales) (h : ℝ) (τ : St) (p : Ladder f) (m : ScalarMode) (i j : Mode)
    (t : ℝ) (x : Space) (n : ℕ) : Space :=
  let b := multiplier z h τ p m t n
  let w := wave z h τ i j t (x 0)
  ![speed z h τ i j + b * w.im * Real.cos (x 1), -b * w.re * Real.sin (x 1), 0]

def pressure (z : AllScales) (h : ℝ) (τ : St) (p : Ladder f) (m : ScalarMode) (i j : Mode)
    (t : ℝ) (x : Space) (n : ℕ) :=
  (multiplier z h τ p m t n)^2/2 *
    ((wave z h τ i j t (x 0)).re^2 + Real.cos (x 1)^2)

private theorem wave_eq (r : Entailment.run S y) (tr : TraceLaw τ) (h : ℝ)
    (i j : Mode) (t x : ℝ) :
    wave y.2 h τ i j t x = Real.cos (x-(gap i-gap j)*t) +
      Real.sin (x-(gap i-gap j)*t) * Complex.I := by
  rw [wave,drift_eq r tr,phase,← Complex.exp_add,← Complex.exp_ofReal_mul_I]
  congr 1
  push_cast
  ring

/-- The velocity and pressure are limits of unforced two-time measurements. The unit wave-number
spatial profile is chosen explicitly. At the inserted decay rate the viscosity is half that rate,
and by `FluidProjection.solution` every other rate also works. The drift is the measured angular
velocity. -/
theorem moving_vortex (r : Entailment.run S y) (tr : TraceLaw τ) (h : ℝ) (p : Ladder f)
    (m : ScalarMode) (i j : Mode) :
    let V := speed y.2 h τ i j
    let a := eigenvalue m
    (∀ t, 0 ≤ t → ∀ x : Space,
      Tendsto (velocity y.2 h τ p m i j t x) atTop (𝓝 (FluidProjection.flow a V t x)) ∧
      Tendsto (pressure y.2 h τ p m i j t x) atTop (𝓝 (FluidProjection.pressure a V t x))) ∧
    (∀ ν, NavierStokes ν (FluidProjection.flow a V) (FluidProjection.pressure a V) ↔
      ν = a/2) := by
  refine ⟨?_,FluidProjection.viscosity _ _⟩
  intro t ht x
  have c := diffusion r tr h p m ht
  have re : (wave y.2 h τ i j t (x 0)).re = Real.cos (x 0-(gap i-gap j)*t) := by
    rw [wave_eq r tr,Complex.add_re,Complex.mul_re]
    simp only [Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,mul_zero,zero_mul,
      sub_zero,add_zero]
  have im : (wave y.2 h τ i j t (x 0)).im = Real.sin (x 0-(gap i-gap j)*t) := by
    rw [wave_eq r tr,Complex.add_im,Complex.mul_im]
    simp only [Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,
      mul_one,add_zero,zero_add]
  constructor
  · apply tendsto_pi_nhds.mpr
    intro k
    fin_cases k <;> simp [velocity,FluidProjection.flow,speed_eq r tr,re,im]
    · exact tendsto_const_nhds.add ((c.mul_const _).mul_const _)
    · exact (c.mul_const _).mul_const _
  · unfold pressure
    simp only [FluidProjection.pressure,speed_eq r tr,re]
    exact ((c.pow 2).div_const _).mul_const _

/-- One trace and one ladder work for every shell. Adjacent modes already
supply unit nonzero drift, with no velocity parameter in the readout. -/
theorem fromRun (r : Entailment.run S y) (h : ℝ) :
    ∃ τ : St, TraceLaw τ ∧ ∃ f : ℕ → Mode, ∃ p : Ladder f,
    speed y.2 h τ (f 1) (f 0) = 1 ∧
    ∀ m : ScalarMode,
      (∀ t, 0 ≤ t → ∀ x : Space,
        Tendsto (velocity y.2 h τ p m (f 1) (f 0) t x) atTop
          (𝓝 (FluidProjection.flow (eigenvalue m) 1 t x)) ∧
        Tendsto (pressure y.2 h τ p m (f 1) (f 0) t x) atTop
          (𝓝 (FluidProjection.pressure (eigenvalue m) 1 t x))) ∧
      (∀ ν, NavierStokes ν (FluidProjection.flow (eigenvalue m) 1)
        (FluidProjection.pressure (eigenvalue m) 1) ↔ ν = eigenvalue m / 2) := by
  obtain ⟨τ,tr,_⟩ := (base r).uniqueTrace
  have avail (n : ℕ) : ∃ k : Mode, gap k = (n:ℝ)+3/2 := by
    obtain ⟨k,hk⟩ := (base r).realized n
    exact ⟨k, by rw [gap,hk,abs_neg,abs_of_nonneg (by positivity)]⟩
  choose f p using avail
  have v : speed y.2 h τ (f 1) (f 0) = 1 := by
    rw [speed_eq r tr,p,p]
    norm_num
  refine ⟨τ,tr,f,p,v,fun m => ?_⟩
  simpa only [v] using moving_vortex r tr h p m (f 1) (f 0)

end
end Physics.AdvectedFlow
