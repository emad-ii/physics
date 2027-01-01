module

public import Derivations.Transport
public import Determination

@[expose] public section

/-! Flow time, inverse temperature and scalar heat time are distinct parameters. Every solution
fixes all finite joint occupation projectors in flow time. At positive inverse temperature a
four-mode Pauli imbalance vanishes exactly when the gaps balance. The scalar heat amplitude decays
at rate `exponent k`, zero at gap 3/2. For the Taylor–Green profile on flat space, the rate
determines the viscosity. -/

namespace Physics.ResolvedTransport
noncomputable section
open FieldTheory.Vacuum FieldTheory.Vacuum.WeylBasis FieldTheory.Vacuum.WeylOccupation
open FieldTheory.Vacuum.FieldEvolution Equilibrium.Heat Foundation.Root Filter Topology
open Single hiding Space
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 140000
local notation "A" => FieldAlgebra

universe u v
variable {L : Type u} {G : Type v} {S : Consequence L G}
    {y : (ℝ → Trial) × AllScales}

private theorem base (r : Entailment.run S y) : Consequences y.2 := by
  rw [((determination.entailment S).complete y |>.mp r).2]
  exact determination.{0,0}.direct.physics _ ((determination.{0,0}.direct.answer _).mpr rfl)

private theorem fixed_number_free (t : ℝ) (i : Mode) :
    fieldEvolution t (Equilibrium.Heat.number i) = Equilibrium.Heat.number i := by
  have h := spectral_mul (spectral_star (lower_spectrum i)) (lower_spectrum i) t
  simpa [Equilibrium.Heat.number, Evolution.phase] using h

/-- All finite joint occupation distributions are stationary for every initial
state, including correlated states away from thermal equilibrium. -/
theorem fixed_block (r : Entailment.run S y) (h t : ℝ)
    {ι : Type} [Fintype ι] (e : ι ↪ Mode) (n : ι → Bool) :
    (y.2.2 h).flow t (block e n) = block e n := by
  rw [((determination.entailment S).complete y |>.mp r).2]
  have num := fixed_number_free t
  change fieldEvolution t (event e n Finset.univ.toList) = event e n Finset.univ.toList
  induction Finset.univ.toList (α := ι) with
  | nil => simp [event]
  | cons i l ih =>
    rw [event, map_mul, ih, click]
    split <;> simp [num]

/-- Even arbitrary cutoff-dependent time changes cannot create dynamics from these blocks alone. The
readout may depend on the cutoff. -/
theorem limit_constant (r : Entailment.run S y) {ι : ℕ → Type} [∀ k, Fintype (ι k)]
    (e : ∀ k, ι k ↪ Mode) (h : ℕ → ℝ) (clock : ℕ → ℝ → ℝ)
    (read : ∀ k, ((ι k → Bool) → A) → ℝ) (f : ℝ → ℝ)
    (lim : ∀ t, Tendsto (fun k => read k (fun n =>
      (y.2.2 (h k)).flow (clock k t) (block (e k) n))) atTop (𝓝 (f t))) :
    ∀ t s, f t = f s := by
  simp only [fixed_block r] at lim
  exact fun t s => tendsto_nhds_unique (lim t) (lim s)

/-- Any fixed scalar function of the *entire* flow that is nondecreasing at nonnegative times is
constant there. -/
theorem monotone_constant (r : Entailment.run S y) (h : ℝ)
    (F : (A ≃⋆ₐ[ℂ] A) → ℝ)
    (mono : MonotoneOn (fun t => F ((y.2.2 h).flow t)) (Set.Ici 0)) :
    ∀ t : ℝ, 0 ≤ t → F ((y.2.2 h).flow t) = F ((y.2.2 h).flow 0) := by
  intro t ht
  have per : Function.Periodic (fun s => F ((y.2.2 h).flow s)) (4*Real.pi) :=
    fun s => congrArg F ((base r).period h s)
  obtain ⟨n, hn⟩ := exists_nat_gt (t / (4*Real.pi))
  have p : t < n * (4*Real.pi) := (div_lt_iff₀ (by positivity)).mp hn
  refine le_antisymm ?_ (mono (show (0:ℝ) ≤ 0 from le_rfl) ht ht)
  have k := mono ht (ht.trans p.le) p.le
  apply k.trans_eq
  simpa using (per.nat_mul n) 0

/-- Binary fermionic gain minus loss with Pauli blocking. -/
def pauli (f : Mode → ℝ) (i j k l : Mode) :=
  f k*f l*(1-f i)*(1-f j) - f i*f j*(1-f k)*(1-f l)

def occupation (z : AllScales) (h : ℝ) (b : Temp) (i : Mode) :=
  ((z.2 h).family b (Equilibrium.Heat.number i)).re

def transition (i j k l : Mode) := star (lower k) * star (lower l) * lower i * lower j

def defect (i j k l : Mode) := gap i + gap j - (gap k + gap l)

/-- The phase detuning of the quartic CAR transition vanishes exactly
when the two thermal collision terms balance, channel by channel. -/
theorem binary (r : Entailment.run S y) (h : ℝ) (b : Temp) (i j k l : Mode) :
    Eigen (y.2.2 h).flow (transition i j k l) (defect i j k l) ∧
    (pauli (occupation y.2 h b) i j k l = 0 ↔ defect i j k l = 0) := by
  constructor
  · rw [((determination.entailment S).complete y |>.mp r).2]
    rw [show defect i j k l = -gap k + -gap l + gap i + gap j by unfold defect; ring]
    exact spectral_mul (spectral_mul (spectral_mul (spectral_star (lower_spectrum k))
      (spectral_star (lower_spectrum l))) (lower_spectrum i)) (lower_spectrum j)
  have odds' (m : Mode) : 1 - occupation y.2 h b m =
      Real.exp (b.val * gap m) * occupation y.2 h b m := by
    rw [occupation,(base r).fields,Complex.ofReal_re,fermi]
    field_simp
    ring
  have pos (m : Mode) : 0 < occupation y.2 h b m := by
    rw [occupation,(base r).fields,Complex.ofReal_re]
    exact fermi_pos ..
  let f := occupation y.2 h b
  have nz : f i*f j*f k*f l ≠ 0 :=
    (mul_pos (mul_pos (mul_pos (pos i) (pos j)) (pos k)) (pos l)).ne'
  have factor : pauli f i j k l = f i*f j*f k*f l *
      (Real.exp (b.val*(gap i+gap j))-Real.exp (b.val*(gap k+gap l))) := by
    unfold pauli f
    rw [odds',odds',odds',odds',mul_add,mul_add,Real.exp_add,Real.exp_add]
    ring
  rw [factor,mul_eq_zero,or_iff_right nz,sub_eq_zero,Real.exp_eq_exp,
    mul_right_inj' b.property.ne',defect,sub_eq_zero]

local notation "St" => State FieldAlgebra

def population (z : AllScales) (h : ℝ) (φ : St) (t : ℝ) (i : Mode) :=
  (φ ((z.2 h).flow t (Equilibrium.Heat.number i))).re

private theorem still (r : Entailment.run S y) (h : ℝ) (φ : St) (t : ℝ) (i : Mode) :
    population y.2 h φ t i = (φ (Equilibrium.Heat.number i)).re := by
  rw [population,((determination.entailment S).complete y |>.mp r).2]
  exact congrArg (fun X => (φ X).re) (fixed_number_free t i)

/-- Empty the target mode alone, using the schedule theorem for the solution. A finite sum of Pauli
gain-minus-loss terms agrees with the derivative for this state iff every channel creating
the target without consuming it has zero rate. The test works for any finite channel list and all
nonnegative rates, including the energy-conserving sublist. -/
theorem collision_test (r : Entailment.run S y) (h : ℝ) (i : Mode) :
    ∃ φ : St, φ 1 = 1 ∧
      ∀ {ι : Type} [Fintype ι] (j k l : ι → Mode) (w : ι → ℝ) (_ : ∀ m, 0 ≤ w m) (t : ℝ),
        (HasDerivAt (fun s => population y.2 h φ s i)
          (∑ m, w m * pauli (population y.2 h φ t) i (j m) (k m) (l m)) t ↔
          ∀ m, w m = 0 ∨ k m = i ∨ l m = i) := by
  classical
  let q : Mode → ℝ := fun x => if x = i then 0 else 1
  obtain ⟨φ,ok,_⟩ := (base r).schedules q (by intro m; unfold q; split <;> norm_num)
  have read (t : ℝ) (x : Mode) :
      population y.2 h φ t x = if x = i then 0 else 1/2 := by
    rw [still r]
    have a := ok.2 x (star (lower x))
    rw [eq_sub_of_add_eq (mixed x),map_sub,ok.1] at a
    change φ (Equilibrium.Heat.number x) = (q x:ℂ) * (1 - φ (Equilibrium.Heat.number x)) at a
    have b := congrArg Complex.re a
    by_cases e : x = i <;> simp [q,e] at b ⊢ <;> linarith
  refine ⟨φ,ok.1,?_⟩
  intro ι inst j k l w pos t
  have fact (m : ι) : 0 ≤ w m * pauli (population y.2 h φ t) i (j m) (k m) (l m) ∧
      (w m * pauli (population y.2 h φ t) i (j m) (k m) (l m) = 0 ↔
      w m = 0 ∨ k m = i ∨ l m = i) := by
    have p := pos m
    simp only [pauli,read,ite_true]
    split_ifs <;> simp_all only [mul_zero, zero_mul, sub_zero, mul_one,
      or_true, or_false, and_true, le_refl] <;> grind
  simp only [show (fun s => population y.2 h φ s i) = fun _ => 0 by funext s; simp [read]]
  rw [show ∀ u : ℝ, HasDerivAt (fun _ : ℝ => (0:ℝ)) u t ↔ u = 0 from
    fun u => ⟨fun hu => hu.unique (hasDerivAt_const t 0), by rintro rfl; exact hasDerivAt_const t 0⟩,
    Finset.sum_eq_zero_iff_of_nonneg (fun m _ => (fact m).1)]
  simp only [Finset.mem_univ,true_implies,fun m => (fact m).2]

open Equilibrium.Round (decay)
open Transport (Space NavierStokes dx)

def vortex (a t : ℝ) (x : Space) : Space :=
  ![decay a t * Real.sin (x 0) * Real.cos (x 1),
    -decay a t * Real.cos (x 0) * Real.sin (x 1), 0]

def pressure (a t : ℝ) (x : Space) :=
  (decay a t)^2/2 * (Real.cos (x 0)^2 + Real.cos (x 1)^2)

private theorem ddecay (a t : ℝ) : deriv (decay a) t = -a * decay a t :=
  (Equilibrium.Round.first a t).deriv

/-- Unit spatial wave numbers. Advection now contributes to the equation,
and the pressure cancels it. -/
theorem taylor_green (a : ℝ) : NavierStokes (a/2) (vortex a) (pressure a) := by
  refine ⟨?_,fun t => by unfold pressure; fun_prop,?_⟩
  · intro i
    fin_cases i <;> simp [vortex,decay] <;> fun_prop
  intro t x
  constructor
  · simp [Fin.sum_univ_three,vortex,dx]
  intro i
  fin_cases i <;>
    simp [Fin.sum_univ_three,vortex,pressure,dx,ddecay]
  · linear_combination (decay a t)^2 * Real.sin (x 0) * Real.cos (x 0) *
      Real.sin_sq_add_cos_sq (x 1)
  · linear_combination (decay a t)^2 * Real.sin (x 1) * Real.cos (x 1) *
      Real.sin_sq_add_cos_sq (x 0)

/-- Once the decay rate a of this unit-frequency profile is prescribed, the
viscosity must be a/2. -/
theorem viscosity_iff (a ν : ℝ) :
    NavierStokes ν (vortex a) (pressure a) ↔ ν = a/2 := by
  constructor
  · intro sol
    have h := (sol.2.2 0 ![Real.pi/2,0,0]).2 0
    simp [Fin.sum_univ_three,vortex,pressure,dx,ddecay] at h
    norm_num [decay] at h
    linarith
  · rintro rfl
    exact taylor_green a

/-- For every real viscosity ν the vortex and pressure with rate 2ν
solve the Navier–Stokes equation. -/
theorem any_viscosity (ν : ℝ) : NavierStokes ν (vortex (2*ν)) (pressure (2*ν)) := by
  simpa using taylor_green (2*ν)

def measuredOdds (z : AllScales) (h : ℝ) (b : Temp) (k : Mode) :=
  occupation z h b k / (1 - occupation z h b k)

private theorem measured (r : Entailment.run S y) (h : ℝ) (b : Temp) (k : Mode) :
    measuredOdds y.2 h b k = Real.exp (-(b.val * gap k)) := by
  rw [measuredOdds,occupation,(base r).fields,Complex.ofReal_re,odds_eq]
  have pos := odds_pos b.val k
  change _ = odds b.val k
  rw [show 1 - odds b.val k/(1+odds b.val k) = 1/(1+odds b.val k) by field_simp; ring]
  field_simp

open FieldTheory.Scalar.RoundBasis (eigenvalue fullMode orthonormal_fullMode)
open FieldTheory.Scalar.RoundClosed (coeff)

def exponent (k : Mode) := gap k ^ 2 - 9/4

/-- The thermal odds at a common inverse temperature give the scalar heat multiplier through the
difference of squares. This holds for every solution. The last clause uses that rate for a
Taylor–Green field on flat space. By `any_viscosity` the same spatial profile works at any other
rate with the corresponding viscosity. -/
theorem thermal_vortex (r : Entailment.run S y) (h : ℝ) (k : Mode) :
    ∃ j : Mode, ∃ i : FieldTheory.Scalar.RoundBasis.Mode 5,
      gap j = 3/2 ∧ eigenvalue i = exponent k ∧
      (∀ b : Temp, measuredOdds y.2 h b k / measuredOdds y.2 h b j =
        decay (exponent k) (b.val / (gap k + gap j))) ∧
      (∀ t : ℝ, 0 ≤ t →
        coeff (Equilibrium.Round.heat t (fullMode i)) i = (decay (exponent k) t : ℂ)) ∧
      (∀ ν, NavierStokes ν (vortex (exponent k)) (pressure (exponent k)) ↔ ν = exponent k/2) := by
  obtain ⟨j,hj⟩ := (base r).realized 0
  obtain ⟨n,hk,_,i,hi⟩ := (base r).spectrum k
  have low : gap j = 3/2 := by norm_num [gap,hj]
  have sq : eigenvalue i = exponent k := by
    rw [hi,exponent,gap,hk,FieldTheory.Scalar.RoundEigenvalues.lambda]
    push_cast
    ring
  refine ⟨j,i,low,sq,?_,?_,viscosity_iff _⟩
  · intro b
    have p := gap_pos k
    rw [measured r,measured r,← Real.exp_sub,low,decay,exponent]
    congr 1
    field_simp
    ring
  · intro t ht
    have one : coeff (fullMode i) i = 1 := by
      unfold coeff
      rw [inner_self_eq_norm_sq_to_K,FieldTheory.Scalar.RoundBasis.orthonormal_fullMode.norm_eq_one]
      norm_num
    rw [Equilibrium.Round.heat_coeff,sq,one,mul_one,max_eq_left ht]

end
end Physics.ResolvedTransport
