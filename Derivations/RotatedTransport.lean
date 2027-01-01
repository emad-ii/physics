module

public import Derivations.ResolvedTransport
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

@[expose] public section

/-! Two rotated CAR modes. The free flow transfers occupation coherently.
We compare two limits of a specified observation protocol, the nonselective
projective readout of the symmetric mode after each free step. -/
namespace Physics.RotatedTransport
noncomputable section
open FieldTheory.Vacuum FieldTheory.Vacuum.WeylBasis FieldTheory.Vacuum.WeylOccupation
open FieldTheory.Vacuum.FieldEvolution Equilibrium.Heat Foundation.Root Filter Topology
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 140000
local notation "A" => FieldAlgebra
universe u v
variable {L : Type u} {G : Type v} {S : Consequence L G}
    {y : (ℝ → Trial) × AllScales} {i j : Mode}

def sumMode (i j : Mode) := lower i + lower j
def P (i j : Mode) := (1/2:ℂ) • (star (sumMode i j) * sumMode i j)
def Q (i j : Mode) := (1/2:ℂ) •
  (star (lower i - lower j) * (lower i - lower j))
def hop (i j : Mode) := star (lower i) * lower j
def contrast (i j : Mode) := hop i j + hop j i
def R (i j : Mode) := 1 - star (sumMode i j) * sumMode i j

theorem rotated (i j : Mode) :
    P i j + Q i j = Equilibrium.Heat.number i + Equilibrium.Heat.number j ∧ P i j - Q i j = contrast i j := by
  simp only [P,Q,contrast,hop,Equilibrium.Heat.number,sumMode,star_add,star_sub,add_mul,mul_add,sub_mul,mul_sub]
  constructor <;> module

private theorem sq (i j : Mode) : sumMode i j * sumMode i j = 0 := by
  rw [sumMode,add_mul,mul_add,mul_add,square,square,anticomm i j]
  abel

private theorem part (ne : i ≠ j) :
    lower i * star (sumMode i j) + star (sumMode i j) * lower i = 1 := by
  rw [sumMode,star_add,mul_add,add_mul,anticomm' ne,← Equilibrium.Heat.number,eq_sub_of_add_eq (mixed i)]
  abel

private theorem car (ne : i ≠ j) :
    sumMode i j * star (sumMode i j) + star (sumMode i j) * sumMode i j = 1+1 := by
  have a := part ne
  have b := part ne.symm
  rw [show sumMode j i = sumMode i j by rw [sumMode,sumMode,add_comm]] at b
  conv => lhs; lhs; lhs; unfold sumMode
  conv => lhs; rhs; rhs; unfold sumMode
  rw [add_mul,mul_add,add_add_add_comm,a,b]

private theorem product (ne : i ≠ j) :
    sumMode i j * (star (sumMode i j) * sumMode i j) = sumMode i j + sumMode i j := by
  rw [← mul_assoc,eq_sub_of_add_eq (car ne),sub_mul,add_mul,one_mul,mul_assoc,sq,mul_zero,sub_zero]

theorem projection (ne : i ≠ j) : IsStarProjection (P i j) := by
  rw [isStarProjection_iff']
  constructor
  · rw [P,smul_mul_assoc,mul_smul_comm,mul_assoc,product ne,mul_add]
    module
  · simp [P]

private theorem swap (ne : i ≠ j) : R i j * lower i = -(lower j * R i j) := by
  have anti : sumMode i j * lower i = -(lower i * sumMode i j) := by
    rw [sumMode,add_mul,mul_add,square,anticomm i j]
    abel
  have p := product ne
  conv at p => lhs; lhs; unfold sumMode
  rw [add_mul] at p
  rw [R,sub_mul,mul_sub,one_mul,mul_one,mul_assoc,anti,mul_neg,← mul_assoc,
    eq_sub_of_add_eq' (part ne),sub_mul,one_mul,mul_assoc]
  rw [eq_sub_of_add_eq p]
  unfold sumMode
  abel

private theorem inv (ne : i ≠ j) : R i j * R i j = 1 := by
  rw [R,sub_mul,one_mul,mul_sub,mul_one,mul_assoc,product ne,mul_add]
  abel

private theorem rev (ne : i ≠ j) : R i j * hop i j * R i j = hop j i := by
  have e : R j i = R i j := by simp [R,sumMode,add_comm]
  have b := swap ne.symm
  rw [e] at b
  have sr : star (R i j) = R i j := by simp [R]
  have c : R i j * star (lower i) = -(star (lower j) * R i j) := by
    have h := congrArg star b
    rw [star_mul,star_neg,star_mul,sr] at h
    exact (neg_eq_iff_eq_neg.mpr h).symm
  rw [hop,hop,← mul_assoc,c,neg_mul,mul_assoc,b,mul_neg,neg_neg,
    mul_assoc,mul_assoc,inv ne,mul_one]

/-- Read the symmetric occupation and forget the outcome. -/
def erase (i j : Mode) (X : A) := P i j * X * P i j + (1-P i j) * X * (1-P i j)

private theorem erase_eq (i j : Mode) (X : A) :
    erase i j X = (1/2:ℂ) • (X + R i j * X * R i j) := by
  simp only [erase,P,R,sub_mul,mul_sub,mul_one,one_mul,smul_mul_assoc,mul_smul_comm]
  module

def delta (i j : Mode) := gap j - gap i

theorem coherent (r : Entailment.run S y) (h t : ℝ) (i j : Mode) :
    (y.2.2 h).flow t (contrast i j) =
      Evolution.phase (delta i j) t • hop i j + Evolution.phase (-delta i j) t • hop j i := by
  rw [((determination.entailment S).complete y |>.mp r).2]
  change fieldEvolution t (hop i j + hop j i) = _
  rw [map_add,hop,hop,spectral_mul (spectral_star (lower_spectrum i)) (lower_spectrum j) t,
    spectral_mul (spectral_star (lower_spectrum j)) (lower_spectrum i) t,
    show -gap i + gap j = delta i j by unfold delta; ring,
    show -gap j + gap i = -delta i j by unfold delta; ring]

def step (z : AllScales) (h t : ℝ) (i j : Mode) (X : A) :=
  erase i j ((z.2 h).flow t X)

theorem projected (r : Entailment.run S y) (h t : ℝ) (ne : i ≠ j) :
    step y.2 h t i j (contrast i j) =
      (Real.cos (delta i j*t):ℂ) • contrast i j := by
  have w : R j i = R i j := by simp [R,sumMode,add_comm]
  have m := rev ne.symm
  rw [w] at m
  rw [step,erase_eq,coherent r,mul_add,add_mul,mul_smul_comm,mul_smul_comm,
    smul_mul_assoc,smul_mul_assoc,rev ne,m]
  simp only [contrast,Evolution.phase,Complex.exp_ofReal_mul_I,Real.cos_neg,Real.sin_neg,
    mul_neg,neg_neg,mul_comm t (delta i j)]
  simp only [Complex.ofReal_neg]
  module

theorem repeated (r : Entailment.run S y) (h t : ℝ) (ne : i ≠ j) (n : ℕ) :
    (step y.2 h t i j)^[n] (contrast i j) =
      ((Real.cos (delta i j*t)^n : ℝ):ℂ) • contrast i j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have linear (a : ℂ) (X : A) :
        step y.2 h t i j (a • X) = a • step y.2 h t i j X := by
      simp only [step,erase,map_smul,mul_smul_comm,smul_mul_assoc,smul_add]
    rw [Function.iterate_succ_apply',ih,linear,projected r _ _ ne,smul_smul,
      pow_succ,Complex.ofReal_mul]

private theorem sinc_identity (x : ℝ) :
    Real.cos x - 1 = -(x^2/2)*Real.sinc (x/2)^2 := by
  have e : Real.sin (x/2) = x/2 * Real.sinc (x/2) := by
    by_cases h : x/2 = 0
    · simp [h]
    rw [Real.sinc_of_ne_zero h,mul_div_cancel₀ _ h]
  have u := Real.cos_two_mul_eq_one_sub (x/2)
  rw [show 2*(x/2) = x by ring,e] at u
  rw [u]
  ring

/-- For n repeated nonselective measurements with step sₙ
tending to zero, the diffusion time is the limit of n·sₙ²/2. -/
theorem diffusion (r : Entailment.run S y) (h : ℝ) (ne : i ≠ j)
    {s : ℕ → ℝ} {t : ℝ} (small : Tendsto s atTop (𝓝 0))
    (scale : Tendsto (fun n : ℕ => (n:ℝ) * s n ^ 2 / 2) atTop (𝓝 t)) :
    Tendsto (fun n => (step y.2 h (s n) i j)^[n] (contrast i j)) atTop
      (𝓝 ((Equilibrium.Round.decay (delta i j ^ 2) t : ℂ) • contrast i j)) := by
  have v : Tendsto (fun n => Real.sinc (delta i j*s n/2)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (Real.continuous_sinc.tendsto _).comp ((small.const_mul (delta i j)).div_const 2)
  have u : Tendsto (fun n : ℕ => n * (Real.cos (delta i j*s n) - 1))
      atTop (𝓝 (-(t*delta i j^2))) := by
    have w := ((scale.mul_const (delta i j ^ 2)).neg).mul (v.pow 2)
    rw [one_pow,mul_one] at w
    apply w.congr'
    filter_upwards with n
    rw [sinc_identity]
    ring
  have a := Real.tendsto_one_add_pow_exp_of_tendsto (g := fun n => Real.cos (delta i j*s n)-1) u
  simp only [add_sub_cancel] at a
  simp only [repeated r h _ ne,Equilibrium.Round.decay]
  exact (Complex.continuous_ofReal.continuousAt.tendsto.comp a).smul tendsto_const_nhds

theorem frozen (r : Entailment.run S y) (h T : ℝ) (ne : i ≠ j) :
    Tendsto (fun n : ℕ => (step y.2 h (T/n) i j)^[n] (contrast i j))
      atTop (𝓝 (contrast i j)) := by
  have small : Tendsto (fun n : ℕ => T / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have scale : Tendsto (fun n : ℕ => (n:ℝ) * (T/n)^2 / 2) atTop (𝓝 0) := by
    have e : Tendsto (fun n : ℕ => (T^2/2) / (n:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    apply e.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have h' : (n:ℝ) ≠ 0 := by positivity
    field_simp
  simpa [Equilibrium.Round.decay] using diffusion r h ne small scale

theorem diffusive_steps (r : Entailment.run S y) (h : ℝ) (ne : i ≠ j)
    (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ => (step y.2 h (Real.sqrt (2*t/n)) i j)^[n] (contrast i j))
      atTop (𝓝 ((Equilibrium.Round.decay (delta i j^2) t : ℂ) • contrast i j)) := by
  have e : Tendsto (fun n : ℕ => 2*t/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have small : Tendsto (fun n : ℕ => Real.sqrt (2*t/n)) atTop (𝓝 0) := by
    simpa using e.sqrt
  apply diffusion r h ne small
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Real.sq_sqrt (by positivity)]
  have h' : (n:ℝ) ≠ 0 := by positivity
  field_simp

theorem distinct (ne : i ≠ j) : contrast i j ≠ 0 := by
  have c : lower i * contrast i j - contrast i j * lower i = lower j := by
    rw [contrast,mul_add,add_mul,hop,hop,← mul_assoc,eq_sub_of_add_eq (mixed i),
      sub_mul,one_mul,Equilibrium.Heat.number,mul_assoc,← mul_assoc (lower i) (star (lower j)),
      anticomm' ne,neg_mul,mul_assoc (star (lower j)),square,mul_zero,neg_zero,
      mul_assoc (star (lower i)) (lower j),anticomm j i,mul_neg]
    abel
  intro e
  rw [e,mul_zero,zero_mul,sub_zero] at c
  have d := mixed j
  rw [Equilibrium.Heat.number,← c,zero_mul,mul_zero,zero_add] at d
  have m := congrArg (state 0) d
  rw [map_zero,(spec 0).1] at m
  exact zero_ne_one m

/-- When the two gaps differ, the free flow at the half beat π / `delta i j` exchanges the
occupation projectors `P i j` and `Q i j`. -/
theorem half_beat (r : Entailment.run S y) (h : ℝ) (nd : delta i j ≠ 0) :
    (y.2.2 h).flow (Real.pi / delta i j) (P i j) = Q i j ∧
    (y.2.2 h).flow (Real.pi / delta i j) (Q i j) = P i j := by
  let t := Real.pi / delta i j
  let f := (y.2.2 h).flow t
  have c : f (P i j) - f (Q i j) = -(P i j - Q i j) := by
    rw [← map_sub,(rotated i j).2]
    dsimp only [f,t]
    rw [coherent r, Evolution.phase,Evolution.phase,div_mul_cancel₀ _ nd,
      mul_neg,div_mul_cancel₀ _ nd]
    simp [Complex.exp_ofReal_mul_I,contrast,add_comm]
  have p : f (P i j) + f (Q i j) = P i j + Q i j := by
    rw [← map_add,(rotated i j).1,map_add]
    dsimp only [f]
    rw [((determination.entailment S).complete y |>.mp r).2]
    have num (k : Mode) : fieldEvolution t (Equilibrium.Heat.number k) =
        Equilibrium.Heat.number k := by
      have n := spectral_mul (spectral_star (lower_spectrum k)) (lower_spectrum k) t
      simpa [Equilibrium.Heat.number, Evolution.phase] using n
    exact congrArg₂ (· + ·) (num i) (num j)
  change f (P i j) = Q i j ∧ f (Q i j) = P i j
  have a : f (P i j) = Q i j := by
    apply sub_eq_zero.mp
    suffices e : (2:ℂ) • (f (P i j) - Q i j) = 0 from (smul_eq_zero.mp e).resolve_left two_ne_zero
    rw [two_smul]
    calc
      _ = (f (P i j) - f (Q i j)) + (f (P i j) + f (Q i j)) - (Q i j + Q i j) := by abel
      _ = 0 := by rw [c,p]; abel
  rw [a, add_comm] at p
  exact ⟨a,add_right_cancel p⟩

open ResolvedTransport (thermal_vortex exponent measuredOdds vortex pressure)
open FieldTheory.Scalar.RoundClosed (coeff)

/-- Three ways to obtain the same multiplier. The lowest excited scalar heat mode, the odds ratio
and the repeated nonselective readout of a pair two gaps apart coincide. The last clause inserts the
rate 4 into a Taylor–Green field on flat space, whose viscosity must then be 2. The field is an
added example. By `any_viscosity` the same spatial profile accepts every other rate. -/
theorem matched_limit (r : Entailment.run S y) (h : ℝ) :
    ∃ i j k : Mode, ∃ m : FieldTheory.Scalar.RoundBasis.Mode 5,
      gap i = 3/2 ∧ gap j = 7/2 ∧ gap k = 5/2 ∧ contrast i j ≠ 0 ∧
      IsStarProjection (P i j) ∧ FieldTheory.Scalar.RoundBasis.eigenvalue m = 4 ∧
      (∀ t : ℝ, 0 ≤ t →
        Tendsto (fun n : ℕ => (step y.2 h (Real.sqrt (2*t/n)) i j)^[n] (contrast i j))
          atTop (𝓝 (coeff (Equilibrium.Round.heat t
            (FieldTheory.Scalar.RoundBasis.fullMode m)) m • contrast i j))) ∧
      (∀ b : Temp, measuredOdds y.2 h b k / measuredOdds y.2 h b i =
        Equilibrium.Round.decay 4 (b.val / 4)) ∧
      (∀ ν, Transport.NavierStokes ν (vortex 4) (pressure 4) ↔ ν = 2) := by
  have a : Consequences y.2 := by
    rw [((determination.entailment S).complete y |>.mp r).2]
    exact determination.{0,0}.direct.physics _ ((determination.{0,0}.direct.answer _).mpr rfl)
  obtain ⟨j,jh⟩ := a.realized 2
  obtain ⟨k,kh⟩ := a.realized 1
  have hj : gap j = 7/2 := by norm_num [gap,jh]
  have hk : gap k = 5/2 := by norm_num [gap,kh]
  have e : exponent k = 4 := by norm_num [exponent,hk]
  obtain ⟨i,m,hi,hm,u,v,w⟩ := thermal_vortex r h k
  have ne : i ≠ j := by intro eq; rw [eq,hj] at hi; norm_num at hi
  have d : delta i j^2 = 4 := by norm_num [delta,hi,hj]
  refine ⟨i,j,k,m,hi,hj,hk,distinct ne,projection ne,hm.trans e,?_,?_,?_⟩
  · intro t ht
    rw [v _ ht,e]
    simpa only [d] using diffusive_steps r h ne t ht
  · intro b
    rw [u b,e,hk,hi]
    norm_num
  · rw [e] at w
    norm_num at w
    exact w

def detector (i j : Mode) (a b : ℝ) : A :=
  let d := (a:ℂ) • lower i + (b:ℂ) • lower j
  star d * d

private theorem expand_detector (i j : Mode) (a b : ℝ) :
    detector i j a b = ((a:ℂ)^2) • Equilibrium.Heat.number i +
      ((b:ℂ)^2) • Equilibrium.Heat.number j + ((a:ℂ)*b) • contrast i j := by
  simp only [detector,star_add,star_smul,Complex.star_def,Complex.conj_ofReal,
    add_mul,mul_add,smul_mul_assoc,mul_smul_comm,Equilibrium.Heat.number,contrast,hop]
  module

/-- For distinct gaps, the thermal state rules out exact exchange at any time in an unbalanced
basis. An orthonormal real pair admits exchange exactly at equal weights. A half beat realizes it. -/
theorem swap_iff (r : Entailment.run S y) (h : ℝ) (nd : delta i j ≠ 0) (a b : ℝ) :
    (∃ t, (y.2.2 h).flow t (detector i j a b) = detector i j b (-a)) ↔ a^2 = b^2 := by
  have diff : gap i ≠ gap j := by
    intro e
    exact nd (sub_eq_zero.mpr e.symm)
  constructor
  · rintro ⟨t,ht⟩
    rw [((determination.entailment S).complete y |>.mp r).2] at ht
    change fieldEvolution t (detector i j a b) = _ at ht
    have z : state 1 (contrast i j) = 0 := by
      have p (k l : Mode) (d : gap k ≠ gap l) : state 1 (hop k l) = 0 := by
        apply vanishes zero_lt_one (spectral_mul (spectral_star (lower_spectrum k)) (lower_spectrum l))
        rw [neg_add_eq_sub]
        exact sub_ne_zero.mpr d.symm
      rw [contrast,map_add,p _ _ diff,p _ _ diff.symm,zero_add]
    have e := (fixed zero_lt_one t (detector i j a b)).symm.trans (congrArg (state 1) ht)
    simp only [expand_detector,map_add,map_smul,smul_eq_mul,z,mul_zero,add_zero,
      Complex.ofReal_neg,neg_sq,occupation] at e
    have n : (fermi 1 i:ℂ) ≠ fermi 1 j := by
      simpa only [ne_eq,Complex.ofReal_inj,fermi,one_div,inv_inj,add_right_inj,
        Real.exp_eq_exp,one_mul] using diff
    have k : (a:ℂ)^2 = (b:ℂ)^2 := by
      apply mul_right_cancel₀ (sub_ne_zero.mpr n)
      linear_combination e
    exact_mod_cast k
  · intro eq
    have ex := half_beat r h nd
    let f := (y.2.2 h).flow (Real.pi / delta i j)
    have inv : f (Equilibrium.Heat.number i) + f (Equilibrium.Heat.number j) =
        Equilibrium.Heat.number i + Equilibrium.Heat.number j := by
      rw [← map_add,← (rotated i j).1,map_add]
      exact (congrArg₂ (· + ·) ex.1 ex.2).trans (add_comm _ _)
    have flip : f (contrast i j) = -contrast i j := by
      rw [← (rotated i j).2,map_sub]
      exact (congrArg₂ (· - ·) ex.1 ex.2).trans (neg_sub _ _).symm
    have k : (a:ℂ)^2 = (b:ℂ)^2 := by exact_mod_cast eq
    refine ⟨Real.pi / delta i j,?_⟩
    change f _ = _
    simp only [expand_detector,map_add,map_smul,flip,Complex.ofReal_neg,neg_sq,k]
    rw [← smul_add,inv]
    module

end
end Physics.RotatedTransport
