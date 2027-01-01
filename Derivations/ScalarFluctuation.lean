module

public import Derivations.DoubletFlow

@[expose] public section

/-!
# Radial perturbations and the signed gap on one doublet pulse

The coefficient in the radial variational equation is the derivative of
the restoring force. It agrees with the squared input gap of the normalized
signed insertion at nonzero equilibria. During an exact pulse their ratio
varies even where both are strictly positive. The fluctuation coefficient
is instantaneous. No identification with an asymptotic particle mass or
assumption about the backreaction of inserted fermions is made here.
-/
namespace Physics.ScalarFluctuation
noncomputable section
open Gauge (Pair unitPoint)
open DoubletFlow SignedMass DoubletMap
open BeforeProjection (energy)
open scoped Matrix
set_option maxHeartbeats 1100000

def gapSq (r : ℝ) := 2*r^2
def ratio (t : ℝ) := deriv force (radial t) / gapSq (radial t)
def crossing := 2 * Real.log (1+Real.sqrt 2)

theorem at_equilibrium {z : Pair} (h : unitPoint z) (r : ℝ) :
    deriv force r = gapSq r ↔ Higgs.balance energy (r • z) 0 ∧ r ≠ 0 := by
  rw [(stiffness r).1.deriv,gapSq,stationary,DoubletFlow.size h]
  constructor
  · intro e
    exact ⟨Or.inl (by linarith),by rintro rfl; norm_num at e⟩
  · rintro ⟨eq,nz⟩
    rcases eq with e|e
    · linarith
    · have q : Higgs.size (r • z) = r^2 := DoubletFlow.size h r
      rw [e] at q
      simp [Higgs.size] at q
      exact (nz (by nlinarith)).elim

/-- A radial perturbation d obeys d'' + force'(r) d = 0. -/
def Variation (d : ℝ → ℝ) :=
  ∀ t, HasDerivAt d (deriv d t) t ∧
    HasDerivAt (deriv d) (-(deriv force (radial t)) * d t) t

/-- Differentiate the exact time translates of the solution. -/
theorem translation :
    (∀ t, HasDerivAt (fun s => radial (t+s)) (speed t) 0) ∧
    Variation speed ∧ deriv speed 0 = -Real.sqrt 2/8 := by
  have e : deriv speed = fun t => -force (radial t) :=
    funext fun t => (motion t).2.deriv
  refine ⟨?_,?_,?_⟩
  · intro t
    have d := (motion (t+0)).1.comp 0 ((hasDerivAt_id' (0:ℝ)).const_add t)
    simpa only [Function.comp_def,add_zero,mul_one] using d
  · intro t
    rw [e,(stiffness _).1.deriv]
    rw [neg_mul]
    exact ⟨(motion t).2,((stiffness (radial t)).1.comp t (motion t).1).neg⟩
  · have q : radial 0 = Real.sqrt 2 / 2 := by simp [radial,GaugePulse.sech]
    rw [(motion 0).2.deriv,q,force,div_pow,Real.sq_sqrt (by norm_num)]
    ring

theorem expression (t : ℝ) : ratio t = 3/2 - Real.cosh (1/2*t)^2/4 := by
  have e : radial t ^ 2 = (1/2)/Real.cosh (1/2*t)^2 := by
    rw [radial,GaugePulse.sech,div_pow,div_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  have p := Real.cosh_pos (1/2*t)
  rw [ratio,(stiffness _).1.deriv,gapSq,e]
  field_simp

theorem decreasing : StrictAntiOn ratio (Set.Ici 0) := by
  intro s hs t ht lt
  have h := Real.cosh_strictMonoOn (show 1/2*s ∈ Set.Ici (0:ℝ) from mul_nonneg (by norm_num) hs)
    (show 1/2*t ∈ Set.Ici (0:ℝ) from mul_nonneg (by norm_num) ht)
    (mul_lt_mul_of_pos_left lt (by norm_num))
  rw [expression,expression]
  nlinarith [Real.cosh_pos (1/2*s)]

theorem crossing_data : 0 < crossing ∧ radial crossing = 1/2 ∧
    speed crossing = -Real.sqrt 2/8 ∧ ratio 0 = 5/4 ∧ ratio crossing = 1 := by
  have p : 0 < Real.sqrt 2 := by positivity
  have q := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have e : (1+Real.sqrt 2)⁻¹ = Real.sqrt 2 - 1 := by
    field_simp
    nlinarith
  have c : Real.cosh (1/2*crossing) = Real.sqrt 2 := by
    rw [Real.cosh_eq,Real.exp_neg,crossing,← mul_assoc,one_div,inv_mul_cancel₀ (by norm_num),
      one_mul,Real.exp_log (by positivity),e]
    ring
  have s : Real.sinh (1/2*crossing) = 1 := by
    rw [Real.sinh_eq,Real.exp_neg,crossing,← mul_assoc,one_div,inv_mul_cancel₀ (by norm_num),
      one_mul,Real.exp_log (by positivity),e]
    ring
  have f : radial crossing = 1/2 := by rw [radial,GaugePulse.sech,c]; field_simp
  refine ⟨mul_pos (by norm_num) (Real.log_pos (by linarith)),f,?_,?_,?_⟩
  · change -(1/2:ℝ) * radial crossing * Real.tanh (1/2*crossing) = _
    rw [Real.tanh_eq_sinh_div_cosh,f,s,c]
    field_simp
    nlinarith
  · norm_num [expression]
  · rw [expression,c,q]
    norm_num

theorem positive {t : ℝ} (ht : t ∈ Set.Icc 0 crossing) :
    0 < gapSq (radial t) ∧ 0 < deriv force (radial t) := by
  have p : 0 < gapSq (radial t) := by
    have := Real.cosh_pos (1/2*t)
    unfold gapSq radial GaugePulse.sech
    positivity
  have h := decreasing.antitoneOn ht.1 (Set.mem_Ici.mpr crossing_data.1.le) ht.2
  rw [crossing_data.2.2.2.2,ratio] at h
  exact ⟨p,lt_of_lt_of_le (by simpa using p : (0:ℝ) < 1*gapSq (radial t)) ((le_div_iff₀ p).mp h)⟩

/-- Even restricting to a connected interval with both readings positive
does not give a constant proportionality between them. -/
theorem no_factor : ¬ ∃ c : ℝ, ∀ t ∈ Set.Icc 0 crossing,
    deriv force (radial t) = c * gapSq (radial t) := by
  rintro ⟨c,h⟩
  have e (t : ℝ) (ht : t ∈ Set.Icc 0 crossing) : ratio t = c :=
    (div_eq_iff (positive ht).1.ne').mpr (h t ht)
  exact (decreasing (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr crossing_data.1.le)
    crossing_data.1).ne ((e _ ⟨crossing_data.1.le,le_rfl⟩).trans
      (e _ ⟨le_rfl,crossing_data.1.le⟩).symm)

/-- The same radius appears in the balance equation, its variation and the
actual matrix in the run. At the crossing the configuration has the static
radius but the speed is nonzero. -/
def Pulse (A : SignedMass.V) (z : Pair) : Prop :=
  (∀ t, HasDerivAt (field z) (velocity z t) t ∧
    HasDerivAt (velocity z) (acceleration z t) t ∧
    Higgs.balance energy (field z t) (acceleration z t) ∧
    (insert A (field z t))ᴴ * insert A (field z t) =
      (gapSq (radial t) : ℂ) • (1:Square)) ∧
  Variation speed ∧ deriv speed 0 ≠ 0 ∧
  Higgs.balance energy (field z crossing) 0 ∧ speed crossing ≠ 0 ∧
  (∀ t ∈ Set.Icc 0 crossing, 0 < gapSq (radial t) ∧ 0 < deriv force (radial t)) ∧
  ¬ ∃ c : ℝ, ∀ t ∈ Set.Icc 0 crossing, deriv force (radial t) = c * gapSq (radial t)

variable {L G : Type*} {S : Foundation.Root.Consequence L G}
  {y : (ℝ → Trial) × AllScales}

theorem fromRun (r : Entailment.run S y) (H : ℝ) {i j : Fin 3} (ne : i ≠ j)
    {z : Pair} (hz : unitPoint z) : Pulse (paired i j 2) z := by
  have nz : -Real.sqrt 2/8 ≠ 0 := by
    exact div_ne_zero (neg_ne_zero.mpr (by positivity)) (by norm_num)
  refine ⟨fun t => ⟨(solves hz t).1,(solves hz t).2.1,(solves hz t).2.2,?_⟩,
    translation.2.1,by rw [translation.2.2]; exact nz,?_,
    by rw [crossing_data.2.2.1]; exact nz,fun _ => positive,no_factor⟩
  · rw [(DoubletFlow.diagonal (DoubletMap.actual r H ne) hz t).1,gapSq]
    push_cast
    rfl
  · rw [stationary,field,DoubletFlow.size hz,crossing_data.2.1]
    norm_num

theorem underMU (mu : S.MU) :
    ∃! y, Entailment.run S y ∧ ∀ H : ℝ,
      ∃ C ∈ (y.2.1 H).scalars, VacuumScalar.adjacent C ∧
        (∀ k m, SignedMass.Match C k m ↔ m^2 = 2) ∧
        ∀ i j : Fin 3, i ≠ j → Pulse (paired i j 2) EightPulse.origin := by
  obtain ⟨z,r,unique⟩ := (determination.entailment S).determined.mp mu
  refine ⟨z,⟨r,fun H => ?_⟩,fun _ h => unique _ h.1⟩
  obtain ⟨C,⟨hc,adj,m,_⟩,_⟩ := SignedMass.fromRun r H
  exact ⟨C,hc,adj,m,fun _ _ h => fromRun r H h determination.{0,0}.tomography.points.1⟩

end
end Physics.ScalarFluctuation
