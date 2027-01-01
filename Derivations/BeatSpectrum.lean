module

public import Derivations.RotatedTransport

@[expose] public section

/-! Every scalar heat coefficient at a time `t ≥ 0` is the limit of a ratio of two observed CAR
contrasts. Both detectors use the same number of measurements and the same step length, and the
reference with frequency difference 3 removes the constant term in the spin square. The equivalence
`heat_iff` holds for arbitrary scalar data without a cutoff. -/
namespace Physics.BeatSpectrum
noncomputable section
open FieldTheory.Vacuum.WeylBasis Equilibrium.Heat
open RotatedTransport ResolvedTransport Foundation.Root Filter Topology
open FieldTheory.Scalar.RoundClosed (coeff)
open FieldTheory.Scalar.RoundBasis (eigenvalue)
open FieldTheory.Scalar.RoundEigenvalues (eigenvalue_exact)
open Equilibrium.Round (decay heat)
set_option maxHeartbeats 1000000
abbrev ScalarMode := FieldTheory.Scalar.RoundBasis.Mode 5
universe u v
variable {L : Type u} {G : Type v} {S : Consequence L G}
    {y : (ℝ → Trial) × AllScales} {i j l : Mode}

private theorem facts (r : Entailment.run S y) : Consequences y.2 := by
  rw [((determination.entailment S).complete y |>.mp r).2]
  exact determination.{0,0}.direct.physics _ ((determination.{0,0}.direct.answer _).mpr rfl)

def signal (z : AllScales) (h t : ℝ) (i j : Mode) (n : ℕ) : ℝ :=
  ‖(step z h (Real.sqrt (2*(t/4)/n)) i j)^[n] (contrast i j)‖ / ‖contrast i j‖

def ratio (z : AllScales) (h t : ℝ) (i j l : Mode) (n : ℕ) :=
  signal z h t i j n / signal z h t i l n

theorem signal_limit (r : Entailment.run S y) (h : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (ne : i ≠ j) :
    Tendsto (signal y.2 h t i j) atTop (𝓝 (decay (delta i j ^ 2) (t/4))) := by
  have u := (diffusive_steps r h ne (t/4) (by positivity)).norm.div_const ‖contrast i j‖
  have p : 0 ≤ decay (delta i j ^ 2) (t/4) := (Real.exp_pos _).le
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg p,
    mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr (distinct ne))] at u
  exact u

def matchesShell (m : ScalarMode) (i j l : Mode) : Prop :=
  delta i j = 2*(m.1:ℝ)+3 ∧ delta i l = 3

/-- The denominator is eventually strictly positive. The limit is common
to every pair of detectors with the specified frequency differences. -/
theorem ratio_limit (r : Entailment.run S y) (h : ℝ) {t : ℝ} (ht : 0 ≤ t)
    {m : ScalarMode} (w : matchesShell m i j l) :
    (∀ᶠ n in atTop, 0 < signal y.2 h t i l n) ∧
      Tendsto (ratio y.2 h t i j l) atTop (𝓝 (decay (eigenvalue m) t)) := by
  have a : i ≠ j := by
    intro e
    have x := w.1
    rw [e,delta,sub_self] at x
    linarith [Nat.cast_nonneg (α := ℝ) m.1]
  have b : i ≠ l := by
    intro e
    have x := w.2
    rw [e,delta,sub_self] at x
    norm_num at x
  have q := signal_limit r h ht b
  have pos : 0 < decay (delta i l ^ 2) (t/4) := Real.exp_pos _
  refine ⟨q.eventually (lt_mem_nhds pos),?_⟩
  have e : decay (delta i j ^ 2) (t/4) / decay (delta i l ^ 2) (t/4) =
      decay (eigenvalue m) t := by
    rw [w.1,w.2,eigenvalue_exact,FieldTheory.Scalar.RoundEigenvalues.lambda]
    unfold decay
    rw [← Real.exp_sub]
    congr 1
    push_cast
    ring
  rw [← e]
  exact (signal_limit r h ht a).div q pos.ne'

/-- For each shell, including the constant mode, there are modes whose squared beat-rate difference
gives the exact scalar spectrum. The thermal odds give the same time dependence. Inserting that rate
into a Taylor–Green field on flat space fixes its viscosity. By `any_viscosity` the same profile
works at every other rate with the corresponding viscosity. -/
theorem spectrum (r : Entailment.run S y) (h : ℝ) (m : ScalarMode) :
    ∃ i j l k : Mode, matchesShell m i j l ∧ gap i = 3/2 ∧ gap k = (m.1:ℝ)+3/2 ∧
      delta i j = 2 * gap k ∧ delta i l = 2 * gap i ∧
      (∀ t : ℝ, 0 ≤ t → Tendsto (ratio y.2 h t i j l) atTop (𝓝 (decay (eigenvalue m) t))) ∧
      (∀ b : Temp, measuredOdds y.2 h b k / measuredOdds y.2 h b i =
         decay (eigenvalue m) (b.val / (gap k + gap i))) ∧
      (∀ ν, Transport.NavierStokes ν (vortex (eigenvalue m)) (pressure (eigenvalue m)) ↔
        ν = eigenvalue m / 2) := by
  have a := facts r
  have avail (n : ℕ) : ∃ k : Mode, gap k = (n:ℝ)+3/2 := by
    obtain ⟨k,hk⟩ := a.realized n
    exact ⟨k, by rw [gap,hk,abs_neg,abs_of_nonneg (by positivity)]⟩
  obtain ⟨k,hk⟩ := avail m.1
  obtain ⟨j,hj⟩ := avail (2*m.1+3)
  obtain ⟨l,hl⟩ := avail 3
  obtain ⟨i,_,hi,_,o,_,p⟩ := thermal_vortex r h k
  have d : matchesShell m i j l := by
    unfold matchesShell delta
    rw [hj,hl,hi]
    push_cast
    constructor <;> ring
  have ksq : exponent k = eigenvalue m := by
    rw [exponent,hk,eigenvalue_exact,FieldTheory.Scalar.RoundEigenvalues.lambda]
    push_cast
    ring
  rw [ksq] at o p
  exact ⟨i,j,l,k,d,hi,hk,by rw [d.1,hk]; ring,by rw [d.2,hi]; norm_num,
    fun _ ht => (ratio_limit r h ht d).2,o,p⟩

/-- The family of limiting CAR measurements characterizes the heat operator on the entire scalar
Hilbert space, coefficient by coefficient. -/
theorem heat_iff (r : Entailment.run S y) (h : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (f g : Single.Field) :
    g = heat t f ↔ ∀ m : ScalarMode, ∃ i j l : Mode, matchesShell m i j l ∧
      Tendsto (fun n => (ratio y.2 h t i j l n : ℂ) * coeff f m) atTop (𝓝 (coeff g m)) := by
  have read (m : ScalarMode) {i j l : Mode} (w : matchesShell m i j l) :
      Tendsto (fun n => (ratio y.2 h t i j l n : ℂ) * coeff f m) atTop
        (𝓝 (coeff (heat t f) m)) := by
    rw [Equilibrium.Round.heat_coeff,max_eq_left ht]
    exact (Complex.continuous_ofReal.continuousAt.tendsto.comp
      (ratio_limit r h ht w).2).mul_const _
  constructor
  · rintro rfl m
    obtain ⟨i,j,l,_,d,_⟩ := spectrum r h m
    exact ⟨i,j,l,d,read m d⟩
  · intro q
    apply Equilibrium.Round.ext5
    intro m
    obtain ⟨i,j,l,d,k⟩ := q m
    exact tendsto_nhds_unique k (read m d)

private theorem signal_bound (r : Entailment.run S y) (h t : ℝ) (ne : i ≠ j) (n : ℕ) :
    ‖signal y.2 h t i j n‖ ≤ 1 := by
  rw [signal,repeated r _ _ ne,norm_smul,mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr
    (distinct ne)),norm_norm,Complex.norm_real,norm_pow,Real.norm_eq_abs]
  exact pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _)

open FieldTheory.Scalar.RoundBasis (completedBasis eigenvalue_nonneg)
open Equilibrium.Round (coord heat_coeff decay_bound)
open scoped lp

/-- One common ground and reference suffice for *all* modes simultaneously.
The total squared coefficient error tends to zero for every initial field. -/
theorem all_modes (r : Entailment.run S y) (h : ℝ) :
    ∃ i l : Mode, ∃ j : ScalarMode → Mode, (∀ m, matchesShell m i (j m) l) ∧
      ∀ (t : ℝ), 0 ≤ t → ∀ f : Single.Field,
        (∀ᶠ n in atTop, Summable (fun m => ‖(ratio y.2 h t i (j m) l n : ℂ) * coeff f m -
          coeff (heat t f) m‖^2)) ∧
        Tendsto (fun n => ∑' m, ‖(ratio y.2 h t i (j m) l n : ℂ) * coeff f m -
          coeff (heat t f) m‖^2) atTop (𝓝 0) := by
  have a := facts r
  have avail (n : ℕ) : ∃ k : Mode, gap k = (n:ℝ)+3/2 := by
    obtain ⟨k,hk⟩ := a.realized n
    exact ⟨k, by rw [gap,hk,abs_neg,abs_of_nonneg (by positivity)]⟩
  choose k hk using avail
  let i := k 0
  let l := k 3
  let j := fun m : ScalarMode => k (2*m.1+3)
  have d (m : ScalarMode) : matchesShell m i (j m) l := by
    unfold matchesShell delta j i l
    rw [hk,hk,hk]
    push_cast
    constructor <;> ring
  have ne : i ≠ l := by
    intro eq
    have e := congrArg gap eq
    norm_num [i,l,hk] at e
  refine ⟨i,l,j,d,?_⟩
  intro t ht f
  let s := signal y.2 h t i l
  let q := fun m => ratio y.2 h t i (j m) l
  let D := decay (delta i l ^ 2) (t/4) / 2
  have pos : 0 < D := half_pos (Real.exp_pos _)
  have gt : ∀ᶠ n in atTop, D < s n := (signal_limit r h ht ne).eventually
    (lt_mem_nhds (half_lt_self (Real.exp_pos _)))
  let err := fun n m => ‖(q m n : ℂ) * coeff f m - coeff (heat t f) m‖^2
  have hsum : Summable (fun m => ‖coeff f m‖ ^ 2) := by
    simpa [coord] using (lp.memℓp ((completedBasis 5).repr f)).summable
      (by norm_num : 0 < (2 : ENNReal).toReal)
  have point (m : ScalarMode) : Tendsto (fun n => err n m) atTop (𝓝 0) := by
    have lim : Tendsto (fun n => (q m n : ℂ) * coeff f m) atTop (𝓝 (coeff (heat t f) m)) := by
      rw [heat_coeff,max_eq_left ht]
      exact (Complex.continuous_ofReal.continuousAt.tendsto.comp
        (ratio_limit r h ht (d m)).2).mul_const _
    simpa [err] using (lim.sub_const (coeff (heat t f) m)).norm.pow 2
  have dom : ∀ᶠ n in atTop, ∀ m, ‖err n m‖ ≤ (1/D+1)^2 * ‖coeff f m‖^2 := by
    filter_upwards [gt] with n hn m
    have e : i ≠ j m := by
      intro eq
      have p := (d m).1
      rw [eq,delta,sub_self] at p
      linarith [Nat.cast_nonneg (α := ℝ) m.1]
    have b : ‖q m n‖ ≤ 1 / D := by
      change ‖signal y.2 h t i (j m) n / s n‖ ≤ _
      rw [norm_div,Real.norm_of_nonneg (pos.trans hn).le]
      exact div_le_div₀ zero_le_one (signal_bound r h t e n) pos hn.le
    have c : ‖coeff (heat t f) m‖ ≤ ‖coeff f m‖ := by
      rw [heat_coeff,norm_mul,Complex.norm_real]
      exact mul_le_of_le_one_left (norm_nonneg _) (decay_bound _ t (eigenvalue_nonneg m))
    unfold err
    rw [Real.norm_of_nonneg (sq_nonneg _),← mul_pow]
    apply pow_le_pow_left₀ (norm_nonneg _)
    apply (norm_sub_le _ _).trans
    rw [norm_mul,Complex.norm_real,add_mul,one_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right b (norm_nonneg _)) c
  constructor
  · filter_upwards [dom] with n hn
    exact Summable.of_norm_bounded (hsum.mul_left ((1/D+1)^2)) hn
  simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence
    (hsum.mul_left ((1/D+1)^2)) point dom

end
end Physics.BeatSpectrum
