module

public import Derivations.BeatSpectrum
public import Derivations.Rotation
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

/-! The energy gap of the five modes gives the second reference frequency. First take the limit of
the contrast ratio, then integrate the limiting profile. -/
namespace Physics.BeatMass
noncomputable section
open BeatSpectrum RotatedTransport Foundation.Root Filter Topology
open FieldTheory.Vacuum.WeylBasis Equilibrium.Heat
open FieldTheory.Scalar.RoundClosed (coeff)
open FieldTheory.Scalar.RoundBasis (fullMode eigenvalue eigenvalue_nonneg)
open FieldTheory.Scalar.RoundEigenvalues (eigenvalue_exact)
open Equilibrium.Round (decay)
open MeasureTheory
set_option maxHeartbeats 1200000

def visible := (Gauge.energy 0 0 - Gauge.energy 3 3).re
theorem visible_eq : visible = 1 := by norm_num [visible,Gauge.energy,Matrix.diagonal]

def read (z : AllScales) (h : ℝ) (i j l : Mode) (t : ℝ) :=
  limUnder atTop (ratio z h t i j l)

universe u v
variable {L : Type u} {G : Type v} {S : Consequence L G}
    {y : (ℝ → Trial) × AllScales} {i j l : Mode} {m : ScalarMode}

theorem rate (r : Entailment.run S y) (h : ℝ)
    (num : delta i j = 2*(m.1:ℝ)+3) (pos : 0 < delta i l)
    {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (ratio y.2 h t i j l) atTop
      (𝓝 (decay (eigenvalue m + (9-delta i l^2)/4) t)) := by
  have a : i ≠ j := by
    intro e
    rw [e,delta,sub_self] at num
    linarith [Nat.cast_nonneg (α := ℝ) m.1]
  have b : i ≠ l := by intro e; rw [e,delta,sub_self] at pos; exact lt_irrefl _ pos
  have u := (signal_limit r h ht a).div (signal_limit r h ht b) (Real.exp_pos _).ne'
  have e : decay (delta i j ^ 2) (t/4) / decay (delta i l ^ 2) (t/4) =
      decay (eigenvalue m + (9-delta i l^2)/4) t := by
    rw [num,eigenvalue_exact,FieldTheory.Scalar.RoundEigenvalues.lambda]
    unfold decay
    rw [← Real.exp_sub]
    congr 1
    push_cast
    ring
  rwa [e] at u

/-- For a numerator matching a scalar shell, one measurement at time 1 decides whether the positive
reference difference equals the energy gap of the five modes (`visible`). The comparison uses the
energy of any normalized matrix `EightCurrent.K D` hidden from the currents. -/
theorem reference (r : Entailment.run S y) (h : ℝ)
    (num : delta i j = 2*(m.1:ℝ)+3) (pos : 0 < delta i l)
    {D : EightCurrent.Three} (n : AmbientOrbit.Normalized (EightCurrent.K D)) :
    read y.2 h i j l 1 =
      decay (eigenvalue m - (Moments.energy (EightCurrent.K D)).re) 1 ↔
    delta i l = visible := by
  have e := ((AmbientOrbit.rest determination.{u,v}.eightCurrent _).mp n).1
  rw [read,(rate r h num pos zero_le_one).limUnder_eq,visible_eq,e]
  simp only [decay,Real.exp_eq_exp,Complex.neg_re,Complex.re_ofNat]
  constructor
  · intro a
    nlinarith
  · intro a
    rw [a]
    ring

def Records (z : AllScales) (h : ℝ) (C : Single.Cov) : Prop :=
  ∃ i l : Mode, ∃ j : ScalarMode → Mode, delta i l = visible ∧
    ∀ m : ScalarMode, delta i (j m) = 2*(m.1:ℝ)+3 ∧
      IntegrableOn (read z h i (j m) l) (Set.Ioi 0) ∧
      coeff (C (fullMode m)) m = ((∫ t in Set.Ioi (0:ℝ), read z h i (j m) l t : ℝ) : ℂ)

private theorem model (r : Entailment.run S y) : y.2 ∈ models raw := by
  rw [((determination.entailment S).complete y |>.mp r).2]
  exact (determination.{0,0}.direct.answer _).mpr rfl

theorem integral (r : Entailment.run S y) (h : ℝ)
    (num : delta i j = 2*(m.1:ℝ)+3) (ref : delta i l = visible) :
    IntegrableOn (read y.2 h i j l) (Set.Ioi 0) ∧
    (∫ t in Set.Ioi (0:ℝ), read y.2 h i j l t) =
      4 * Zonal.weight m.1 * Zonal.weight (m.1+1) := by
  have pos : -(eigenvalue m+2) < 0 := by linarith [eigenvalue_nonneg m]
  have e : Set.EqOn (read y.2 h i j l) (fun t => Real.exp (-(eigenvalue m+2)*t))
      (Set.Ioi 0) := by
    intro t ht
    have p : 0 < delta i l := by rw [ref,visible_eq]; norm_num
    rw [read,(rate r h num p (le_of_lt ht)).limUnder_eq,ref,visible_eq,decay]
    congr 1
    ring
  have a := MeasureTheory.ae_restrict_of_forall_mem (μ := volume) measurableSet_Ioi e
  refine ⟨(integrableOn_exp_mul_Ioi pos 0).congr_fun e.symm measurableSet_Ioi,?_⟩
  rw [integral_congr_ae a,integral_exp_mul_Ioi pos,neg_div_neg_eq,
    ((determination.{u,v}.vacuum.spectrum _ (model r) h).1 m.1).2,
    eigenvalue_exact,FieldTheory.Scalar.RoundEigenvalues.lambda]
  norm_num
  ring_nf
  simp

theorem adjacent (r : Entailment.run S y) (h : ℝ) (C : Single.Cov) :
    Records y.2 h C ↔ VacuumScalar.adjacent C := by
  constructor
  · rintro ⟨i,l,j,ref,e⟩ m
    rw [(e m).2.2,(integral r h (e m).1 ref).2]
  · intro a
    have c := determination.{u,v}.direct.physics _ (model r)
    have avail (n : ℕ) : ∃ k : Mode, gap k = (n:ℝ)+3/2 := by
      obtain ⟨k,hk⟩ := c.realized n
      exact ⟨k,by rw [gap,hk,abs_neg,abs_of_nonneg (by positivity)]⟩
    choose k hk using avail
    have ref : delta (k 0) (k 1) = visible := by rw [delta,hk,hk,visible_eq]; norm_num
    refine ⟨k 0,k 1,fun m => k (2*m.1+3),ref,?_⟩
    intro m
    have num : delta (k 0) (k (2*m.1+3)) = 2*(m.1:ℝ)+3 := by
      rw [delta,hk,hk]
      push_cast
      ring
    obtain ⟨b,f⟩ := integral r h num ref
    exact ⟨num,b,by rw [a m,f]⟩

theorem fromRun (r : Entailment.run S y) (h : ℝ) :
    ∃! C : Single.Cov, C ∈ (y.2.1 h).scalars ∧ Records y.2 h C ∧
      ∀ k m, SignedMass.Match C k m ↔ m^2 = 2 := by
  obtain ⟨C,⟨c,a,u,_⟩,_⟩ := SignedMass.fromRun r h
  have one := (determination.{u,v}.vacuum.spectrum _ (model r) h).2.2.1
  exact ⟨C,⟨c,(adjacent r h C).mpr a,u⟩,
    fun C' e => one.unique ⟨e.1,(adjacent r h _).mp e.2.1⟩ ⟨c,a⟩⟩

end
end Physics.BeatMass
