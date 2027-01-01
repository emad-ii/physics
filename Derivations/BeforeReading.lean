module

public import Derivations.ChargedFlow
public import Derivations.GravityFlow
public import Derivations.HorizonFlow
public import Derivations.KineticFlow
public import Derivations.AdvectedFlow

@[expose] public section

/-! `Together` compares quantities from one law. These include the flow recovered from finite joint
tables, a scalar calibration, a transition probability used for the metric and for the gauge and
doublet profiles, and a kinetic equilibrium condition. The oriented coherence of one mode pair gives
the signed amplitudes and the fluid drift. `fromRun` proves these relations for every solution at
every scale. -/
namespace Physics.BeforeReading
noncomputable section
open Foundation.Root Single Equilibrium.Heat
open FieldTheory.Vacuum.WeylBasis (Mode)
open FieldTheory.Vacuum.WeylOccupation (FieldAlgebra)
open RotatedTransport (delta)
open GravityFlow (probability calibration)
open Filter Topology
open FieldTheory.Vacuum (State)
set_option maxHeartbeats 1900000
universe u v
variable {L : Type u} {G : Type v} {S : Consequence L G} {y : (ℝ → Trial) × AllScales}
    {i j : Mode}

theorem frame_speed (r : Entailment.run S y) (h : ℝ) (d : delta i j = 1) (t : ℝ) :
    let q := probability y.2 h i j calibration
    (-deriv q t) = calibration/2 * (Real.cosh (calibration*t))⁻¹ ^ 2 := by
  intro q
  have a : GravityFlow.Adjacent i j := Or.inl d
  have g := (GravityFlow.logistic r h a calibration t).2.2.deriv
  have w : q t = (1 - ClockProjection.Y calibration t)/2 := by
    unfold q probability
    rw [GravityFlow.weight r h _ a.ne,d,one_mul]
    rfl
  have e := (ClockProjection.quadratures calibration t).2.2
  rw [ClockProjection.X,(Settling.clock calibration t).1] at e
  change -deriv (probability y.2 h i j calibration) t = _
  rw [g,GravityFlow.rate,d]
  change -( -(2*(1*calibration))*q t*(1-q t)) = _
  rw [w]
  linear_combination -(calibration/2)*e

/-- For a mode pair with frequency difference 1, the squares of `GaugePulse.φ` and
`DoubletFlow.radial` are constant multiples of the derivative of the same projected frame
probability. That derivative is read at the time `2*t` for the first and `calibration*t` for the
second. -/
theorem profiles (r : Entailment.run S y) (h : ℝ) (d : delta i j = 1) (t : ℝ) :
    let q := probability y.2 h i j calibration
    GaugePulse.φ t ^ 2 = -4/calibration * deriv q (2*t) ∧
    DoubletFlow.radial t ^ 2 = -1/calibration * deriv q (calibration*t) := by
  intro q
  have n : 0 < calibration := by unfold calibration; positivity
  have eq : 2*calibration = Real.sqrt 2 := by
    have s := GravityFlow.calibrated
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg 2]
  have a := frame_speed r h d (2*t)
  have b := frame_speed r h d (calibration*t)
  change -deriv q _ = _ at a b
  rw [show calibration*(2*t) = Real.sqrt 2*t by rw [← eq]; ring] at a
  rw [← mul_assoc,← sq,GravityFlow.calibrated] at b
  rw [GaugePulse.φ,DoubletFlow.radial,GaugePulse.sech,GaugePulse.sech,
    div_pow,div_pow,div_pow,Real.sq_sqrt (by norm_num),neg_eq_iff_eq_neg.mp a,
    neg_eq_iff_eq_neg.mp b]
  constructor <;> field_simp
  ring

def Together (z : AllScales) (h : ℝ) : Prop :=
  ∃ C : Cov, C ∈ (z.1 h).scalars ∧ BeatMass.Records z h C ∧
  ∃ i j : Mode, delta i j = 1 ∧ ∃ p : ℝ → ℂ, Coherence.Reads z h i j p ∧
    (∀ b : Temp, ∀ σ, HorizonFlow.FromTables ((z.2 h).family b) σ →
      ∀ t, σ (t/b.val) = (z.2 h).flow t) ∧
    (∀ H, GravityFlow.Response (probability z h i j H) ↔ H^2 = 1/2) ∧
    (∀ t, let q := probability z h i j calibration
          GaugePulse.φ t ^ 2 = -4/calibration * deriv q (2*t) ∧
          DoubletFlow.radial t ^ 2 = -1/calibration * deriv q (calibration*t)) ∧
    (∀ k m, ∀ l n : Fin 3, l ≠ n → ∀ w, Gauge.unitPoint w →
      (SignedMass.Match C k m ↔ ChargedFlow.Coupled p (SignedMass.paired l n 2) w m)) ∧
    (∀ τ : State FieldAlgebra, TraceLaw τ → AdvectedFlow.drift z h τ j i = p) ∧
    ∀ u : Mode → ℝ, ∃! φ : State FieldAlgebra, Fits (CollisionOrbit.oddsOf u) φ ∧
      ((∀ a b c d, CollisionOrbit.Four a b c d → KineticFlow.projected z h φ a b c d = 0) ↔
        ∃ a b : ℝ, ∀ k, u k = a + b * gap k)

theorem fromRun (r : Entailment.run S y) (h : ℝ) : Together y.2 h := by
  obtain ⟨C,⟨hc,rec,k⟩,_⟩ := BeatMass.fromRun r h
  refine ⟨C,hc,rec,?_⟩
  obtain ⟨i,j,_,d,_⟩ := rec
  rw [BeatMass.visible_eq] at d
  have ne : i ≠ j := by rintro rfl; simp [delta] at d
  have p := (Coherence.unique r h ne _).mpr rfl
  refine ⟨i,j,d,_,p,?_,?_,profiles r h d,?_,?_,KineticFlow.equilibrium r h⟩
  · intro b σ a t
    rw [(HorizonFlow.unique_extension r h b).mp a,HorizonFlow.scaled,mul_div_cancel₀ _ b.property.ne']
  · intro H
    rw [GravityFlow.classification r h ne,and_iff_right (show GravityFlow.Adjacent i j from Or.inl d)]
  · intro x m l n lk w hw
    rw [k,ChargedFlow.coupled_iff r d p lk hw]
  · intro τ tr
    exact funext (AdvectedFlow.drift_eq r tr h j i)

end
end Physics.BeforeReading
