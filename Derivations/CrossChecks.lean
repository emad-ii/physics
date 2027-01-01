module

public import Derivations.DoubletFlow
public import Derivations.PlaneConnection
public import Derivations.Settling
public import Derivations.MatterDuality

@[expose] public section

/-! Compare measurements from one solution. The profile identities use separate time variables for
the free-fall chart, conformal gauge evolution and FLRW proper time. -/
namespace Physics.CrossChecks
noncomputable section
open Foundation.Root Single
open FieldTheory.Vacuum FieldTheory.Vacuum.WeylBasis
open Equilibrium.Heat RotatedTransport
open SpinOrbit
open scoped Matrix

universe u v
variable {L : Type u} {G : Type v} {S : Consequence L G}
    {y : (ℝ → Trial) × AllScales}

private theorem base (r : Entailment.run S y) : Consequences y.2 := by
  rw [((determination.entailment S).complete y |>.mp r).2]
  exact determination.{0,0}.direct.physics _ ((determination.{0,0}.direct.answer _).mpr rfl)

/-- A single nonselective readout at the unique free-fall angle. No
sequence of measurements and no large-time limit enters this result. -/
theorem clock (r : Entailment.run S y) (h : ℝ) :
    ∃ i j : Mode, delta i j = BeatMass.visible ∧ contrast i j ≠ 0 ∧
      (∀ H η, η 0 = 0 → (∀ t, HasDerivAt η (H * Real.cos (η t)) t) →
        ∀ t, step y.2 h (η t) i j (contrast i j) =
          ((Real.cosh (H*t))⁻¹ : ℝ) • contrast i j) ∧
      ∀ t,
        Real.sqrt 2 • step y.2 h (Settling.angle (Real.sqrt 2) t) i j (contrast i j) =
          GaugePulse.φ t • contrast i j ∧
        (Real.sqrt 2/2) • step y.2 h (Settling.angle (1/2) t) i j (contrast i j) =
          DoubletFlow.radial t • contrast i j := by
  obtain ⟨i,a⟩ := (base r).realized 0
  obtain ⟨j,b⟩ := (base r).realized 1
  have eq : delta i j = 1 := by norm_num [RotatedTransport.delta,gap,a,b]
  have ne : i ≠ j := by intro e; rw [e,RotatedTransport.delta,sub_self] at eq; norm_num at eq
  have act (H t : ℝ) : step y.2 h (Settling.angle H t) i j (contrast i j) =
      ((Real.cosh (H*t))⁻¹ : ℝ) • contrast i j := by
    rw [RotatedTransport.projected r h _ ne,eq,one_mul,(Settling.clock H t).1,Complex.coe_smul]
  refine ⟨i,j,eq.trans BeatMass.visible_eq.symm,distinct ne,?_,?_⟩
  · intro H η z d
    rw [(Settling.proper H η).mp ⟨z,d⟩]
    exact act H
  · intro t
    simp only [act,smul_smul,GaugePulse.φ,GaugePulse.sech,DoubletFlow.radial,div_eq_mul_inv,and_self]

/-- Coupling of the massive pair written entirely in terms of
the observed embedded current. The balanced plane generates the spin
connection used in that term. -/
theorem term (r : Entailment.run S y) {v : Gauge.Pair} (hv : Gauge.unitPoint v)
    (x : FrameBoost.S) {u : ℂ} (hu : u * star u = 1) :
    let z := RotatedPair.point v x
    (fun i => (2:ℂ)⁻¹ • (PlaneConnection.plane z * (PlaneConnection.turn z i)ᴴ)) =
      RoundGauge.spin ∧
    Chiral.op v x = (1/2:ℂ) • EightCurrent.observe (generator v) u (Affine.chart x.val) := by
  intro z
  have c := base r
  have hz : Gauge.unitPoint z := unit (c.affine.unit x) hv
  refine ⟨(PlaneConnection.balanced hz).2.2.1,?_⟩
  rw [Chiral.op,PlaneConnection.coupling c.gauge hz,SpinProjection.compressed c.gauge hz,
    SpinOrbit.lifted determination.{u,v}.events c.gauge hv (c.affine.unit x) hu]
  rfl

/-- One scalar field correlation, a dynamical response, a two-charge orbit and the input Gram matrix
of every signed matching give the same condition on the mass. -/
def Joint (law : AllScales) (H : ℝ) : Prop :=
  ∃! C : Cov, C ∈ (law.1 H).scalars ∧ BeatMass.Records law H C ∧
    ∀ k m, (SignedMass.Match C k m ↔ m^2 = 2) ∧
      (SignedMass.Match C k m ↔ Chiral.Orbit m (Real.sqrt 3)) ∧
      (∀ p, SignedMass.Match C k m ↔ ExpandingCylinder.matchesGeometry m p) ∧
      ∀ i j : Fin 3, i ≠ j → ∀ z, Gauge.unitPoint z →
        let Y := DoubletMap.insert (SignedMass.paired i j 2) z
        (SignedMass.Match C k m ↔ Yᴴ * Y = ((m^2:ℝ):ℂ) • (1:DoubletMap.Square))

theorem fromRun (r : Entailment.run S y) (H : ℝ) : Joint y.2 H := by
  obtain ⟨C,⟨hc,w,a⟩,one⟩ := BeatMass.fromRun r H
  refine ⟨C,⟨hc,w,fun k m => ⟨a k m,?_,?_,?_⟩⟩,
    fun D d => one D ⟨d.1,d.2.1,fun k m => (d.2.2 k m).1⟩⟩
  · rw [a,Chiral.dispersion r,Real.sqrt_inj (by norm_num) (by positivity)]
    constructor <;> intro h <;> linarith
  · intro p
    rw [a,ExpandingCylinder.rate_iff]
  intro i j ne z hz Y
  have g := DoubletMap.actual r H ne
  have e := (DoubletFlow.diagonal g hz 0).2.1
  rw [a,show Yᴴ * Y = _ from e,smul_left_inj (one_ne_zero : (1:DoubletMap.Square) ≠ 0),
    eq_comm,← Complex.ofReal_ofNat,Complex.ofReal_inj]

end
end Physics.CrossChecks
