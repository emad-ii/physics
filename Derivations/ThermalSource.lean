module

public import Derivations.GravityFlow
public import Derivations.ThermalTrace

@[expose] public section

/-! The eight-mode thermal covariance has a unique scalar subtraction
that makes the centered matrix hidden from the currents. Its first moments give a signed relative stress.
The transition measurement supplies a separate redshift. Dividing by
the occupation contrast cancels the temperature dependence. We compare
both versions with the projected frame and the retained vacuum. -/

namespace Physics.ThermalSource
noncomputable section
open Foundation.Root EightCurrent
open ThermalTrace (occupation contrast)
open Equilibrium.Heat (Temp)
open FieldTheory.Vacuum.WeylBasis (Mode)
open FieldTheory.Cartan FieldTheory.Cartan.Contractions
open FieldTheory.Cartan.FieldVacuum (Point curvature)
open GravityFlow (Adjacent probability calibration)
open scoped Matrix
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 180000
universe u v
variable {L : Type u} {G : Type v} {S : Consequence L G}
    {y : (ℝ → Trial) × AllScales} {i j : Mode}

/-- The order of the two letters is the one in `ThermalTrace.pair`. -/
def covariance (z : AllScales) (h : ℝ) (b : Temp) : Eight := fun i j =>
  (z.2 h).family b (Affine.allModes i * star (Affine.allModes j))

def centered (z : AllScales) (h : ℝ) (b : Temp) : Eight :=
  covariance z h b - ((covariance z h b).trace / 8) • (1 : Eight)

theorem mean (r : Entailment.run S y) (h : ℝ) (b : Temp) :
    (covariance y.2 h b).trace / 8 =
      (3 * (occupation (5/2) b.val : ℂ) + (occupation (3/2) b.val : ℂ)) / 4 := by
  norm_num [Matrix.trace,Fin.sum_univ_succ,covariance,ThermalTrace.pair r,frequency]
  ring

/-- Six equal outer diagonal entries and two equal middle entries.
The centered matrix records a signed difference of occupations. -/
theorem centered_eq (r : Entailment.run S y) (h : ℝ) (b : Temp) :
    centered y.2 h b = (-(contrast b.val : ℂ)/4) • K 1 := by
  rw [centered,mean r]
  ext a c
  fin_cases a <;> fin_cases c <;>
    norm_num [covariance,ThermalTrace.pair r,frequency,contrast,K,low,Matrix.one_apply,
      Matrix.trace,Fin.sum_univ_three] <;> ring

/-- Among scalar baselines the current condition forces the subtraction. -/
theorem silent_iff (r : Entailment.run S y) (h : ℝ) (b : Temp) (c : ℂ) :
    silent (covariance y.2 h b - c • (1 : Eight)) ↔ c = (covariance y.2 h b).trace / 8 := by
  have d := determination.{u,v}.eightCurrent
  constructor
  · intro s
    obtain ⟨D,e,_⟩ := (d.reduction.kernel _).mp ((d.physical _).mp s)
    have t := (congrArg Matrix.trace e).trans (d.reduction.trace_K D)
    rw [Matrix.trace_sub,Matrix.trace_smul,smul_eq_mul,Matrix.trace_one,Fintype.card_fin] at t
    norm_num at t
    apply (eq_div_iff (by norm_num : (8:ℂ) ≠ 0)).mpr
    linear_combination -t
  rintro rfl
  change silent (centered y.2 h b)
  rw [centered_eq r]
  change silent (_ • invisibleMap 1)
  rw [← map_smul]
  exact Stress.hidden d _

/-- The redshift belongs to the chosen lift and is separate from the
thermal covariance. The weight q is the inverse squared radius. -/
def redshift (z : AllScales) (h : ℝ) (b : Temp) (q : ℝ → ℝ) (p : Point) : Eight :=
  (q (p 0) : ℂ)^2 • centered z h b

def normalized (z : AllScales) (h : ℝ) (b : Temp) (q : ℝ → ℝ) (p : Point) : Eight :=
  (contrast b.val : ℂ)⁻¹ • redshift z h b q p

/-- The hidden coefficient of the magnetic triad is read from the
thermal covariance at every positive inverse temperature. -/
theorem normalized_eq (r : Entailment.run S y) (h : ℝ) (b : Temp)
    (q : ℝ → ℝ) (p : Point) :
    normalized y.2 h b q p = GravityFlow.hidden q p := by
  have nz : (contrast b.val : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ThermalTrace.positive b).ne'
  rw [normalized,redshift,centered_eq r,smul_smul,smul_smul,GravityFlow.hidden]
  change _ • invisibleMap 1 = invisibleMap (_ • (1 : Three))
  rw [map_smul]
  congr 1
  field_simp

/-- The transition selects a sourced frame within the prescribed
lift. Its covariant Einstein response agrees with the first moments of
the normalized, redshifted coefficient at every event. -/
theorem projected (r : Entailment.run S y) (h : ℝ) (d : Adjacent i j) :
    let q := probability y.2 h i j calibration
    (∃! v, GravityFlow.Carries q v) ∧ ∀ v, GravityFlow.Carries q v →
      Single.regular v ∧ ∀ (b : Temp) p θ x,
        EventMoments.ReadsAt (normalized y.2 h b q p) θ x
          (GravityFlow.covariant (Gravity.einsteinTensor v calibration p)) := by
  have w := (GravityFlow.classification r h d.ne calibration).mpr ⟨d,GravityFlow.calibrated⟩
  refine ⟨w.1,fun v hv => ⟨(w.2 v hv).1,?_⟩⟩
  intro b p θ x
  rw [normalized_eq r]
  exact (w.2 v hv).2.2.1 p θ x

private theorem moments_of_reads {M : Eight} {T : Stress.Form} (e : Stress.Reads M T) :
    Stress.moments M = T := by
  funext a c
  cases a using Fin.cases with
  | zero =>
    cases c using Fin.cases with
    | zero =>
      change (Moments.energy M).re = T 0 0
      rw [e.2.1,Complex.ofReal_re]
    | succ j =>
      change (-Complex.I * Moments.momentum M j).re = T 0 j.succ
      rw [(e.2.2.1 j).1,← mul_assoc,neg_mul,Complex.I_mul_I,neg_neg,one_mul,
        Complex.ofReal_re,Stress.flow]
  | succ i =>
    cases c using Fin.cases with
    | zero =>
      change (-Complex.I * Moments.momentum M i).re = T i.succ 0
      rw [(e.2.2.1 i).2,← mul_assoc,neg_mul,Complex.I_mul_I,neg_neg,one_mul,
        Complex.ofReal_re]
    | succ j =>
      change (Moments.stress M i j).re = T i.succ j.succ
      rw [e.2.2.2 i j,Complex.ofReal_re,Stress.spatial]

private theorem base (r : Entailment.run S y) : Consequences y.2 := by
  rw [((determination.entailment S).complete y |>.mp r).2]
  exact determination.{0,0}.direct.physics _ ((determination.{0,0}.direct.answer _).mpr rfl)

/-- The covariant tensor before normalization carries a factor Δ
equal to the occupation contrast. Its first index is lowered. -/
theorem raw (r : Entailment.run S y) (h : ℝ) (b : Temp)
    (q : ℝ → ℝ) (p : Point) (a c : Idx) :
    Stress.moments (redshift y.2 h b q p) a c =
      contrast b.val * GravityFlow.covariant (GravityFlow.stress q p) a c := by
  let w := fun t => Real.sqrt (contrast b.val) * q t
  have root := Real.sq_sqrt (ThermalTrace.positive b).le
  have e : redshift y.2 h b q p = GravityFlow.hidden w p := by
    rw [redshift,centered_eq r,smul_smul,GravityFlow.hidden]
    change _ • invisibleMap 1 = invisibleMap (_ • (1 : Three))
    rw [map_smul]
    congr 1
    unfold w
    rw [Complex.ofReal_mul,mul_pow,← Complex.ofReal_pow (Real.sqrt (contrast b.val)),root]
    ring
  obtain ⟨x,_,_⟩ := Moments.event determination.{u,v}.eightCurrent
  have f := (EventMoments.reads_iff (base r).affine determination.{u,v}.eightCurrent
    _ 0 x _).mp (GravityFlow.invisible r w p 0 x)
  rw [e,moments_of_reads f]
  simp only [GravityFlow.covariant,GravityFlow.stress,w,mul_pow,root]
  split <;> ring

/-- The mixed Einstein equation for the raw relative stress fixes the
product of coupling and contrast. -/
theorem compatible (r : Entailment.run S y) (h : ℝ) (b : Temp) (d : Adjacent i j)
    {H : ℝ} (moving : H ≠ 0) {v : Single.Patch}
    (lift : GravityFlow.Projects (probability y.2 h i j H) v) (Λ κ : ℝ) :
    (∀ p a c, Gravity.einsteinTensor v Λ p a c = κ *
      GravityFlow.covariant (Stress.moments (redshift y.2 h b (probability y.2 h i j H) p)) a c) ↔
      H^2 = 1/2 ∧ Λ^2 = 1/2 ∧ κ * contrast b.val = 1 := by
  have e (p : Point) (a c : Idx) (q : ℝ → ℝ) :
      κ * GravityFlow.covariant (Stress.moments (redshift y.2 h b q p)) a c =
        κ * contrast b.val * GravityFlow.stress q p a c := by
    simp only [GravityFlow.covariant,raw r]
    split <;> ring
  simp only [e]
  exact GravityFlow.compatible r h d moving lift Λ (κ * contrast b.val)

/-- For every constant coupling some positive temperature violates the
raw comparison. The proof takes the high-temperature limit. -/
theorem no_common_coupling (κ : ℝ) : ¬ ∀ b : Temp, κ * contrast b.val = 1 := by
  intro all
  have cont (g : ℝ) : Continuous (occupation g) := by
    have c : Continuous (fun x : ℝ => 1 + Real.exp (x * g)) := by fun_prop
    exact c.inv₀ (fun x => by positivity)
  have closed : IsClosed {x : ℝ | κ * contrast x = 1} :=
    isClosed_eq (continuous_const.mul ((cont (3/2)).sub (cont (5/2)))) continuous_const
  have sub : Set.Ioi (0 : ℝ) ⊆ {x : ℝ | κ * contrast x = 1} :=
    fun x hx => all ⟨x,hx⟩
  have z : (0 : ℝ) ∈ closure (Set.Ioi (0 : ℝ)) := by simp [closure_Ioi]
  have e : κ * contrast 0 = 1 := closure_minimal sub closed z
  norm_num [contrast,occupation] at e

/-- At nonzero redshift on a retained vacuum patch the equation
forces both the coupling and the metric shift to vanish. -/
theorem retained (r : Entailment.run S y) (h : ℝ) (b : Temp)
    {H : ℝ} {v : Single.Patch} (hv : v ∈ (y.2.1 H).patches) {p : Point} (hp : p ∈ v.U)
    (q : ℝ → ℝ) (n : q (p 0) ≠ 0) (κ offset : ℝ) :
    (∀ a c, TraceResponse.response H (curvature v.E v.Γ p) a c =
      κ * Stress.moments (redshift y.2 h b q p) a c + offset * lorentzMetric a c) ↔
        κ = 0 ∧ offset = 0 := by
  rw [TraceResponse.vacuum (base r).geometry hv hp]
  constructor
  · intro e
    have a := e 0 0
    have c := e 1 1
    norm_num [raw r,GravityFlow.covariant,GravityFlow.stress,StaticCylinder.total,
      SpinOrbit.isotropic (StaticCylinder.unit p),Cylinder.components,
      lorentzMetric,FieldTheory.Cartan.lorentzSign] at a c
    have z : κ * (contrast b.val * q (p 0)^2) = 0 := by linarith
    have k := (mul_eq_zero.mp z).resolve_right
      (mul_ne_zero (ThermalTrace.positive b).ne' (pow_ne_zero 2 n))
    exact ⟨k,by simpa [k] using c.symm⟩
  rintro ⟨rfl,rfl⟩
  simp

/-- Each solution supplies one transition and projected geometry for
all positive temperatures. Normalizing the contrast gives a common
response. Keeping it makes the required coupling depend on the state. -/
theorem fromRun (r : Entailment.run S y) (h : ℝ) :
    ∃ i j : Mode, Adjacent i j ∧
      let q := probability y.2 h i j calibration
      ∃ v : Single.Patch, GravityFlow.Carries q v ∧ Single.regular v ∧
        (∀ (b : Temp) p θ x, EventMoments.ReadsAt (normalized y.2 h b q p) θ x
          (GravityFlow.covariant (Gravity.einsteinTensor v calibration p))) ∧
        ¬ ∃ κ : ℝ, ∀ (b : Temp) p a c, Gravity.einsteinTensor v calibration p a c =
          κ * GravityFlow.covariant (Stress.moments (redshift y.2 h b q p)) a c := by
  obtain ⟨_,_,_,i,j,gap,_⟩ := GravityFlow.fromRun r h
  have d : Adjacent i j := Or.inl (gap.trans BeatMass.visible_eq)
  have resp := projected r h d
  obtain ⟨v,hv,_⟩ := resp.1
  refine ⟨i,j,d,v,hv,(resp.2 v hv).1,(resp.2 v hv).2,?_⟩
  rintro ⟨κ,all⟩
  have m : calibration ≠ 0 := by unfold GravityFlow.calibration; positivity
  have lift := (GravityFlow.carries_iff
    (fun t => (GravityFlow.logistic r h d calibration t).1) v).mp hv
  exact no_common_coupling κ fun b =>
    ((compatible r h b d m lift calibration κ).mp (all b)).2.2

end
end Physics.ThermalSource
