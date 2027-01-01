module

public import Derivations.ObserverInverse
public import Derivations.MetricTime
import Batteries.Tactic.OpenPrivate
import all Derivations.MatterDuality

@[expose] public section

/-! Nine differences of timelike measurements compare the field and
curvature tensors. The absolute value at rest is recorded separately. -/
open private Physics.MatterDuality.symm from Derivations.MatterDuality

namespace Physics.ObserverResponse
noncomputable section
open EightCurrent ObserverData ObserverInverse TraceResponse MatterDuality Foundation.Root
open FieldTheory.Cartan FieldTheory.Cartan.Contractions FieldTheory.Cartan.FieldVacuum
open Equilibrium.Heat (Temp)
open scoped Matrix
set_option maxHeartbeats 1600000
universe u v
variable {L : Type u} {G : Type v} {S : Consequence L G} {y : (ℝ → Trial) × AllScales}

/-- First form a stress from the hidden coefficient. Boost the stress,
then read only changes in its time-time component. -/
theorem field_inverse {M : Eight} {T : Tensor} (m : Physics.Stress.Reads M T)
    {s : ℝ} (hs : s ≠ 0) :
    invert s (changes T s) = NullData.read M ∧
    K (NullData.decode (invert s (changes T s))) = M := by
  have d := determination.{0,0}.eightCurrent
  have e : invert s (changes T s) = NullData.read M := by
    rw [ObserverInverse.inverse _ hs]
    funext a
    rw [samples,light]
    exact (NullData.light d m _).symm
  refine ⟨e,?_⟩
  obtain ⟨D,rfl,_⟩ := (d.reduction.kernel _).mp ((d.physical _).mp m.1)
  rw [e,NullData.inverse]

/-- Two finite scans agree exactly when the coefficients hidden from the currents agree. Only
changes from the base measurement enter the comparison. -/
theorem agreement {M : Eight} {T : Tensor} (m : Physics.Stress.Reads M T)
    {R : Curvature} (a : Algebraic R) {s : ℝ} (hs : s ≠ 0) :
    changes (curvatureRicci R) s = changes T s ↔ recover R = M := by
  constructor
  · intro e
    rw [← recover_nine R hs,e,(field_inverse m hs).2]
  intro e
  have d := determination.{0,0}.eightCurrent
  have v := (MatterDuality.inverse d a).2.2.1
  rw [e] at v
  have sr := Physics.MatterDuality.symm a
  have st := (Physics.Stress.necessary d m).1
  rw [fibre sr st hs,← NullData.residual d sr st]
  intro i
  apply Complex.ofReal_injective
  exact (congrFun v.symm i).trans (NullData.light d m _)

/-- The scalar correction vanishes exactly when the timelike measurement satisfies the time-time
clause of the original comparison. -/
def offset (k : ℝ) (R : Curvature) := curvatureRicci R 0 0 + 3*k^2

theorem completion (r : Entailment.run S y) (h t k : ℝ) (b : Temp)
    {M : Eight} {T : Tensor} (m : Physics.Stress.Reads M T)
    {R : Curvature} (a : Algebraic R) {s : ℝ} (hs : s ≠ 0)
    (e : changes (curvatureRicci R) s = changes T s) :
    let E := ThermalTrace.reading y.2 h t b M
    response k R = (fun i j => T i j + (offset k R - E)*lorentzMetric i j) ∧
      tr (response k R) = 4*(offset k R-E) ∧
      traceHessian (curvatureRicci R) = 8*E := by
  have d := determination.{u,v}.eightCurrent
  have eq := (agreement m a hs).mp e
  have same : T = NullData.remove (curvatureRicci R) := by
    have f := MatterDuality.inverse d a
    have x := Physics.Stress.real_slice d _ f.1 f.2.1.1
    exact x.unique (eq.symm ▸ m) f.2.1
  have u : ThermalTrace.reading y.2 h t b M = (Moments.energy (recover R)).re := by
    rw [← eq,recover,ThermalTrace.read r]
  dsimp only
  rw [u,ObserverData.energy,TraceReading.block,TraceReading.response_trace,same]
  refine ⟨?_,?_,rfl⟩
  · funext i j
    unfold response reverseTrace NullData.remove offset
    rw [TraceReading.scalar]
    ring
  unfold offset
  rw [TraceReading.scalar]
  ring

/-- One solution supplies both measurements. The equivalence holds for every algebraic
curvature tensor. -/
theorem fromRun (r : Entailment.run S y) (h t k : ℝ) (b : Temp)
    {s : ℝ} (hs : s ≠ 0) (M : Eight) (herm : Mᴴ = M) (m : silent M) :
    ∃! T : Tensor, Physics.Stress.Reads M T ∧
      K (NullData.decode (invert s (changes T s))) = M ∧
      ∀ R, Algebraic R → (response k R = HiddenResponse.predicted y.2 h t b M T ↔
        changes (curvatureRicci R) s = changes T s ∧ offset k R = 0) := by
  obtain ⟨T,w,f⟩ := Physics.Stress.real_slice determination.{u,v}.eightCurrent _ herm m
  refine ⟨T,⟨w,(field_inverse w hs).2,fun R a => ?_⟩,fun X v => f X v.1⟩
  rw [(HiddenResponse.classify r h t k b w).2 _ a,agreement w a hs,offset]
  exact and_congr_right fun _ => by constructor <;> intro e <;> linarith

open GravityFlow FrameTrace
open FieldTheory.Vacuum.WeylBasis (Mode)
open Real (sinh)
variable {i j : Mode}

def raw (m : ℝ) (p : Point) :=
  curvatureRicci (curvature (ExpandingCylinder.E m) (levi (ExpandingCylinder.E m)) p)

/-- Compare all future unit directions parametrized by rapidity and
a spatial unit vector. This calculation varies the observer at a fixed event. -/
theorem moving (r : Entailment.run S y) (h : ℝ) (d : Adjacent i j) (H k : ℝ)
    (p : Point) (n : NullData.Space) (hn : n ⬝ᵥ n = 1) (s : ℝ) :
    let q := probability y.2 h i j H (p 0)
    ObserverData.read (raw (rate i j H) p) n s + 3*k^2 =
      3*(k^2-H^2*(1-q^2)) + 2*W H k q*sinh s^2 := by
  let m := rate i j H
  let A := ExpandingCylinder.acceleration m (p 0)
  let B := ExpandingCylinder.sectional m (p 0)
  have f (a b : Idx) : raw m p a b =
      if a = b then (if a = 0 then -3*A else A+2*B) else 0 := by
    have w := ExpandingCylinder.ricci m p a b
    change sign a * raw m p a b = _ at w
    dsimp [A,B]
    unfold sign at w
    split_ifs at w ⊢ <;> linarith
  have v : evenPart (raw m p) n = 2*(B-A) := by
    norm_num [evenPart,Fin.sum_univ_succ,f]
    simp [dotProduct,Fin.sum_univ_three] at hn
    linear_combination (A+2*B)*hn
  have u : oddPart (raw m p) n = 0 := by norm_num [oddPart,Fin.sum_univ_succ,f]
  have w : B-A = W H k (probability y.2 h i j H (p 0)) := by
    rw [measured r h d]
    unfold B A m W τ ExpandingCylinder.acceleration ExpandingCylinder.sectional
      ExpandingCylinder.rate ExpandingCylinder.h
    rcases d with a|a <;> rw [rate,a] <;> ring
  have x : raw m p 0 0 + 3*k^2 = _ := (MetricTime.residual_eq r h d H k p).1
  dsimp only
  rw [shape,v,u,w]
  linear_combination x

/-- At the moving calibration the original time-time comparison
holds for no observer, at rest or boosted. -/
theorem calibrated_gap (r : Entailment.run S y) (h : ℝ) (d : Adjacent i j)
    (p : Point) (n : NullData.Space) (hn : n ⬝ᵥ n = 1) (s : ℝ) :
    -3*calibration^2 < ObserverData.read (raw (rate i j calibration) p) n s := by
  have e := moving r h d calibration calibration p n hn s
  let q := probability y.2 h i j calibration (p 0)
  have pos : 0 < q := (logistic r h d calibration (p 0)).1
  have a : 0 < q^2 * (3/2 + 2*sinh s^2) := by positivity
  unfold W τ at e
  dsimp only [q] at a
  rw [calibrated] at e ⊢
  linarith

theorem static_gap (r : Entailment.run S y) (h : ℝ) (d : Adjacent i j)
    (p : Point) (n : NullData.Space) (hn : n ⬝ᵥ n = 1) (s : ℝ) :
    ObserverData.read (raw (rate i j 0) p) n s = sinh s^2 := by
  have e := moving r h d 0 0 p n hn s
  rw [measured r h d,ExpandingCylinder.u,inv_pow,ExpandingCylinder.radius_sq] at e
  norm_num [rate,τ,W] at e ⊢
  linarith

/-- One solution supplies the observer comparison, the thermal field inverse, the signed transition
rate and the conservation residual. -/
structure Facts (z : AllScales) : Prop where
  vacuum : ∀ H (p : Single.Patch) (s : ℝ), s ≠ 0 →
    (p ∈ (z.1 H).patches ↔ Single.regular p ∧ Set.EqOn p.Γ (levi p.E) p.U ∧
      ∀ x ∈ p.U, allMatch H s (curvatureRicci (curvature p.E p.Γ x)))
  field : ∀ h t k b (s : ℝ), s ≠ 0 → ∀ M, Mᴴ = M → silent M →
    ∃! T : Tensor, Physics.Stress.Reads M T ∧
      K (NullData.decode (invert s (changes T s))) = M ∧
      ∀ R, Algebraic R → (response k R = HiddenResponse.predicted z h t b M T ↔
        changes (curvatureRicci R) s = changes T s ∧ offset k R = 0)
  evolve : ∀ h i j, Adjacent i j → ∀ H t,
    let q := probability z h i j H
    let m := -deriv q t / (q t * (1 - q t))
    m = rate i j H ∧ ∀ u, (q (t+u))⁻¹ - 1 = ((q t)⁻¹ - 1) * Real.exp (m*u)
  correction : ∀ h i j, Adjacent i j → ∀ H Λ p a,
    let q := probability z h i j H
    let m := rate i j H
    let v := ExpandingCylinder.patch m
    ExpandingCylinder.divergence v (MetricTime.freePart H Λ q) p a -
      along v.E a (MetricTime.energy H Λ q) p = -along v.E a (MetricTime.residual m Λ) p

theorem together (r : Entailment.run S y) : Facts y.2 :=
  ⟨fun H p _ hs => ObserverInverse.retained r H p hs,
   fun h t k b _ hs => fromRun r h t k b hs,
   fun h _ _ d => MetricTime.measured_jet r h d,
   fun h _ _ d => MetricTime.residual_gradient r h d⟩

end
end Physics.ObserverResponse
