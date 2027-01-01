module

public import Derivations.ThermalSource
import Batteries.Tactic.OpenPrivate
import all Physics.Cascade.Geometry

@[expose] public section

/-! Scaling every frame vector by c > 0 gives the spatial
cometric c² q. Curvature scales by c² and the quadratic magnetic
stress by c⁴. The source includes the thermal amplitude, with
inverse temperature in the time units of the field flow. -/

open private Physics.Scale.axes Physics.Scale.structure_eq Physics.Scale.curvature_eq
  from Physics.Cascade.Geometry

namespace Physics.ThermalGeometry
noncomputable section
open Foundation.Root FieldTheory.Cartan FieldTheory.Cartan.Contractions
open FieldTheory.Cartan.FieldVacuum FieldTheory.Projections
open FieldTheory.Vacuum.WeylBasis (Mode)
open Equilibrium.Heat (Temp)
open ThermalTrace (contrast)
open GravityFlow (Adjacent probability calibration)
open scoped ContDiff
set_option maxHeartbeats 1600000
universe u v
variable {L : Type u} {G : Type v} {S : Consequence L G}
    {y : (ℝ → Trial) × AllScales} {i j : Mode}

def spatial (c : ℝˣ) (q : ℝ → ℝ) (t : ℝ) := (c:ℝ)^2 * q t

/-- Regularity and the frame factors after changing scale. -/
theorem geometry (c : ℝˣ) (pos : 0 < (c:ℝ)) {v : Single.Patch} {q : ℝ → ℝ}
    (reg : Single.regular v) (lift : GravityFlow.Projects q v) :
    let w := Scale.move c v
    Single.regular w ∧ w.U = Set.univ ∧ w.Γ = levi w.E ∧
      ∀ p k, axis w.E k p =
        (if k = 0 then (c:ℝ) else Real.sqrt (spatial c q (p 0))) • axis StaticCylinder.E k p := by
  have lc : levi (Scale.frame c v.E) = Scale.conn c v.Γ := by
    rw [lift.2.1]
    funext x i j k
    change contorsion (bracket (Scale.frame c v.E) x) i j k =
      (c:ℝ) * contorsion (bracket v.E x) i j k
    simp only [contorsion,Physics.Scale.structure_eq]
    ring
  refine ⟨⟨reg.1,reg.2.1,?_,?_,?_⟩,lift.1,lc.symm,?_⟩
  · change LorentzOn _ (Scale.conn c v.Γ)
    rw [← lc]
    exact levi_lorentz _ _
  · intro x hx k
    change ContDiffAt ℝ 2 (axis (Scale.frame c v.E) k) x
    rw [Physics.Scale.axes]
    exact (reg.2.2.2.1 x hx k).const_smul (c:ℝ)
  · exact fun x hx =>
      (differentiableAt_const (𝕜 := ℝ) (c := (Scale.dilate c).symm.toContinuousLinearMap)).clm_comp
        (reg.2.2.2.2 x hx)
  intro p k
  change axis (Scale.frame c v.E) k p = _
  rw [Physics.Scale.axes,Pi.smul_apply,lift.2.2,smul_smul,spatial,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq pos.le]
  split <;> simp

private theorem transport (c : ℝˣ) (v : Single.Patch) (Λ : ℝ) (p : Point) (a b : Idx) :
    Gravity.einsteinTensor (Scale.move c v) Λ p a b =
      (c:ℝ)^2 * Gravity.einsteinTensor v calibration p a b +
        if a = b then 3*(Λ^2 - (c:ℝ)^2/2) else 0 := by
  have ric (i j : Idx) :
      mixedRicci (curvature (Scale.move c v).E (Scale.move c v).Γ p) i j =
        (c:ℝ)^2 * mixedRicci (curvature v.E v.Γ p) i j := by
    simp only [Scale.move,mixedRicci,curvatureRicci,Physics.Scale.curvature_eq,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  simp only [Gravity.einsteinTensor,scalarCurvature,ric,← Finset.mul_sum,GravityFlow.calibrated]
  split <;> ring

/-- Mixed stress of the centered two-point function, with the
inverse radius squared z. The formula retains the full thermal contrast. -/
def relative (law : AllScales) (h : ℝ) (b : Temp) (z : ℝ → ℝ) (p : Point) :=
  GravityFlow.covariant (Stress.moments (ThermalSource.redshift law h b z p))

/-- Even a single event fixes both combinations. A common rescaling
allows a raw, temperature-dependent source at a fixed coupling. -/
theorem matchAt (r : Entailment.run S y) (h : ℝ) (b : Temp) (d : Adjacent i j)
    {v : Single.Patch} (lift : GravityFlow.Projects (probability y.2 h i j calibration) v)
    (c : ℝˣ) (Λ κ : ℝ) (p : Point) :
    let q := probability y.2 h i j calibration
    (∀ a k, Gravity.einsteinTensor (Scale.move c v) Λ p a k =
      κ * relative y.2 h b (spatial c q) p a k) ↔
        Λ^2 = (c:ℝ)^2/2 ∧ κ * contrast b.val * (c:ℝ)^2 = 1 := by
  let q := probability y.2 h i j calibration
  have n : calibration ≠ 0 := by unfold GravityFlow.calibration; positivity
  have g := (GravityFlow.compatible r h d n lift calibration 1).mpr
    ⟨GravityFlow.calibrated,GravityFlow.calibrated,rfl⟩
  have rhs (a k : Idx) :
      κ * relative y.2 h b (spatial c q) p a k =
        (κ * contrast b.val * (c:ℝ)^2) * ((c:ℝ)^2 * GravityFlow.stress q p a k) := by
    simp only [relative,GravityFlow.covariant,ThermalSource.raw r,GravityFlow.stress,spatial]
    split <;> ring
  unfold q at rhs
  dsimp only
  simp only [transport,g,one_mul,rhs]
  constructor
  · intro e
    have a := e 0 0
    have k := e 1 1
    norm_num [GravityFlow.stress,StaticCylinder.total,SpinOrbit.isotropic (StaticCylinder.unit p),
      Cylinder.components] at a k
    have z : (κ * contrast b.val * (c:ℝ)^2 - 1)*((c:ℝ)^2 * q (p 0)^2) = 0 := by
      unfold q
      linarith
    have nz := mul_ne_zero (pow_ne_zero 2 c.ne_zero)
      (pow_ne_zero 2 (GravityFlow.logistic r h d calibration (p 0)).1.ne')
    exact ⟨by linarith,sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_right nz)⟩
  rintro ⟨e,f⟩ a k
  rw [e,f]
  simp

/-- Use the same scale for the state in the law and the cosmological
term. The construction uses unit coupling. Changing it changes
the inferred scale according to matchAt. It is a sourced extension. -/
theorem fromRun (r : Entailment.run S y) (b : Temp) :
    ∃ (c : ℝˣ) (h : ℝ) (i j : Mode) (w : Single.Patch),
      0 < (c:ℝ) ∧ contrast b.val * (c:ℝ)^2 = 1 ∧ h = (c:ℝ)*calibration ∧ Adjacent i j ∧
      Single.regular w ∧ w.U = Set.univ ∧ w.Γ = levi w.E ∧
      let z := spatial c (probability y.2 h i j calibration)
      (∀ p k, axis w.E k p =
        (if k = 0 then (c:ℝ) else Real.sqrt (z (p 0))) • axis StaticCylinder.E k p) ∧
      (∀ p, Gravity.einsteinTensor w h p = relative y.2 h b z p) ∧
      (∀ p, relative y.2 h b z p 0 0 < 0) := by
  have pos := ThermalTrace.positive b
  let c := Units.mk0 (Real.sqrt (contrast b.val))⁻¹ (by positivity)
  have cp : 0 < (c:ℝ) := inv_pos.mpr (Real.sqrt_pos.mpr pos)
  have ce : contrast b.val * (c:ℝ)^2 = 1 := by
    change contrast b.val * (Real.sqrt (contrast b.val))⁻¹^2 = 1
    rw [inv_pow,Real.sq_sqrt pos.le,mul_inv_cancel₀ pos.ne']
  let h := (c:ℝ)*calibration
  obtain ⟨_,_,_,i,j,gap,_⟩ := GravityFlow.fromRun r h
  have d : Adjacent i j := Or.inl (gap.trans BeatMass.visible_eq)
  let v := ExpandingCylinder.patch (GravityFlow.rate i j calibration)
  have lift := GravityFlow.frame r h d calibration
  obtain ⟨reg,U,lc,axes⟩ := geometry c cp (ExpandingCylinder.regular _) lift
  refine ⟨c,h,i,j,Scale.move c v,cp,ce,rfl,d,reg,U,lc,axes,?_,?_⟩
  · intro p
    funext a k
    have e := (matchAt r h b d lift c h 1 p).mpr
      ⟨by unfold h; rw [mul_pow,GravityFlow.calibrated]; ring,by rw [one_mul,ce]⟩
    exact (e a k).trans (one_mul _)
  intro p
  have lo := (GravityFlow.logistic r h d calibration (p 0)).1
  norm_num [relative,GravityFlow.covariant,ThermalSource.raw r,GravityFlow.stress,
    StaticCylinder.total,SpinOrbit.isotropic (StaticCylinder.unit p),Cylinder.components,spatial]
  nlinarith [mul_pos pos (pow_pos (mul_pos (pow_pos cp 2) lo) 2)]

end
end Physics.ThermalGeometry
