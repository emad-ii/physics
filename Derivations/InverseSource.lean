module

public import Derivations.SourceEvolution
public import Derivations.QuantumSource

@[expose] public section

/-! Recover the closed FLRW scale from conditional quantum stress.
The inverse result uses the diagonal Ricci form, a moving signal and a
constant mixture of two operator products in the sourced Einstein equation.
It recovers the radius and both coefficients for any positive temperature. -/

namespace Physics.QuantumSource
noncomputable section
open Foundation.Root GravityFlow
open Equilibrium.Heat (Temp)
open FieldTheory.Vacuum.WeylBasis (Mode)
open FieldTheory.Cartan FieldTheory.Cartan.Contractions FieldTheory.Cartan.FieldVacuum
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 180000
universe u v
variable {L : Type u} {G : Type v} {S : Consequence L G}
    {y : (ℝ → Trial) × AllScales} {i j : Mode}

/-- Diagonal Ricci contractions for an arbitrary positive, twice differentiable
radius. Spatial curvature is normalized to +1 and the coordinate is proper time. -/
structure ClosedRicci (v : Single.Patch) (a u w : ℝ → ℝ) : Prop where
  pos : ∀ t, 0 < a t
  da : ∀ t, HasDerivAt a (u t) t
  du : ∀ t, HasDerivAt u (w t) t
  diagonal : ∀ (p : Point) (k : Idx),
    mixedRicci (curvature v.E v.Γ p) k k =
      if k = 0 then 3 * (w (p 0) / a (p 0))
      else w (p 0) / a (p 0) + 2*((u (p 0) / a (p 0))^2 + (a (p 0))⁻¹^2)

/-- The expanding cylinder with its Levi-Civita connection has the specified Ricci components. -/
theorem cylinder (m : ℝ) :
    ClosedRicci (ExpandingCylinder.patch m) (ExpandingCylinder.radius m)
      (fun t => ExpandingCylinder.h m t * ExpandingCylinder.radius m t)
      (fun t => ExpandingCylinder.acceleration m t * ExpandingCylinder.radius m t) := by
  refine ⟨ExpandingCylinder.pos m,ExpandingCylinder.dr m,?_,?_⟩
  · intro t
    convert (ExpandingCylinder.dh m t).mul (ExpandingCylinder.dr m t) using 1
    unfold ExpandingCylinder.acceleration
    ring
  intro p k
  have n := (ExpandingCylinder.pos m (p 0)).ne'
  simp only [ExpandingCylinder.patch,ExpandingCylinder.ricci,ite_true,mul_div_cancel_right₀ _ n,
    ExpandingCylinder.sectional,ExpandingCylinder.u]

private theorem equations {v : Single.Patch} {a u w : ℝ → ℝ} (shape : ClosedRicci v a u w)
    (r : Entailment.run S y) (h : ℝ) (b : Temp) (d : Adjacent i j) {H Λ α β : ℝ}
    (eq : ∀ p, fits v Λ (source y.2 h b i j H α β) p) :
    SourceEvolution.Closed (fun t => u t / a t) (fun t => (a t)⁻¹^2)
      (probability y.2 h i j H) (Λ^2) α β := by
  apply SourceEvolution.of_radius shape.pos shape.da shape.du
  intro t
  have e := eq (fun _ => t) 0 0
  have f := eq (fun _ => t) 1 1
  norm_num [Gravity.einsteinTensor,scalarCurvature,Fin.sum_univ_four,shape.diagonal,
    source,measuredIntensity r h b d,mix,StaticCylinder.total,
    SpinOrbit.isotropic (StaticCylinder.unit _),Cylinder.components] at e f
  rw [inv_pow]
  constructor <;> linarith

private theorem covered (r : Entailment.run S y) (h : ℝ) (d : Adjacent i j)
    {H : ℝ} (n : rate i j H ≠ 0) (x : ℝ) (lo : 0 < x) (hi : x < 1) :
    ∃ t, probability y.2 h i j H t = x := by
  have good : 0 < x⁻¹ - 1 := sub_pos.mpr (one_lt_inv₀ lo |>.mpr hi)
  refine ⟨Real.log (x⁻¹ - 1) / rate i j H,?_⟩
  rw [measured r h d,ExpandingCylinder.u,inv_pow,ExpandingCylinder.radius_sq,
    mul_div_cancel₀ _ n,Real.exp_log good,add_sub_cancel,inv_inv]

/-- For a moving adjacent signal with at least one nonzero coefficient,
the equations fix the order, normalization, squared cosmological scale,
expansion rate and positive radius. -/
theorem recoverScale (r : Entailment.run S y) (h : ℝ) (b : Temp) (d : Adjacent i j)
    {H Λ α β : ℝ} (moving : H ≠ 0) (active : α ≠ 0 ∨ β ≠ 0)
    {v : Single.Patch} {a u w : ℝ → ℝ} (shape : ClosedRicci v a u w)
    (eq : ∀ p, fits v Λ (source y.2 h b i j H α β) p) :
    let m := rate i j H
    let q := probability y.2 h i j H
    α = 0 ∧ β = m^2/2 ∧ Λ^2 = m^2/4 ∧
      ∀ t, u t / a t = m/2*(1-q t) ∧ (a t)⁻¹^2 = m^2/2*q t := by
  have n : rate i j H ≠ 0 := by rcases d with e|e <;> simp [rate,e,moving]
  exact SourceEvolution.recover (equations shape r h b d eq)
    (fun t => (logistic r h d H t).1) (fun t => (logistic r h d H t).2.2)
    (covered r h d n) n active

/-- At unit magnetic normalization the equations identify the inverse
squared radius with the transition probability. -/
theorem unitScale (r : Entailment.run S y) (h : ℝ) (b : Temp) (d : Adjacent i j)
    {H Λ : ℝ} (moving : H ≠ 0) {v : Single.Patch} {a u w : ℝ → ℝ}
    (shape : ClosedRicci v a u w) (eq : ∀ p, fits v Λ (source y.2 h b i j H 0 1) p) :
    H^2 = 1/2 ∧ Λ^2 = 1/2 ∧ ∀ t, (a t)⁻¹^2 = probability y.2 h i j H t := by
  obtain ⟨_,e,f,g⟩ := recoverScale r h b d moving (Or.inr one_ne_zero) shape eq
  refine ⟨(calibrate d H).mp (by linarith),by linarith,fun t => ?_⟩
  rw [(g t).2,← e,one_mul]

/-- The same conditional source works at every positive temperature.
The regular patch, its differentiated connection and the full tensor
are exhibited here, independently of the inverse theorem. -/
theorem fromRun (r : Entailment.run S y) (h : ℝ) :
    ∃ i j : Mode, Adjacent i j ∧
      ∃ (v : Single.Patch) (a u w : ℝ → ℝ), Single.regular v ∧ ClosedRicci v a u w ∧
        ∀ (b : Temp) (p : Point),
          fits v calibration (source y.2 h b i j calibration 0 1) p ∧
          source y.2 h b i j calibration 0 1 p 0 0 < 0 := by
  obtain ⟨_,_,_,i,j,gap,_⟩ := GravityFlow.fromRun r h
  have d : Adjacent i j := Or.inl (gap.trans BeatMass.visible_eq)
  let m := rate i j calibration
  refine ⟨i,j,d,ExpandingCylinder.patch m,_,_,_,ExpandingCylinder.regular m,cylinder m,?_⟩
  intro b p
  have n : calibration ≠ 0 := by unfold calibration; positivity
  have e := (moving r h b d n (frame r h d calibration) calibration 0 1).mpr
    ⟨calibrated,calibrated,rfl,rfl⟩
  refine ⟨e p,?_⟩
  have lo := (logistic r h d calibration (p 0)).1
  rw [magnetic r h b d,GravityFlow.total,stress]
  apply mul_neg_of_pos_of_neg (pow_pos lo _)
  norm_num [StaticCylinder.total,SpinOrbit.isotropic (StaticCylinder.unit p),Cylinder.components]

end
end Physics.QuantumSource
