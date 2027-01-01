module

public import Derivations.GravityFlow
import Batteries.Tactic.OpenPrivate
import all Derivations.ExpandingCylinder

@[expose] public section

/-! The transition weight evolves with the clock and determines
the moving frame used in the curvature calculation. The flow
label h, clock H and cosmological scale Λ vary independently. -/
open private Physics.ExpandingCylinder.axis_eq Physics.ExpandingCylinder.connection
  from Derivations.ExpandingCylinder

namespace Physics.FrameTrace
noncomputable section
open Foundation.Root GravityFlow
open FieldTheory.Vacuum FieldTheory.Vacuum.WeylBasis
open FieldTheory.Cartan FieldTheory.Cartan.Contractions FieldTheory.Cartan.FieldVacuum
set_option maxHeartbeats 1800000
universe u v
variable {L : Type u} {G : Type v} {S : Consequence L G}
    {y : (ℝ → Trial) × AllScales} {i j : Mode}

def τ (H Λ z : ℝ) := 12*(Λ^2-H^2) + 6*(2*H^2-1)*z

def W (H Λ z : ℝ) := z^2 - (τ H Λ z - 12*(Λ^2-H^2))*(1-z)/6

def tensor (H Λ z : ℝ) (a b : Idx) :=
  (if a = b then τ H Λ z / 4 else 0) + W H Λ z * ExpandingCylinder.weight a b

/-- The variable part of the trace redshifts with exponent two.
The temporal component gives the energy continuity equation since
ρ = -T⁰₀ and ρ + P = 2W. -/
theorem evolution (r : Entailment.run S y) (h : ℝ) (d : Adjacent i j) (H Λ t : ℝ) :
    let q := probability y.2 h i j H
    let b := ExpandingCylinder.h (rate i j H) t
    HasDerivAt (fun s => τ H Λ (q s)) (-2*b*(τ H Λ (q t) - 12*(Λ^2-H^2))) t ∧
    HasDerivAt (fun s => tensor H Λ (q s) 0 0) (6*b*W H Λ (q t)) t := by
  let q := probability y.2 h i j H
  let m := rate i j H
  let b := ExpandingCylinder.h m t
  have dq : HasDerivAt q (-2*b*q t) t := by
    convert (logistic r h d H t).2.2 using 1
    unfold q b m ExpandingCylinder.h
    rw [measured r h d]
    ring
  have dt : HasDerivAt (fun s => τ H Λ (q s)) (-2*b*(τ H Λ (q t)-12*(Λ^2-H^2))) t := by
    unfold τ
    convert (dq.const_mul (6*(2*H^2-1))).const_add (12*(Λ^2-H^2)) using 1
    ring
  have dw := (dq.pow 2).sub (((dt.sub_const (12*(Λ^2-H^2))).mul (dq.const_sub 1)).div_const 6)
  refine ⟨dt,?_⟩
  change HasDerivAt (fun s => τ H Λ (q s)/4 + W H Λ (q s)*(-3/2)) (6*b*W H Λ (q t)) t
  convert (dt.div_const 4).add (dw.mul_const (-3/2)) using 1
  · rfl
  unfold W τ
  ring

/-- The unique projected frame has this mixed tensor at every clock
rate, including zero, for any choice of the cosmological scale. -/
theorem projected (r : Entailment.run S y) (h : ℝ) (d : Adjacent i j) (H Λ : ℝ) :
    let q := probability y.2 h i j H
    let v := ExpandingCylinder.patch (rate i j H)
    Projects q v ∧ ∀ p : Point,
      Gravity.einsteinTensor v Λ p = tensor H Λ (q (p 0)) ∧
      (∑ a, Gravity.einsteinTensor v Λ p a a) = τ H Λ (q (p 0)) ∧
      scalarCurvature v p = 12*Λ^2 - τ H Λ (q (p 0)) := by
  refine ⟨frame r h d H,fun p => ?_⟩
  have e : Gravity.einsteinTensor (ExpandingCylinder.patch (rate i j H)) Λ p =
      tensor H Λ (probability y.2 h i j H (p 0)) := by
    funext a b
    rw [Gravity.einsteinTensor,ExpandingCylinder.scalar,measured r h d]
    simp only [ExpandingCylinder.patch,ExpandingCylinder.ricci,ExpandingCylinder.acceleration,
      ExpandingCylinder.sectional,ExpandingCylinder.rate,ExpandingCylinder.h,
      tensor,ExpandingCylinder.weight,W,τ]
    rcases d with s|s <;> rw [rate,s] <;> split_ifs <;> ring
  refine ⟨e,?_,?_⟩
  · rw [e]
    norm_num [Fin.sum_univ_four,tensor,ExpandingCylinder.weight]
    ring
  rw [ExpandingCylinder.scalar,measured r h d]
  unfold ExpandingCylinder.acceleration ExpandingCylinder.sectional
    ExpandingCylinder.rate ExpandingCylinder.h τ
  rcases d with s|s <;> rw [rate,s] <;> ring

private theorem along_time (m : ℝ) (p : Point) (a : Idx)
    (f : ℝ → ℝ) (df : DifferentiableAt ℝ f (p 0)) :
    along (ExpandingCylinder.E m) a (fun x => f (x 0)) p =
      if a = 0 then deriv f (p 0) else 0 := by
  let c : Point →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have d := df.hasDerivAt.comp_hasFDerivAt p (c.hasFDerivAt (x := p))
  unfold along
  change fderiv ℝ (f ∘ c) p _ = _
  rw [d.fderiv,Physics.ExpandingCylinder.axis_eq]
  fin_cases a <;> norm_num [c,Pi.single_apply,ExpandingCylinder.scale]

/-- All four mixed divergence components in the moving frame. -/
theorem conserved (r : Entailment.run S y) (h : ℝ) (d : Adjacent i j) (H Λ : ℝ)
    (p : Point) (k : Idx) :
    let v := ExpandingCylinder.patch (rate i j H)
    ExpandingCylinder.divergence v (Gravity.einsteinTensor v Λ) p k = 0 := by
  let q := probability y.2 h i j H
  let m := rate i j H
  have e : Gravity.einsteinTensor (ExpandingCylinder.patch m) Λ =
      (fun x => tensor H Λ (q (x 0))) :=
    funext fun x => ((projected r h d H Λ).2 x).1
  have dq : DifferentiableAt ℝ q (p 0) := (logistic r h d H (p 0)).2.2.differentiableAt
  have df (a b : Idx) : DifferentiableAt ℝ (fun t => tensor H Λ (q t) a b) (p 0) := by
    unfold tensor W τ
    split <;> fun_prop
  have u (a b : Idx) := along_time m p a _ (df a b)
  have dt : deriv (fun s => tensor H Λ (q s) 0 0) (p 0) =
      6*ExpandingCylinder.h m (p 0)*W H Λ (q (p 0)) := (evolution r h d H Λ (p 0)).2.deriv
  change ExpandingCylinder.divergence (ExpandingCylinder.patch m)
    (Gravity.einsteinTensor (ExpandingCylinder.patch m) Λ) p k = 0
  rw [e]
  simp only [ExpandingCylinder.divergence,ExpandingCylinder.patch,Physics.ExpandingCylinder.connection,u]
  norm_num [tensor,ExpandingCylinder.weight] at dt
  fin_cases k <;>
    norm_num [Fin.sum_univ_four,sign,Physics.ExpandingCylinder.Γ,Physics.ExpandingCylinder.q,
      Physics.ExpandingCylinder.δ,tensor,ExpandingCylinder.weight]
  rw [dt]
  ring

end
end Physics.FrameTrace
