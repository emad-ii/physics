module

public import Derivations.SpinOrbit

@[expose] public section

/-! The round cylinder in stereographic coordinates on the spatial
sphere. The frame and coframe are inverses throughout the chart.
Differentiating the frame gives the Koszul connection and curvature. -/

namespace Physics.StaticCylinder
noncomputable section
open FieldTheory.Cartan FieldTheory.Cartan.Contractions FieldTheory.Cartan.FieldVacuum
open FieldTheory.Projections
set_option maxHeartbeats 2800000

def f (p : Point) := (1+p 1^2+p 2^2+p 3^2)/2

theorem positive (p : Point) : 0 < f p := by unfold f; positivity

def c (i : Idx) : Point →L[ℝ] ℝ := ContinuousLinearMap.proj i
def time : Point →L[ℝ] Point := (c 0).smulRight (Pi.single 0 1)
def space := ContinuousLinearMap.id ℝ Point - time

def moving (p : Point) := time + f p • space
def coframe (p : Point) := time + (f p)⁻¹ • space

theorem inverses (p v : Point) :
    coframe p (moving p v) = v ∧ moving p (coframe p v) = v := by
  have n := (positive p).ne'
  constructor <;> funext i <;> fin_cases i <;>
    simp [coframe,moving,space,time,c,n]

def E : Frame := fun p =>
  { toFun := moving p
    invFun := coframe p
    left_inv := fun v => (inverses p v).1
    right_inv := fun v => (inverses p v).2
    map_add' := (moving p).map_add
    map_smul' := (moving p).map_smul
    continuous_toFun := (moving p).continuous
    continuous_invFun := (coframe p).continuous }

def patch : Single.Patch := ⟨E,levi E,Set.univ⟩

def scale (i : Idx) (p : Point) := if i = 0 then 1 else f p

private theorem axis_eq (i : Idx) :
    axis E i = fun p => scale i p • (Pi.single i 1 : Point) := by
  funext p j
  change moving p (Pi.single i 1) j = _
  fin_cases i <;> fin_cases j <;> norm_num [moving,space,time,c,scale,Pi.single_apply]

theorem regular : Single.regular patch := by
  refine ⟨isOpen_univ,Set.univ_nonempty,levi_lorentz E _,?_,?_⟩
  · intro p _ i
    change ContDiffAt ℝ 2 (axis E i) p
    rw [axis_eq]
    by_cases h : i = 0 <;> simp [scale,h,f] <;> fun_prop
  · intro p _
    change DifferentiableAt ℝ coframe p
    have d := (show DifferentiableAt ℝ f p by unfold f; fun_prop).inv (positive p).ne'
    exact (d.smul (differentiableAt_const space)).const_add time

private theorem df (p v : Point) :
    fderiv ℝ f p v = p 1*v 1+p 2*v 2+p 3*v 3 := by
  have d (i) := (c i).hasFDerivAt (x := p)
  have a := (((((d 1).pow 2).const_add 1).add ((d 2).pow 2)).add ((d 3).pow 2)).mul_const (2:ℝ)⁻¹
  have h : f = (fun x : Point => (((fun y => 1+c 1 y ^ 2)+(fun y => c 2 y ^ 2)+
    (fun y => c 3 y ^ 2) : Point → ℝ) x) * (2:ℝ)⁻¹) := by
    funext x
    simp [f,c,div_eq_mul_inv]
  rw [h,a.fderiv]
  simp [c]
  ring

private theorem ds (i : Idx) (p v : Point) :
    fderiv ℝ (scale i) p v = if i = 0 then 0 else p 1*v 1+p 2*v 2+p 3*v 3 := by
  by_cases h : i = 0
  · unfold scale
    simp [h]
  rw [show scale i = f by funext q; simp [scale,h], df]
  simp [h]

private theorem daxis (i : Idx) (p v : Point) :
    fderiv ℝ (axis E i) p v =
      (if i = 0 then 0 else p 1*v 1+p 2*v 2+p 3*v 3) • (Pi.single i 1 : Point) := by
  have d : DifferentiableAt ℝ (scale i) p := by
    unfold scale
    by_cases h : i = 0 <;> simp [h,f]
    fun_prop
  rw [axis_eq,← ds,(d.hasFDerivAt.smul_const (Pi.single i 1 : Point)).fderiv]
  rfl

def δ (i j : Idx) : ℝ := if i = j ∧ i ≠ 0 then 1 else 0
def coord (i : Idx) : Point →L[ℝ] ℝ := if i = 0 then 0 else c i
def comm (p : Point) (i j a : Idx) :=
  coord i p * δ j a - coord j p * δ i a
def Γ (i j a : Idx) : Point →L[ℝ] ℝ :=
  δ i j • coord a - δ i a • coord j

private theorem frame_bracket (p : Point) : bracket E p = comm p := by
  funext i j a
  unfold bracket
  rw [daxis,daxis]
  change sign a * coframe p _ a = _
  have n := (positive p).ne'
  simp only [axis_eq]
  fin_cases i <;> fin_cases j <;> fin_cases a <;>
    norm_num [coframe,space,time,c,comm,coord,δ,scale,sign,Pi.single_apply] <;>
    field_simp

private theorem connection : levi E = fun p i j a => Γ i j a p := by
  funext p i j a
  rw [levi,frame_bracket]
  simp only [contorsion,comm,Γ,sub_apply,smul_apply,
    smul_eq_mul]
  have sym (a b : Idx) : δ a b = δ b a := by
    by_cases h : a = b
    · rw [h]
    simp [δ,h,Ne.symm h]
  rw [sym j i,sym a j,sym a i]
  ring

private theorem gamma_derivative (p : Point) (i j a b : Idx) :
    along E i (fun q => Γ j b a q) p = Γ j b a (scale i p • (Pi.single i 1 : Point)) := by
  unfold along
  rw [axis_eq]
  exact DFunLike.congr_fun ((Γ j b a).hasFDerivAt (x := p)).fderiv _

set_option maxHeartbeats 12000000 in
theorem shape (p : Point) : curvature patch.E patch.Γ p = Gravity.flrw 1 0 0 1 := by
  change curvature E (levi E) p = _
  rw [connection]
  funext a b i j
  simp only [curvature,frame_bracket,gamma_derivative]
  fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
    norm_num [Fin.sum_univ_four,sign,Γ,comm,coord,c,scale,δ,Pi.single_apply,
      Gravity.flrw,Gravity.radial,lorentzMetric,FieldTheory.Cartan.lorentzSign] <;>
    (try unfold f) <;> ring

/-- Inverse stereographic projection into the two complex coordinates
of the affine chart. The temporal coordinate drops out. -/
def spinor (p : Point) : Gauge.Pair :=
  ![((1-f p:ℝ) - Complex.I*p 1)/f p,((p 2:ℂ) - Complex.I*p 3)/f p]

theorem unit (p : Point) : Gauge.unitPoint (spinor p) := by
  have n : (f p:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (positive p).ne'
  simp [Gauge.unitPoint,spinor,Fin.sum_univ_two]
  field_simp
  ring_nf
  rw [Complex.I_sq]
  unfold f
  push_cast
  ring

/-- The pointwise sum is independent of the orientation of the
orthonormal frame, since the three stresses sum to an isotropic tensor. -/
def total (p : Point) (i j : Idx) :=
  ∑ a, SpinOrbit.stress (SpinOrbit.B (spinor p) a) i j

theorem compatible (p : Point) (H κ : ℝ) :
    (∀ i j, Gravity.einsteinTensor patch H p i j = κ * total p i j) ↔
      H^2 = 1/2 ∧ κ = 1 := by
  have e (i j : Idx) : κ * total p i j = κ * 4 * Cylinder.stress 1 i j := by
    rw [total,SpinOrbit.isotropic (unit p),mul_assoc]
  simp only [e]
  rw [Cylinder.cylinder (by norm_num) (shape p)]
  norm_num

theorem realized (p : Point) (i j : Idx) :
    Gravity.einsteinTensor patch (Real.sqrt (1/2)) p i j = total p i j := by
  simpa using (compatible p (Real.sqrt (1/2)) 1).mpr
    ⟨Real.sq_sqrt (by norm_num),rfl⟩ i j

open FieldTheory.Cartan.RawRestrictions FieldTheory.Cartan.FourDimensions
open FieldTheory.Cartan.ProperEquivariance

/-- Evaluate every admissible original response at this same coframe.
The result is the magnetic sum with the response's own nonzero gain. -/
theorem volumes {B : RawBiv} {V : RawVec} (ad : Admissible (Real.sqrt (1/2)) B V) :
    Gravity.gain V ≠ 0 ∧
    ∀ x, originalVolumes B V (torsion E (levi E) x) (curvature E (levi E) x) =
      (0,fun i j => Gravity.gain V * total x i j) := by
  obtain ⟨g,e⟩ := Gravity.sourced_iff ad regular total
  exact ⟨g,fun x => e.mpr ⟨fun _ _ => rfl,fun p _ => realized p⟩ x (Set.mem_univ _)⟩

end
end Physics.StaticCylinder
