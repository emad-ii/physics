module

public import Derivations.StaticCylinder
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Batteries.Tactic.OpenPrivate
import all Derivations.StaticCylinder

@[expose] public section

/-! Curvature on a round spatial chart with arbitrary positive C² radius.
The stereographic scale and temporal and spatial projections come from
StaticCylinder. The warp calculation adapts ExpandingCylinder to independent
radius, speed and acceleration. Only at the end do we choose a time law. -/
open private Physics.StaticCylinder.df from Derivations.StaticCylinder

namespace Physics.MassGeometry
noncomputable section
open FieldTheory.Cartan FieldTheory.Cartan.Contractions FieldTheory.Cartan.FieldVacuum
open FieldTheory.Projections
open StaticCylinder (f c space time δ)
set_option maxHeartbeats 2800000

structure Scale where
  r : ℝ → ℝ
  v : ℝ → ℝ
  b : ℝ → ℝ
  pos : ∀ t, 0 < r t
  smooth : ContDiff ℝ 2 r
  dr : ∀ t, HasDerivAt r (v t) t
  dv : ∀ t, HasDerivAt v (b t) t

namespace Scale

def u (m : Scale) (t : ℝ) := (m.r t)⁻¹
def h (m : Scale) (t : ℝ) := m.v t / m.r t
def rate (m : Scale) (t : ℝ) := m.b t / m.r t - h m t ^ 2

private theorem du (m : Scale) (t : ℝ) : HasDerivAt (u m) (-h m t * u m t) t := by
  refine ((m.dr t).inv (m.pos t).ne').congr_deriv ?_
  unfold h u
  have := m.pos t
  field_simp

private theorem dh (m : Scale) (t : ℝ) : HasDerivAt (h m) (rate m t) t := by
  refine ((m.dv t).div (m.dr t) (m.pos t).ne').congr_deriv ?_
  unfold rate h
  have := m.pos t
  field_simp

def w (m : Scale) (p : Point) := u m (p 0) * f p
private theorem wpos (m : Scale) (p : Point) : 0 < w m p :=
  mul_pos (inv_pos.mpr (m.pos _)) (StaticCylinder.positive _)

def moving (m : Scale) (p : Point) := time + w m p • space
def coframe (m : Scale) (p : Point) := time + (w m p)⁻¹ • space

theorem inverses (m : Scale) (p v : Point) :
    coframe m p (moving m p v) = v ∧ moving m p (coframe m p v) = v := by
  have n := (wpos m p).ne'
  constructor <;> funext i <;> fin_cases i <;>
    simp [coframe,moving,space,time,c,n]

def E (m : Scale) : Frame := fun p =>
  { toFun := moving m p
    invFun := coframe m p
    left_inv := fun v => (inverses m p v).1
    right_inv := fun v => (inverses m p v).2
    map_add' := (moving m p).map_add
    map_smul' := (moving m p).map_smul
    continuous_toFun := (moving m p).continuous
    continuous_invFun := (coframe m p).continuous }

def patch (m : Scale) : Single.Patch := ⟨E m,levi (E m),Set.univ⟩

def scale (m : Scale) (i : Idx) (p : Point) := if i = 0 then 1 else w m p

private theorem axis_eq (m : Scale) (i : Idx) :
    axis (E m) i = fun p => scale m i p • (Pi.single i 1 : Point) := by
  funext p j
  change moving m p (Pi.single i 1) j = _
  fin_cases i <;> fin_cases j <;> norm_num [moving,space,time,c,scale,Pi.single_apply]

private theorem warpSmooth (m : Scale) : ContDiff ℝ 2 (w m) := by
  have a := m.smooth.comp (show ContDiff ℝ 2 (fun p : Point => p 0) by fun_prop)
  exact (a.inv (fun p => (m.pos (p 0)).ne')).mul
    (show ContDiff ℝ 2 f by unfold f; fun_prop)

theorem regular (m : Scale) : Single.regular (patch m) := by
  refine ⟨isOpen_univ,Set.univ_nonempty,levi_lorentz (E m) _,?_,?_⟩
  · intro p _ i
    change ContDiffAt ℝ 2 (axis (E m) i) p
    rw [axis_eq]
    by_cases e : i = 0
    · simp [scale,e]; exact contDiffAt_const
    · simp [scale,e]
      exact (warpSmooth m).contDiffAt.smul contDiffAt_const
  · intro p _
    change DifferentiableAt ℝ (coframe m) p
    have d := ((warpSmooth m).differentiable (by norm_num) p).inv (wpos m p).ne'
    exact (d.smul (differentiableAt_const space)).const_add time

def q (m : Scale) (p : Point) (i : Idx) :=
  if i = 0 then -h m (p 0) else u m (p 0) * p i
def comm (m : Scale) (p : Point) (i j a : Idx) :=
  q m p i * δ j a - q m p j * δ i a
def Γ (m : Scale) : Connection := fun p i j a =>
  δ i j * q m p a - δ i a * q m p j

private theorem warp (m : Scale) (p : Point) (i : Idx) :
    fderiv ℝ (w m) p (axis (E m) i p) = w m p * q m p i := by
  have b : DifferentiableAt ℝ f p := by unfold f; fun_prop
  have a := (du m (p 0)).comp_hasFDerivAt p ((c 0).hasFDerivAt (x := p))
  have d := a.fun_mul b.hasFDerivAt
  change fderiv ℝ (fun x => (u m ∘ c 0) x * f x) p _ = _
  rw [d.fderiv,add_apply,smul_apply,smul_apply,Physics.StaticCylinder.df,axis_eq]
  fin_cases i <;> norm_num [c,scale,q,Pi.single_apply,w] <;> ring

private theorem daxis (m : Scale) (p : Point) (i j : Idx) :
    fderiv ℝ (axis (E m) j) p (axis (E m) i p) =
      (if j = 0 then 0 else w m p * q m p i) • (Pi.single j 1 : Point) := by
  rw [axis_eq m j]
  by_cases e : j = 0
  · simp [scale,e]
  simp [scale,e]
  have d := (warpSmooth m).differentiable (by norm_num) p
  rw [(d.hasFDerivAt.smul_const (Pi.single j 1 : Point)).fderiv]
  exact congrArg (fun k : ℝ => k • (Pi.single j 1 : Point)) (warp m p i)

private theorem frame_bracket (m : Scale) (p : Point) : bracket (E m) p = comm m p := by
  funext i j a
  unfold bracket
  rw [daxis,daxis]
  change sign a * coframe m p _ a = _
  have n := (wpos m p).ne'
  fin_cases i <;> fin_cases j <;> fin_cases a <;>
    norm_num [coframe,space,time,c,comm,δ,sign,Pi.single_apply] <;> field_simp

private theorem connection (m : Scale) : levi (E m) = Γ m := by
  funext p i j a
  rw [levi,frame_bracket]
  simp only [contorsion,comm,Γ]
  have sym (a b : Idx) : δ a b = δ b a := by
    by_cases e : a = b
    · rw [e]
    simp [δ,e,Ne.symm e]
  rw [sym j i,sym a j,sym a i]
  ring

def Dq (m : Scale) (p : Point) (i j : Idx) :=
  if i = 0 then (if j = 0 then -rate m (p 0) else -h m (p 0)*u m (p 0)*p j)
  else δ i j * (u m (p 0))^2 * f p

private theorem dq (m : Scale) (p : Point) (i j : Idx) :
    DifferentiableAt ℝ (fun x => q m x j) p ∧
    along (E m) i (fun x => q m x j) p = Dq m p i j := by
  by_cases e : j = 0
  · have d := ((dh m (p 0)).comp_hasFDerivAt p ((c 0).hasFDerivAt (x := p))).neg
    refine ⟨by simpa [q,e,c,Function.comp_def] using! d.differentiableAt,?_⟩
    unfold along
    rw [show (fun x => q m x j) = -(h m ∘ c 0) by funext x; simp [q,e,c],d.fderiv,axis_eq]
    fin_cases i <;> norm_num [c,e,Dq,δ,scale,Pi.single_apply]
  · have d := ((du m (p 0)).comp_hasFDerivAt p ((c 0).hasFDerivAt (x := p))).fun_mul
      ((c j).hasFDerivAt (x := p))
    refine ⟨by simpa [q,e,c,Function.comp_def] using! d.differentiableAt,?_⟩
    unfold along
    rw [show (fun x => q m x j) = (fun x => (u m ∘ c 0) x * c j x) by funext x; simp [q,e,c],
      d.fderiv,axis_eq]
    fin_cases i <;> fin_cases j <;>
      norm_num [c,Dq,δ,scale,Pi.single_apply,w] at * <;> ring

private theorem gamma_derivative (m : Scale) (p : Point) (i j a b : Idx) :
    along (E m) i (fun x => Γ m x j b a) p =
      δ j b * Dq m p i a - δ j a * Dq m p i b := by
  have da := dq m p i a
  have db := dq m p i b
  have r := (da.1.hasFDerivAt.const_mul (δ j b)).fun_sub (db.1.hasFDerivAt.const_mul (δ j a))
  rw [← da.2,← db.2]
  unfold along Γ
  rw [r.fderiv,sub_apply,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul]

set_option maxHeartbeats 9500000 in
private theorem ricci (m : Scale) (p : Point) (a b : Idx) :
    curvatureRicci (curvature (E m) (levi (E m)) p) a b =
      (if a = 0 then 3*(rate m (p 0) + h m (p 0)^2)
        else rate m (p 0) + h m (p 0)^2 + 2*(h m (p 0)^2 + u m (p 0)^2)) *
      lorentzMetric a b := by
  rw [connection]
  simp only [curvatureRicci,curvature,frame_bracket,gamma_derivative]
  fin_cases a <;> fin_cases b <;>
    norm_num [Fin.sum_univ_four,sign,Γ,comm,Dq,q,δ,lorentzMetric,
      FieldTheory.Cartan.lorentzSign] <;> (try unfold f) <;> ring

/-- Contraction computed from the actual Levi-Civita connection. -/
theorem shape (m : Scale) (p : Point) :
    curvatureRicci (curvature m.patch.E m.patch.Γ p) =
      curvatureRicci (Gravity.flrw (m.r (p 0)) (m.v (p 0)) (m.b (p 0)) 1) := by
  have space (t : ℝ) : h m t ^ 2 + u m t ^ 2 = (m.v t ^ 2 + 1) / m.r t ^ 2 := by
    unfold h u
    rw [div_pow,inv_pow,add_div,one_div]
  funext a b
  rw [Gravity.flrw,Gravity.trace_radial]
  change curvatureRicci (curvature (E m) (levi (E m)) p) a b = _
  rw [ricci,space,rate]
  split_ifs <;> ring

end Scale

def radius (t : ℝ) := Real.sqrt (7/10) * Real.cosh t
def speed (t : ℝ) := Real.sqrt (7/10) * Real.sinh t

theorem pos (t : ℝ) : 0 < radius t :=
  mul_pos (Real.sqrt_pos.mpr (by norm_num)) (Real.cosh_pos t)

theorem dr (t : ℝ) : HasDerivAt radius (speed t) t :=
  (Real.hasDerivAt_cosh t).const_mul _

theorem ds (t : ℝ) : HasDerivAt speed (radius t) t :=
  (Real.hasDerivAt_sinh t).const_mul _

def model : Scale := ⟨radius,speed,radius,pos,by unfold radius; fun_prop,dr,ds⟩
def patch := model.patch

theorem regular : Single.regular patch := model.regular

theorem shape (p : Point) :
    curvatureRicci (curvature patch.E patch.Γ p) =
      curvatureRicci (Gravity.flrw (radius (p 0)) (speed (p 0)) (radius (p 0)) 1) :=
  model.shape p

end
end Physics.MassGeometry
