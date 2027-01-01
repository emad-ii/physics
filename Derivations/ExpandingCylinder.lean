module

public import Derivations.StaticCylinder
public import Derivations.SignedMass
import Batteries.Tactic.OpenPrivate
import all Derivations.StaticCylinder

@[expose] public section

/-! The time-dependent Einstein response of three magnetic stresses.
In the scaled orthonormal frame each two-form carries two inverse scale
factors. The equations determine the square of the rate for this family. -/
open private Physics.StaticCylinder.df from Derivations.StaticCylinder

namespace Physics.ExpandingCylinder
noncomputable section
open FieldTheory.Cartan FieldTheory.Cartan.Contractions FieldTheory.Cartan.FieldVacuum
open FieldTheory.Projections
open Physics.StaticCylinder (f)
set_option maxHeartbeats 2800000

/-- Squared radius minus one is an exponential in proper time. -/
def radius (m t : ℝ) := Real.sqrt (1+Real.exp (m*t))
def u (m t : ℝ) := (radius m t)⁻¹
def h (m t : ℝ) := m/2 * (1-u m t^2)
def rate (m t : ℝ) := m * h m t * u m t^2

theorem pos (m t : ℝ) : 0 < radius m t := by unfold radius; positivity
theorem radius_sq (m t : ℝ) : radius m t^2 = 1+Real.exp (m*t) := Real.sq_sqrt (by positivity)
theorem upos (m t : ℝ) : 0 < u m t := inv_pos.mpr (pos _ _)

theorem gap (m t : ℝ) : 0 < 1-u m t^2 := by
  rw [u,inv_pow,radius_sq]
  have e := Real.exp_pos (m*t)
  exact sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith))

theorem dr (m t : ℝ) : HasDerivAt (radius m) (h m t * radius m t) t := by
  have a := ((((hasDerivAt_id' t).const_mul m).exp).const_add 1).sqrt (by dsimp; positivity)
  convert a using 1
  · rfl
  change h m t * radius m t = Real.exp (m*t) * (m*1) / (2*radius m t)
  have n := pos m t
  unfold h u
  field_simp
  rw [radius_sq]
  ring

theorem du (m t : ℝ) : HasDerivAt (u m) (-h m t * u m t) t := by
  convert (dr m t).inv (pos m t).ne' using 1
  · rfl
  unfold u
  have n := pos m t
  field_simp

theorem dh (m t : ℝ) : HasDerivAt (h m) (rate m t) t := by
  convert (((du m t).pow 2).const_sub 1).const_mul (m/2) using 1
  · rfl
  unfold rate
  ring

theorem expanding {m : ℝ} (hm : 0 < m) : StrictMono (radius m) := by
  apply strictMono_of_deriv_pos
  intro t
  rw [(dr m t).deriv]
  exact mul_pos (mul_pos (by positivity) (gap m t)) (pos m t)

def c (i : Idx) : Point →L[ℝ] ℝ := ContinuousLinearMap.proj i
def time : Point →L[ℝ] Point := (c 0).smulRight (Pi.single 0 1)
def space := ContinuousLinearMap.id ℝ Point - time
def w (m : ℝ) (p : Point) := u m (p 0) * f p
private theorem wpos (m : ℝ) (p : Point) : 0 < w m p :=
  mul_pos (upos _ _) (StaticCylinder.positive _)

def moving (m : ℝ) (p : Point) := time + w m p • space
def coframe (m : ℝ) (p : Point) := time + (w m p)⁻¹ • space

theorem inverses (m : ℝ) (p v : Point) :
    coframe m p (moving m p v) = v ∧ moving m p (coframe m p v) = v := by
  have n := (wpos m p).ne'
  constructor <;> funext i <;> fin_cases i <;>
    simp [coframe,moving,space,time,c,n]

def E (m : ℝ) : Frame := fun p =>
  { toFun := moving m p
    invFun := coframe m p
    left_inv := fun v => (inverses m p v).1
    right_inv := fun v => (inverses m p v).2
    map_add' := (moving m p).map_add
    map_smul' := (moving m p).map_smul
    continuous_toFun := (moving m p).continuous
    continuous_invFun := (coframe m p).continuous }

def patch (m : ℝ) : Single.Patch := ⟨E m,levi (E m),Set.univ⟩

def scale (m : ℝ) (i : Idx) (p : Point) := if i = 0 then 1 else w m p

private theorem axis_eq (m : ℝ) (i : Idx) :
    axis (E m) i = fun p => scale m i p • (Pi.single i 1 : Point) := by
  funext p j
  change moving m p (Pi.single i 1) j = _
  fin_cases i <;> fin_cases j <;> norm_num [moving,space,time,c,scale,Pi.single_apply]

private theorem smooth (m : ℝ) : ContDiff ℝ 2 (w m) := by
  have a : ContDiff ℝ 2 (fun p : Point => radius m (p 0)) :=
    (show ContDiff ℝ 2 (fun p : Point => 1+Real.exp (m*p 0)) by fun_prop).sqrt
      (fun p => by dsimp; positivity)
  exact (a.inv (fun p => (pos m (p 0)).ne')).mul
    (show ContDiff ℝ 2 f by unfold f; fun_prop)

theorem regular (m : ℝ) : Single.regular (patch m) := by
  refine ⟨isOpen_univ,Set.univ_nonempty,levi_lorentz (E m) _,?_,?_⟩
  · intro p _ i
    change ContDiffAt ℝ 2 (axis (E m) i) p
    rw [axis_eq]
    by_cases e : i = 0
    · simp [scale,e]; exact contDiffAt_const
    · simp [scale,e]
      exact (smooth m).contDiffAt.smul contDiffAt_const
  · intro p _
    change DifferentiableAt ℝ (coframe m) p
    have d := ((smooth m).differentiable (by norm_num) p).inv (wpos m p).ne'
    exact (d.smul (differentiableAt_const space)).const_add time

def δ (i j : Idx) : ℝ := if i = j ∧ i ≠ 0 then 1 else 0
def q (m : ℝ) (p : Point) (i : Idx) :=
  if i = 0 then -h m (p 0) else u m (p 0) * p i
def comm (m : ℝ) (p : Point) (i j a : Idx) :=
  q m p i * δ j a - q m p j * δ i a
def Γ (m : ℝ) : Connection := fun p i j a =>
  δ i j * q m p a - δ i a * q m p j

private theorem warp (m : ℝ) (p : Point) (i : Idx) :
    fderiv ℝ (w m) p (axis (E m) i p) = w m p * q m p i := by
  have b : DifferentiableAt ℝ f p := by unfold f; fun_prop
  have a := (du m (p 0)).comp_hasFDerivAt p ((c 0).hasFDerivAt (x := p))
  have d := a.fun_mul b.hasFDerivAt
  change fderiv ℝ (fun x => (u m ∘ c 0) x * f x) p _ = _
  rw [d.fderiv,add_apply,smul_apply,smul_apply,Physics.StaticCylinder.df,axis_eq]
  fin_cases i <;> norm_num [c,scale,q,Pi.single_apply,w] <;> ring

private theorem daxis (m : ℝ) (p : Point) (i j : Idx) :
    fderiv ℝ (axis (E m) j) p (axis (E m) i p) =
      (if j = 0 then 0 else w m p * q m p i) • (Pi.single j 1 : Point) := by
  rw [axis_eq m j]
  by_cases e : j = 0
  · simp [scale,e]
  simp [scale,e]
  have d := (smooth m).differentiable (by norm_num) p
  rw [(d.hasFDerivAt.smul_const (Pi.single j 1 : Point)).fderiv]
  exact congrArg (fun k : ℝ => k • (Pi.single j 1 : Point)) (warp m p i)

private theorem frame_bracket (m : ℝ) (p : Point) : bracket (E m) p = comm m p := by
  funext i j a
  unfold bracket
  rw [daxis,daxis]
  change sign a * coframe m p _ a = _
  have n := (wpos m p).ne'
  fin_cases i <;> fin_cases j <;> fin_cases a <;>
    norm_num [coframe,space,time,c,comm,δ,sign,Pi.single_apply] <;> field_simp

private theorem connection (m : ℝ) : levi (E m) = Γ m := by
  funext p i j a
  rw [levi,frame_bracket]
  simp only [contorsion,comm,Γ]
  have sym (a b : Idx) : δ a b = δ b a := by
    by_cases e : a = b
    · rw [e]
    simp [δ,e,Ne.symm e]
  rw [sym j i,sym a j,sym a i]
  ring

def Dq (m : ℝ) (p : Point) (i j : Idx) :=
  if i = 0 then (if j = 0 then -rate m (p 0) else -h m (p 0)*u m (p 0)*p j)
  else δ i j * (u m (p 0))^2 * f p

private theorem dq (m : ℝ) (p : Point) (i j : Idx) :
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

private theorem gamma_derivative (m : ℝ) (p : Point) (i j a b : Idx) :
    along (E m) i (fun x => Γ m x j b a) p =
      δ j b * Dq m p i a - δ j a * Dq m p i b := by
  have da := dq m p i a
  have db := dq m p i b
  have r := (da.1.hasFDerivAt.const_mul (δ j b)).fun_sub (db.1.hasFDerivAt.const_mul (δ j a))
  rw [← da.2,← db.2]
  unfold along Γ
  rw [r.fderiv,sub_apply,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul]

def acceleration (m t : ℝ) := rate m t + h m t^2
def sectional (m t : ℝ) := h m t^2 + u m t^2

set_option maxHeartbeats 9500000 in
/-- The contractions are evaluated directly on the differentiated
connection, with neither a curvature shape nor a Friedmann law as input. -/
theorem ricci (m : ℝ) (p : Point) (a b : Idx) :
    mixedRicci (curvature (E m) (levi (E m)) p) a b =
      if a = b then (if a = 0 then 3*acceleration m (p 0)
        else acceleration m (p 0) + 2*sectional m (p 0)) else 0 := by
  rw [connection]
  simp only [mixedRicci,curvatureRicci,curvature,frame_bracket,gamma_derivative]
  fin_cases a <;> fin_cases b <;>
    norm_num [Fin.sum_univ_four,sign,Γ,comm,Dq,q,δ,FieldTheory.Cartan.lorentzSign,
      acceleration,sectional] <;> (try unfold f) <;> ring

theorem scalar (m : ℝ) (p : Point) :
    scalarCurvature (patch m) p = 6 * (acceleration m (p 0) + sectional m (p 0)) := by
  norm_num [scalarCurvature,patch,ricci,Fin.sum_univ_four]
  ring

/-- Take the same three spatial two-forms in the scaled orthonormal frame. -/
def field (m : ℝ) (p : Point) (a : Fin 3) :=
  u m (p 0)^2 • SpinOrbit.B (StaticCylinder.spinor p) a

def total (m : ℝ) (p : Point) (i j : Idx) :=
  ∑ a, SpinOrbit.stress (field m p a) i j

theorem dilate (b : Fin 3 → ℝ) (c : ℝ) (i j : Idx) :
    SpinOrbit.stress (c • b) i j = c^2 * SpinOrbit.stress b i j := by
  have en : Maxwell.energy 0 (c • b) = c^2 * Maxwell.energy 0 b := by
    rw [Maxwell.energy,Maxwell.energy,smul_dotProduct,dotProduct_smul]
    simp [pow_two]
    ring
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [SpinOrbit.stress,en]
  split_ifs <;> ring

theorem scale_stress (m : ℝ) (p : Point) (i j : Idx) :
    total m p i j = u m (p 0)^4 * StaticCylinder.total p i j := by
  simp only [total,StaticCylinder.total,field,dilate,← Finset.mul_sum,← pow_mul]

def weight (i j : Idx) : ℝ := if i = j then (if i = 0 then -3 else 1)/2 else 0

theorem components (m : ℝ) (p : Point) (i j : Idx) :
    total m p i j = u m (p 0)^4 * weight i j := by
  rw [scale_stress,StaticCylinder.total,SpinOrbit.isotropic (StaticCylinder.unit p),
    Cylinder.components,weight]
  split_ifs <;> ring

def density (m t : ℝ) := (3/2:ℝ) * u m t^4

theorem redshift (m t : ℝ) :
    density m t * radius m t^4 = 3/2 ∧
    HasDerivAt (density m) (-4*h m t*density m t) t := by
  constructor
  · have n := pos m t
    unfold density u
    field_simp
  · unfold density
    convert ((du m t).pow 4).const_mul (3/2) using 1
    ring

/-- Covariant divergence of a mixed tensor in the moving frame.
The last index of the connection coefficients is lowered. -/
def divergence (v : Single.Patch) (T : Point → Idx → Idx → ℝ) (p : Point) (j : Idx) :=
  ∑ i, (along v.E i (fun x => T x i j) p +
    ∑ k, (sign i * v.Γ p i k i * T p k j - sign k * v.Γ p i j k * T p i k))

private theorem transported (m : ℝ) (p : Point) (i j : Idx) :
    along (E m) i (fun x => total m x i j) p =
      if i = 0 then -4*h m (p 0)*u m (p 0)^4 * weight i j else 0 := by
  have d := (((du m (p 0)).pow 4).mul_const (weight i j)).comp_hasFDerivAt p
    ((c 0).hasFDerivAt (x := p))
  have f : (fun x => total m x i j) = (fun t => u m t^4 * weight i j) ∘ c 0 :=
    funext (fun x => components m x i j)
  rw [f,along]
  change fderiv ℝ ((fun y => (u m ^ 4) y * weight i j) ∘ c 0) p _ = _
  rw [d.fderiv,axis_eq]
  fin_cases i <;> norm_num [c,Pi.single_apply,scale]
  ring_nf
  simp

theorem conserved (m : ℝ) (p : Point) (j : Idx) :
    divergence (patch m) (total m) p j = 0 := by
  simp only [divergence,patch,connection,transported]
  simp only [components]
  fin_cases j <;>
    norm_num [Fin.sum_univ_four,weight,sign,Γ,q,δ]
  ring

/-- Spatial and temporal equations of the calibrated mixed response. -/
def matchesGeometry (m : ℝ) (p : Point) :=
  ∀ i j, Gravity.einsteinTensor (patch m) (Real.sqrt (1/2)) p i j = total m p i j

theorem constraint (m : ℝ) (p : Point) :
    Gravity.einsteinTensor (patch m) (Real.sqrt (1/2)) p 0 0 - total m p 0 0 =
      3/4 * (2-m^2) * (1-u m (p 0)^2)^2 := by
  rw [Gravity.einsteinTensor,scalar,components,Real.sq_sqrt (by norm_num)]
  norm_num [patch,ricci,weight,sectional,h]
  ring

theorem rate_iff (m : ℝ) (p : Point) : matchesGeometry m p ↔ m^2 = 2 := by
  constructor
  · intro e
    have zero := (constraint m p).symm.trans (sub_eq_zero.mpr (e 0 0))
    have n := (pow_ne_zero 2 (gap m (p 0)).ne')
    have t := (mul_eq_zero.mp zero).resolve_right n
    linarith
  intro e i j
  have a : acceleration m (p 0) = (1-u m (p 0)^4)/2 := by
    unfold acceleration rate h
    linear_combination (1-u m (p 0)^4)/4 * e
  have b : sectional m (p 0) = (1+u m (p 0)^4)/2 := by
    unfold sectional h
    linear_combination (1-u m (p 0)^2)^2/4 * e
  rw [Gravity.einsteinTensor,scalar,components,Real.sq_sqrt (by norm_num)]
  simp only [patch,ricci,a,b,weight]
  split_ifs <;> ring

theorem realized (p : Point) : matchesGeometry (Real.sqrt 2) p ∧
    StrictMono (radius (Real.sqrt 2)) :=
  ⟨(rate_iff _ _).mpr (Real.sq_sqrt (by norm_num)),expanding (by positivity)⟩

/-- In the nonconstant family, varying the cosmological coefficient and
source strength independently gives exactly the same normalizations. -/
theorem rigidity (m H κ : ℝ) (hm : m ≠ 0) :
    (∀ p i j, Gravity.einsteinTensor (patch m) H p i j = κ * total m p i j) ↔
      m^2 = 2 ∧ H^2 = 1/2 ∧ κ = 1 := by
  constructor
  · intro e
    have tr (t : ℝ) : 12*H^2-3*m^2*(1-u m t^2)-6*u m t^2 = 0 := by
      have a := e (fun _ => t) 0 0
      have b := e (fun _ => t) 1 1
      rw [Gravity.einsteinTensor,scalar,components] at a b
      norm_num [patch,ricci,weight,sectional,acceleration,rate,h] at a b
      linear_combination a + 3*b
    have start : u m 0^2 = 1/2 := by rw [u,inv_pow,radius_sq]; norm_num
    have diff : u m 1^2-1/2 ≠ 0 := by
      rw [sub_ne_zero,u,inv_pow,radius_sq,mul_one,inv_eq_one_div]
      intro v
      have n := (div_eq_div_iff (by positivity) (by norm_num)).mp v
      apply hm
      exact Real.exp_injective (by rw [Real.exp_zero]; linarith)
    have t := tr 0
    rw [start] at t
    have test : (m^2-2)*(u m 1^2-1/2) = 0 := by linear_combination (tr 1-t)/3
    have m2 := sub_eq_zero.mp ((mul_eq_zero.mp test).resolve_right diff)
    have k := e (fun _ => 0) 0 0
    rw [Gravity.einsteinTensor,scalar,components] at k
    norm_num [patch,ricci,weight,sectional,h,acceleration,rate,start] at k
    rw [show u m 0 ^ 4 = (u m 0 ^ 2)^2 by ring,start] at k
    exact ⟨m2,by linarith,by linarith⟩
  rintro ⟨e,v,rfl⟩ p i j
  have a := (rate_iff m p).mpr e i j
  rw [Gravity.einsteinTensor,Real.sq_sqrt (by norm_num)] at a
  rw [Gravity.einsteinTensor,v,one_mul]
  exact a

open FieldTheory.Cartan.RawRestrictions FieldTheory.Cartan.FourDimensions
open FieldTheory.Cartan.ProperEquivariance

/-- The same criterion holds for every admissible response. -/
theorem volumes {B : RawBiv} {V : RawVec} (ad : Admissible (Real.sqrt (1/2)) B V) (m : ℝ) :
    Gravity.gain V ≠ 0 ∧
    ((∀ x, originalVolumes B V (torsion (E m) (levi (E m)) x) (curvature (E m) (levi (E m)) x) =
      (0,fun i j => Gravity.gain V * total m x i j)) ↔ m^2 = 2) := by
  obtain ⟨g,e⟩ := Gravity.sourced_iff ad (regular m) (total m)
  refine ⟨g,?_⟩
  constructor
  · intro s
    exact (rate_iff m 0).mp ((e.mp (fun p _ => s p)).2 0 (Set.mem_univ _))
  intro t x
  exact e.mpr ⟨fun _ _ => rfl,fun p _ => (rate_iff m p).mpr t⟩ x (Set.mem_univ _)

open Foundation.Root FieldTheory.Vacuum.ConcreteWeyl Single
universe u v

/-- The mass match and the geometry give the same rates. Neither direction
requires a choice of oscillator data or of an initial velocity. -/
theorem fromRun {L₀ : Type u} {G : Type v} {S : Consequence L₀ G}
    {y : (ℝ → Trial) × AllScales} (r : Entailment.run S y) (H : ℝ) :
    ∃! C : Cov, C ∈ (y.2.1 H).scalars ∧ VacuumScalar.adjacent C ∧
      ∀ k m p, SignedMass.Match C k m ↔ matchesGeometry m p := by
  obtain ⟨C,⟨hc,adj,eq,_⟩,_⟩ := SignedMass.fromRun r H
  have hz : y.2 ∈ models raw := by
    rw [((determination.entailment S).complete y |>.mp r).2]
    exact (determination.{0,0}.direct.answer _).mpr rfl
  obtain ⟨D,_,one⟩ := (determination.{u,v}.vacuum.spectrum _ hz H).2.2.1
  refine ⟨C,⟨hc,adj,fun k m p => (eq k m).trans (rate_iff m p).symm⟩,?_⟩
  exact fun X e => (one X ⟨e.1,e.2.1⟩).trans (one C ⟨hc,adj⟩).symm

end
end Physics.ExpandingCylinder
