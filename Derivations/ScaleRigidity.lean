module

public import Derivations.ExpandingCylinder

@[expose] public section

/-! Integrate the entire positive closed FLRW sector at the unit triad
normalization. The time dependence of the scale is unrestricted at input.
The constraint fixes the branch at a single point. The spatial equation
prevents branch changes, including at zero velocity. -/

namespace Physics.ScaleRigidity
noncomputable section
open FieldTheory.Cartan FieldTheory.Cartan.Contractions FieldTheory.Cartan.FieldVacuum
open Gravity
set_option maxHeartbeats 1800000

def triad (a : ℝ) (p : Point) (i j : Idx) :=
  StaticCylinder.total p i j / a^4

/-- Both directions hold for arbitrary jets of the radius. -/
theorem jets {v : Single.Patch} {p : Point} {a u w H : ℝ}
    (ha : 0 < a) (cal : H^2 = 1/2) (shape : curvature v.E v.Γ p = flrw a u w 1) :
    (∀ i j, einsteinTensor v H p i j = triad a p i j) ↔
      (2*a*u)^2 = 2*(a^2-1)^2 ∧ 2*u^2 + 2*a*w = 2*(a^2-1) := by
  let C := (2*a*u)^2 - 2*(a^2-1)^2
  let L := 2*u^2 + 2*a*w - 2*(a^2-1)
  have ric (i j : Idx) : mixedRicci (curvature v.E v.Γ p) i j =
      if i = j then (if i = 0 then 3*w/a else w/a + 2*(u^2+1)/a^2) else 0 := by
    rw [shape,flrw,mixedRicci,trace_radial]
    fin_cases i <;> fin_cases j <;>
      norm_num [sign,lorentzMetric,FieldTheory.Cartan.lorentzSign] <;> ring
  have diff (i j : Idx) : einsteinTensor v H p i j - triad a p i j =
      if i = j then (if i = 0 then -(3*C)/(4*a^4) else C/(4*a^4)-L/a^2) else 0 := by
    rw [einsteinTensor,cal,triad,StaticCylinder.total,
      SpinOrbit.isotropic (StaticCylinder.unit p),Cylinder.components]
    norm_num [scalarCurvature,Fin.sum_univ_four,ric]
    unfold C L
    split_ifs <;> field_simp <;> ring
  constructor
  · intro e
    have z := (diff 0 0).symm.trans (sub_eq_zero.mpr (e 0 0))
    have s := (diff 1 1).symm.trans (sub_eq_zero.mpr (e 1 1))
    norm_num at z s
    have c : C = 0 := z.resolve_right ha.ne'
    have l : L = 0 := by simpa [c,ha.ne'] using s
    exact ⟨sub_eq_zero.mp c,sub_eq_zero.mp l⟩
  rintro ⟨e,f⟩ i j
  apply sub_eq_zero.mp
  rw [diff]
  simp [C,L,e,f]

private theorem constant {f : ℝ → ℝ} (d : ∀ t, HasDerivAt f 0 t) (t : ℝ) : f t = f 0 :=
  is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt) (fun s => (d s).deriv) t 0

theorem integrate {x v : ℝ → ℝ} (dx : ∀ t, HasDerivAt x (v t) t)
    (dv : ∀ t, HasDerivAt v (2*x t) t) (initial : v 0^2 = 2*(x 0)^2) :
    ∃ m : ℝ, m^2 = 2 ∧ ∀ t, x t = x 0 * Real.exp (m*t) := by
  have start : ∃ m : ℝ, m^2 = 2 ∧ v 0 = m*x 0 := by
    have h : v 0^2 = (Real.sqrt 2 * x 0)^2 := by
      rw [mul_pow,Real.sq_sqrt (by norm_num),initial]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with e|e
    · exact ⟨_,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),e⟩
    exact ⟨-Real.sqrt 2,by norm_num,by rw [neg_mul,e]⟩
  obtain ⟨m,hm,init⟩ := start
  refine ⟨m,hm,?_⟩
  have d (t : ℝ) : HasDerivAt (fun s => (v s - m*x s)*Real.exp (m*s)) 0 t := by
    convert ((dv t).sub ((dx t).const_mul m)).mul (((hasDerivAt_id' t).const_mul m).exp)
      using 1
    simp only [Pi.sub_apply]
    linear_combination x t * Real.exp (m*t) * hm
  have branch (t : ℝ) : v t = m*x t := by
    have k := constant d t
    simp only [init,sub_self,zero_mul] at k
    exact sub_eq_zero.mp ((mul_eq_zero.mp k).resolve_right (Real.exp_pos _).ne')
  have q (t : ℝ) : HasDerivAt (fun s => x s * Real.exp (-(m*s))) 0 t := by
    convert (dx t).mul (((hasDerivAt_id' t).const_mul m).neg.exp) using 1
    rw [branch]
    ring
  intro t
  have k := constant q t
  simp only [Real.exp_neg,mul_zero,Real.exp_zero,inv_one,mul_one,← div_eq_mul_inv] at k
  exact (div_eq_iff (Real.exp_pos _).ne').mp k

def Profile (a : ℝ → ℝ) := ∃ m C : ℝ, m^2 = 2 ∧ 0 ≤ C ∧
  ∀ t, a t ^ 2 - 1 = C * Real.exp (m*t)

private theorem nonnegative {a : ℝ → ℝ} {m C : ℝ} (ha : ∀ t, 0 < a t)
    (hm : m^2 = 2) (e : ∀ t, a t ^ 2 - 1 = C * Real.exp (m*t)) : 0 ≤ C := by
  by_contra! neg
  have nz : m ≠ 0 := by intro h; rw [h] at hm; norm_num at hm
  let t := Real.log ((-1)/C) / m
  have ht : m*t = Real.log ((-1)/C) := mul_div_cancel₀ _ nz
  have y := e t
  rw [ht,Real.exp_log (div_pos_of_neg_of_neg (by norm_num) neg),mul_div_cancel₀ _ neg.ne] at y
  nlinarith [ha t]

/-- No initial data are prescribed. The static branch is included with C = 0. -/
theorem classify {v : Single.Patch} {H : ℝ} (cal : H^2 = 1/2)
    (p : ℝ → Point) (a u w : ℝ → ℝ) (ha : ∀ t, 0 < a t)
    (da : ∀ t, HasDerivAt a (u t) t) (du : ∀ t, HasDerivAt u (w t) t)
    (shape : ∀ t, curvature v.E v.Γ (p t) = flrw (a t) (u t) (w t) 1) :
    (∀ t i j, einsteinTensor v H (p t) i j = triad (a t) (p t) i j) ↔ Profile a := by
  let x := fun t => a t ^ 2 - 1
  let s := fun t => 2*a t*u t
  have dx (t : ℝ) : HasDerivAt x (s t) t := by
    convert ((da t).pow 2).sub_const 1 using 1
    norm_num [s]
  have ds (t : ℝ) : HasDerivAt s (2*u t ^2 + 2*a t*w t) t := by
    convert ((da t).const_mul 2).mul (du t) using 1
    ring
  constructor
  · intro f
    have q t := (jets (ha t) cal (shape t)).mp (f t)
    have d (t : ℝ) : HasDerivAt s (2*x t) t := (q t).2 ▸ ds t
    obtain ⟨m,hm,e⟩ := integrate dx d (q 0).1
    exact ⟨m,x 0,hm,nonnegative ha hm e,e⟩
  rintro ⟨m,C,hm,_,e⟩ t
  have branch (r : ℝ) : s r = m*x r := by
    have g := (((hasDerivAt_id' r).const_mul m).exp).const_mul C
    have eq : x = fun y => C * Real.exp (m*y) := funext e
    have d := dx r
    rw [eq] at d
    rw [d.unique g,eq]
    ring
  have acc := (ds t).unique (show HasDerivAt s (m*s t) t by
    have d := (dx t).const_mul m
    rw [← show s = fun y => m*x y from funext branch] at d
    exact d)
  apply (jets (ha t) cal (shape t)).mpr
  change s t ^2 = 2*x t ^2 ∧ _ = 2*x t
  rw [acc,branch,mul_pow,hm,← mul_assoc,← sq,hm]
  exact ⟨rfl,rfl⟩

open FieldTheory.Cartan.RawRestrictions FieldTheory.Cartan.FourDimensions
open FieldTheory.Cartan.ProperEquivariance

/-- Re-express the classification before reduction of the admissible
response. The chart needs to cover all proper times, but it need not
cover the whole spatial section. -/
theorem volumes {v : Single.Patch} {H : ℝ} {B : RawBiv} {V : RawVec}
    (ad : Admissible H B V) (reg : Single.regular v) (cal : H^2 = 1/2)
    (time : Point → ℝ) (onto : ∀ t : ℝ, ∃ p ∈ v.U, time p = t)
    (a u w : ℝ → ℝ) (ha : ∀ t, 0 < a t)
    (da : ∀ t, HasDerivAt a (u t) t) (du : ∀ t, HasDerivAt u (w t) t)
    (shape : ∀ p ∈ v.U, curvature v.E v.Γ p =
      flrw (a (time p)) (u (time p)) (w (time p)) 1) :
    gain V ≠ 0 ∧
    ((∀ p ∈ v.U, originalVolumes B V (torsion v.E v.Γ p) (curvature v.E v.Γ p) =
      (0,fun i j => gain V * triad (a (time p)) p i j)) ↔
      Set.EqOn v.Γ (levi v.E) v.U ∧ Profile a) := by
  obtain ⟨g,e⟩ := sourced_iff ad reg (fun p => triad (a (time p)) p)
  choose p inside atTime using onto
  have chart (t : ℝ) : curvature v.E v.Γ (p t) = flrw (a t) (u t) (w t) 1 := by
    rw [shape _ (inside t),atTime]
  have eq := classify cal p a u w ha da du chart
  refine ⟨g,e.trans (and_congr_right fun _ => ?_)⟩
  constructor
  · intro sol
    apply eq.mp
    intro t
    simpa only [atTime] using sol (p t) (inside t)
  intro law x hx
  apply (jets (ha _) cal (shape x hx)).mpr
  exact (jets (ha (time x)) cal (chart (time x))).mp (eq.mpr law (time x))

/-- Positive coefficients are exactly changes of time origin. -/
theorem normal_form {a : ℝ → ℝ} (ha : ∀ t, 0 < a t) :
    Profile a ↔ (∀ t, a t = 1) ∨
      ∃ m s : ℝ, m^2 = 2 ∧ ∀ t, a t = ExpandingCylinder.radius m (t+s) := by
  constructor
  · rintro ⟨m,C,hm,hC,e⟩
    rcases hC.eq_or_lt with z|pos
    · left
      intro t
      have k := e t
      rw [← z,zero_mul] at k
      nlinarith [ha t]
    right
    have n : m ≠ 0 := by intro h; rw [h] at hm; norm_num at hm
    refine ⟨m,Real.log C/m,hm,fun t => ?_⟩
    apply (sq_eq_sq₀ (ha t).le (ExpandingCylinder.pos _ _).le).mp
    rw [ExpandingCylinder.radius_sq,mul_add,mul_div_cancel₀ _ n,Real.exp_add,Real.exp_log pos]
    linarith [e t]
  rintro (h|⟨m,s,hm,h⟩)
  · exact ⟨Real.sqrt 2,0,by norm_num,le_rfl,fun t => by simp [h]⟩
  exact ⟨m,Real.exp (m*s),hm,(Real.exp_pos _).le,fun t => by
    rw [h,ExpandingCylinder.radius_sq,mul_add,Real.exp_add]; ring⟩

open Foundation.Root FieldTheory.Vacuum.ConcreteWeyl Single
universe u v

theorem fromRun {L₀ : Type u} {G : Type v} {S : Consequence L₀ G}
    {y : (ℝ → Trial) × AllScales} (r : Entailment.run S y) (H : ℝ) :
    ∃ C : Cov, C ∈ (y.2.1 H).scalars ∧ VacuumScalar.adjacent C ∧
      ∀ k (a : ℝ → ℝ), (∀ t, 0 < a t) → (Profile a ↔ (∀ t, a t = 1) ∨
        ∃ m s : ℝ, SignedMass.Match C k m ∧ ∀ t, a t = ExpandingCylinder.radius m (t+s)) := by
  obtain ⟨C,⟨hc,adj,eq,_⟩,_⟩ := SignedMass.fromRun r H
  refine ⟨C,hc,adj,fun k a ha => ?_⟩
  simp only [eq]
  exact normal_form ha

end
end Physics.ScaleRigidity
