module

public import Derivations.ObserverMetric
import Batteries.Tactic.OpenPrivate
import all Derivations.ExpandingCylinder
import all Derivations.FrameTrace

@[expose] public section

/-! Determine which instantaneous geometric data of the transition frame fix subsequent
measurements in the given proper-time coordinate. -/
open private Physics.ExpandingCylinder.axis_eq from Derivations.ExpandingCylinder
open private Physics.FrameTrace.along_time from Derivations.FrameTrace

namespace Physics.MetricTime
noncomputable section
open Foundation.Root GravityFlow
open FieldTheory.Vacuum.WeylBasis FieldTheory.Cartan FieldTheory.Cartan.Contractions
open FieldTheory.Cartan.FieldVacuum
open ExpandingCylinder (E patch radius radius_sq u)
set_option maxHeartbeats 1200000
universe u v
variable {L : Type u} {G : Type v} {S : Consequence L G} {y : (ℝ → Trial) × AllScales}
    {i j : Mode}

abbrev g := Physics.ObserverMetric.metric

def e : Point := Pi.single 1 1

/-- The spatial coordinate component of the covariant metric gives the
reciprocal of the measured transition weight after chart normalization. -/
theorem component (m : ℝ) (p : Point) :
    StaticCylinder.f p ^ 2 * g (E m) p e e = 1 + Real.exp (m * p 0) := by
  have f := StaticCylinder.positive p
  have a := ExpandingCylinder.upos m (p 0)
  have n : ExpandingCylinder.w m p ≠ 0 := (mul_pos a f).ne'
  have k : (E m p).symm e = (ExpandingCylinder.w m p)⁻¹ • e := by
    apply (E m p).injective
    rw [ContinuousLinearEquiv.apply_symm_apply,map_smul]
    change e = _ • axis (E m) 1 p
    rw [Physics.ExpandingCylinder.axis_eq]
    simp [ExpandingCylinder.scale,e,smul_smul,n]
  unfold g ObserverMetric.metric ObserverMetric.η
  rw [k]
  norm_num [e,Fin.sum_univ_four,sign,ExpandingCylinder.w,u]
  rw [← radius_sq m (p 0)]
  field_simp

theorem metric_read (r : Entailment.run S y) (h : ℝ) (d : Adjacent i j) (H : ℝ) (p : Point) :
    probability y.2 h i j H (p 0) * (StaticCylinder.f p ^ 2 * g (E (rate i j H)) p e e) = 1 := by
  rw [component,measured r h d,u,inv_pow,radius_sq,inv_mul_cancel₀ (by positivity)]

/-- The only time at which distinct rates give the same metric at
a fixed coordinate point is the central slice. -/
theorem metric_iff (m n : ℝ) (p : Point) :
    g (E m) p = g (E n) p ↔ m = n ∨ p 0 = 0 := by
  constructor
  · intro a
    have c := component m p
    rw [a,component,add_right_inj,Real.exp_eq_exp] at c
    by_cases h : p 0 = 0
    · exact Or.inr h
    exact Or.inl (mul_right_cancel₀ h c.symm)
  rintro (rfl|z)
  · rfl
  have c : E m p = E n p := by
    apply ContinuousLinearEquiv.ext
    funext v
    change Physics.ExpandingCylinder.moving m p v = Physics.ExpandingCylinder.moving n p v
    simp [Physics.ExpandingCylinder.moving,ExpandingCylinder.w,u,radius,z]
  unfold g ObserverMetric.metric ObserverMetric.η
  rw [c]

private theorem response_zero (m Λ : ℝ) (p : Point) (hp : p 0 = 0) (a b : Idx) :
    Gravity.einsteinTensor (patch m) Λ p a b =
      if a = b then (if a = 0 then 3*(Λ^2-1/2-m^2/16) else 3*Λ^2-1/2-7*m^2/16) else 0 := by
  rw [Gravity.einsteinTensor,ExpandingCylinder.scalar]
  simp only [patch,ExpandingCylinder.ricci,ExpandingCylinder.acceleration,
    ExpandingCylinder.sectional,ExpandingCylinder.rate,ExpandingCylinder.h,u,inv_pow,radius_sq,hp,
    mul_zero,Real.exp_zero]
  split_ifs <;> ring

/-- On the central slice adding the mixed Einstein tensor fixes the
magnitude of the rate, and leaves precisely its sign undetermined. -/
theorem response_iff (m n Λ : ℝ) (p : Point) (hp : p 0 = 0) :
    Gravity.einsteinTensor (patch m) Λ p = Gravity.einsteinTensor (patch n) Λ p ↔
      m = n ∨ m = -n := by
  rw [← sq_eq_sq_iff_eq_or_eq_neg]
  constructor
  · intro a
    have b := congrFun (congrFun a 0) 0
    simp only [response_zero _ _ _ hp,ite_true] at b
    linarith
  intro h
  funext a b
  rw [response_zero _ _ _ hp,response_zero _ _ _ hp,h]

def center (t : ℝ) : Point := Pi.single 0 t
def entry (m t : ℝ) := g (E m) (center t) e e

theorem entry_eq (m t : ℝ) : entry m t = 4*(1+Real.exp (m*t)) := by
  have a := component m (center t)
  norm_num [StaticCylinder.f,center,Pi.single_apply] at a
  unfold entry center
  linarith

theorem speed (m t : ℝ) :
    HasDerivAt (entry m) (4*m*Real.exp (m*t)) t := by
  simp_rw [funext (entry_eq m)]
  convert ((((hasDerivAt_id' t).const_mul m).exp).const_add 1).const_mul 4 using 1
  ring

theorem signed_rate (m t : ℝ) :
    deriv (entry m) t / (entry m t - 4) = m := by
  rw [(speed m t).deriv,entry_eq,div_eq_iff (by linarith [Real.exp_pos (m*t)])]
  ring

/-- A single spatial component and its proper-time derivative determine the
entire time-shifted profile, including at zero rate. -/
theorem advance (m t u : ℝ) :
    entry m (t+u) = 4 + (entry m t - 4) *
      Real.exp ((deriv (entry m) t / (entry m t - 4))*u) := by
  rw [signed_rate,entry_eq,entry_eq,mul_add m t u,Real.exp_add]
  ring

theorem closed (m t : ℝ) :
    (entry m t - 4) * deriv (deriv (entry m)) t = (deriv (entry m) t)^2 := by
  have d : deriv (entry m) = fun s => 4*m*Real.exp (m*s) :=
    funext fun s => (speed m s).deriv
  rw [entry_eq,d,((((hasDerivAt_id' t).const_mul m).exp).const_mul (4*m)).deriv]
  ring

theorem history_iff (m n s t : ℝ) :
    (∀ u, entry m (s+u) = entry n (t+u)) ↔
      entry m s = entry n t ∧ deriv (entry m) s = deriv (entry n) t := by
  constructor
  · intro a
    have e : (fun u => entry m (s+u)) = fun u => entry n (t+u) := funext a
    have dm := (speed m (s+0)).comp 0 ((hasDerivAt_id' (0:ℝ)).const_add s)
    have dn := (speed n (t+0)).comp 0 ((hasDerivAt_id' (0:ℝ)).const_add t)
    simp only [Function.comp_def,add_zero,mul_one] at dm dn
    rw [e] at dm
    refine ⟨by simpa using a 0,?_⟩
    rw [(speed m s).deriv,(speed n t).deriv]
    exact dm.unique dn
  rintro ⟨a,b⟩ u
  rw [advance,advance,a,b]

theorem time_arrow (m Λ : ℝ) (hm : m ≠ 0) :
    (∀ p : Point, p 0 = 0 → g (E m) p = g (E (-m)) p ∧
      Gravity.einsteinTensor (patch m) Λ p = Gravity.einsteinTensor (patch (-m)) Λ p) ∧
    deriv (entry m) 0 = 4*m ∧ deriv (entry (-m)) 0 = -(4*m) ∧
    ∀ p : Point, p 0 ≠ 0 → g (E m) p ≠ g (E (-m)) p := by
  refine ⟨fun p hp => ⟨(metric_iff _ _ _).mpr (Or.inr hp),
    (response_iff _ _ _ _ hp).mpr (Or.inr (neg_neg m).symm)⟩,?_,?_,?_⟩
  · simp [(speed m 0).deriv]
  · simp [(speed (-m) 0).deriv]
  intro p h a
  have b := ((metric_iff _ _ _).mp a).resolve_right h
  exact hm (by linarith)


/-- Recover the signed rate from the transition measurement, then recover the measurements at all
future and past times. -/
theorem measured_jet (r : Entailment.run S y) (h : ℝ) (d : Adjacent i j) (H t : ℝ) :
    let q := probability y.2 h i j H
    let m := -deriv q t / (q t * (1 - q t))
    m = rate i j H ∧
      ∀ s, (q (t+s))⁻¹ - 1 = ((q t)⁻¹ - 1) * Real.exp (m*s) := by
  obtain ⟨lo,hi,dq⟩ := logistic r h d H t
  dsimp only
  have e : -deriv (probability y.2 h i j H) t /
      (probability y.2 h i j H t * (1-probability y.2 h i j H t)) = rate i j H := by
    rw [dq.deriv,div_eq_iff (mul_pos lo (sub_pos.mpr hi)).ne']
    ring
  rw [e]
  refine ⟨rfl,fun s => ?_⟩
  simp only [measured r h d,u,inv_pow,inv_inv,radius_sq,mul_add (rate i j H),Real.exp_add]
  ring

/-- Reversing the order of the same two modes of one solution gives the opposite rate. -/
theorem fromRun (r : Entailment.run S y) (h Λ : ℝ) :
    ∃ i j, Adjacent i j ∧ Adjacent j i ∧ ∀ H,
      Projects (probability y.2 h i j H) (patch (2*H)) ∧
      Projects (probability y.2 h j i H) (patch (-(2*H))) ∧
      (∀ p : Point, p 0 = 0 → g (E (2*H)) p = g (E (-(2*H))) p ∧
        Gravity.einsteinTensor (patch (2*H)) Λ p =
        Gravity.einsteinTensor (patch (-(2*H))) Λ p) ∧
      deriv (entry (2*H)) 0 = 8*H ∧ deriv (entry (-(2*H))) 0 = -(8*H) ∧
      (∀ p : Point, g (E (2*H)) p = g (E (-(2*H))) p ↔ H = 0 ∨ p 0 = 0) := by
  obtain ⟨_,_,_,i,j,w,_⟩ := GravityFlow.fromRun r h
  have a : RotatedTransport.delta i j = 1 := w.trans BeatMass.visible_eq
  have b : RotatedTransport.delta j i = -1 := by rw [← a]; unfold RotatedTransport.delta; ring
  refine ⟨i,j,Or.inl a,Or.inr b,fun H => ?_⟩
  have f := frame r h (show Adjacent i j from Or.inl a) H
  have v := frame r h (show Adjacent j i from Or.inr b) H
  rw [rate,a,one_mul] at f
  rw [rate,b,neg_one_mul,mul_neg] at v
  refine ⟨f,v,fun p hp => ⟨(metric_iff _ _ _).mpr (Or.inr hp),
    (response_iff _ _ _ _ hp).mpr (Or.inr (neg_neg _).symm)⟩,?_,?_,?_⟩
  · rw [(speed _ 0).deriv,mul_zero,Real.exp_zero]
    ring
  · rw [(speed _ 0).deriv,mul_zero,Real.exp_zero]
    ring
  intro p
  rw [metric_iff]
  have c : 2*H = -(2*H) ↔ H = 0 := by constructor <;> intro e <;> linarith
  rw [c]

/-- The divergence of the mixed scalar term uses only its gradient.
Both connection contractions cancel identically for every connection. -/
theorem shift (v : Single.Patch) (T : Point → Idx → Idx → ℝ) (f : Point → ℝ)
    (p : Point) (j : Idx) (df : DifferentiableAt ℝ f p)
    (dt : ∀ i, DifferentiableAt ℝ (fun x => T x i j) p) :
    ExpandingCylinder.divergence v (fun x i k => (if i = k then f x else 0) + T x i k) p j =
      along v.E j f p + ExpandingCylinder.divergence v T p j := by
  have a (i : Idx) :
      along v.E i (fun x => (if i = j then f x else 0) + T x i j) p =
      (if i = j then along v.E j f p else 0) + along v.E i (fun x => T x i j) p := by
    by_cases h : i = j
    · subst i
      simp only [ite_true,along]
      rw [(df.hasFDerivAt.fun_add (dt j).hasFDerivAt).fderiv]
      rfl
    simp [h]
  have b (i : Idx) :
      ∑ k, (sign i * v.Γ p i k i * ((if k = j then f p else 0) + T p k j) -
        sign k * v.Γ p i j k * ((if i = k then f p else 0) + T p i k)) =
      ∑ k, (sign i * v.Γ p i k i * T p k j - sign k * v.Γ p i j k * T p i k) := by
    simp [mul_add,mul_ite,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  simp only [ExpandingCylinder.divergence,a,b,add_assoc]
  rw [Finset.sum_add_distrib]
  simp


open FrameTrace (τ W)

def freePart (H Λ : ℝ) (q : ℝ → ℝ) (p : Point) (a b : Idx) :=
  W H Λ (q (p 0)) * ExpandingCylinder.weight a b

def energy (H Λ : ℝ) (q : ℝ → ℝ) (p : Point) := 3*W H Λ (q (p 0))/2

/-- The thermal measurement of the block recovered from the transition frame. -/
theorem thermal (r : Entailment.run S y) (h : ℝ) (d : Adjacent i j) (H Λ t : ℝ)
    (b : Equilibrium.Heat.Temp) (p : Point) :
    let v := patch (rate i j H)
    let M := MatterDuality.recover (curvature v.E v.Γ p)
    ThermalTrace.reading y.2 h t b M = energy H Λ (probability y.2 h i j H) p := by
  dsimp only
  rw [FrameMeeting.coefficient r h d H Λ p,ThermalTrace.read r,Moments.lost_energy]
  norm_num [energy,Matrix.trace,Fin.sum_univ_three,Matrix.one_apply,Complex.mul_re,
    Complex.div_re,Complex.normSq_apply]
  ring

private theorem spatially_constant (p : Point) {f : ℝ → ℝ} {a : ℝ} (d : HasDerivAt f a (p 0)) :
    DifferentiableAt ℝ (fun x : Point => f (x 0)) p := by
  let c : Point →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have h : HasDerivAt f a (c p) := d
  have r := h.comp_hasFDerivAt p (c.hasFDerivAt (x := p))
  exact r.differentiableAt

/-- All four divergence components of the trace-free part are fixed
by the gradient of the scalar term. -/
theorem balance (r : Entailment.run S y) (h : ℝ) (d : Adjacent i j) (H Λ : ℝ)
    (p : Point) (k : Idx) :
    let q := probability y.2 h i j H
    let v := patch (rate i j H)
    ExpandingCylinder.divergence v (freePart H Λ q) p k =
      -along v.E k (fun x => τ H Λ (q (x 0))/4) p := by
  let q := probability y.2 h i j H
  let v := patch (rate i j H)
  have dt := ((FrameTrace.evolution r h d H Λ (p 0)).1).div_const 4
  have df := spatially_constant p dt
  have ds (a : Idx) := spatially_constant p
    ((FrameMeeting.amplitude r h d H Λ (p 0)).mul_const (ExpandingCylinder.weight a k))
  have s := shift v (freePart H Λ q) (fun x => τ H Λ (q (x 0))/4) p k df ds
  have f : Gravity.einsteinTensor v Λ = fun x => FrameTrace.tensor H Λ (q (x 0)) :=
    funext fun x => ((FrameTrace.projected r h d H Λ).2 x).1
  have z : ExpandingCylinder.divergence v (Gravity.einsteinTensor v Λ) p k = 0 :=
    FrameTrace.conserved r h d H Λ p k
  rw [f] at z
  exact eq_neg_of_add_eq_zero_right (s.symm.trans z)

/-- For the transition of rate m, subtract the energy gradient
from the divergence of the trace-free part. The spatial
components vanish and the time component is (3/2)m³q²(1−q). -/
theorem defect (r : Entailment.run S y) (h : ℝ) (d : Adjacent i j) (H Λ : ℝ)
    (p : Point) (k : Idx) :
    let q := probability y.2 h i j H
    let m := rate i j H
    let v := patch m
    ExpandingCylinder.divergence v (freePart H Λ q) p k - along v.E k (energy H Λ q) p =
      if k = 0 then 3*m^3/2 * q (p 0)^2 * (1-q (p 0)) else 0 := by
  have dt := ((FrameTrace.evolution r h d H Λ (p 0)).1).div_const 4
  have de := ((FrameMeeting.amplitude r h d H Λ (p 0)).const_mul 3).div_const 2
  dsimp only
  rw [balance r h d]
  unfold energy
  change -along (E (rate i j H)) k _ p - along (E (rate i j H)) k _ p = _
  rw [Physics.FrameTrace.along_time _ _ k _ dt.differentiableAt,
    Physics.FrameTrace.along_time _ _ k _ de.differentiableAt,dt.deriv,de.deriv]
  split
  · unfold ExpandingCylinder.h τ
    rw [← measured r h d]
    rcases d with e|e <;> rw [rate,e] <;> ring
  ring

/-- Departure from the time-time equation of Meeting.sample. -/
def residual (m Λ : ℝ) (p : Point) :=
  curvatureRicci (curvature (E m) (levi (E m)) p) 0 0 + 3*Λ^2

theorem residual_eq (r : Entailment.run S y) (h : ℝ) (d : Adjacent i j) (H Λ : ℝ)
    (p : Point) :
    let q := probability y.2 h i j H
    residual (rate i j H) Λ p = 3*(Λ^2-H^2*(1-q (p 0)^2)) ∧
    residual (rate i j H) Λ p = energy H Λ q p + τ H Λ (q (p 0))/4 := by
  have a := ExpandingCylinder.ricci (rate i j H) p 0 0
  simp only [mixedRicci,sign,ite_true,neg_mul,one_mul,ExpandingCylinder.acceleration,
    ExpandingCylinder.rate,ExpandingCylinder.h,← measured r h d] at a
  have b : residual (rate i j H) Λ p = 3*(Λ^2-H^2*(1-probability y.2 h i j H (p 0)^2)) := by
    unfold residual
    rw [← neg_neg (curvatureRicci _ 0 0),a]
    rcases d with e|e <;> rw [rate,e] <;> ring
  refine ⟨b,?_⟩
  rw [b]
  unfold energy W τ
  ring

theorem comparison_iff (r : Entailment.run S y) (h : ℝ) (d : Adjacent i j) (H Λ : ℝ)
    (p : Point) :
    FrameMeeting.testAt y.2 i j H Λ p ↔ residual (rate i j H) Λ p = 0 := by
  rw [FrameMeeting.pointwise r h d,(residual_eq r h d H Λ p).1]
  constructor <;> intro e <;> linarith

/-- The divergence defect is exactly minus the derivative of the
timelike comparison residual. Equality at a point alone cannot fix
the derivative there. -/
theorem residual_gradient (r : Entailment.run S y) (h : ℝ) (d : Adjacent i j) (H Λ : ℝ)
    (p : Point) (k : Idx) :
    let q := probability y.2 h i j H
    let m := rate i j H
    let v := patch m
    ExpandingCylinder.divergence v (freePart H Λ q) p k - along v.E k (energy H Λ q) p =
      -along v.E k (residual m Λ) p := by
  let q := probability y.2 h i j H
  let m := rate i j H
  have a : residual m Λ = fun x => energy H Λ q x + τ H Λ (q (x 0))/4 :=
    funext fun x => (residual_eq r h d H Λ x).2
  have dt := spatially_constant p (((FrameTrace.evolution r h d H Λ (p 0)).1).div_const 4)
  have de := spatially_constant p (((FrameMeeting.amplitude r h d H Λ (p 0)).const_mul 3).div_const 2)
  dsimp only
  rw [balance r h d,a]
  unfold along energy
  rw [(de.hasFDerivAt.fun_add dt.hasFDerivAt).fderiv,add_apply]
  ring

theorem balance_iff (r : Entailment.run S y) (h : ℝ) (d : Adjacent i j) (H Λ : ℝ)
    (p : Point) :
    let q := probability y.2 h i j H
    let v := patch (rate i j H)
    (ExpandingCylinder.divergence v (freePart H Λ q) p 0 = along v.E 0 (energy H Λ q) p) ↔ H = 0 := by
  dsimp only
  rw [← sub_eq_zero,defect r h d]
  obtain ⟨lo,hi,_⟩ := logistic r h d H (p 0)
  rcases d with a|a <;> simp [rate,a,lo.ne',sub_ne_zero.mpr hi.ne']

end
end Physics.MetricTime
