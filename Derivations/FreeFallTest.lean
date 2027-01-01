module

public import Derivations.MassReading

@[expose] public section

/-! Inertial response and free fall at release. A lapse multiplying the
whole local energy is an extra coupling rule. The last theorem tests what
the existing general particle Hamiltonian permits with no such rule. -/
namespace Physics.FreeFallTest
noncomputable section
open Limits.Slow
set_option maxHeartbeats 1000000

def H (m c : ℝ) (N U : ℝ → ℝ) (x p : ℝ) := N x * energy m c (p^2) + U x

def velocity (m c : ℝ) (N : ℝ → ℝ) (x p : ℝ) :=
  N x * c * p / Real.sqrt (p^2 + (m*c)^2)

variable {m c x₀ t G F : ℝ} {N U x p : ℝ → ℝ}

/-- The local dispersion law fixes the momentum derivative. -/
theorem momentum (hm : 0 < m) (hc : 0 < c) (N U : ℝ → ℝ) (x p : ℝ) :
    HasDerivAt (H m c N U x) (velocity m c N x p) p := by
  have pos : 0 < p^2+(m*c)^2 := by positivity
  refine ((((((hasDerivAt_id' p).pow 2).add_const ((m*c)^2)).sqrt pos.ne').const_mul c
    ).const_mul (N x) |>.add_const (U x)).congr_deriv ?_
  unfold velocity
  simp only [Pi.pow_apply]
  ring

/-- At rest, a unit lapse gradient G/c² contributes exactly mG.
A further scalar potential contributes its own gradient F. -/
theorem passive (hm : 0 < m) (hc : 0 < c)
    (dN : HasDerivAt N (G/c^2) x₀) (dU : HasDerivAt U F x₀) :
    HasDerivAt (fun y => H m c N U y 0) (m*G + F) x₀ := by
  have e := (MassReading.rest_energy hm.le hc (le_refl 0)).mpr rfl
  refine ((dN.mul_const (energy m c (0^2))).add dU).congr_deriv ?_
  rw [zero_pow (by decide : 2 ≠ 0),e]
  field_simp

/-- In a local clock with N=1 the inverse slope of speed against
momentum at rest is exactly the same mass. -/
theorem inertia (hm : 0 < m) (hc : 0 < c) (h : N x₀ = 1) :
    HasDerivAt (velocity m c N x₀) (1/m) 0 := by
  have a : 0 < (0:ℝ)^2 + (m*c)^2 := by positivity
  refine (((hasDerivAt_id' (0:ℝ)).const_mul (N x₀*c)).div
    ((((hasDerivAt_id' (0:ℝ)).pow 2).add_const ((m*c)^2)).sqrt a.ne')
    (Real.sqrt_pos.mpr a).ne').congr_deriv ?_
  simp only [Pi.pow_apply,h,zero_pow (by decide : 2 ≠ 0),zero_add,Real.sqrt_sq (mul_pos hm hc).le]
  field_simp
  ring

/-- Hamilton's momentum equation at a release event suffices. The
particle trajectory need only be differentiable there. -/
theorem release (hm : 0 < m) (hc : 0 < c) (h : N (x t) = 1)
    (dN : HasDerivAt N (G/c^2) (x t)) (dU : HasDerivAt U F (x t))
    (dx : DifferentiableAt ℝ x t) (rest : p t = 0)
    (law : HasDerivAt p (-deriv (fun y => H m c N U y (p t)) (x t)) t) :
    HasDerivAt (fun s => deriv (H m c N U (x s)) (p s)) (-G-F/m) t := by
  rw [rest,(passive hm hc dN dU).deriv] at law
  simp_rw [(momentum hm hc N U _ _).deriv]
  have a : 0 < p t ^ 2 + (m*c)^2 := by positivity
  refine ((((dN.comp t dx.hasDerivAt).mul_const c).mul law).div
    (((law.pow 2).add_const ((m*c)^2)).sqrt a.ne') (Real.sqrt_pos.mpr a).ne').congr_deriv ?_
  simp only [Pi.pow_apply,Function.comp_apply,h,rest,zero_pow (by decide : 2 ≠ 0),zero_add,
    Real.sqrt_sq (mul_pos hm hc).le,mul_zero,one_mul]
  field_simp
  ring

/-! Spatially varying proper mass. Assume the same lapse for both species. -/
def profile (c : ℝ) (N M : ℝ → ℝ) (z q : ℝ) :=
  H (M z) c N (fun _ => 0) z q

/-- Both Hamilton equations, with the spatial derivative evaluated at fixed momentum. -/
def Flows (c : ℝ) (N M x p : ℝ → ℝ) : Prop :=
  ∀ t, HasDerivAt x (deriv (profile c N M (x t)) (p t)) t ∧
    ∃ f, HasDerivAt (fun z => profile c N M z (p t)) f (x t) ∧ HasDerivAt p (-f) t

variable {M B : ℝ → ℝ} {a : ℝ}

private theorem rescale (ha : 0 < a) (m c q : ℝ) :
    Real.sqrt ((a*q)^2 + (a*m*c)^2) = a * Real.sqrt (q^2 + (m*c)^2) := by
  rw [show (a*q)^2 + (a*m*c)^2 = a^2 * (q^2+(m*c)^2) by ring,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq ha.le]

theorem profile_scale (ha : 0 < a) (c : ℝ) (N M : ℝ → ℝ) (z q : ℝ) :
    profile c N (fun y => a*M y) z (a*q) = a*profile c N M z q := by
  unfold profile H energy
  rw [rescale ha]
  ring

theorem transport (hc : 0 < c) (hm : ∀ z, 0 < M z) (ha : 0 < a) (sol : Flows c N M x p) :
    Flows c N (fun z => a*M z) x (fun s => a*p s) := by
  intro t
  obtain ⟨dx,f,df,dp⟩ := sol t
  refine ⟨?_,a*f,?_,by rw [← mul_neg]; exact dp.const_mul a⟩
  · unfold profile at dx ⊢
    rw [(momentum (hm _) hc _ _ _ _).deriv] at dx
    rw [(momentum (mul_pos ha (hm _)) hc _ _ _ _).deriv]
    refine dx.congr_deriv ?_
    unfold velocity
    rw [rescale ha]
    field_simp
  · simp_rw [profile_scale ha]
    exact df.const_mul a

/-- Equal sets of position histories, at arbitrary momenta and for any lapse. -/
theorem histories (hc : 0 < c) (hm : ∀ z, 0 < M z) (ha : 0 < a) :
    (∃ p, Flows c N M x p) ↔ ∃ p, Flows c N (fun z => a*M z) x p := by
  constructor
  · rintro ⟨q,s⟩
    exact ⟨_,transport hc hm ha s⟩
  · rintro ⟨q,s⟩
    have e := transport hc (fun z => mul_pos ha (hm z)) (inv_pos.mpr ha) s
    simp only [inv_mul_cancel_left₀ ha.ne'] at e
    exact ⟨_,e⟩

/-- The acceleration at rest in a locally normalized lapse. -/
def reading (c G : ℝ) (M : ℝ → ℝ) (z : ℝ) :=
  -G - c^2 * deriv M z / M z

theorem profile_release (hc : 0 < c) (hm : ∀ z, 0 < M z)
    (h : N (x t) = 1) (dN : HasDerivAt N (G/c^2) (x t)) (dM : DifferentiableAt ℝ M (x t))
    (sol : Flows c N M x p) (rest : p t = 0) :
    HasDerivAt (deriv x) (reading c G M (x t)) t := by
  obtain ⟨dx,f,df,dp⟩ := sol t
  have e : (fun z => profile c N M z (p t)) = fun z => N z * (M z * c^2) := by
    funext z
    rw [rest,profile,H,zero_pow (by decide : 2 ≠ 0),
      (MassReading.rest_energy (hm z).le hc (le_refl 0)).mpr rfl,add_zero]
  rw [e] at df
  have ef := df.unique (dN.mul (dM.hasDerivAt.mul_const (c^2)))
  have motion : deriv x = fun s => velocity (M (x s)) c N (x s) (p s) := by
    funext s
    rw [(sol s).1.deriv]
    exact (momentum (hm (x s)) hc N (fun _ => 0) (x s) (p s)).deriv
  rw [motion]
  have mx := hm (x t)
  have pos : 0 < p t^2 + (M (x t)*c)^2 := by positivity
  have dm := (dM.hasDerivAt.comp t dx).mul_const c
  refine ((((dN.comp t dx).mul_const c).mul dp).div
    (((dp.pow 2).add (dm.pow 2)).sqrt pos.ne') (Real.sqrt_pos.mpr pos).ne').congr_deriv ?_
  rw [ef]
  simp only [reading,Pi.add_apply,Pi.mul_apply,Pi.pow_apply,Function.comp_apply,h,rest,zero_pow (by decide : 2 ≠ 0),
    zero_add,Real.sqrt_sq (mul_pos mx hc).le,mul_zero,one_mul]
  field_simp
  ring

/-- Necessity and sufficiency for equal local release readings everywhere.
Each event uses a unit lapse and a common local gravitational gradient. -/
theorem universal_iff (hc : 0 < c) (hm : ∀ z, 0 < M z) (hb : ∀ z, 0 < B z)
    (dm : Differentiable ℝ M) (db : Differentiable ℝ B) (field : ℝ → ℝ) :
    (∀ z, reading c (field z) M z = reading c (field z) B z) ↔
      ∃ a : ℝ, 0 < a ∧ M = fun z => a*B z := by
  constructor
  · intro eq
    have d (z : ℝ) : HasDerivAt (fun y => M y / B y) 0 z := by
      refine (((dm z).hasDerivAt.div (db z).hasDerivAt (hb z).ne')).congr_deriv ?_
      have e := sub_right_inj.mp (show -field z - c^2*deriv M z / M z =
        -field z - c^2*deriv B z / B z from eq z)
      rw [div_eq_div_iff (hm z).ne' (hb z).ne',mul_assoc,mul_assoc] at e
      have q := mul_left_cancel₀ (pow_ne_zero 2 hc.ne') e
      rw [q,mul_comm (deriv B z),sub_self,zero_div]
    refine ⟨M 0 / B 0,div_pos (hm _) (hb _),?_⟩
    funext z
    exact (div_eq_iff (hb z).ne').mp (is_const_of_deriv_eq_zero
      (fun y => (d y).differentiableAt) (fun y => (d y).deriv) z 0)
  · rintro ⟨k,hk,rfl⟩ z
    rw [reading,reading,((db z).hasDerivAt.const_mul k).deriv]
    field_simp

theorem same_fall (hc : 0 < c) (hm : ∀ z, 0 < M z) (hb : ∀ z, 0 < B z)
    (dm : Differentiable ℝ M) (db : Differentiable ℝ B) (field : ℝ → ℝ)
    (agree : ∀ z, reading c (field z) M z = reading c (field z) B z) :
    (∃ p, Flows c N M x p) ↔ ∃ p, Flows c N B x p := by
  obtain ⟨k,hk,rfl⟩ := (universal_iff hc hm hb dm db field).mp agree
  exact (histories hc hb hk).symm

open Limits.Particle

/-- Linear potential with arbitrary coefficient B, using exactly the
nonrelativistic Hamiltonian of Limits.Particle. -/
def potential (B G : ℝ) (z : Site ℝ) := (B*G) * z.2
def path (m B G t : ℝ) := -(B*G/m) * t^2 / 2
def speed (m B G t : ℝ) := -(B*G/m)*t
def moment (B G t : ℝ) := -(B*G)*t

theorem falls (hm : 0 < m) (B G : ℝ) :
    Hamilton (model m 0 (potential B G)) (fun _ => 0) (fun _ => 0)
      (path m B G) (speed m B G) (moment B G) ∧
    ∀ t, HasDerivAt (speed m B G) (-(B*G/m)) t := by
  have dx (t : ℝ) : HasDerivAt (path m B G) (speed m B G t) t := by
    refine ((((hasDerivAt_id' t).pow 2).const_mul (-(B*G/m))).div_const 2).congr_deriv ?_
    unfold speed
    ring
  have dv (t : ℝ) : HasDerivAt (speed m B G) (-(B*G/m)) t := by
    exact ((hasDerivAt_id' t).const_mul (-(B*G/m))).congr_deriv (mul_one _)
  have d (z : Site ℝ) : HasFDerivAt (potential B G)
      ((B*G) • ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.const_mul (B*G)
  refine ⟨(trajectory_iff hm (fun t => ⟨differentiableAt_const _,
    (d _).differentiableAt,differentiableAt_const _⟩)).mpr ⟨?_,?_⟩,dv⟩
  · refine fun t => ⟨dx t,_,dv t,fun w => ?_⟩
    rw [applied,force,(d _).fderiv]
    simp only [Real.inner_apply,smul_apply,smul_eq_mul,
      zero_mul,add_zero]
    change m * (-(B*G/m) * w) = -(B*G*w)
    field_simp
  · intro t
    simp [moment,speed]
    field_simp

theorem calibrated_iff (hm : 0 < m) (hG : G ≠ 0) (B t : ℝ) :
    deriv (speed m B G) t = -G ↔ B = m := by
  rw [((falls hm B G).2 t).deriv,neg_inj,div_eq_iff hm.ne',mul_comm G,mul_left_inj' hG]

theorem arbitrary (hm : 0 < m) (G ratio : ℝ) :
    ∃ B, Hamilton (model m 0 (potential B G)) (fun _ => 0) (fun _ => 0)
      (path m B G) (speed m B G) (moment B G) ∧
      path m B G 0 = 0 ∧ speed m B G 0 = 0 ∧ ∀ t, deriv (speed m B G) t = -ratio*G := by
  refine ⟨ratio*m,(falls hm _ G).1,by simp [path],by simp [speed],fun t => ?_⟩
  rw [((falls hm _ G).2 t).deriv]
  field_simp

end
end Physics.FreeFallTest
