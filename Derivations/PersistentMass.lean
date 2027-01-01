module

public import Derivations.MassScale
public import Derivations.MassExpansion

@[expose] public section

/-!
# Moving scalar masses on an expanding sphere

Assume the homogeneous radial scalar equation in proper time, with friction
3 a'/a, the spatial cost of `MassScale`, and potential coefficient m.
The geometry is prescribed. The gauge coefficients and a test chiral pair
can be read along the field without feeding either back into the scalar.
The time dependence of m is extra input. No Friedmann equation is imposed.

For the fixed potential we prove an energy barrier for arbitrary expanding
histories. Two exact moving solutions on one background then distinguish
persistence from dilution even at the same nonzero field reading.
-/

namespace Physics.PersistentMass
noncomputable section
open Filter Topology ElectroweakMass
set_option maxHeartbeats 1000000

/-- The velocity is an independent unknown. No stationarity is required. -/
structure Motion (a u m φ v : ℝ → ℝ) (t : ℝ) : Prop where
  pos : 0 < a t
  scale : HasDerivAt a (u t) t
  field : HasDerivAt φ (v t) t
  velocity : HasDerivAt v (-3*(u t/a t)*v t -
    (φ t^2 - m t + MassScale.shift (a t))*φ t) t

def fixed (_ : ℝ) : ℝ := 1
def scaled (a : ℝ → ℝ) (t : ℝ) := 1 / a t^2

/-- Energy per unit proper volume for the original potential. -/
def energy (a φ v : ℝ → ℝ) (t : ℝ) :=
  v t^2/2 + (φ t^2 - 1)^2/4 + MassScale.shift (a t)*φ t^2/2

variable {a u φ v : ℝ → ℝ} {s t : ℝ}

theorem radial_energy (a φ v : ℝ → ℝ) (t : ℝ) :
    energy a φ v t = v t^2/2 + MassScale.energy (a t) 1 (Higgs.neutral (φ t)) := by
  have size : Higgs.size (Higgs.neutral (φ t)) = φ t^2 := by
    simp [Higgs.neutral,Higgs.size,Complex.normSq_apply,pow_two]
  rw [energy,MassScale.energy,MassScale.potential,Higgs.potential,size]
  ring

theorem dissipation (h : Motion a u fixed φ v t) :
    HasDerivAt (energy a φ v)
      (-(u t/a t)*(3*v t^2 + MassScale.shift (a t)*φ t^2)) t := by
  have d := (hasDerivAt_const t ((3:ℝ)/4)).div (h.scale.pow 2) (pow_ne_zero 2 h.pos.ne')
  refine ((((h.velocity.pow 2).div_const 2).add
    ((((h.field.pow 2).sub_const 1).pow 2).div_const 4)).add
    ((d.mul (h.field.pow 2)).div_const 2)).congr_deriv ?_
  simp only [Pi.pow_apply,Pi.div_apply,fixed,MassScale.shift]
  have := h.pos
  field_simp
  ring

theorem energy_down (sol : ∀ r, s ≤ r → Motion a u fixed φ v r)
    (expands : ∀ r, s ≤ r → 0 ≤ u r) : AntitoneOn (energy a φ v) (Set.Ici s) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici s)
    (fun r h => (dissipation (sol r h)).continuousAt.continuousWithinAt)
    (fun r h => (dissipation (sol r (interior_subset h))).differentiableAt.differentiableWithinAt) ?_
  intro r h
  have hr := sol r (interior_subset h)
  rw [(dissipation hr).deriv]
  exact mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (div_nonneg (expands r (interior_subset h)) hr.pos.le))
    (by unfold MassScale.shift; positivity)

/-- Below the central barrier an expanding solution has a uniform proper
mass bound. The estimate holds for every later time without a tracking
hypothesis or a lower bound on the expansion rate. -/
theorem trapped (sol : ∀ r, s ≤ r → Motion a u fixed φ v r)
    (expands : ∀ r, s ≤ r → 0 ≤ u r) (low : energy a φ v s < 1/4) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r, s ≤ r → δ ≤ φ r^2 ∧
      ∀ g g', δ * g^2/4 ≤ mW2 (φ r) g ∧ δ * (g^2 + g'^2)/4 ≤ mZ2 (φ r) g g' := by
  have down := energy_down sol expands
  let δ := 1 - Real.sqrt (4 * energy a φ v s)
  refine ⟨δ, sub_pos.mpr ((Real.sqrt_lt' one_pos).mpr (by linarith)),?_⟩
  intro r h
  have dec := down (show s ∈ Set.Ici s from le_rfl) h h
  have p : 0 ≤ MassScale.shift (a r)*φ r^2 := by unfold MassScale.shift; positivity
  have d : (1-φ r^2)^2 ≤ 4 * energy a φ v s := by
    unfold energy at *
    nlinarith [sq_nonneg (v r)]
  have bound : δ ≤ φ r^2 := by
    have e := le_of_sq_le_sq (d.trans_eq (Real.sq_sqrt ((sq_nonneg _).trans d)).symm)
      (Real.sqrt_nonneg _)
    unfold δ
    linarith
  refine ⟨bound,fun g g' => ?_⟩
  exact ⟨div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right bound (by positivity)) (by norm_num),
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right bound (by positivity)) (by norm_num)⟩

/-- A prescribed expanding half of a smooth bouncing geometry.
The algebraic solutions below extend across the bounce at zero. -/
def radius (c t : ℝ) := Real.sqrt (3/4 + (c*t)^2)
def speed (c t : ℝ) := c^2*t / radius c t
def rise (c t : ℝ) := c*t / radius c t
def rising (c t : ℝ) := (3/4)*c / radius c t^3
def fall (c b t : ℝ) := b / radius c t
def falling (c b t : ℝ) := -b*c^2*t / radius c t^3

theorem pos (c t : ℝ) : 0 < radius c t := by unfold radius; positivity

theorem square (c t : ℝ) : radius c t^2 = 3/4 + (c*t)^2 :=
  Real.sq_sqrt (by positivity)

theorem rate (c t : ℝ) : HasDerivAt (radius c) (speed c t) t := by
  have h := ((((hasDerivAt_id' t).const_mul c).pow 2).const_add (3/4:ℝ)).sqrt
    (by simp only [Pi.pow_apply]; positivity)
  refine h.congr_deriv ?_
  simp only [speed,radius,Pi.pow_apply]
  ring

/-- On this particular background the static minimum is a trajectory.
The acceleration of the field cancels its friction term. -/
theorem persistent (c t : ℝ) :
    Motion (radius c) (speed c) fixed (rise c) (rising c) t := by
  have hr := pos c t
  have eq : rise c t^2 - fixed t + MassScale.shift (radius c t) = 0 := by
    unfold rise fixed MassScale.shift
    field_simp
    nlinarith [square c t]
  refine ⟨hr,rate c t,(((hasDerivAt_id' t).const_mul c).div (rate c t) hr.ne').congr_deriv ?_,
    ((hasDerivAt_const t ((3/4:ℝ)*c)).div ((rate c t).pow 3)
      (pow_ne_zero 3 hr.ne')).congr_deriv ?_⟩
  · unfold speed rising
    field_simp
    linear_combination 4*c * square c t
  · rw [eq]
    simp only [Pi.pow_apply,rising]
    field_simp
    ring

/-- For the scaled quadratic coefficient, the decaying branch solves the
same kinetic equation, here with a nonzero restoring force. -/
theorem diluting (c b t : ℝ) (matchSq : b^2 = c^2 + 1/4) :
    Motion (radius c) (speed c) (scaled (radius c)) (fall c b) (falling c b) t := by
  have hr := pos c t
  have eq : fall c b t^2 - scaled (radius c) t + MassScale.shift (radius c t) =
      c^2 / radius c t^2 := by
    unfold fall scaled MassScale.shift
    rw [div_pow, matchSq]
    ring
  refine ⟨hr,rate c t,((hasDerivAt_const t b).div (rate c t) hr.ne').congr_deriv ?_,
    (((hasDerivAt_id' t).const_mul (-b*c^2)).div ((rate c t).pow 3)
      (pow_ne_zero 3 hr.ne')).congr_deriv ?_⟩
  · unfold speed falling
    field_simp
    ring
  · rw [eq]
    simp only [Pi.pow_apply,falling,fall]
    field_simp
    ring

theorem large {c : ℝ} (hc : 0 < c) : Tendsto (radius c) atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ (tendsto_id.const_mul_atTop hc)
  exact Eventually.of_forall fun t => le_of_sq_le_sq (by
    change (c*t)^2 ≤ _
    rw [square]
    linarith) (pos c t).le

theorem rise_limit {c : ℝ} (hc : 0 < c) : Tendsto (rise c) atTop (𝓝 1) := by
  have h : Tendsto (fun t => MassScale.vev (radius c t) 1) atTop (𝓝 1) :=
    (MassScale.limits 1 1).1.comp (large hc)
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with t ht
  have := pos c t
  unfold MassScale.vev rise MassScale.shift
  rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)]
  field_simp
  nlinarith [square c t]

theorem fall_limit {c : ℝ} (hc : 0 < c) (b : ℝ) :
    Tendsto (fall c b) atTop (𝓝 0) :=
  (large hc).const_div_atTop b

/-- The two nonconstant histories pass through the same nonzero field
on the same expanding background. They need different potential histories
and have opposite velocities there. -/
theorem comparison :
    let c : ℝ := 3/8
    let b : ℝ := 5/8
    let τ : ℝ := 5/3
    Tendsto (radius c) atTop atTop ∧
    (∀ t : ℝ, 0 < t → 0 < speed c t ∧ 0 < rising c t ∧ falling c b t < 0) ∧
    (∀ t : ℝ, Motion (radius c) (speed c) fixed (rise c) (rising c) t ∧
      Motion (radius c) (speed c) (scaled (radius c)) (fall c b) (falling c b) t) ∧
    0 < rise c τ ∧ rise c τ = fall c b τ ∧
    Tendsto (rise c) atTop (𝓝 1) ∧ Tendsto (fall c b) atTop (𝓝 0) := by
  intro c b τ
  have hc : 0 < c := by unfold c; norm_num
  have hb : 0 < b := by unfold b; norm_num
  have ht : 0 < τ := by unfold τ; norm_num
  have := pos c τ
  refine ⟨large hc, ?_, fun t => ⟨persistent c t,diluting c b t (by unfold b c; norm_num)⟩,
    by unfold rise; positivity,?_,rise_limit hc,fall_limit hc b⟩
  · intro t h
    have := pos c t
    unfold speed rising falling
    refine ⟨by positivity,by positivity,div_neg_of_neg_of_pos ?_ (by positivity)⟩
    rw [neg_mul,neg_mul]
    exact neg_neg_of_pos (by positivity)
  · rw [rise,fall,show c*τ = b by unfold c τ b; norm_num]

/-- The same fixed potential and expansion also admit the symmetric
zero solution. The equation alone cannot force entry into a broken phase. -/
theorem symmetric (c t : ℝ) :
    Motion (radius c) (speed c) fixed (fun _ => 0) (fun _ => 0) t :=
  ⟨pos c t,rate c t,hasDerivAt_const _ _,by simpa using hasDerivAt_const t (0:ℝ)⟩

theorem gauge_limits {c : ℝ} (hc : 0 < c) (b g g' : ℝ) :
    Tendsto (fun t => mW2 (rise c t) g) atTop (𝓝 (g^2/4)) ∧
    Tendsto (fun t => mZ2 (rise c t) g g') atTop (𝓝 ((g^2 + g'^2)/4)) ∧
    Tendsto (fun t => mW2 (fall c b t) g) atTop (𝓝 0) ∧
    Tendsto (fun t => mZ2 (fall c b t) g g') atTop (𝓝 0) := by
  refine ⟨?_,?_,?_,?_⟩
  · simpa [mW2] using (((rise_limit hc).pow 2).mul_const (g^2)).div_const 4
  · simpa [mZ2] using (((rise_limit hc).pow 2).mul_const (g^2 + g'^2)).div_const 4
  · simpa [mW2] using (((fall_limit hc b).pow 2).mul_const (g^2)).div_const 4
  · simpa [mZ2] using (((fall_limit hc b).pow 2).mul_const (g^2 + g'^2)).div_const 4

open MassWork

variable {w : Pair} {k : ℝ} {m d : ℝ → ℝ}

/-- Energy in proper mass units, less the momentum in the same units. -/
def margin (w : Pair) (k : ℝ) (a m : ℝ → ℝ) (t : ℝ) :=
  X w t + k / (a t*m t) * (Z w t - 1)

/-- The phase terms cancel in the derivative. Growth of the conformal
mass, even for a decreasing proper mass, gives a one-sided estimate. -/
theorem margin_rate (ha : 0 < a t) (hm : 0 < m t)
    (da : HasDerivAt a (u t) t) (dm : HasDerivAt m (d t) t)
    (e : Evolves w (k/a t) (m t) t) :
    HasDerivAt (margin w k a m)
      (k*(u t*m t+a t*d t)*(1-Z w t)/(a t*m t)^2) t := by
  obtain ⟨_,dx,_,dz⟩ := MassWork.moments e
  have dp := (hasDerivAt_const t k).div (da.mul dm) (mul_pos ha hm).ne'
  refine (dx.add (dp.mul (dz.sub_const 1))).congr_deriv ?_
  simp only [Pi.mul_apply,Pi.div_apply]
  field_simp
  ring

/-- For any normalized evolving pair with a positive initial margin, a
positive nondecreasing, unbounded conformal mass gives cold dilution in
proper mass units. No instantaneous eigenstate or constant mass is required. -/
theorem cold (ha : ∀ t, 0 < a t) (da : ∀ t, HasDerivAt a (u t) t)
    (hm : ∀ t, s ≤ t → 0 < m t) (dm : ∀ t, HasDerivAt m (d t) t)
    (up : ∀ t, s ≤ t → 0 ≤ u t*m t + a t*d t)
    (growth : Tendsto (fun t => a t*m t) atTop atTop) (hk : 0 ≤ k)
    (e : ∀ t, Evolves w (k/a t) (m t) t) (unit : N w s = 1)
    (initial : k/a s < MassWork.energy w k a m s) :
    ∃ L : ℝ, 0 < L ∧ L ≤ 1 ∧
      Tendsto (fun t => a t^3 * density w k a m t / m t) atTop (𝓝 L) ∧
      Tendsto (fun t => pressure w k a t / density w k a m t) atTop (𝓝 0) := by
  have bounds (t : ℝ) : X w t ≤ 1 ∧ -1 ≤ Z w t ∧ Z w t ≤ 1 := by
    have n := (norm_constant (p := fun t => k/a t) (m := m) e t s).trans unit
    have h := sphere w t
    rw [n] at h
    refine ⟨?_,?_,?_⟩ <;> nlinarith [sq_nonneg (X w t),sq_nonneg (Y w t),sq_nonneg (Z w t)]
  let q (t : ℝ) := k / (a t*m t)
  let f := margin w k a m
  have df (t : ℝ) (ht : s ≤ t) := margin_rate (ha t) (hm t ht) (da t) (dm t) (e t)
  have mono : MonotoneOn f (Set.Ici s) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici s)
      (fun t h => (df t h).continuousAt.continuousWithinAt)
      (fun t h => (df t (interior_subset h)).differentiableAt.differentiableWithinAt) ?_
    intro t h
    rw [show deriv f t = _ from (df t (interior_subset h)).deriv]
    exact div_nonneg (mul_nonneg (mul_nonneg hk (up t (interior_subset h)))
      (sub_nonneg.mpr (bounds t).2.2)) (sq_nonneg _)
  let F (t : ℝ) := f (max s t)
  have mon : Monotone F := fun _ _ h =>
    mono (le_max_left _ _) (le_max_left _ _) (max_le_max_left s h)
  have upper (t : ℝ) : F t ≤ 1 := by
    have ht := hm (max s t) (le_max_left _ _)
    have hr := ha (max s t)
    exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
      (div_nonneg hk (mul_pos hr ht).le) (sub_nonpos.mpr (bounds _).2.2))).trans (bounds _).1
  have b : BddAbove (Set.range F) := ⟨1,by rintro _ ⟨t,rfl⟩; exact upper t⟩
  let L := ⨆ t, F t
  have positive : 0 < L := by
    refine lt_of_lt_of_le ?_ (le_ciSup b s)
    have ms := hm s le_rfl
    have hs := ha s
    have rel : F s * m s = MassWork.energy w k a m s - k/a s := by
      simp only [F,max_self,f,margin,MassWork.energy]
      field_simp
      ring
    exact pos_of_mul_pos_left (rel.symm ▸ sub_pos.mpr initial) ms.le
  have ql : Tendsto q atTop (𝓝 0) := growth.const_div_atTop k
  have fl : Tendsto f atTop (𝓝 L) := by
    apply (tendsto_atTop_ciSup mon b).congr'
    filter_upwards [eventually_ge_atTop s] with t h
    simp only [F,max_eq_right h]
  let E (t : ℝ) := a t^3 * density w k a m t / m t
  have el : Tendsto E atTop (𝓝 L) := by
    have lim := fl.add ql
    rw [add_zero] at lim
    apply lim.congr'
    filter_upwards [eventually_ge_atTop s] with t h
    have := hm t h
    have := ha t
    simp only [f,margin,q,E,density,MassWork.energy]
    field_simp
    ring
  have zl : Tendsto (fun t => q t * Z w t) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun t => -q t) (h := q)
      (by simpa using ql.neg) ql ?_ ?_
    · filter_upwards [eventually_ge_atTop s] with t h
      have qt : 0 ≤ q t := div_nonneg hk (mul_pos (ha t) (hm t h)).le
      simpa using mul_le_mul_of_nonneg_left (bounds t).2.1 qt
    · filter_upwards [eventually_ge_atTop s] with t h
      have qt : 0 ≤ q t := div_nonneg hk (mul_pos (ha t) (hm t h)).le
      simpa using mul_le_mul_of_nonneg_left (bounds t).2.2 qt
  refine ⟨L,positive,ciSup_le upper,el,?_⟩
  have lim := (zl.div el positive.ne').div_const 3
  rw [zero_div,zero_div] at lim
  apply lim.congr'
  filter_upwards [eventually_ge_atTop s] with t h
  have := hm t h
  have := ha t
  simp only [Pi.div_apply,q,E,pressure]
  field_simp

/-- On the rising trajectory a positive Yukawa coupling gives a positive
proper mass limit. The test pair then has positive limiting comoving energy
and vanishing pressure fraction under the indicated initial energy margin. -/
theorem rising_cold {c g : ℝ} (hc : 0 < c) (hg : 0 < g) (hs : 0 < s) (hk : 0 ≤ k)
    (e : ∀ t, Evolves w (k/radius c t) (g * rise c t) t) (unit : N w s = 1)
    (initial : k/radius c s < MassWork.energy w k (radius c) (fun t => g * rise c t) s) :
    let μ := fun t => g * rise c t
    Tendsto μ atTop (𝓝 g) ∧ ∃ L : ℝ, 0 < L ∧ L ≤ g ∧
      Tendsto (fun t => radius c t^3 * density w k (radius c) μ t) atTop (𝓝 L) ∧
      Tendsto (fun t => pressure w k (radius c) t / density w k (radius c) μ t) atTop (𝓝 0) := by
  intro μ
  have ml : Tendsto μ atTop (𝓝 g) := by simpa [μ] using (rise_limit hc).const_mul g
  have hm (t : ℝ) (ht : s ≤ t) : 0 < μ t := by
    have := hs.trans_le ht
    have := pos c t
    unfold μ rise
    positivity
  have dm (t : ℝ) : HasDerivAt μ (g * rising c t) t := (persistent c t).field.const_mul g
  have grow : Tendsto (fun t => radius c t * μ t) atTop atTop := by
    apply ((tendsto_id.const_mul_atTop hc).const_mul_atTop hg).congr'
    exact Eventually.of_forall fun t => by
      have := pos c t
      simp only [id_eq,μ,rise]
      field_simp
  have up (t : ℝ) (ht : s ≤ t) :
      0 ≤ speed c t * μ t + radius c t * (g * rising c t) := by
    have := hm t ht
    have := hs.trans_le ht
    have := pos c t
    unfold speed rising
    positivity
  obtain ⟨L,p,b,el,pl⟩ := cold (pos c) (rate c) hm dm up grow hk e unit initial
  refine ⟨ml,L*g,mul_pos p hg,by nlinarith,?_,pl⟩
  apply (el.mul ml).congr'
  filter_upwards [eventually_ge_atTop s] with t ht
  exact div_mul_cancel₀ _ (hm t ht).ne'

/-- In contrast the scaled prescription keeps conformal mass constant.
The a⁴ identity holds for arbitrary phases and amplitudes. -/
theorem radiation (c b g : ℝ) (matchSq : b^2 = c^2 + 1/4)
    (e : ∀ t, Evolves w (k/radius c t) (g * fall c b t) t) (s t : ℝ) :
    let μ := fun r => g * fall c b r
    radius c s^4 * density w k (radius c) μ s =
      radius c t^4 * density w k (radius c) μ t := by
  intro μ
  have dm (r : ℝ) : HasDerivAt μ (g * falling c b r) r :=
    (diluting c b r matchSq).field.const_mul g
  refine MassWork.radiation (pos c) (rate c) dm ?_ e s t
  intro r
  have := pos c r
  unfold speed μ fall falling
  field_simp
  ring

/-- A phase for momentum 3/2 and conformal mass 2 on the new geometry. -/
def phase (c t : ℝ) := (5/2)/c * Real.log (c*t + radius c t)

theorem phase_rate {c : ℝ} (hc : 0 < c) (t : ℝ) :
    HasDerivAt (phase c) (5/2 / radius c t) t := by
  have hr := pos c t
  have hl : 0 < c*t + radius c t := by nlinarith [square c t]
  have d := (((hasDerivAt_id' t).const_mul c).add (rate c t)).log hl.ne'
  refine (d.const_mul _).congr_deriv ?_
  simp only [speed,Pi.add_apply]
  field_simp
  ring

def re (c t : ℝ) := Real.cos (phase c t) / Real.sqrt 5
def im (c t : ℝ) := -Real.sin (phase c t) / Real.sqrt 5
def state (c : ℝ) : Pair := ⟨fun t => 2 * re c t, fun t => 2 * im c t, re c, im c⟩

theorem moments (c t : ℝ) :
    N (state c) t = 1 ∧ X (state c) t = 4/5 ∧ Z (state c) t = 3/5 := by
  have h : re c t ^ 2 + im c t ^ 2 = 1/5 := by
    rw [re,im,div_pow,div_pow,neg_sq,Real.sq_sqrt (by norm_num),← add_div,
      Real.cos_sq_add_sin_sq]
  simp only [N,X,Z,state]
  refine ⟨?_,?_,?_⟩ <;> linarith

theorem evolves {c : ℝ} (hc : 0 < c) (t : ℝ) :
    Evolves (state c) (3/2/radius c t) (2/radius c t) t := by
  have dp := phase_rate hc t
  have dr : HasDerivAt (re c) ((5/2/radius c t) * im c t) t := by
    refine (dp.cos.div_const _).congr_deriv ?_
    unfold im
    ring
  have di : HasDerivAt (im c) (-(5/2/radius c t) * re c t) t := by
    refine (dp.sin.neg.div_const _).congr_deriv ?_
    unfold re
    ring
  refine ⟨(dr.const_mul 2).congr_deriv ?_,(di.const_mul 2).congr_deriv ?_,
    dr.congr_deriv ?_,di.congr_deriv ?_⟩ <;> simp only [state] <;> ring

/-- An explicit moving scalar with an evolving, normalized test pair.
The proper mass is positive at every finite time but tends to zero.
Comoving energy redshifts even though the conformal gap is nonzero. -/
theorem counterexample {c b : ℝ} (hc : 0 < c) (hb : 0 < b)
    (matchSq : b^2 = c^2 + 1/4) :
    let μ := fun t => 2/b * fall c b t
    Tendsto (radius c) atTop atTop ∧ Tendsto μ atTop (𝓝 0) ∧
    ∀ t, Motion (radius c) (speed c) (scaled (radius c)) (fall c b) (falling c b) t ∧
      0 < μ t ∧ radius c t * μ t = 2 ∧ N (state c) t = 1 ∧
      Evolves (state c) (3/2/radius c t) (μ t) t ∧
      radius c t^4 * density (state c) (3/2) (radius c) μ t = 5/2 := by
  intro μ
  have eq (t : ℝ) : μ t = 2 / radius c t := by
    unfold μ fall
    field_simp
  refine ⟨large hc,by simpa [μ] using (fall_limit hc b).const_mul (2/b),?_⟩
  intro t
  have hr := pos c t
  refine ⟨diluting c b t matchSq,by rw [eq]; positivity,by rw [eq]; field_simp,
    (moments c t).1,by rw [eq]; exact evolves hc t,?_⟩
  rw [density,MassWork.energy,eq,(moments c t).2.1,(moments c t).2.2]
  field_simp
  ring

/-- Mean value on unit intervals gives a cofinal sequence of small
derivatives for a converging field. -/
private theorem small {f f' : ℝ → ℝ} {L : ℝ} (df : ∀ t, HasDerivAt f (f' t) t)
    (lim : Tendsto f atTop (𝓝 L)) :
    ∃ r : ℝ → ℝ, Tendsto r atTop atTop ∧ Tendsto (f' ∘ r) atTop (𝓝 0) := by
  have h (t : ℝ) := exists_hasDerivAt_eq_slope f f' (show t < t+1 by linarith)
    (fun x _ => (df x).continuousAt.continuousWithinAt) (fun x _ => df x)
  choose r hr eq using h
  refine ⟨r,tendsto_atTop_mono (fun t => (hr t).1.le) tendsto_id,?_⟩
  have e := (lim.comp (tendsto_atTop_add_const_right atTop 1 tendsto_id)).sub lim
  rw [sub_self] at e
  exact e.congr' (Eventually.of_forall fun t => by simp [eq])

/-- For any all-time fixed-potential history expanding from s onward,
if the field and expansion rate have finite limits, the field comes to
rest. Below the initial barrier only a unit absolute limit is possible.
Neither convergence of the velocity nor static tracking is assumed. -/
theorem selection {L H : ℝ} (sol : ∀ r, Motion a u fixed φ v r)
    (expands : ∀ r, s ≤ r → 0 ≤ u r) (low : energy a φ v s < 1/4)
    (big : Tendsto a atTop atTop) (rateLimit : Tendsto (fun t => u t/a t) atTop (𝓝 H))
    (settles : Tendsto φ atTop (𝓝 L)) :
    Tendsto v atTop (𝓝 0) ∧ L^2 = 1 := by
  have dec := energy_down (fun t _ => sol t) expands
  let F (t : ℝ) := energy a φ v (max s t)
  have anti : Antitone F := fun _ _ h =>
    dec (le_max_left _ _) (le_max_left _ _) (max_le_max_left s h)
  have bounded : BddBelow (Set.range F) := by
    refine ⟨0,?_⟩
    rintro _ ⟨t,rfl⟩
    unfold F energy MassScale.shift
    positivity
  let E := ⨅ t, F t
  have el : Tendsto (energy a φ v) atTop (𝓝 E) := by
    apply (tendsto_atTop_ciInf anti bounded).congr'
    filter_upwards [eventually_ge_atTop s] with t ht
    simp only [F,max_eq_right ht]
  have sh : Tendsto (fun t => MassScale.shift (a t)) atTop (𝓝 0) :=
    ((tendsto_pow_atTop (n := 2) (by decide)).comp big).const_div_atTop _
  let K := (E - (L^2 - 1)^2/4 - 0*L^2/2)*2
  have kl : Tendsto (fun t => v t^2) atTop (𝓝 K) := by
    apply (((el.sub ((((settles.pow 2).sub_const 1).pow 2).div_const 4)).sub
      ((sh.mul (settles.pow 2)).div_const 2)).mul_const 2).congr'
    exact Eventually.of_forall fun t => by simp only [energy]; ring
  obtain ⟨r,largeR,vl⟩ := small (fun t => (sol t).field) settles
  have k0 : K = 0 := by
    simpa using tendsto_nhds_unique (kl.comp largeR) (vl.pow 2)
  rw [k0] at kl
  have rest : Tendsto v atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero v).mpr
    simpa [Function.comp_def,Real.sqrt_sq_eq_abs] using kl.sqrt
  obtain ⟨q,largeQ,al⟩ := small (fun t => (sol t).velocity) rest
  have a0 := tendsto_nhds_unique
    ((((rateLimit.const_mul (-3)).mul rest).sub
      ((((settles.pow 2).sub_const 1).add sh).mul settles)).comp largeQ) al
  obtain ⟨δ,p,b⟩ := trapped (fun t _ => sol t) expands low
  have l : δ ≤ L^2 := ge_of_tendsto (settles.pow 2)
    ((eventually_ge_atTop s).mono fun t ht => (b t ht).1)
  have nz : L ≠ 0 := by intro e; rw [e] at l; linarith
  simp [nz] at a0
  exact ⟨rest,by linarith⟩

/-- Persistence in this model means a lower bound or a nonzero limit.
An exactly constant nonzero field is incompatible with a change of
radius for the original potential. -/
theorem no_constant {q : ℝ} (sol : ∀ r, Motion a u fixed (fun _ => q) v r)
    (changeRadius : a s < a t) : q = 0 := by
  have zero : v = fun _ => 0 :=
    funext fun r => (sol r).field.unique (hasDerivAt_const r q)
  subst v
  by_contra nz
  have force (r : ℝ) : q^2 - 1 + MassScale.shift (a r) = 0 := by
    have d := (sol r).velocity.unique (hasDerivAt_const r (0:ℝ))
    simpa [fixed,nz] using d
  have p := (sol s).pos
  have lt : MassScale.shift (a t) < MassScale.shift (a s) :=
    div_lt_div_of_pos_left (by norm_num) (by positivity) (by nlinarith)
  linarith [force s,force t]

theorem selected_masses {L H : ℝ} (sol : ∀ r, Motion a u fixed φ v r)
    (expands : ∀ r, s ≤ r → 0 ≤ u r) (low : energy a φ v s < 1/4)
    (big : Tendsto a atTop atTop) (rateLimit : Tendsto (fun t => u t/a t) atTop (𝓝 H))
    (settles : Tendsto φ atTop (𝓝 L)) (g g' : ℝ) :
    Tendsto (fun t => mW2 (φ t) g) atTop (𝓝 (g^2/4)) ∧
    Tendsto (fun t => mZ2 (φ t) g g') atTop (𝓝 ((g^2 + g'^2)/4)) := by
  have norm := (selection sol expands low big rateLimit settles).2
  have z := settles.pow 2
  rw [norm] at z
  exact ⟨by simpa [mW2] using (z.mul_const (g^2)).div_const 4,
    by simpa [mZ2] using (z.mul_const (g^2 + g'^2)).div_const 4⟩

end
end Physics.PersistentMass
