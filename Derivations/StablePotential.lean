module

public import Derivations.BeatCalibration

@[expose] public section

/-! The two closed solutions only sample the potential in x² < 6.
A cubic in the positive part of x² − 6 supplies a family of globally C²
extensions with a quadratic lower bound. Dynamical stability of
the trajectories remains a separate question. -/
namespace Physics.StablePotential
noncomputable section
open Filter Topology
set_option maxHeartbeats 1200000

/-- The coefficient one gives one explicit completion. -/
def potential (c x : ℝ) := MassCosmos.potential x + c * (max (x^2 - 6) 0)^3

private theorem positivePower (n : ℕ) (hn : 0 < n) (x : ℝ) :
    HasDerivAt (fun y : ℝ => (max y 0)^(n+1)) (((n:ℝ)+1) * (max x 0)^n) x := by
  have d (y : ℝ) : HasDerivAt (fun z : ℝ => z^(n+1)) (((n:ℝ)+1)*y^n) y := by
    exact ((hasDerivAt_id' y).pow (n+1)).congr_deriv (by simp)
  rcases lt_trichotomy x 0 with h|rfl|h
  · rw [max_eq_right h.le,zero_pow hn.ne',mul_zero]
    exact (hasDerivAt_const x ((0:ℝ)^(n+1))).congr_of_eventuallyEq
      ((gt_mem_nhds h).mono fun y hy => by dsimp only; rw [max_eq_right (le_of_lt hy)])
  · rw [max_self,zero_pow hn.ne',mul_zero]
    have l : HasDerivWithinAt (fun y : ℝ => (max y 0)^(n+1)) 0 (Set.Iic 0) 0 :=
      (hasDerivAt_const 0 ((0:ℝ)^(n+1))).hasDerivWithinAt.congr
        (fun y hy => by rw [max_eq_right hy]) (by rw [max_self])
    have r : HasDerivWithinAt (fun y : ℝ => (max y 0)^(n+1)) 0 (Set.Ici 0) 0 :=
      ((d 0).congr_deriv (by rw [zero_pow hn.ne',mul_zero])).hasDerivWithinAt.congr
        (fun y hy => by rw [max_eq_left hy]) (by rw [max_self])
    simpa only [Set.Iic_union_Ici,hasDerivWithinAt_univ] using l.union r
  · rw [max_eq_left h.le]
    exact (d x).congr_of_eventuallyEq
      ((lt_mem_nhds h).mono fun y hy => by dsimp only; rw [max_eq_left (le_of_lt hy)])

private theorem smoothCube : ContDiff ℝ 2 (fun y : ℝ => (max y 0)^3) := by
  have sq : ContDiff ℝ 1 (fun y : ℝ => (max y 0)^2) := by
    have d := positivePower 1 (by decide)
    refine contDiff_one_iff_deriv.mpr ⟨fun x => (d x).differentiableAt,?_⟩
    rw [show deriv (fun y : ℝ => (max y 0)^2) = _ from funext fun x => (d x).deriv]
    fun_prop
  have d := positivePower 2 (by decide)
  refine (contDiff_succ_iff_deriv (n := 1)).mpr ⟨fun x => (d x).differentiableAt,by simp,?_⟩
  rw [show deriv (fun y : ℝ => (max y 0)^3) = _ from funext fun x => (d x).deriv]
  exact contDiff_const.mul sq

theorem smooth (c : ℝ) : ContDiff ℝ 2 (potential c) := by
  have p : ContDiff ℝ 2 MassCosmos.potential := by unfold MassCosmos.potential; fun_prop
  exact p.add (contDiff_const.mul (smoothCube.comp
    (show ContDiff ℝ 2 (fun x : ℝ => x^2 - 6) by fun_prop)))

/-- Below the cutoff this holds even for negative c. Above it, c ≥ 1
is a sufficient condition. -/
theorem lower {c : ℝ} (hc : 1 ≤ c) (x : ℝ) : x^2 / 2 ≤ potential c x := by
  unfold potential MassCosmos.potential
  rcases le_total (x^2 - 6) 0 with h|h
  · rw [max_eq_right h]
    nlinarith [mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg x),sq_nonneg x]
  rw [max_eq_left h]
  generalize hx : x^2 - 6 = y at *
  have coef := le_mul_of_one_le_left (pow_nonneg h 3) hc
  rw [show x^4 = (x^2)^2 by ring,show x^2 = y + 6 by linarith]
  rcases le_total y 1 with e|e
  · nlinarith [pow_nonneg h 3]
  · nlinarith [mul_nonneg h (sub_nonneg.mpr e),mul_nonneg (sq_nonneg y) (sub_nonneg.mpr e)]

theorem minimum {c : ℝ} (hc : 1 ≤ c) :
    BddBelow (Set.range (potential c)) ∧ IsMinOn (potential c) Set.univ 0 ∧
    ∀ x, potential c x = 0 ↔ x = 0 := by
  have zero : potential c 0 = 0 := by norm_num [potential,MassCosmos.potential]
  have bound (x : ℝ) : 0 ≤ potential c x := le_trans (by positivity) (lower hc x)
  refine ⟨⟨0,?_⟩,?_,?_⟩
  · rintro _ ⟨x,rfl⟩
    exact bound x
  · intro x _
    exact zero.le.trans (bound x)
  intro x
  constructor
  · intro eq
    nlinarith [lower hc x,sq_nonneg x]
  · rintro rfl
    exact zero

theorem coercive {c : ℝ} (hc : 1 ≤ c) : Tendsto (potential c) (cocompact ℝ) atTop := by
  apply tendsto_atTop_mono (lower hc)
  have p : Tendsto (fun x : ℝ => x^2) atTop atTop := tendsto_pow_atTop (by decide)
  simpa [Function.comp_def,Real.norm_eq_abs] using
    (p.comp (tendsto_norm_cocompact_atTop (E := ℝ))).atTop_div_const (by norm_num : (0:ℝ) < 2)

theorem injective : Function.Injective potential := by
  intro c d eq
  have h := congrFun eq 3
  norm_num [potential] at h
  linarith

/-! ### Field ranges and agreement along both solutions -/

open MassGeometry (radius)
open BeatCalibration (φ b q a)

theorem field_bound (t : ℝ) : MassCosmos.field t ^ 2 ≤ 40/7 := by
  rw [MassCosmos.field,div_pow,div_le_iff₀ (pow_pos (MassGeometry.pos t) 2)]
  linarith [MassCosmos.first t,sq_nonneg (MassGeometry.speed t)]

private theorem amplitude : q^2 = 56/11*b := by
  apply mul_right_cancel₀ (pow_ne_zero 2 BeatCalibration.qp.ne')
  have h := BeatCalibration.balance.1
  rw [show 4/BeatCalibration.R = 2/5 * (10/BeatCalibration.R) by ring,
    ← BeatCalibration.balance.2.1] at h
  linarith

theorem beat_bound (t : ℝ) : φ t ^ 2 ≤ 56/11 := by
  rw [BeatCalibration.φ,div_pow,div_le_iff₀ (pow_pos (BeatCalibration.ap t) 2),amplitude]
  linarith [BeatCalibration.first t,sq_nonneg (BeatCalibration.v t)]

theorem inside (t : ℝ) : MassCosmos.field t ^ 2 < 6 ∧ φ t ^ 2 < 6 :=
  ⟨lt_of_le_of_lt (field_bound t) (by norm_num),lt_of_le_of_lt (beat_bound t) (by norm_num)⟩

/-- Equality on an open neighborhood includes equality of derivatives there. -/
theorem agrees (c : ℝ) {x : ℝ} (hx : x^2 < 6) :
    potential c =ᶠ[𝓝 x] MassCosmos.potential := by
  have near : ∀ᶠ y : ℝ in 𝓝 x, y ^ 2 < 6 :=
    (continuousAt_id.pow 2).eventually (gt_mem_nhds hx)
  exact near.mono fun y hy => by simp [potential,max_eq_right (sub_nonpos.mpr hy.le)]

private theorem quartic_deriv (x : ℝ) :
    HasDerivAt MassCosmos.potential (MassCosmos.force x) x := by
  refine (((hasDerivAt_id' x).pow 2).sub
    ((((hasDerivAt_id' x).pow 4).const_mul 11).div_const 160)).congr_deriv ?_
  unfold MassCosmos.force
  ring

/-- The correction introduces no additional stationary field values. -/
theorem stationary_iff {c : ℝ} (hc : 1 ≤ c) (x : ℝ) :
    deriv (potential c) x = 0 ↔ x = 0 := by
  let y := x^2 - 6
  have d : HasDerivAt (potential c) (x * (2 - 11*x^2/40 + 6*c*(max y 0)^2)) x := by
    have shift : HasDerivAt (fun z : ℝ => z^2 - 6) (2*x) x :=
      (((hasDerivAt_id' x).pow 2).sub_const 6).congr_deriv (by simp)
    have correction := ((positivePower 2 (by decide) y).comp x shift).const_mul c
    refine ((quartic_deriv x).add correction).congr_deriv ?_
    unfold MassCosmos.force
    push_cast
    ring
  have gt : 0 < 2 - 11*x^2/40 + 6*c*(max y 0)^2 := by
    have e : y = x^2 - 6 := rfl
    rcases le_total y 0 with h|h
    · rw [max_eq_right h]
      linarith
    rw [max_eq_left h]
    linarith [sq_nonneg (1-11*y/2),sq_nonneg y,
      le_mul_of_one_le_left (sq_nonneg y) hc]
  rw [d.deriv,mul_eq_zero,or_iff_left gt.ne']

private theorem second (c : ℝ) {x : ℝ} (hx : x^2 < 6) :
    deriv (deriv (potential c)) x = 2 - 33*x^2/40 := by
  rw [(agrees c hx).deriv.deriv_eq,
    show deriv MassCosmos.potential = MassCosmos.force from funext fun t => (quartic_deriv t).deriv]
  apply HasDerivAt.deriv
  refine (((hasDerivAt_id' x).const_mul 2).sub
    ((((hasDerivAt_id' x).pow 3).const_mul 11).div_const 40)).congr_deriv ?_
  ring

/-- In particular the negative second derivatives at the two bounces
persist despite the global lower bound. -/
theorem bounce_curvatures (c : ℝ) :
    deriv (deriv (potential c)) (MassCosmos.field 0) = -19/7 ∧
    deriv (deriv (potential c)) (φ 0) = -11/5 := by
  rw [second c (inside 0).1,second c (inside 0).2]
  have f : MassCosmos.field 0 ^ 2 = 40/7 := by
    rw [MassCosmos.field,radius,div_pow,Real.cosh_zero,mul_one,Real.sq_sqrt (by norm_num)]
    norm_num
  have g : φ 0 ^ 2 = 56/11 := by
    rw [φ,a,div_pow,Real.cosh_zero,mul_one,Real.sq_sqrt BeatCalibration.bp.le,
      div_eq_iff BeatCalibration.bp.ne']
    exact amplitude
  rw [f,g]
  constructor <;> norm_num

open FieldTheory.Cartan.FieldVacuum (curvature Point)
open FieldTheory.Vacuum FieldTheory.Vacuum.WeylBasis
open TraceResponse MassExchange

section Original
open MassCosmos (field velocity state spin clock force)
open MassGeometry (speed patch)

/-- Both parts of the stress agree for arbitrary constant weights. -/
theorem original_stress (c l r t : ℝ) :
    l * block state (3/2) 1 radius field t + r * scalar field velocity (potential c) t =
      MassCosmos.densitySum l r t ∧
    l * MassWork.pressure state (3/2) radius t +
      r * scalarPressure field velocity (potential c) t = MassCosmos.pressureSum l r t := by
  simp only [MassCosmos.densitySum,MassCosmos.pressureSum,scalar,scalarPressure,
    (agrees c (inside t).1).eq_of_nhds,and_self]

/-- The same geometric uniqueness test works for all these extensions. -/
theorem einstein_iff (c H l r : ℝ) :
    (∀ p : Point, response H (curvature patch.E patch.Γ p) =
      MassTrace.fluid 1
        (l * block state (3/2) 1 radius field (p 0) +
          r * scalar field velocity (potential c) (p 0))
        (l * MassWork.pressure state (3/2) radius (p 0) +
          r * scalarPressure field velocity (potential c) (p 0))) ↔
      H^2 = 1 ∧ l = 3/20 ∧ r = 3/20 := by
  simp only [(original_stress c l r _).1,(original_stress c l r _).2]
  exact MassCosmos.einstein H l r

/-- The solution with conformal mass 2 and the modified potential. -/
theorem original_joint (c : ℝ) :
    (∃ k, omega k = -(3/2) ∧ Dirac.Solves 2 (spin k) ∧
      MassWork.project k (spin k ∘ clock) = ⟨state.C,state.D,state.A,state.B⟩) ∧
    (∀ t, HasDerivAt clock (1/radius t) t ∧ MassWork.N state t = 1 ∧
      MassWork.Evolves state (3/2/radius t) (1*field t) t ∧
      HasDerivAt field (velocity t) t ∧
      HasDerivAt (potential c) (force (field t)) (field t) ∧
      Driven state radius velocity 1 (speed t) (force (field t)) t) ∧
    Single.regular patch ∧
    (∀ p : Point, response 1 (curvature patch.E patch.Γ p) =
      MassTrace.fluid 1
        (3/20 * block state (3/2) 1 radius field (p 0) +
          3/20 * scalar field velocity (potential c) (p 0))
        (3/20 * MassWork.pressure state (3/2) radius (p 0) +
          3/20 * scalarPressure field velocity (potential c) (p 0))) := by
  obtain ⟨spinor,flow,reg,_⟩ := MassCosmos.joint
  refine ⟨spinor,?_,reg,(einstein_iff c 1 _ _).mpr (by norm_num)⟩
  intro t
  obtain ⟨dc,n,e,df,dv,s⟩ := flow t
  exact ⟨dc,n,e,df,dv.congr_of_eventuallyEq (agrees c (inside t).1),s⟩

end Original

section Beat
open Foundation.Root BeatCalibration

theorem beat_stress (c t : ℝ) :
    scalar φ speed (potential c) t = scalar φ speed MassCosmos.potential t ∧
    scalarPressure φ speed (potential c) t = scalarPressure φ speed MassCosmos.potential t := by
  simp only [scalar,scalarPressure,(agrees c (inside t).2).eq_of_nhds,and_self]

/-- The same family keeps the signed beat match, scalar motion and
gravitational response with the recalibrated constants. -/
theorem beat_joint (c : ℝ) {L G : Type*} {S : Foundation.Root.Consequence L G}
    {y : (ℝ → Trial) × AllScales} (r : Entailment.run S y) (H : ℝ) :
    ∃ C ∈ (y.2.1 H).scalars, BeatMass.Records y.2 H C ∧
    ∃ k, omega k = -(3/2) ∧ SignedMass.Match C k μ ∧
      Dirac.Solves μ (spin k) ∧ Single.regular model.patch ∧
      (∀ t, HasDerivAt clock (1/a t) t ∧ MassWork.N (state k) t = 1 ∧
        MassWork.Evolves (state k) (omega k/a t) (g*φ t) t ∧
        HasDerivAt φ (speed t) t ∧
        HasDerivAt (potential c) (MassCosmos.force (φ t)) (φ t) ∧
        Driven (state k) a speed g (v t) (MassCosmos.force (φ t)) t) ∧
      ∀ p : Point, response 1 (curvature model.patch.E model.patch.Γ p) =
        MassTrace.fluid κ (block (state k) (omega k) g a φ (p 0) +
          MassExchange.scalar φ speed (potential c) (p 0))
          (MassWork.pressure (state k) (omega k) a (p 0) +
            scalarPressure φ speed (potential c) (p 0)) := by
  obtain ⟨C,hc,obs,k,hk,m,d,reg,flow,eq⟩ := BeatCalibration.joint r H
  refine ⟨C,hc,obs,k,hk,m,d,reg,?_,?_⟩
  · intro t
    obtain ⟨dc,n,e,df,dv,s⟩ := flow t
    exact ⟨dc,n,e,df,dv.congr_of_eventuallyEq (agrees c (inside t).2),s⟩
  · intro p
    rw [(beat_stress c _).1,(beat_stress c _).2]
    exact eq p

end Beat

/-! ### Distinct completions and analytic rigidity -/

theorem infinitely_many : (potential '' Set.Ici 1).Infinite :=
  (Set.Ici_infinite (1:ℝ)).image injective.injOn

/-- Only the potential values along one trajectory need to be fixed. -/
def Matches (W : ℝ → ℝ) : Prop :=
  (∀ t, W (MassCosmos.field t) = MassCosmos.potential (MassCosmos.field t)) ∨
  (∀ t, W (φ t) = MassCosmos.potential (φ t))

private theorem local_match {W f : ℝ → ℝ} (hc : Continuous f) (drop : f 1 < f 0)
    (h : ∀ t, W (f t) = MassCosmos.potential (f t)) :
    ∃ x, W =ᶠ[𝓝 x] MassCosmos.potential := by
  obtain ⟨x,hx,hy⟩ := exists_between drop
  refine ⟨x,?_⟩
  filter_upwards [lt_mem_nhds hx,gt_mem_nhds hy] with y lo hi
  obtain ⟨t,_,rfl⟩ := intermediate_value_Icc' (zero_le_one : (0:ℝ) ≤ 1)
    hc.continuousOn (show y ∈ Set.Icc (f 1) (f 0) from ⟨lo.le,hi.le⟩)
  exact h t

theorem analytic_rigidity {W : ℝ → ℝ} (an : AnalyticOnNhd ℝ W Set.univ)
    (h : Matches W) : W = MassCosmos.potential := by
  have some_interval : ∃ x, W =ᶠ[𝓝 x] MassCosmos.potential := by
    have cosh : Real.cosh 0 < Real.cosh 1 := by
      rw [Real.cosh_zero,Real.one_lt_cosh]
      norm_num
    rcases h with original|beat
    · apply local_match _ _ original
      · exact continuous_iff_continuousAt.mpr fun t => (MassCosmos.equations t).1.continuousAt
      · exact div_lt_div_of_pos_left (by norm_num : (0:ℝ) < 2) (MassGeometry.pos 0)
          (mul_lt_mul_of_pos_left cosh (by positivity))
    · apply local_match _ _ beat
      · exact continuous_iff_continuousAt.mpr fun t => (BeatCalibration.dφ t).continuousAt
      · exact div_lt_div_of_pos_left BeatCalibration.qp (BeatCalibration.ap 0)
          (mul_lt_mul_of_pos_left cosh (Real.sqrt_pos.mpr BeatCalibration.bp))
  obtain ⟨x,hx⟩ := some_interval
  have quartic : AnalyticOnNhd ℝ MassCosmos.potential Set.univ := by
    intro y _
    exact (analyticAt_id.pow 2).sub ((analyticAt_const.mul (analyticAt_id.pow 4)).div_const)
  exact funext fun y => an.eqOn_of_preconnected_of_eventuallyEq quartic
    isPreconnected_univ (Set.mem_univ x) hx (Set.mem_univ y)

theorem analytic_unbounded {W : ℝ → ℝ} (an : AnalyticOnNhd ℝ W Set.univ)
    (h : Matches W) : ¬ BddBelow (Set.range W) := by
  rw [analytic_rigidity an h]
  rintro ⟨m,bound⟩
  obtain ⟨x,hx⟩ := ((tendsto_pow_atTop (by decide : 2 ≠ 0)).eventually
    (eventually_gt_atTop (max 30 (-m)))).exists
  obtain ⟨large,above⟩ := max_lt_iff.mp hx
  have low : m ≤ MassCosmos.potential x := bound ⟨x,rfl⟩
  unfold MassCosmos.potential at low
  nlinarith [mul_le_mul_of_nonneg_left large.le (sq_nonneg x)]

theorem polynomial_unbounded (p : Polynomial ℝ) (h : Matches (fun x => p.eval x)) :
    ¬ BddBelow (Set.range (fun x => p.eval x)) := by
  refine analytic_unbounded ?_ h
  intro x _
  clear h
  induction p using Polynomial.induction_on' with
  | add p q ih jh =>
    simp only [Polynomial.eval_add]
    exact ih.add jh
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact analyticAt_const.mul (analyticAt_id.pow n)

end
end Physics.StablePotential
