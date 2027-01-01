module

public import Derivations.BeatCalibration
public import Derivations.MassClock

@[expose] public section

/-!
# Fixed spectral species on a common radius

A retained covariance fixes a positive conformal Dirac mass. Suppose a
nonzero solution is read on a differentiable clock, initially arbitrary for
each species. Require the projected first-order equations with physical
momentum ω/a on a common background. Then both the clock rate and the proper
mass are forced by the measured amplitudes and their first derivatives.

This uses full complex amplitudes in a fixed frame, including phase. A
choice of momentum law and a single fixed conformal species along a history
are inputs to the comparison. The run itself supplies the spectrum and the
strong solutions. No spatial force law or backreaction is inferred.
-/
namespace Physics.SpectralRatios
noncomputable section
open MassWork Foundation.Root
open FieldTheory.Vacuum FieldTheory.Vacuum.WeylBasis FieldTheory.Vacuum.ConcreteWeyl
open FieldTheory.Vacuum.Evolution
set_option maxHeartbeats 1300000

def momentumJet (w : Pair) (t : ℝ) :=
  w.B t * deriv w.A t - w.A t * deriv w.B t - w.D t * deriv w.C t + w.C t * deriv w.D t

def massJet (w : Pair) (t : ℝ) :=
  w.D t * deriv w.A t - w.C t * deriv w.B t + w.B t * deriv w.C t - w.A t * deriv w.D t

variable {w : Pair} {p m t μ ν : ℝ} {f : ℝ → Spinor × Spinor}
  {η ξ a M B : ℝ → ℝ}

/-- Two orthogonal directions in the first derivative of the four real
amplitudes have common squared length N. No division by a chiral component. -/
theorem recover (h : Evolves w p m t) :
    momentumJet w t = p * N w t ∧ massJet w t = m * N w t := by
  unfold momentumJet massJet N
  rw [h.leftRe.deriv,h.leftIm.deriv,h.rightRe.deriv,h.rightIm.deriv]
  constructor <;> ring

theorem identify {p' m' : ℝ} (nz : N w t ≠ 0) (h : Evolves w p m t)
    (g : Evolves w p' m' t) : p = p' ∧ m = m' :=
  ⟨mul_right_cancel₀ nz ((recover h).1.symm.trans (recover g).1),
    mul_right_cancel₀ nz ((recover h).2.symm.trans (recover g).2)⟩

private theorem total (x : Spinor) (orth : ∀ k, inner ℂ (coreMode k) x = 0) : x = 0 := by
  have h := LinearMap.ext_on coreMode_span (f := innerₛₗ ℂ x) (g := 0) (by
    rintro _ ⟨k,rfl⟩
    exact (inner_eq_zero_symm (𝕜 := ℂ) (E := Spinor)).mp (orth k))
  exact inner_self_eq_zero.mp (LinearMap.congr_fun h _)

/-- Completeness and norm conservation prevent a nonzero solution from
losing every projected mode at the time of observation. -/
theorem occupied (sol : Dirac.Solves μ f) (nz : f 0 ≠ 0) (η : ℝ → ℝ) (t : ℝ) :
    ∃ k, N (project k (f ∘ η)) t ≠ 0 := by
  by_contra! empty
  have vanish (k : Mode) :
      inner ℂ (coreMode k) (f (η t)).1 = 0 ∧ inner ℂ (coreMode k) (f (η t)).2 = 0 := by
    have h := empty k
    simp only [N,project,Function.comp_apply] at h
    constructor <;> apply Complex.ext <;> simp only [Complex.zero_re,Complex.zero_im] <;> nlinarith
  have c := Dirac.conserved sol (η t)
  rw [total _ (fun k => (vanish k).1),total _ (fun k => (vanish k).2),norm_zero] at c
  apply nz
  exact Prod.ext (norm_eq_zero.mp (by nlinarith [sq_nonneg ‖(f 0).2‖]))
    (norm_eq_zero.mp (by nlinarith [sq_nonneg ‖(f 0).1‖]))

/-- A single occupied mode suffices at this instant. -/
theorem local_reading (sol : Dirac.Solves μ f) (d : DifferentiableAt ℝ η t)
    (k : Mode) (nz : N (project k (f ∘ η)) t ≠ 0)
    (physical : Evolves (project k (f ∘ η)) (omega k / a t) m t) :
    HasDerivAt η (1/a t) t ∧ m = μ/a t := by
  have e := MassWork.projected k ((sol (η t)).scomp t d.hasDerivAt)
  obtain ⟨p,q⟩ := identify nz e physical
  have rate : deriv η t = 1/a t := by
    apply mul_right_cancel₀ (frequency_nonzero k)
    rw [p,one_div,inv_mul_eq_div]
  exact ⟨d.hasDerivAt.congr_deriv rate,by rw [← q,rate,one_div,inv_mul_eq_div]⟩

/-- The observable comparison. The time change is allowed to depend on the
species and no value of its derivative is assumed. -/
def Physical (f : ℝ → Spinor × Spinor) (η a M : ℝ → ℝ) :=
  ∀ k t, Evolves (project k (f ∘ η)) (omega k / a t) (M t) t

theorem clock_iff (sol : Dirac.Solves μ f) (nz : f 0 ≠ 0) (d : Differentiable ℝ η) :
    Physical f η a M ↔ (∀ t, HasDerivAt η (1/a t) t) ∧ M = fun t => μ/a t := by
  constructor
  · intro h
    have key (t : ℝ) : HasDerivAt η (1/a t) t ∧ M t = μ/a t := by
      obtain ⟨k,hk⟩ := occupied sol nz η t
      exact local_reading sol (d t) k hk (h k t)
    exact ⟨fun t => (key t).1,funext fun t => (key t).2⟩
  · rintro ⟨clock,rfl⟩ k t
    simpa only [one_div,inv_mul_eq_div] using MassWork.projected k ((sol (η t)).scomp t (clock t))

/-- Existence of a nonzero realization on one clock, with no preferred
choice of initial data. -/
def Realizes (μ : ℝ) (η a M : ℝ → ℝ) : Prop :=
  Differentiable ℝ η ∧ ∃ f, Dirac.Solves μ f ∧ f 0 ≠ 0 ∧ Physical f η a M

theorem realizes_iff :
    Realizes μ η a M ↔ (∀ t, HasDerivAt η (1/a t) t) ∧ M = fun t => μ/a t := by
  constructor
  · rintro ⟨d,f,sol,nz,h⟩
    exact (clock_iff sol nz d).mp h
  · rintro h
    obtain ⟨k,_⟩ := Frequency.attained 0
    obtain ⟨f,⟨init,sol⟩,_⟩ := Dirac.wellPosed (Dirac.free Mass.facts μ) (coreMode k,0)
    have nz : f 0 ≠ 0 := by
      rw [init]
      exact fun e => orthonormal_coreMode.ne_zero k (congrArg Prod.fst e)
    have d (t : ℝ) := (h.1 t).differentiableAt
    exact ⟨d,f,sol,nz,(clock_iff sol nz d).mpr h⟩

theorem shared (ha : ∀ t, 0 < a t) (hν : 0 < ν)
    (first : Realizes μ η a M) (second : Realizes ν ξ a B) :
    (∀ t, η t - ξ t = η 0 - ξ 0) ∧ ∀ t, M t / B t = μ / ν := by
  obtain ⟨d,rfl⟩ := realizes_iff.mp first
  obtain ⟨e,rfl⟩ := realizes_iff.mp second
  have zero (t : ℝ) : HasDerivAt (fun s => η s - ξ s) 0 t := by
    simpa only [sub_self] using (d t).fun_sub (e t)
  refine ⟨fun t => is_const_of_deriv_eq_zero (fun s => (zero s).differentiableAt)
    (fun s => (zero s).deriv) t 0, fun t => ?_⟩
  have := ha t
  field_simp

open Single Equilibrium.Round

universe u v
variable {L : Type u} {G : Type v} {S : Consequence L G}
  {y : (ℝ → Trial) × AllScales}

/-- Along the beat-calibrated background the forced dependence can be
written directly in terms of the scalar. These are test solutions. The
matter stress of an arbitrary additional species is not included in the
equations of the background. -/
theorem beat_profile :
    Realizes μ η BeatCalibration.a M ↔
      (∀ t, η t - BeatCalibration.clock t = η 0 - BeatCalibration.clock 0) ∧
      M = fun t => (μ / BeatCalibration.q) * BeatCalibration.φ t := by
  have e : (fun t => (μ / BeatCalibration.q) * BeatCalibration.φ t) =
      (fun t => μ / BeatCalibration.a t) := by
    funext t
    unfold BeatCalibration.φ
    have := BeatCalibration.qp
    field_simp
  rw [e,realizes_iff]
  apply and_congr_left
  intro _
  constructor
  · intro h
    have zero (t : ℝ) : HasDerivAt (fun s => η s - BeatCalibration.clock s) 0 t := by
      simpa only [sub_self] using (h t).fun_sub (BeatCalibration.clock_rate t)
    exact fun t => is_const_of_deriv_eq_zero (fun s => (zero s).differentiableAt)
      (fun s => (zero s).deriv) t 0
  · intro h t
    have formula : η = fun s => BeatCalibration.clock s + (η 0 - BeatCalibration.clock 0) := by
      funext s
      linarith [h s]
    exact ((BeatCalibration.clock_rate t).add_const _).congr_of_eventuallyEq
      (Filter.Eventually.of_forall (congrFun formula))

/-- Every covariance retained at any one scale determines one positive
conformal mass. Its prescribed proper profiles on the beat background form
a singleton under the projected momentum test, with no clock supplied. -/
def Fixed (C : Cov) (p : Cal × Cal) : Prop :=
  readsPair C p ∧
  (∀ x : Spinor × Spinor, ∃! u, u 0 = x ∧ Dirac.Solves (Real.sqrt p.2.val) u) ∧
  ∀ M, (∃ η, Realizes (Real.sqrt p.2.val) η BeatCalibration.a M) ↔
    M = fun t => (Real.sqrt p.2.val / BeatCalibration.q) * BeatCalibration.φ t

theorem fromRun (r : Entailment.run S y) (H : ℝ) (C : Cov) (hc : C ∈ (y.2.1 H).scalars) :
    ∃! p, Fixed C p := by
  obtain ⟨p,⟨read,_,_,dyn⟩,_⟩ := Dirac.fromRun r H C hc
  have hv : C ∈ Observables.massiveCovariances 5 := by
    rw [((determination.entailment S).complete y |>.mp r).2] at hc
    exact hc
  refine ⟨p,⟨read,dyn,fun M => ?_⟩,fun _ h => (parameters hv).1.unique h.1 read⟩
  constructor
  · rintro ⟨η,h⟩
    exact (beat_profile.mp h).2
  · intro e
    exact ⟨BeatCalibration.clock,beat_profile.mpr ⟨by simp,e⟩⟩

/-- The common physical momentum test fixes their clock rates, so the two
proper mass readings on a common radius recover the initial spectral ratio. -/
theorem ratio (ha : ∀ t, 0 < a t) {p q : Cal × Cal} {C D : Cov}
    (x : Fixed C p) (z : Fixed D q)
    (first : Realizes (Real.sqrt p.2.val) η a M)
    (second : Realizes (Real.sqrt q.2.val) ξ a B) :
    readsPair C p ∧ readsPair D q ∧ (∀ t, η t - ξ t = η 0 - ξ 0) ∧
      ∀ t, (M t / B t)^2 = p.2.val / q.2.val := by
  obtain ⟨d,b⟩ := shared ha (Real.sqrt_pos.mpr q.2.property) first second
  refine ⟨x.1,z.1,d,fun t => ?_⟩
  rw [b t,div_pow,Real.sq_sqrt p.2.property.le,Real.sq_sqrt q.2.property.le]

theorem underMU (mu : S.MU) :
    ∃! y, Entailment.run S y ∧ ∀ H, ∀ C ∈ (y.2.1 H).scalars, ∃! p, Fixed C p := by
  obtain ⟨z,r,unique⟩ := (determination.entailment S).determined.mp mu
  exact ⟨z,⟨r,fromRun r⟩,fun w h => unique w h.1⟩

end
end Physics.SpectralRatios
