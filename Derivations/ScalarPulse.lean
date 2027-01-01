module

public import Derivations.StaticDust
public import Derivations.SpinorLift
public import Derivations.SpectralRatios
public import Derivations.StablePotential
public import Derivations.MassSections

@[expose] public section

/-! A time-dependent extension on the static round chart.
Two normalized signed chiral modes couple to one canonical scalar.
The first mass is exp(-√5 φ), the second is constant. Use MassWork's
isotropic pressure and the scalar force from the mass derivative.
This tests the sourced equations. The varying mass is not a re-clocking
of a fixed conformal Dirac sector with unchanged momentum. -/
namespace Physics.ScalarPulse
noncomputable section
open Real MassWork
set_option maxHeartbeats 1600000

def s (t : ℝ) := 1 / cosh t
def φ (t : ℝ) := log (cosh t) / √5
def v (t : ℝ) := tanh t / √5
def M (x : ℝ) := exp (-√5 * x)
def V (x : ℝ) := (1 - M x ^ 2) / 5
def radius (_ : ℝ) : ℝ := 1
def k : ℝ := -(3/2)

theorem positive (t : ℝ) : 0 < s t := by unfold s; positivity

theorem circle (t : ℝ) : s t ^ 2 + tanh t ^ 2 = 1 := by
  have := cosh_pos t
  rw [s,tanh_eq_sinh_div_cosh]
  field_simp
  linarith [cosh_sq_sub_sinh_sq t]

theorem derivatives (t : ℝ) :
    HasDerivAt s (-(s t * tanh t)) t ∧ HasDerivAt tanh (s t ^ 2) t := by
  have h := cosh_pos t
  constructor
  · refine ((hasDerivAt_const t (1:ℝ)).div (hasDerivAt_cosh t) h.ne').congr_deriv ?_
    rw [s,tanh_eq_sinh_div_cosh]
    ring
  · rw [show tanh = (fun t => sinh t / cosh t) from funext tanh_eq_sinh_div_cosh]
    refine ((hasDerivAt_sinh t).div (hasDerivAt_cosh t) h.ne').congr_deriv ?_
    rw [s]
    field_simp
    linarith [cosh_sq_sub_sinh_sq t]

theorem profile (t : ℝ) : M (φ t) = s t := by
  rw [φ,M,show -√5 * (log (cosh t) / √5) = -log (cosh t) by field_simp,
    exp_neg,exp_log (cosh_pos t),s,one_div]

theorem field (t : ℝ) : HasDerivAt φ (v t) t ∧ HasDerivAt v (s t ^ 2 / √5) t := by
  refine ⟨(((hasDerivAt_cosh t).log (cosh_pos t).ne').div_const _).congr_deriv ?_,
    (derivatives t).2.div_const _⟩
  rw [v,tanh_eq_sinh_div_cosh]

theorem gradient (x : ℝ) : HasDerivAt M (-√5 * M x) x ∧
    HasDerivAt V (2 * M x ^ 2 / √5) x := by
  have d : HasDerivAt M (-√5 * M x) x := by
    refine ((hasDerivAt_id' x).const_mul (-√5)).exp.congr_deriv ?_
    rw [M]
    ring
  refine ⟨d,(((d.pow 2).const_sub 1).div_const _).congr_deriv ?_⟩
  norm_num
  field_simp
  rw [sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]

def re (ω n t : ℝ) := cos (ω*t) / √n
def im (ω n t : ℝ) := -sin (ω*t) / √n
theorem phase (ω n t : ℝ) (hn : 0 < n) :
    HasDerivAt (re ω n) (ω*im ω n t) t ∧
    HasDerivAt (im ω n) (-ω*re ω n t) t ∧
    re ω n t ^ 2 + im ω n t ^ 2 = 1/n := by
  have d := (hasDerivAt_id' t).const_mul ω
  refine ⟨(d.cos.div_const _).congr_deriv ?_,(d.sin.neg.div_const _).congr_deriv ?_,?_⟩
  · unfold im
    ring
  · unfold re
    ring
  · rw [re,im,div_pow,div_pow,neg_sq,← add_div,cos_sq_add_sin_sq,sq_sqrt hn.le]

def wave : Pair :=
  let r := re (3/2) 10
  let i := im (3/2) 10
  ⟨fun t => s t * r t,fun t => s t * i t,fun t => 3*r t + tanh t*i t,
    fun t => 3*i t - tanh t*r t⟩

def steady : Pair :=
  let r := re (5/2) 5
  let i := im (5/2) 5
  ⟨r,i,fun t => 2*r t,fun t => 2*i t⟩

theorem motion (t : ℝ) : Evolves wave k (M (φ t)) t ∧ Evolves steady k 2 t := by
  obtain ⟨a,b,_⟩ := phase (3/2) 10 t (by norm_num)
  obtain ⟨c,d,_⟩ := phase (5/2) 5 t (by norm_num)
  obtain ⟨ds,dt⟩ := derivatives t
  rw [profile]
  constructor
  · refine ⟨(ds.mul a).congr_deriv ?_,(ds.mul b).congr_deriv ?_,
      ((a.const_mul 3).add (dt.mul b)).congr_deriv ?_,
      ((b.const_mul 3).sub (dt.mul a)).congr_deriv ?_⟩ <;>
        simp only [wave,k] <;> ring
  · refine ⟨c.congr_deriv ?_,d.congr_deriv ?_,(c.const_mul 2).congr_deriv ?_,
      (d.const_mul 2).congr_deriv ?_⟩ <;> simp only [steady,k] <;> ring

theorem readings (t : ℝ) :
    (N wave t = 1 ∧ X wave t = 3*s t/5 ∧ Z wave t = -1+s t^2/5) ∧
    (N steady t = 1 ∧ X steady t = 4/5 ∧ Z steady t = -3/5) := by
  have a := (phase (3/2) 10 t (by norm_num)).2.2
  have c := (phase (5/2) 5 t (by norm_num)).2.2
  let r := re (3/2) 10 t
  let i := im (3/2) 10 t
  constructor
  · change r^2 + i^2 = 1/10 at a
    have e := circle t
    simp only [N,X,Z,wave]
    constructor
    · linear_combination (r^2+i^2)*e + 10*a
    constructor
    · linear_combination (6*s t)*a
    · linear_combination -(r^2+i^2)*e + (2*s t^2-10)*a
  · simp only [N,X,Z,steady]
    exact ⟨by linarith,by linarith,by linarith⟩

theorem driven (t : ℝ) :
    HasDerivAt v (-deriv V (φ t) - deriv M (φ t) * X wave t -
      deriv (fun _ : ℝ => (2:ℝ)) (φ t) * X steady t) t := by
  refine (field t).2.congr_deriv ?_
  rw [((gradient _).2).deriv,((gradient _).1).deriv,profile,(readings t).1.2.1,
    (hasDerivAt_const _ _).deriv]
  field_simp
  ring_nf
  norm_num [sq_sqrt]
  ring

def ρ (t : ℝ) := density wave k radius (M ∘ φ) t + density steady k radius (fun _ => 2) t +
  MassExchange.scalar φ v V t
def P (t : ℝ) := pressure wave k radius t + pressure steady k radius t +
  MassExchange.scalarPressure φ v V t

theorem totals (t : ℝ) : ρ t = 43/10 ∧ P t = 7/10 := by
  obtain ⟨⟨_,a,b⟩,⟨_,c,d⟩⟩ := readings t
  simp only [ρ,P,density,energy,pressure,k,radius,Function.comp_apply,MassExchange.scalar,
    MassExchange.scalarPressure,v,V,profile,a,b,c,d,div_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
  constructor <;> linarith [circle t]

theorem exchange (t : ℝ) :
    let J := -(3:ℝ)/5 * s t^2 * tanh t
    HasDerivAt (density wave k radius (M ∘ φ)) J t ∧
    HasDerivAt (MassExchange.scalar φ v V) (-J) t ∧
    HasDerivAt ρ 0 t := by
  have d := ((gradient (φ t)).1.comp t (field t).1)
  have e : Evolves wave (k/radius t) ((M ∘ φ) t) t := by
    simpa [radius] using (motion t).1
  have w := energy_rate (a := radius) (k := k) one_ne_zero (hasDerivAt_const _ _) d e
  have g := MassExchange.scalar_rate radius 0 (field t).1 (field t).2 (gradient (φ t)).2
  dsimp only
  have z : ρ = fun _ => 43/10 := funext fun t => (totals t).1
  rw [z]
  refine ⟨?_,?_,hasDerivAt_const _ _⟩
  · have eq : density wave k radius (M ∘ φ) = energy wave k radius (M ∘ φ) := by
      funext u
      simp [density,radius]
    rw [eq]
    refine w.congr_deriv ?_
    rw [profile,(readings t).1.2.1,v]
    field_simp
    ring
  · refine g.congr_deriv ?_
    rw [profile,v,radius]
    norm_num
    field_simp
    ring_nf
    norm_num
    ring

open FieldTheory.Cartan FieldTheory.Cartan.FieldVacuum
open StaticCylinder (patch)

/-- Both stress components are computed from the very same state.
The gravitational coefficient and cosmological term are uniquely fixed. -/
theorem gravity (κ Λ : ℝ) :
    FixedLambda.Sourced patch (fun _ => Λ)
      (DustMotion.fluid (fun p => κ * ρ (p 0)) (fun p => κ * P (p 0)) StaticDust.rest) ↔
      κ = 2/5 ∧ Λ = 32/25 := by
  rw [StaticDust.fluid_iff]
  constructor
  · intro all
    obtain ⟨a,b⟩ := all 0
    rw [(totals _).2] at a
    rw [(totals _).1,(totals _).2] at b
    constructor <;> linarith
  · rintro ⟨rfl,rfl⟩ p
    rw [(totals _).1,(totals _).2]
    norm_num

theorem drift :
    M (φ 0)/2 = 1/2 ∧ M (φ (log 2))/2 = 2/5 ∧
      ¬ ∃ q : ℝ, ∀ t, M (φ t) = q * 2 := by
  have a : M (φ 0) = 1 := by simp [profile,s]
  have b : M (φ (log 2)) = 4/5 := by
    rw [profile,s,cosh_eq,exp_neg,exp_log (by norm_num)]
    norm_num
  rw [a,b]
  refine ⟨rfl,by norm_num,?_⟩
  rintro ⟨q,h⟩
  linarith [h 0,h (log 2)]

/-- A bounded-below extension. The extra term is identically zero in a
neighbourhood of every field value attained by the pulse. -/
def W (x : ℝ) := V x + (max ((2*M x)^2-6) 0)^3

theorem bounded : ContDiff ℝ 2 W ∧ ∀ x, -(1:ℝ)/5 ≤ W x := by
  constructor
  · have e : W = fun x => V x + (StablePotential.potential 1 (2*M x) -
        MassCosmos.potential (2*M x)) := by
      funext x
      simp [W,StablePotential.potential]
    rw [e]
    have d : ContDiff ℝ 2 (fun x => 2*M x) := by unfold M; fun_prop
    apply ContDiff.add
    · unfold V M
      fun_prop
    exact ((StablePotential.smooth 1).comp d).sub
      ((show ContDiff ℝ 2 MassCosmos.potential by unfold MassCosmos.potential; fun_prop).comp d)
  · intro x
    unfold W V
    rcases le_total (M x ^ 2) 2 with h|h
    · linarith [pow_nonneg (le_max_right ((2*M x)^2-6) 0) 3]
    have e : M x ^ 2 ≤ max ((2*M x)^2-6) 0 := le_max_of_le_left (by nlinarith)
    have q := pow_le_pow_left₀ (sq_nonneg _) e 3
    nlinarith [show M x ^ 2 ≤ (M x ^ 2)^3 from le_self_pow₀ (by linarith) (by norm_num)]

open Filter Topology in
theorem agrees (t : ℝ) : W (φ t) = V (φ t) ∧ deriv W (φ t) = deriv V (φ t) := by
  have p : (2*M (φ t))^2 - 6 < 0 := by
    rw [profile]
    nlinarith [circle t,sq_nonneg (tanh t)]
  have c : Continuous (fun x => (2*M x)^2 - 6) := by unfold M; fun_prop
  have h : W =ᶠ[𝓝 (φ t)] V := by
    filter_upwards [c.continuousAt.eventually (gt_mem_nhds p)] with x hx
    simp [W,max_eq_right (le_of_lt (show (2*M x)^2-6 < 0 from hx))]
  exact ⟨h.eq_of_nhds,h.deriv_eq⟩

theorem no_reclock (μ : ℝ) (η : ℝ → ℝ) :
    ¬ SpectralRatios.Realizes μ η radius (M ∘ φ) := by
  intro h
  have q := (SpectralRatios.realizes_iff.mp h).2
  refine drift.2.2 ⟨μ/2,fun t => ?_⟩
  have e := congrFun q t
  simpa [radius] using e

open Foundation.Root FieldTheory.Vacuum FieldTheory.Vacuum.WeylBasis
open FieldTheory.Vacuum.ConcreteWeyl

/-- Pointwise spectral availability, genuine evolution, the single scalar
source equation and the sourced gravitational equation are separate tests.
The variable sector is allowed to change labels, the other stays fixed. -/
structure Example (y : MassSections.Table) : Prop where
  spectra : ∃ A : ℝ → Single.Cov, ∃ B : Single.Cov, ∀ t H,
    MassSections.Tests y H (A t) (M (φ t)) ∧ MassSections.Tests y H B 2
  modes : ∃ i, omega i = k ∧ ∃ f g : ℝ → Spinor × Spinor,
    project i f = wave ∧ project i g = steady ∧ Dirac.Solves 2 g ∧
    ∀ t, HasDerivAt f ((-Complex.I) • Mass.block (M (φ t)) (f t)) t ∧
      N wave t = 1 ∧ N steady t = 1
  scalar : ∀ t, HasDerivAt φ (v t) t ∧
    HasDerivAt v (-deriv W (φ t) - deriv M (φ t) * X wave t -
      deriv (fun _ : ℝ => (2:ℝ)) (φ t) * X steady t) t
  source : FixedLambda.Sourced patch (fun _ => 32/25)
    (DustMotion.fluid (fun p => 2/5 * (density wave k radius (M ∘ φ) (p 0) +
      density steady k radius (fun _ => 2) (p 0) + MassExchange.scalar φ v W (p 0)))
      (fun p => 2/5 * (pressure wave k radius (p 0) + pressure steady k radius (p 0) +
        MassExchange.scalarPressure φ v W (p 0))) StaticDust.rest)
  ratio : ¬ ∃ q : ℝ, ∀ t, M (φ t) = q * 2
  exclusion : ∀ μ η, ¬ SpectralRatios.Realizes μ η radius (M ∘ φ)

universe u w
variable {L : Type u} {G : Type w} {S : Consequence L G} {y : MassSections.Table}

theorem fromRun (r : Entailment.run S y) : Example y := by
  refine ⟨?_,?_,?_,?_,drift.2.2,no_reclock⟩
  · obtain ⟨A,a,_⟩ := MassSections.sections r (M ∘ φ)
      (fun t => show 0 < M (φ t) by rw [profile]; exact positive t)
    obtain ⟨B,b,_⟩ := MassSections.unique r 0 (by norm_num : (0:ℝ) < 2)
    exact ⟨A,B,fun t H => ⟨a t H,MassSections.tests r (MassSections.allScales r b H)⟩⟩
  · obtain ⟨i,hi⟩ := Frequency.attained 0
    norm_num at hi
    have h : omega i = k := hi
    obtain ⟨f,hf,df⟩ := SpinorLift.lift (m := M ∘ φ) (w := wave) h (fun t => (motion t).1)
    obtain ⟨g,hg,dg⟩ := SpinorLift.lift (m := fun _ => 2) (w := steady) h (fun t => (motion t).2)
    exact ⟨i,h,f,g,hf,hg,dg,fun t => ⟨df t,(readings t).1.1,(readings t).2.1⟩⟩
  · intro t
    rw [(agrees t).2]
    exact ⟨(field t).1,driven t⟩
  · simp_rw [MassExchange.scalar,MassExchange.scalarPressure,(agrees _).1]
    exact (gravity _ _).mpr ⟨rfl,rfl⟩

theorem underMU (mu : S.MU) : ∃! y, Entailment.run S y ∧ Example y := by
  obtain ⟨z,r,one⟩ := (determination.entailment S).determined.mp mu
  exact ⟨z,⟨r,fromRun r⟩,fun w h => one w h.1⟩

end
end Physics.ScalarPulse
