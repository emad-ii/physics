module

public import Derivations.MassCosmos

@[expose] public section

/-! Calibration of a coupled solution from the adjacent-beat match.
We keep the potential, positive-energy normalization, k = 3/2 and clock convention
of the cosh ansatz, and impose the adjacent-beat conformal mass squared.
The scalar amplitude and minimum radius are allowed to change. -/

namespace Physics.BeatCalibration
noncomputable section
open Foundation.Root FieldTheory.Cartan FieldTheory.Cartan.Contractions
open FieldTheory.Cartan.FieldVacuum (curvature Point)
open TraceResponse
set_option maxHeartbeats 1200000

def R := Real.sqrt 17
def μ := Real.sqrt 2
def u := Real.sqrt (11 * R / 140)
def g := Real.sqrt u
def q := μ / g
def b := 5 * u / R
def κ := u * (1 - b)

theorem r2 : R ^ 2 = 17 := Real.sq_sqrt (by norm_num)
theorem rp : 4 < R := by unfold R; exact Real.lt_sqrt_of_sq_lt (by norm_num)
theorem mp : 0 < μ := by unfold μ; positivity
theorem m2 : μ ^ 2 = 2 := Real.sq_sqrt (by norm_num)
theorem up : 0 < u := by unfold u R; positivity
theorem u2 : u ^ 2 = 11 * R / 140 :=
  Real.sq_sqrt (by have := rp; linarith)
theorem gp : 0 < g := Real.sqrt_pos.mpr up
theorem g2 : g ^ 2 = u := Real.sq_sqrt up.le
theorem qp : 0 < q := div_pos mp gp
theorem q2 : q ^ 2 = 2 / u := by rw [q,div_pow,m2,g2]
theorem gap : g * q = μ := mul_div_cancel₀ _ gp.ne'
theorem bp : 0 < b := div_pos (mul_pos (by norm_num) up) (by linarith [rp])
theorem kp : κ = u - 11/28 := by
  have hr : 0 < R := by linarith [rp]
  unfold κ b
  field_simp
  linarith [u2]

/-- The couplings of the original demonstration cannot both be retained.
In fact each one changes. -/
theorem bounds : 0 < g ∧ g < 1 ∧ 3/20 < κ ∧ 0 < b ∧ b < 1 := by
  have h : 19/35 < u := by nlinarith [rp,u2,up]
  have j : u < 1 := by nlinarith [r2,rp,u2]
  have l : 3/20 < κ := by linarith [kp]
  refine ⟨gp,by nlinarith [g2],l,bp,?_⟩
  by_contra! e
  have w : κ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos up.le (sub_nonpos.mpr e)
  linarith

/-- U denotes the squared Yukawa coupling. After the conformal mass is
fixed at √2, the squared field amplitude is 2/U. These equations are
the scalar, acceleration and leading density coefficients, respectively.
These equalities compare coefficients within this ansatz. -/
def Coefficients (U B K : ℝ) : Prop :=
  B*(2/U) + 4/R = 11/40 * (2/U)^2 ∧
  B*(2/U) = 10/R ∧ K*(2/U) = 2*(1-B)

theorem coefficients {U B K : ℝ} (pos : 0 < U) :
    Coefficients U B K ↔ U = u ∧ B = b ∧ K = κ := by
  have hr : 0 < R := by linarith [rp]
  constructor
  · rintro ⟨s,a,c⟩
    rw [a] at s
    field_simp at s
    have e : U = u := by nlinarith [up,u2]
    subst U
    have e : B = b := by
      unfold b
      field_simp at a ⊢
      linarith
    subst B
    refine ⟨rfl,rfl,?_⟩
    unfold κ
    field_simp at c ⊢
    linarith
  · rintro ⟨rfl,rfl,rfl⟩
    have hu := up
    unfold Coefficients κ b
    refine ⟨?_,?_,?_⟩ <;> field_simp <;> linarith [u2]

theorem balance :
    b*q^2 + 4/R = 11/40 * q^4 ∧ b*q^2 = 10/R ∧ κ*q^2 = 2*(1-b) := by
  rw [show q^4 = (q^2)^2 by ring,q2]
  exact (coefficients up).mpr ⟨rfl,rfl,rfl⟩

/-- The signed beat comparison is supplied by the original run. -/
theorem fromRun {L G : Type*} {S : Foundation.Root.Consequence L G}
    {y : (ℝ → Trial) × AllScales} (r : Entailment.run S y) (H : ℝ) :
    ∃ C ∈ (y.2.1 H).scalars, BeatMass.Records y.2 H C ∧
      ∀ k, SignedMass.Match C k (g*q) := by
  obtain ⟨C,⟨hc,obs,p⟩,_⟩ := BeatMass.fromRun r H
  exact ⟨C,hc,obs,fun k => (p k _).mpr (by rw [gap,m2])⟩

/-- Positive-energy polarization for the 3/2 mode, with X = 2μ/R and Z = 3/R. -/
def X := 2*μ/R
def Z := 3/R

theorem polarization :
    X^2 + Z^2 = 1 ∧ (3/2)*X = μ*Z ∧ (3/2)*Z + μ*X = R/2 := by
  have hr : 0 < R := by linarith [rp]
  unfold X Z
  refine ⟨?_,?_,?_⟩ <;> field_simp <;> linarith [r2,m2]

def a (t : ℝ) := Real.sqrt b * Real.cosh t
def v (t : ℝ) := Real.sqrt b * Real.sinh t
theorem ap (t : ℝ) : 0 < a t := mul_pos (Real.sqrt_pos.mpr bp) (Real.cosh_pos t)
theorem da (t : ℝ) : HasDerivAt a (v t) t := (Real.hasDerivAt_cosh t).const_mul _
theorem dv (t : ℝ) : HasDerivAt v (a t) t := (Real.hasDerivAt_sinh t).const_mul _
theorem first (t : ℝ) : v t ^ 2 = a t ^ 2 - b := by
  rw [v,a,mul_pow,mul_pow,Real.sq_sqrt bp.le,Real.cosh_sq]
  ring

def model : MassGeometry.Scale := ⟨a,v,a,ap,by unfold a; fun_prop,da,dv⟩
def φ (t : ℝ) := q / a t
def speed (t : ℝ) := -q * v t / a t^2

theorem dφ (t : ℝ) : HasDerivAt φ (speed t) t := by
  refine ((hasDerivAt_const t q).div (da t) (ap t).ne').congr_deriv ?_
  unfold speed
  ring

theorem scalarMotion (t : ℝ) :
    HasDerivAt MassCosmos.potential (MassCosmos.force (φ t)) (φ t) ∧
    HasDerivAt speed (-3*(v t/a t)*speed t - MassCosmos.force (φ t) - g*X/a t^3) t := by
  have ht := ap t
  have hr : 0 < R := by linarith [rp]
  refine ⟨(((hasDerivAt_id' (φ t)).pow 2).sub
      ((((hasDerivAt_id' (φ t)).pow 4).const_mul 11).div_const 160)).congr_deriv ?_,
    (((dv t).const_mul (-q)).div ((da t).pow 2) (pow_ne_zero 2 ht.ne')).congr_deriv ?_⟩
  · unfold MassCosmos.force
    ring
  · have ex : g*X*q = 4/R := by
      rw [X]
      field_simp
      rw [show g*2*μ*q = 2*(g*q)*μ by ring,gap]
      nlinarith [m2]
    apply mul_right_cancel₀ qp.ne'
    simp only [φ,speed,MassCosmos.force,Pi.pow_apply]
    field_simp
    ring_nf
    rw [first]
    have s : b*q^2 + g*X*q = 11/40*q^4 := by rw [ex]; exact balance.1
    linarith only [congrArg (fun y : ℝ => y*a t) s]

def ρ (t : ℝ) := (R/2)/a t^4 + MassExchange.scalar φ speed MassCosmos.potential t

def P (t : ℝ) := (Z/2)/a t^4 + MassExchange.scalarPressure φ speed MassCosmos.potential t

theorem totals (t : ℝ) : ρ t = 3*q^2/(2*a t^2) ∧ P t = -q^2/(2*a t^2) := by
  have ht := ap t
  have hr : 0 < R := by linarith [rp]
  have s := balance.1
  have e := balance.2.1
  field_simp at s e
  simp only [ρ,P,MassExchange.scalar,MassExchange.scalarPressure,φ,speed,MassCosmos.potential,Z,
    div_pow,mul_pow,first]
  constructor
  · field_simp
    apply mul_right_cancel₀ hr.ne'
    linarith [r2]
  · field_simp
    linarith

theorem einstein (p : Point) :
    response 1 (curvature model.patch.E model.patch.Γ p) =
      MassTrace.fluid κ (ρ (p 0)) (P (p 0)) := by
  have e : response 1 (curvature model.patch.E model.patch.Γ p) =
      response 1 (Gravity.flrw (a (p 0)) (v (p 0)) (a (p 0)) 1) := by
    funext i j
    rw [response,response,model.shape]
    rfl
  have ht := ap (p 0)
  rw [e,MassTrace.friedmann,first,(totals _).1,(totals _).2,div_self ht.ne']
  constructor <;> field_simp <;> linarith [balance.2.2]

open FieldTheory.Vacuum FieldTheory.Vacuum.WeylBasis FieldTheory.Vacuum.ConcreteWeyl

/-- Retain the negative sign of the actual Weyl mode through the pressure calculation. -/
def B := Real.sqrt ((1+Z)/2)
def A := X/(2*B)
theorem Bp : 0 < B := by
  have hr : 0 < R := by linarith [rp]
  unfold B Z
  positivity

theorem amplitudes : A^2+B^2 = 1 ∧ 2*(A*B) = X ∧ A^2-B^2 = -Z := by
  have hr : 0 < R := by linarith [rp]
  have s : B^2 = (1+Z)/2 := Real.sq_sqrt (by unfold Z; positivity)
  have d : 2*(A*B) = X := by unfold A; have := Bp; field_simp
  have n : A^2 = (1-Z)/2 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 Bp.ne')
    have f := congrArg (fun y : ℝ => y^2) d
    linear_combination f/4 + polarization.1/4 - (1-Z)/2*s
  exact ⟨by linarith,d,by linarith⟩

theorem eigen :
    -(3/2)*A + μ*B = (R/2)*A ∧ μ*A + (3/2)*B = (R/2)*B := by
  have hr : 0 < R := by linarith [rp]
  have s : B^2 = (1+3/R)/2 := by unfold B Z; rw [Real.sq_sqrt (by positivity)]
  have hb := Bp
  unfold A X
  constructor <;> field_simp <;> rw [s] <;> field_simp <;> nlinarith [r2,m2]

def spin (k : Mode) (η : ℝ) :=
  Evolution.phase (R/2) η • Dirac.data k A B

def clock (t : ℝ) := Real.arctan (Real.sinh t) / Real.sqrt b

theorem clock_rate (t : ℝ) : HasDerivAt clock (1/a t) t := by
  refine ((Real.hasDerivAt_sinh t).arctan.div_const _).congr_deriv ?_
  rw [a,add_comm 1,← Real.cosh_sq]
  have := Real.cosh_pos t
  have := bp
  field_simp

theorem spin_solves {k : Mode} (hk : omega k = -(3/2)) : Dirac.Solves μ (spin k) := by
  have e : Mass.block μ (Dirac.data k A B) = ((R/2:ℝ):ℂ) • Dirac.data k A B := by
    let z := coreMode k
    change (dirac ((A:ℂ) • z) + (μ:ℂ) • ((B:ℂ) • z),
      (μ:ℂ) • ((A:ℂ) • z) - dirac ((B:ℂ) • z)) = _
    simp only [z,map_smul,coreMode_frequency,hk,Dirac.data,Prod.smul_mk,smul_smul,
      ← Complex.ofReal_mul]
    have e₁ : A * -(3/2) + μ*B = (R/2)*A := by linarith [eigen.1]
    have e₂ : μ*A - B * -(3/2) = (R/2)*B := by linarith [eigen.2]
    rw [← e₁,← e₂,Complex.ofReal_add,Complex.ofReal_sub]
    exact Prod.ext (by dsimp; module) (by dsimp; module)
  intro t
  have d := Evolution.mode_derivative (R/2) t 1
  simp only [mul_one] at d
  refine (d.smul_const (Dirac.data k A B)).congr_deriv ?_
  rw [spin,map_smul,e]
  module

def state (k : Mode) := MassWork.project k (spin k ∘ clock)

theorem moments (k : Mode) (t : ℝ) :
    MassWork.N (state k) t = 1 ∧ MassWork.X (state k) t = X ∧ MassWork.Z (state k) t = -Z := by
  have unit : inner ℂ (coreMode k) (coreMode k) = 1 := by
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (E := Spinor),orthonormal_coreMode.1 k]
    simp
  let x := -(clock t * (R/2))
  have h := Real.cos_sq_add_sin_sq x
  simp only [MassWork.N,MassWork.X,MassWork.Z,state,MassWork.project,Function.comp_apply,
    spin,Dirac.data,Prod.smul_fst,Prod.smul_snd,
    inner_smul_right (𝕜 := ℂ) (E := Spinor),unit,mul_one,Evolution.phase,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,mul_zero,sub_zero,zero_add]
  dsimp [x] at h
  refine ⟨?_,?_,?_⟩
  · linear_combination (A^2+B^2)*h + amplitudes.1
  · linear_combination (2*A*B)*h + amplitudes.2.1
  · linear_combination (A^2-B^2)*h + amplitudes.2.2

theorem evolves {k : Mode} (hk : omega k = -(3/2)) (t : ℝ) :
    MassWork.Evolves (state k) (omega k/a t) (g*φ t) t := by
  have e := MassWork.projected k (((spin_solves hk) (clock t)).scomp t (clock_rate t))
  rw [φ,← mul_div_assoc,gap]
  simpa only [state,one_div,inv_mul_eq_div] using e

theorem source {k : Mode} (hk : omega k = -(3/2)) (t : ℝ) :
    MassExchange.block (state k) (omega k) g a φ t +
      MassExchange.scalar φ speed MassCosmos.potential t = ρ t ∧
    MassWork.pressure (state k) (omega k) a t +
      MassExchange.scalarPressure φ speed MassCosmos.potential t = P t := by
  have ht := ap t
  have z := moments k t
  have f : g * φ t = μ / a t := by rw [φ,← mul_div_assoc,gap]
  simp only [ρ,P,MassExchange.block,MassWork.density,MassWork.energy,MassWork.pressure,
    z.2.1,z.2.2,hk,f,add_left_inj]
  constructor <;> field_simp
  linarith [polarization.2.2]

open MassExchange in
/-- A spectral match to the run, a strong spinor solution, and a joint
realization in the specified isotropic matter model. -/
theorem joint {L G : Type*} {S : Foundation.Root.Consequence L G}
    {y : (ℝ → Trial) × AllScales} (r : Entailment.run S y) (H : ℝ) :
    ∃ C ∈ (y.2.1 H).scalars, BeatMass.Records y.2 H C ∧
    ∃ k, omega k = -(3/2) ∧ SignedMass.Match C k μ ∧
      Dirac.Solves μ (spin k) ∧ Single.regular model.patch ∧
      (∀ t, HasDerivAt clock (1/a t) t ∧ MassWork.N (state k) t = 1 ∧
        MassWork.Evolves (state k) (omega k/a t) (g*φ t) t ∧
        HasDerivAt φ (speed t) t ∧
        HasDerivAt MassCosmos.potential (MassCosmos.force (φ t)) (φ t) ∧
        Driven (state k) a speed g (v t) (MassCosmos.force (φ t)) t) ∧
      ∀ p : Point, response 1 (curvature model.patch.E model.patch.Γ p) =
        MassTrace.fluid κ (block (state k) (omega k) g a φ (p 0) +
          MassExchange.scalar φ speed MassCosmos.potential (p 0))
          (MassWork.pressure (state k) (omega k) a (p 0) +
            scalarPressure φ speed MassCosmos.potential (p 0)) := by
  obtain ⟨C,hc,obs,m⟩ := fromRun r H
  obtain ⟨k,hk⟩ := Frequency.attained 0
  norm_num at hk
  rw [gap] at m
  refine ⟨C,hc,obs,k,hk,m k,spin_solves hk,model.regular,?_,?_⟩
  · intro t
    refine ⟨clock_rate t,(moments k t).1,evolves hk t,dφ t,(scalarMotion t).1,?_⟩
    rw [Driven,(moments k t).2.1]
    exact (scalarMotion t).2
  · intro p
    rw [(source hk _).1,(source hk _).2]
    exact einstein p

end
end Physics.BeatCalibration

#print axioms Physics.BeatCalibration.coefficients
#print axioms Physics.BeatCalibration.bounds
#print axioms Physics.BeatCalibration.joint
