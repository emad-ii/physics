module

public import Limits.Coherence

@[expose] public section

/-! Among the nonconstant real affine observations of a single oriented unit beat in the free-fall
chart, `signed_clock` determines those that satisfy the cubic equation `Residual = 0` at all times, for
`H ≠ 0` and either sign of `B`. Neither an envelope nor its two scales is assumed. The forward
direction uses the equation at seven times only. -/
namespace Physics.ClockProjection
noncomputable section
open Foundation.Root Coherence FieldTheory.Vacuum.WeylBasis RotatedTransport
open FieldTheory.Vacuum.Evolution (phase)
set_option maxHeartbeats 2400000

def X (H t : ℝ) := Real.cos (Settling.angle H t)
def Y (H t : ℝ) := Real.sin (Settling.angle H t)

theorem quadratures (H t : ℝ) :
    HasDerivAt (X H) (-H * X H t * Y H t) t ∧
    HasDerivAt (Y H) (H * X H t ^ 2) t ∧ X H t ^ 2 + Y H t ^ 2 = 1 := by
  have d := ((Settling.proper H _).mpr rfl).2 t
  refine ⟨?_,?_,Real.cos_sq_add_sin_sq _⟩
  · convert d.cos using 1
    · rfl
    unfold X Y
    ring
  · convert d.sin using 1
    · rfl
    unfold X
    ring

def reading (p : ℝ → ℂ) (H c a b t : ℝ) :=
  let q := p (Settling.angle H t)
  c + a * q.re - b * q.im

def speed (H a b t : ℝ) := a * (-H * X H t * Y H t) + b * (H * X H t ^ 2)

def second (H a b x y : ℝ) := H^2 * (a*x - 2*x^2*(a*x+b*y))

theorem jets (H c a b t : ℝ) :
    HasDerivAt (reading (phase 1) H c a b) (speed H a b t) t ∧
    HasDerivAt (speed H a b) (second H a b (X H t) (Y H t)) t := by
  obtain ⟨u,v,q⟩ := quadratures H t
  have e : reading (phase 1) H c a b = fun s => c + (a * X H s + b * Y H s) := by
    funext s
    simp only [reading,phase,Complex.exp_ofReal_mul_I,mul_one]
    simp only [X,Y,Real.cos_neg,Real.sin_neg,Complex.add_re,Complex.add_im,Complex.mul_I_re,
      Complex.mul_I_im,Complex.ofReal_re,Complex.ofReal_im]
    ring
  rw [e]
  refine ⟨((u.const_mul a).add (v.const_mul b)).const_add c,?_⟩
  convert (((u.const_mul (-H)).mul v).const_mul a).add (((u.pow 2).const_mul H).const_mul b) using 1
  · rfl
  unfold second
  linear_combination -(a*H^2*X H t)*q

private theorem interpolation (e₀ e₁ e₂ e₃ o₀ o₁ o₂ : ℝ)
    (z : ∀ x y : ℝ, 0 < x → x^2+y^2=1 →
      e₀+e₁*x+e₂*x^2+e₃*x^3+(o₀+o₁*x+o₂*x^2)*y = 0) :
    e₁ = 0 ∧ e₂ = 0 ∧ e₃ = 0 ∧ o₂ = 0 := by
  have a := z 1 0 one_pos (by norm_num)
  have b := z (3/5) (4/5) (by norm_num) (by norm_num)
  have c := z (3/5) (-4/5) (by norm_num) (by norm_num)
  have d := z (4/5) (3/5) (by norm_num) (by norm_num)
  have e := z (4/5) (-3/5) (by norm_num) (by norm_num)
  have f := z (5/13) (12/13) (by norm_num) (by norm_num)
  have g := z (5/13) (-12/13) (by norm_num) (by norm_num)
  constructor <;> [skip; refine ⟨?_,?_,?_⟩] <;> linarith

private theorem realize {H x y : ℝ} (n : H ≠ 0) (pos : 0 < x) (q : x^2+y^2=1) :
    ∃ t, X H t = x ∧ Y H t = y := by
  have w : 0 < 1+y := by nlinarith [sq_pos_of_pos pos]
  let t := Real.log ((1+y)/x)/H
  have r : Real.exp (H*t) = (1+y)/x := by
    rw [show H*t = Real.log ((1+y)/x) by unfold t; field_simp,Real.exp_log (by positivity)]
  have k : Real.cosh (H*t) = x⁻¹ := by
    rw [Real.cosh_eq,Real.exp_neg,r]
    field_simp
    linear_combination q
  have l : Real.sinh (H*t) = y/x := by
    rw [Real.sinh_eq,Real.exp_neg,r]
    field_simp
    linear_combination -q
  refine ⟨t,?_,?_⟩
  · rw [X,(Settling.clock H t).1,k,inv_inv]
  · rw [Y,(Settling.clock H t).2,l,k,inv_inv,div_mul_cancel₀ _ pos.ne']

def Residual (H L B c a b x y : ℝ) :=
  let z := c+a*x+b*y
  second H a b x y - L*z + B*z^3

/-- One of the interpolation points, with its time made explicit. -/
theorem rational_quadrature {H : ℝ} (n : H ≠ 0) :
    X H (Real.log 2 / H) = 4/5 ∧ Y H (Real.log 2 / H) = 3/5 := by
  rw [X,Y,(Settling.clock H _).1,(Settling.clock H _).2,
    show H * (Real.log 2 / H) = Real.log 2 by field_simp,Real.cosh_eq,Real.sinh_eq,Real.exp_neg,Real.exp_log (by norm_num)]
  norm_num

/-- Complete the classification for either sign of the cubic term. -/
theorem signed_clock {H L B c a b : ℝ} (n : H ≠ 0) (motion : a ≠ 0 ∨ b ≠ 0) :
    (∀ t, Residual H L B c a b (X H t) (Y H t) = 0) ↔
      (c = 0 ∧ b = 0 ∧ H^2 = L ∧ B*a^2 = 2*L) ∨
      (c = 0 ∧ a = 0 ∧ L = -2*H^2 ∧ B*b^2 = L) := by
  constructor
  · intro all
    have g := interpolation (c*(B*c^2+3*B*b^2-L)) ((H^2-L+3*B*c^2+3*B*b^2)*a)
      (3*B*c*(a^2-b^2)) (a*(B*a^2-3*B*b^2-2*H^2))
      (b*(B*b^2+3*B*c^2-L)) (6*B*c*a*b) (b*(3*B*a^2-B*b^2-2*H^2)) (by
        intro x y hx q
        obtain ⟨t,rfl,rfl⟩ := realize n hx q
        have e := all t
        simp only [Residual,second] at e
        linear_combination e - (B*b^2*(3*c+3*a*X H t+b*Y H t))*q)
    obtain ⟨e,f,u,v⟩ := g
    by_cases bn : b = 0
    · left
      subst b
      have na := motion.resolve_right (by simp)
      have nb : B ≠ 0 := by
        intro h
        have v := (mul_eq_zero.mp u).resolve_left na
        rw [h] at v
        nlinarith [sq_pos_of_ne_zero n]
      have cz : c = 0 := by
        rw [zero_pow (by decide : 2 ≠ 0),sub_zero,mul_eq_zero] at f
        exact (mul_eq_zero.mp (f.resolve_right (by positivity))).resolve_left (by positivity)
      subst c
      have m := (mul_eq_zero.mp e).resolve_right na
      have r := (mul_eq_zero.mp u).resolve_left na
      norm_num at m r
      exact ⟨rfl,rfl,by linarith,by linarith⟩
    right
    have p := (mul_eq_zero.mp v).resolve_left bn
    have nb : B ≠ 0 := by
      intro h
      rw [h] at p
      nlinarith [sq_pos_of_ne_zero n]
    have cross : a * (2*B*b*(a^2+b^2)) = 0 := by linear_combination a*v-b*u
    have s : 0 < a^2+b^2 := by positivity
    have az := (mul_eq_zero.mp cross).resolve_right (by positivity)
    subst a
    have cz : c = 0 := by
      have d : (0:ℝ)^2-b^2 ≠ 0 := by nlinarith [sq_pos_of_ne_zero bn]
      exact (mul_eq_zero.mp ((mul_eq_zero.mp f).resolve_right d)).resolve_left
        (mul_ne_zero (by norm_num) nb)
    subst c
    obtain ⟨tx,ty⟩ := rational_quadrature n
    have j := all (Real.log 2 / H)
    rw [tx,ty] at j
    simp only [Residual,second] at j
    have q : b * (B*b^2-L) = 0 := by linear_combination (5/3)*j - (16/25)*b*p
    have eq := (mul_eq_zero.mp q).resolve_left bn
    exact ⟨rfl,rfl,by linarith,sub_eq_zero.mp eq⟩
  · rintro (⟨rfl,rfl,rfl,k⟩|⟨rfl,rfl,rfl,k⟩) t
    · unfold Residual second
      dsimp only
      linear_combination (a*X H t^3)*k
    · have circle := (quadratures H t).2.2
      unfold Residual second
      dsimp only
      linear_combination (b*Y H t^3)*k - (2*H^2*b*Y H t)*circle

/-- A moving sine solution forces a negative cubic coefficient. -/
theorem sine_negative {H L B b : ℝ} (n : H ≠ 0) (h : L = -2*H^2) (k : B*b^2 = L) :
    B < 0 := by
  by_contra! hn
  nlinarith [mul_nonneg hn (sq_nonneg b),sq_pos_of_ne_zero n]

theorem classify {H L B c a b : ℝ} (n : H ≠ 0) (pos : 0 < B) (motion : a ≠ 0 ∨ b ≠ 0) :
    (∀ t, Residual H L B c a b (X H t) (Y H t) = 0) ↔
    c = 0 ∧ b = 0 ∧ H^2 = L ∧ B*a^2 = 2*L := by
  rw [signed_clock n motion]
  exact or_iff_left fun ⟨_,_,h,k⟩ => pos.not_ge (sine_negative n h k).le

universe u v
variable {L₀ : Type u} {G : Type v} {S : Consequence L₀ G} {y : (ℝ → Trial) × AllScales}
  {i j : Mode} {p : ℝ → ℂ} {h H c a b : ℝ}

theorem identify (r : Entailment.run S y) (d : delta i j = 1) (q : Reads y.2 h i j p) :
    p = phase 1 := by
  have ne : i ≠ j := by rintro rfl; simp [delta] at d
  rw [(unique r h ne p).mp q,d]

theorem observed (r : Entailment.run S y) (d : delta i j = 1) (q : Reads y.2 h i j p)
    (H c a b t : ℝ) :
    reading p H c a b t = c+a*X H t+b*Y H t ∧
    HasDerivAt (reading p H c a b) (speed H a b t) t ∧
    HasDerivAt (speed H a b) (second H a b (X H t) (Y H t)) t := by
  rw [identify r d q]
  refine ⟨?_,jets H c a b t⟩
  simp only [reading,phase,Complex.exp_ofReal_mul_I,mul_one,X,Y,Real.cos_neg,Real.sin_neg,
    Complex.add_re,Complex.add_im,Complex.mul_I_re,Complex.mul_I_im,
    Complex.ofReal_re,Complex.ofReal_im]
  ring

open RoundGauge

/-- Center the coefficient at the balanced spin lift. Test the
matrix Gauss and curl equations on every real affine quadrature. -/
theorem yangMills (r : Entailment.run S y) (d : delta i j = 1) (q : Reads y.2 h i j p)
    (n : H ≠ 0) (motion : a ≠ 0 ∨ b ≠ 0) :
    (∀ t, vacuum (frame ((1+(reading p H c a b t : ℂ))/2))
      (frame ((speed H a b t:ℂ)/2))
      (frame ((second H a b (X H t) (Y H t):ℂ)/2))) ↔
    c = 0 ∧ b = 0 ∧ H^2 = 2 ∧ a^2 = 2 := by
  have f : ∀ z u w : ℝ, vacuum (frame ((1+(z:ℂ))/2)) (frame ((u:ℂ)/2)) (frame ((w:ℂ)/2)) ↔
      w-2*z+2*z^3 = 0 := by
    intro z u w
    rw [reduction,← Complex.ofReal_inj (z := w-2*z+2*z^3)]
    push_cast
    constructor <;> intro e
    · linear_combination 2*e
    · linear_combination e/2
  simp only [f,(fun t => (observed r d q H c a b t).1)]
  change (∀ t, Residual H 2 2 c a b (X H t) (Y H t) = 0) ↔ _
  rw [classify n (by norm_num) motion]
  simp

/-- Test the ambient energy on every fixed spin direction. -/
theorem higgs (r : Entailment.run S y) (d : delta i j = 1) (q : Reads y.2 h i j p)
    (n : H ≠ 0) (motion : a ≠ 0 ∨ b ≠ 0) {z : Gauge.Pair} (hz : Gauge.unitPoint z) :
    (∀ t, Higgs.balance BeforeProjection.energy (reading p H c a b t • z)
      (second H a b (X H t) (Y H t) • z)) ↔
    c = 0 ∧ b = 0 ∧ H^2 = 1/4 ∧ a^2 = 1/2 := by
  have nz : z ≠ 0 := by rintro rfl; simp [Gauge.unitPoint] at hz
  have f : ∀ u w : ℝ, Higgs.balance BeforeProjection.energy (u • z) (w • z) ↔
      w-1/4*u+1*u^3 = 0 := by
    intro u w
    rw [DoubletFlow.balance,DoubletFlow.size hz,smul_smul,← add_smul,
      smul_eq_zero,or_iff_left nz]
    ring_nf
  simp only [f,(fun t => (observed r d q H c a b t).1)]
  change (∀ t, Residual H (1/4) 1 c a b (X H t) (Y H t) = 0) ↔ _
  rw [classify n (by norm_num) motion]
  norm_num

end
end Physics.ClockProjection
