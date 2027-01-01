module

public import Physics.Cascade.Maxwell

@[expose] public section

/-! A closed Maxwell–Weyl sector. On the unit round cylinder, take two
spatially constant columns with opposite charges and common frequency.
In temporal gauge the additional minimal coupling replaces ∂₀ along the
first spatial frame vector by ∂₀ − i q a. Both the frequency and the
potential are outputs once the charge and the column norms are fixed. -/
namespace Physics.Feedback
noncomputable section
open FieldTheory.Vacuum FieldTheory.Vacuum.Geometry ConcreteWeyl Evolution
open Complex (I)
open scoped Matrix
set_option maxHeartbeats 800000

abbrev V := Fin 3 → ℂ
def plus (ω t : ℝ) : Gauge.Pair := ![phase ω t,0]
def minus (ω t : ℝ) : Gauge.Pair := ![0,phase ω t]
def density (g ω t : ℝ) : Gauge.Two :=
  (g:ℂ) • (Gauge.line (plus ω t) - Gauge.line (minus ω t))
def flux (g ω t : ℝ) : V := fun i => I * (clifford i * density g ω t).trace

theorem current (g ω t : ℝ) :
    (density g ω t).trace = 0 ∧ flux g ω t = ![-2*(g:ℂ),0,0] := by
  have unit : phase ω t * star (phase ω t) = 1 := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_phase]
    norm_num
  constructor
  · simp [density,Matrix.trace_fin_two,Gauge.line,plus,minus]
  funext i
  fin_cases i <;>
    simp only [flux,Matrix.trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two] <;>
    simp [density,clifford,spinA,spinB,spinC,Gauge.line,plus,minus]
  ring_nf
  simp [Complex.I_sq]
  rw [mul_assoc, show phase ω t * (starRingEnd ℂ) (phase ω t) = 1 from unit, mul_one]

def potential (a : ℝ) : V := ![(a:ℂ),0,0]
def field (a : ℝ) : V := I • Maxwell.curl (potential a) 0

def maxwell (g a ω t : ℝ) (x : Maxwell.Point) : Prop :=
  Maxwell.EndEquation (fun _ _ => Affine.triplet (field a)) t x
    (density g ω t).trace (flux g ω t)

theorem maxwell_iff (law : Maxwell.Facts) (g a ω t : ℝ) (x : Maxwell.Point) :
    maxwell g a ω t x ↔ a = -g/2 := by
  have jet : Maxwell.Jet (fun _ _ => field a) t x 0 0 :=
    ⟨hasDerivAt_const _ _,fun _ => hasDerivAt_const _ _⟩
  unfold maxwell
  rw [law.cylinder _ t x _ _ jet, (current g ω t).1,(current g ω t).2]
  simp only [Maxwell.div,Pi.zero_apply,add_zero,smul_zero,true_and]
  constructor
  · intro h
    have e := congrFun h 0
    simp [field,Maxwell.curl,potential] at e
    have z : (a:ℂ) = -(g:ℂ)/2 := by
      apply mul_left_cancel₀ Complex.I_ne_zero
      linear_combination -e/4
    exact_mod_cast z
  · rintro rfl
    funext i
    fin_cases i <;> simp [field,Maxwell.curl,potential]
    ring

/-- Homogeneous reduction of i∂ₜψ = (γⁱ(∂ᵢ − i q Aᵢ) − 3/2)ψ. -/
def weyl (q a : ℝ) (ψ : ℝ → Gauge.Pair) (t : ℝ) : Prop :=
  ∀ i, I * _root_.deriv (fun s => ψ s i) t =
    -(3/2 : ℂ)*ψ t i - I*q*a*((clifford 0).mulVec (ψ t)) i

theorem weyl_iff (g a ω t : ℝ) :
    weyl g a (plus ω) t ∧ weyl (-g) a (minus ω) t ↔ ω = -3/2 + g*a := by
  have d : HasDerivAt (phase ω) ((-(ω : ℂ) * I) * phase ω t) t := by
    simpa using mode_derivative ω t 1
  have unit : phase ω t ≠ 0 := Complex.exp_ne_zero _
  have eq : I * (-(ω:ℂ) * I * phase ω t) =
      -(3/2 : ℂ)*phase ω t - I*g*a*(I*phase ω t) ↔ ω = -3/2 + g*a := by
    rw [show I * (-(ω:ℂ) * I * phase ω t) = (ω:ℂ)*phase ω t by
          ring_nf; simp [Complex.I_sq],
        show -(3/2 : ℂ)*phase ω t - I*g*a*(I*phase ω t) =
          (-3/2 + (g:ℂ)*a)*phase ω t by ring_nf; simp [Complex.I_sq],
        mul_left_inj' unit]
    norm_cast
  constructor
  · intro h
    apply eq.mp
    simpa [plus,d.deriv,Matrix.mulVec,dotProduct,Fin.sum_univ_two,clifford,spinA] using h.1 0
  · intro h
    have e := eq.mpr h
    constructor <;> intro i <;> fin_cases i <;>
      simp [plus,minus,d.deriv,Matrix.mulVec,dotProduct,Fin.sum_univ_two,clifford,spinA] <;>
      linear_combination e

theorem coupled (law : Maxwell.Facts) (g a ω t : ℝ) (x : Maxwell.Point) :
    maxwell g a ω t x ∧ weyl g a (plus ω) t ∧ weyl (-g) a (minus ω) t ↔
      a = -g/2 ∧ ω = -(3+g^2)/2 := by
  rw [maxwell_iff law,weyl_iff]
  apply and_congr_right
  intro h
  rw [h]
  ring_nf

end
end Physics.Feedback
