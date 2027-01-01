module

public import Derivations.Polarization
public import Derivations.RelativeFlow
public import Derivations.WaveSymbol
import Batteries.Tactic.OpenPrivate
import all Derivations.Stress
import all Derivations.Polarization

@[expose] public section

/-! The Ricci contraction of a vacuum mode vanishes. At fixed nonzero null direction the field
algebra encodes the transverse electric amplitude injectively. -/
open private Physics.Stress.hermitian from Derivations.Stress
open private Physics.Polarization.data from Derivations.Polarization
namespace Physics.ModeReading
noncomputable section
open CurvatureTransport EightCurrent
open FieldTheory.Cartan FieldTheory.Cartan.Contractions FieldTheory.Cartan.FieldVacuum
open scoped Matrix
set_option maxHeartbeats 1200000

/-- The event determinant already present on the field side detects
exactly the vacuum curvature characteristics. -/
theorem event {w : Point} (nz : w ≠ 0) :
    (∃ K, Mode w K ∧ K ≠ 0) ↔ (EightEvent.tangent (w 0) (w 1) (w 2) (w 3)).det = 0 := by
  rw [Polarization.characteristic nz,determination.{0,0}.events.signature,Complex.ofReal_eq_zero]
  norm_num [normSq,sign,Fin.sum_univ_four,sq]

def electric (R : Curvature) : TraceResponse.Tensor := fun i j => R 0 i 0 j
def code (R : Curvature) : Three := Stress.encode (electric R)

variable {w : Point} {R S : Curvature}

private theorem balance (h : Mode w R) :
    electric R 1 1 + electric R 2 2 + electric R 3 3 = electric R 0 0 := by
  have u : TraceResponse.tr (electric R) = 0 := (screen h).2.2.1
  norm_num [TraceResponse.tr,Fin.sum_univ_four,sign] at u
  linarith

theorem reads (h : Mode w R) : Stress.Reads (K (code R)) (electric R) :=
  Stress.decode determination.{0,0}.eightCurrent _ (screen h).1 (balance h)

theorem shear (h : Mode w R) (i j : Fin 3) :
    code R i j = (R 0 i.succ 0 j.succ : ℂ) / 4 := by
  have z (j : Idx) : electric R 0 j = 0 := (screen h).2.1 j
  have f : Stress.flow (electric R) = 0 := funext fun k => z k.succ
  simp only [code,Stress.encode,f,z]
  have t : Stress.cross 0 i j = 0 := by fin_cases i <;> fin_cases j <;> simp [Stress.cross]
  rw [t,Complex.ofReal_zero,mul_zero,add_zero]
  simp [Stress.spatial,electric]

/-- The upper phase gives the entire gain for separated field times, for every pulse profile. -/
theorem gain (h : Mode w R) (u : ℝ) :
    RelativeFlow.signal (code R) u = RelativeFlow.upper u • code R := by
  have s : (code R)ᵀ = code R := by
    ext i j
    rw [Matrix.transpose_apply,shear h,shear h,h.1.2.2.1 0 j.succ 0 i.succ]
  have t : (code R).trace = 0 := by
    have b := balance h
    rw [show electric R 0 0 = 0 from (screen h).2.1 0] at b
    have z : ((R 0 1 0 1 : ℂ) + R 0 2 0 2 + R 0 3 0 3) = 0 := by
      unfold electric at b
      exact_mod_cast b
    simp only [Matrix.trace,Matrix.diag_apply,Fin.sum_univ_three,shear h]
    change (R 0 1 0 1:ℂ)/4 + (R 0 2 0 2:ℂ)/4 + (R 0 3 0 3:ℂ)/4 = 0
    linear_combination z/4
  simp [RelativeFlow.formula,RelativeFlow.pairPart,t,s]

/-- For a fixed nonzero null direction the electric amplitude determines the polarization. -/
theorem faithful (nz : w ≠ 0) (h : Mode w R) (k : Mode w S) :
    code R = code S ↔ R = S := by
  constructor
  · intro eq
    have r := reads h
    have s := reads k
    rw [eq] at r
    have E := (Stress.real_slice determination.{0,0}.eightCurrent _
      (Physics.Stress.hermitian _ (screen k).1) s.1).unique r s
    by_cases both : R = 0 ∧ S = 0
    · exact both.1.trans both.2.symm
    have ht : w 0 ≠ 0 := by
      by_cases n : R = 0
      · by_cases m : S = 0
        · exact (both ⟨n,m⟩).elim
        exact (Physics.Polarization.data (cone k m) nz).1
      exact (Physics.Polarization.data (cone h n) nz).1
    funext a b i j
    apply mul_left_cancel₀ (pow_ne_zero 2 ht)
    rw [recover h,recover k]
    exact congrArg (fun A => polar w A a b i j) E
  rintro rfl
  rfl

/-- A passive rotation of the transverse axes. The complex amplitude
p + i q acquires the square of the phase of the rotated basis. -/
def turn (c s : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![c,-s,0;s,c,0;0,0,1]

theorem weight (p q c s : ℝ) :
    let wave := fun x y => polar WaveSymbol.cov (amplitudes x y)
    let a := (c^2-s^2)*p+2*c*s*q
    let b := (c^2-s^2)*q-2*c*s*p
    (turn c s)ᴴ * code (wave p q) * turn c s = code (wave a b) ∧
      (a:ℂ) + Complex.I*b = ((c:ℂ) - Complex.I*s)^2*((p:ℂ)+Complex.I*q) := by
  dsimp only
  constructor
  · have u (x y : ℝ) : Mode WaveSymbol.cov (polar WaveSymbol.cov (amplitudes x y)) :=
      (CurvatureTransport.free (v := -1) (by norm_num) x y).1
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [turn,Matrix.mul_apply,Fin.sum_univ_three,fun a b => shear (u a b),
        polar,WaveSymbol.cov,CurvatureTransport.axis,amplitudes,code,Stress.encode,
        Stress.cross,Stress.flow,Stress.spatial,electric] <;> ring
  push_cast
  ring_nf
  simp only [Complex.I_sq,show Complex.I^3 = -Complex.I by rw [pow_succ,Complex.I_sq,neg_one_mul]]
  ring

end
end Physics.ModeReading
