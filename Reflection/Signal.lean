module

public import Reflection.Reading
public import Determination

@[expose] public section

/-!
# Recovering the power from two finite observables
The time derivative `dt` on the histories `Hist` determines the square of the nonzero frequency.
The second observable is the trace of transfer from the null projector into
the strength-two projector, divided by the rank of the moving projector.
The transfer law is the one proved for the pairing `neutral U` with U unitary.
-/

namespace Return.Signal
noncomputable section
open Physics FieldTheory.Foundation Compatibility
open Physics.EightMaxwell (Hist dt)
open Physics.Pairing (neutral)
open Physics.Transfer (clock zero two movingProjector)
open scoped Matrix
set_option maxHeartbeats 1900000
set_option maxRecDepth 4000
local notation "M" => Matrix (Fin 3) (Fin 3) ℂ

theorem moving (x : Hist) : dt (dt (dt x)) = - dt x := by
  apply Prod.ext
  · funext i
    fin_cases i <;> simp [dt,Physics.EightMaxwell.pack,EightMaxwell.cut,Radiation.dt]
  · apply Prod.ext
    · funext i
      fin_cases i <;> simp [dt,Physics.EightMaxwell.pack,EightMaxwell.cut,Radiation.dt]
    · apply Prod.ext
      · funext i
        fin_cases i <;> simp [dt,Physics.EightMaxwell.pack,EightMaxwell.cut,Radiation.dt]
      · funext i
        fin_cases i <;> simp [dt,Physics.EightMaxwell.pack,EightMaxwell.cut,Radiation.dt]

def frequencySq (b : ℝ) : Prop := ∀ x : Hist, dt (dt (dt x)) = (-(b:ℂ)) • dt x

theorem maxwell (b : ℝ) : frequencySq b ↔ b = 1 := by
  constructor
  · intro h
    let x : Hist := (![0,0,0,0,0,1,0,0],0,0,0)
    have q := h x
    rw [moving] at q
    have e : dt x ≠ 0 := by
      intro v
      have e := congrArg (fun z : Hist => z.1 4) v
      norm_num [x,dt,Physics.EightMaxwell.pack,EightMaxwell.cut,Radiation.dt] at e
    apply Complex.ofReal_injective
    rw [Complex.ofReal_one]
    apply smul_left_injective ℂ e
    simpa using congrArg Neg.neg q.symm
  · rintro rfl x
    simpa using moving x

def signal (U : M) (r : Fin 21 → ℝ) (t : ℝ) : ℝ :=
  let S := neutral U
  let C := clock r t
  (zero S * Cᴴ * two S * C * zero S).trace.re / 5

theorem trace_readout {U : M} (h : Uᴴ * U = 1) (r : Fin 21 → ℝ) :
    signal U r = chance 9 := by
  obtain ⟨_,_,_,proj,rank,_,_,_,_,_,_,_,ch⟩ := determination.{0,0}.transfer.2 U h
  have tr : (movingProjector U).trace = 5 := by
    rw [← Physics.Transfer.idem_rank proj.isIdempotentElem,rank]
    norm_num
  funext t
  unfold signal
  dsimp only
  have q := (ch r t).1
  rw [q,Matrix.trace_smul,tr]
  simp [chance,smul_eq_mul,-Complex.ofReal_sin,-Complex.ofReal_pow]

theorem curvature {U : M} (h : Uᴴ * U = 1) (r : Fin 21 → ℝ) :
    deriv (deriv (signal U r)) 0 = 81/2 := by
  rw [trace_readout h,(acceleration _).deriv]
  norm_num

/-- The result holds for every choice of unused frequencies and
every unitary U in the transfer law. -/
theorem recovery {U : M} (h : Uᴴ * U = 1) (r : Fin 21 → ℝ)
    {b : ℝ} (w : frequencySq b) :
    power (d:=5) (-EightCurrent.frequency) = 3/2*b + deriv (deriv (signal U r)) 0 ∧
    4 * variance (-EightCurrent.frequency) = 3/2*b + deriv (deriv (signal U r)) 0 ∧
    3/2*b + deriv (deriv (signal U r)) 0 = 42 := by
  rw [(maxwell _).mp w,curvature h,variance_eq,power_actual]
  norm_num

def negativeReturn (u : ℝ) : Prop := Complex.exp ((u:ℂ)*(2*Real.pi*Complex.I)) = -1

theorem high : negativeReturn (5/2) := by
  unfold negativeReturn
  rw [show ((↑(5/2:ℝ)):ℂ)*(2*Real.pi*Complex.I) =
    (↑(2:ℤ):ℂ)*(2*Real.pi*Complex.I) + Real.pi*Complex.I by push_cast; ring,
    Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,one_mul,Complex.exp_pi_mul_I]

theorem integral : ¬negativeReturn 2 := by
  unfold negativeReturn
  rw [show (↑(2:ℝ):ℂ) = (↑(2:ℤ):ℂ) by norm_num,Complex.exp_int_mul_two_pi_mul_I]
  norm_num

/-- Knowing the sign of just one high-frequency mode after 2π suffices
to resolve the two positive assignments compatible with both squares. -/
theorem resolve {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    ((u-v)^2 = 1 ∧ (3*u+v)^2 = 81) ∧ negativeReturn u ↔
      u = 5/2 ∧ v = 3/2 := by
  rw [ambiguity hu hv]
  constructor
  · rintro ⟨h|h,k⟩
    · exact h
    · rw [h.1] at k
      exact (integral k).elim
  · rintro ⟨rfl,rfl⟩
    exact ⟨.inl ⟨rfl,rfl⟩,high⟩

#print axioms maxwell
#print axioms recovery
#print axioms resolve
end
end Return.Signal
