module

public import Reflection.Return
public import Physics.Inference.Scores
public import Physics.Cascade.EightCurrent

@[expose] public section

/-! # The opening record on the two-level spectrum

Apply the reflection `theta`, the eight values of `frequency`, the probe `power`
and `BinaryComparison.profile` to the uniform ensemble of eight-bit occupations.
The variance is taken over this ensemble. -/

namespace Return
noncomputable section
open FieldTheory.Foundation Compatibility Physics.EightCurrent

/-- The integral relation `Mirrors x y` holds exactly when the score reflection `theta` sends half
of x to half of y. -/
theorem actual_mirror {d : ℕ} (x y : Fin (d+3) → ℤ) :
    Mirrors x y ↔ (fun i => (y i : ℝ)/2) = theta (m := d) (fun i => (x i : ℝ)/2) := by
  have pos : (0:ℝ) < (d:ℝ) + 3 := by positivity
  rw [funext_iff]
  unfold Mirrors
  apply forall_congr'
  intro i
  have real : ((↑(d+3:ℕ) : ℤ) * (y i - x i) = -2 * ∑ j, x j) ↔
      ((d:ℝ)+3) * (↑(y i) - ↑(x i)) = -2 * ∑ j, (x j : ℝ) := by
    norm_cast
  rw [real]
  simp only [theta,mean, ← Finset.sum_div, Nat.cast_add, Nat.cast_ofNat]
  constructor <;> intro h
  · field_simp
    linarith
  · field_simp at h
    linarith

def levels (u v : ℝ) : Fin 8 → ℝ := ![u,u,u,v,v,u,u,u]

theorem actual_frequency : -frequency = levels (5/2) (3/2) := by
  funext i
  fin_cases i <;> norm_num [levels,frequency]

theorem reflect_levels (u v : ℝ) :
    theta (m:=5) (levels u v) = levels (-(u+v)/2) ((v-3*u)/2) := by
  funext i
  fin_cases i <;> norm_num [theta,mean,levels,Fin.sum_univ_succ] <;> ring

theorem profile_reading (u v : ℝ) (y : Fin 8 → ℝ) :
    BinaryComparison.profile (d:=5) y = BinaryComparison.profile (levels u v) ↔
    y = levels u v ∨ y = levels (-(u+v)/2) ((v-3*u)/2) := by
  rw [BinaryComparison.determination.2.2.1,record_iff,reflect_levels]

theorem power_levels (u v : ℝ) :
    power (d:=5) (levels u v) = 6*u^2 + 2*v^2 := by
  rw [power_eq]
  norm_num [euclidean,levels,Fin.sum_univ_succ]
  ring

theorem power_actual : power (d:=5) (-frequency) = 42 := by
  rw [actual_frequency,power_levels]
  norm_num

/-- The energy of one occupation w, the sum of the levels x i over the positions i where w i is
true. -/
def energy (x : Fin 8 → ℝ) (w : Fin 8 → Bool) : ℝ :=
  ∑ i, if w i then x i else 0

def centre (x : Fin 8 → ℝ) : ℝ := (∑ i, x i)/2

theorem energy_centred (x : Fin 8 → ℝ) (w : Fin 8 → Bool) :
    2 * (energy x w - centre x) = ∑ i, x i * Dynamics.Opening.sign (d:=5) w i := by
  unfold energy centre
  rw [mul_sub,mul_div_cancel₀ _ (two_ne_zero (α:=ℝ)),Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold Dynamics.Opening.sign
  split <;> ring

theorem centre_eq (x : Fin 8 → ℝ) :
    (∑ w, energy x w) / (Fintype.card (Fin 8 → Bool) : ℝ) = centre x := by
  let flip : (Fin 8 → Bool) ≃ (Fin 8 → Bool) :=
    ⟨fun w i => !(w i),fun w i => !(w i),by intro w; funext i; simp,by intro w; funext i; simp⟩
  have pair (w : Fin 8 → Bool) : energy x (flip w) + energy x w = 2 * centre x := by
    unfold energy centre
    rw [mul_div_cancel₀ _ (two_ne_zero (α:=ℝ)), ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    cases h : w i <;> simp [flip,h]
  have h := Finset.sum_congr (s₁:=Finset.univ) rfl (fun w _ => pair w)
  rw [Finset.sum_add_distrib, Equiv.sum_comp flip, Finset.sum_const, Finset.card_univ,nsmul_eq_mul] at h
  apply (div_eq_iff (by positivity)).mpr
  linarith

def variance (x : Fin 8 → ℝ) : ℝ :=
  (∑ w, (energy x w - centre x)^2) / (Fintype.card (Fin 8 → Bool) : ℝ)

theorem variance_eq (x : Fin 8 → ℝ) : 4 * variance x = power (d:=5) x := by
  rw [← BinaryComparison.square_average,variance,← mul_div_assoc,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro w _
  rw [← energy_centred]
  ring

theorem thermal_number : variance (-frequency) = 21/2 := by
  have h := (variance_eq _).trans power_actual
  linarith

/-- Scalar probability on the moving subspace in the transfer formula. -/
def chance (g t : ℝ) := Real.sin (g*t/2)^2

theorem acceleration (g : ℝ) :
    HasDerivAt (fun t => deriv (chance g) t) (g^2/2) 0 := by
  have h (t : ℝ) : HasDerivAt (fun x : ℝ => g*x/2) (g/2) t := by
    convert ((hasDerivAt_id' t).const_mul g).div_const 2 using 1
    ring
  have e : (fun t => deriv (chance g) t) =
      (fun t : ℝ => 2 * Real.sin (g*t/2) * (Real.cos (g*t/2) * (g/2))) := by
    funext t
    have e : chance g = (fun x : ℝ => Real.sin (g*x/2)) ^ 2 := by funext x; rfl
    rw [e]
    simpa using ((h t).sin.pow 2).deriv
  rw [e]
  convert (((h 0).sin.const_mul 2).mul ((h 0).cos.mul_const (g/2))) using 1
  norm_num
  ring

theorem return_score (u v : ℝ) :
    power (d:=5) (levels u v) = 3/2*(u-v)^2 + deriv (deriv (chance (3*u+v))) 0 := by
  rw [power_levels,(acceleration _).deriv]
  ring

#print axioms actual_mirror
#print axioms power_actual
#print axioms profile_reading
#print axioms centre_eq
#print axioms variance_eq
#print axioms thermal_number
#print axioms return_score

end
end Return
