module

public import Limits.FermiBell

@[expose] public section

namespace Physics.ModeBell
open FieldTheory.Vacuum FieldTheory.Vacuum.WeylOccupation FieldTheory.Vacuum.WeylBasis
open Equilibrium.Heat
open VacuumBell (binary chsh)
open scoped ComplexOrder Topology
noncomputable section
local notation "A" => FieldAlgebra
local notation "St" => State FieldAlgebra
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 140000

open Filter

private theorem alignment {ι : Type*} {l : Filter ι} {b : ι → ℝ} {i : ι → Mode}
    (h : Tendsto (fun n => b n * gap (i n)) l atTop) :
    Tendsto (fun n => polar (b n) (i n)) l (𝓝 1) := by
  have e : Tendsto (fun n => 1 + Real.exp (b n * gap (i n))) l atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one) (Real.tendsto_exp_atTop.comp h)
  have z : Tendsto (fun n => fermi (b n) (i n)) l (𝓝 0) := by
    simp only [fermi,one_div]
    exact tendsto_inv_atTop_zero.comp e
  simpa only [polar,mul_zero,sub_zero] using
    (tendsto_const_nhds (x := (1:ℝ))).sub ((tendsto_const_nhds (x := (2:ℝ))).mul z)

private theorem approach {ι : Type*} {l : Filter ι} {b : ι → ℝ} {i j k : ι → Mode}
    (x : Tendsto (fun n => polar (b n) (i n)) l (𝓝 1))
    (y : Tendsto (fun n => polar (b n) (j n)) l (𝓝 1))
    (z : Tendsto (fun n => polar (b n) (k n)) l (𝓝 1)) :
    Tendsto (fun n => curve (b n) (i n) (j n) (k n)) l (𝓝 (2 * Real.sqrt 2)) := by
  rw [show 2 * Real.sqrt 2 = Real.sqrt 2 * 1 * (1 + 1) by ring]
  exact (tendsto_const_nhds.mul x).mul (y.add z)

theorem cold (i j k : Mode) :
    Tendsto (fun b => curve b i j k) atTop (𝓝 (2 * Real.sqrt 2)) := by
  have p (x : Mode) : Tendsto (fun b => polar b x) atTop (𝓝 1) :=
    alignment (i := fun _ => x) (b := id) (tendsto_id.atTop_mul_const (gap_pos x))
  exact approach (b := id) (i := fun _ => i) (j := fun _ => j) (k := fun _ => k)
    (p i) (p j) (p k)

theorem hot (i j k : Mode) : curve 0 i j k = 0 := by
  simp [curve,zero]

theorem continuous_curve (i j k : Mode) : Continuous (fun b => curve b i j k) := by
  have e (x : Mode) : Continuous (fun b => polar b x) := by
    unfold polar fermi
    fun_prop (disch := intro b; positivity)
  exact (continuous_const.mul (e i)).mul ((e j).add (e k))

theorem high : 2 < 2 * Real.sqrt 2 := by
  nlinarith [Real.sq_sqrt (show (2:ℝ) ≥ 0 by norm_num),Real.sqrt_nonneg 2]

/-- Every fixed triple gives a strictly monotone thermometer, and the
binary comparison has exactly one threshold for violation. -/
theorem threshold (i j k : Mode) :
    ∃! b : ℝ, 0 < b ∧ curve b i j k = 2 ∧
      ∀ d : ℝ, 0 ≤ d → (2 < curve d i j k ↔ b < d) := by
  obtain ⟨m,hm,e⟩ := ((eventually_ge_atTop (0:ℝ)).and
    ((cold i j k).eventually (lt_mem_nhds high))).exists
  obtain ⟨b,hb,h⟩ := intermediate_value_Icc hm (continuous_curve i j k).continuousOn
    (show (2:ℝ) ∈ Set.Icc (curve 0 i j k) (curve m i j k) from
     ⟨by rw [hot];norm_num,le_of_lt e⟩)
  change curve b i j k = 2 at h
  have p : 0 < b := lt_of_le_of_ne hb.1 (by
    rintro rfl
    rw [hot] at h
    norm_num at h)
  refine ⟨b,⟨p,h,fun d hd => ?_⟩,?_⟩
  · simpa only [h] using (strict i j k).lt_iff_lt (show 0 ≤ b from hb.1) (show 0 ≤ d from hd)
  · intro d hd
    exact (strict i j k).injOn hd.1.le hb.1 (hd.2.1.trans h.symm)

/-- Choose one actual eigenmode in each negative-frequency shell. -/
def shell (n : ℕ) : Mode := (Frequency.attained n).choose

theorem shell_gap (n : ℕ) : gap (shell n) = (n:ℝ) + 3/2 := by
  rw [gap,shell,(Frequency.attained n).choose_spec,abs_neg,abs_of_pos (by positivity)]

theorem distinct : Function.Injective shell := by
  intro i j h
  have t := congrArg gap h
  rw [shell_gap,shell_gap] at t
  exact_mod_cast add_right_cancel t

theorem shells : Tendsto (fun n => gap (shell n)) atTop atTop := by
  refine tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ)) ?_ tendsto_natCast_atTop_atTop
  intro n
  rw [shell_gap]; linarith

/-- For fixed positive inverse temperature use three consecutive shells.
The excitation energy grows with the shell index. -/
def scan (b : ℝ) (n : ℕ) := curve b (shell n) (shell (n+1)) (shell (n+2))

theorem ultraviolet {b : ℝ} (hb : 0 < b) :
    Tendsto (scan b) atTop (𝓝 (2 * Real.sqrt 2)) := by
  have t : Tendsto (fun n => polar b (shell n)) atTop (𝓝 1) :=
    alignment (b := fun _ => b) (i := shell) (shells.const_mul_atTop hb)
  exact approach (b := fun _ => b) (i := shell) (j := fun n => shell (n+1))
    (k := fun n => shell (n+2)) t (t.comp (tendsto_add_atTop_nat 1))
      (t.comp (tendsto_add_atTop_nat 2))

theorem window (n : ℕ) :
    let i := shell n
    let j := shell (n+1)
    let k := shell (n+2)
    Settings (left i j) (left i k) (rPlus i j k) (rMinus i j k) ∧
    ∀ b : ℝ, (state b (experiment i j k)).re = scan b n := by
  have e : shell n ≠ shell (n+1) := distinct.ne (by omega)
  have f : shell n ≠ shell (n+2) := distinct.ne (by omega)
  have g : shell (n+1) ≠ shell (n+2) := distinct.ne (by omega)
  refine ⟨settings e f g,?_⟩
  intro b
  rw [score e f,Complex.ofReal_re]
  rfl

end
end Physics.ModeBell
