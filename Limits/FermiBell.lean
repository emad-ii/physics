module

public import Limits.BellBound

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
local notation "N" => Equilibrium.Heat.number
variable {i j k : Mode}

/-- Thermal polarization of a signed mode, 1 − 2 times its occupation. -/
def polar (b : ℝ) (i : Mode) := 1 - 2 * fermi b i

def curve (b : ℝ) (i j k : Mode) :=
  Real.sqrt 2 * polar b i * (polar b j + polar b k)

theorem thermal_pair (b : ℝ) (ij : i ≠ j) :
    state b (signOp i * signOp j) = ↑(polar b i * polar b j) := by
  have e : state b (N i * N j) = (fermi b j : ℂ) * state b (N i) :=
    Equilibrium.Heat.split b j (N i) (other ij.symm true).eq
  simp only [signOp,sub_mul,mul_sub,add_mul,mul_add,one_mul,mul_one,map_sub,map_add,e,
    (spec b).1,occupation,polar,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one,
    Complex.ofReal_ofNat]
  ring

theorem vacuum_pair (i j : Mode) :
    completedWeylState (signOp i * signOp j) = 1 := by
  have e (x : A) (l : Mode) : completedWeylState (x * N l) = 0 := by
    rw [Equilibrium.Heat.number,←mul_assoc,vacuumCyclic.2]
    simp
  have g (l : Mode) : completedWeylState (N l) = 0 := by simpa only [one_mul] using e 1 l
  simp only [signOp,sub_mul,mul_sub,add_mul,mul_add,one_mul,mul_one,map_sub,map_add,e,
    vacuumCyclic.1,g,sub_zero,zero_add]

/-- The very same settings give the vacuum maximum and an exact response at
every temperature. No additional distribution over modes is chosen. -/
theorem score (ij : i ≠ j) (ik : i ≠ k) (b : ℝ) :
    state b (experiment i j k) = ↑(curve b i j k) := by
  rw [operator,map_smul,map_add,thermal_pair b ij,thermal_pair b ik,smul_eq_mul,
    curve]
  simp only [Complex.ofReal_mul,Complex.ofReal_add]
  ring

theorem vacuum (i j k : Mode) :
    completedWeylState (experiment i j k) = ↑(2 * Real.sqrt 2) := by
  rw [operator,map_smul,map_add,vacuum_pair,vacuum_pair,smul_eq_mul,Complex.ofReal_mul]
  push_cast
  ring

theorem from_run {L G : Type*} {S : Foundation.Root.Consequence L G}
    {y : (ℝ → Trial) × AllScales} (r : Entailment.run S y) (h : ℝ)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    Settings (left i j) (left i k) (rPlus i j k) (rMinus i j k) ∧
    (y.2.1 h).report.2.1 (experiment i j k) = ↑(2 * Real.sqrt 2) ∧
    ∀ b : Temp, (y.2.2 h).family b (experiment i j k) = ↑(curve b.val i j k) := by
  rw [((determination.entailment S).complete y |>.mp r).2]
  exact ⟨settings ij ik jk,vacuum i j k,fun b => score ij ik b.val⟩

theorem zero (i : Mode) : polar 0 i = 0 := by
  norm_num [polar,fermi]

theorem lt_one (b : ℝ) (i : Mode) : polar b i < 1 := by
  unfold polar
  linarith [fermi_pos b i]

theorem rising (i : Mode) : StrictMono (fun b => polar b i) := by
  intro a b h
  have e : Real.exp (a * gap i) < Real.exp (b * gap i) :=
    Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right h (gap_pos i))
  have d : fermi b i < fermi a i :=
    one_div_lt_one_div_of_lt (by positivity) (add_lt_add_right e 1)
  change polar a i < polar b i
  unfold polar
  linarith

theorem positive {b : ℝ} (hb : 0 < b) (i : Mode) : 0 < polar b i := by
  rw [←zero i]
  exact rising i hb

theorem strict (i j k : Mode) : StrictMonoOn (fun b => curve b i j k) (Set.Ici 0) := by
  intro a ha b _ hab
  have pa (x : Mode) : 0 ≤ polar a x := by
    rw [← zero x]
    exact (rising x).monotone (show 0 ≤ a from ha)
  have pb := lt_of_le_of_lt (show 0 ≤ a from ha) hab
  simp only [curve,mul_assoc]
  apply mul_lt_mul_of_pos_left _ (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2))
  exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos ((rising i).monotone hab.le)
    (add_lt_add (rising j hab) (rising k hab)) (add_nonneg (pa j) (pa k)) (positive pb i)

end
end Physics.ModeBell
