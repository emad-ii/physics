module

public import Derivations.GaugePulse
public import Derivations.DoubletMap
public import Derivations.Pairing

@[expose] public section

/-! A homogeneous doublet evolves on the spin background with `BeforeProjection.energy` as its
potential. Its nonzero static solutions have `Higgs.size` 1/4, while the event points have
`Higgs.size` 1. -/
namespace Physics.DoubletFlow
noncomputable section
open Gauge (Pair unitPoint)
open BeforeProjection
open scoped Matrix
set_option maxHeartbeats 1300000

theorem balance (z a : Pair) :
    Higgs.balance energy z a ↔ a + (Higgs.size z - 1/4) • z = 0 := by
  have eq : energy = Higgs.potential (1/4) (-1) 1 := by
    funext x
    unfold energy Higgs.potential
    ring
  rw [eq,Higgs.equation,show 3/4 + -1 + 1 * Higgs.size z = Higgs.size z - 1/4 by ring]

theorem stationary (z : Pair) :
    Higgs.balance energy z 0 ↔ Higgs.size z = 1/4 ∨ z = 0 := by
  rw [balance,zero_add,smul_eq_zero,sub_eq_zero]

theorem size {z : Pair} (h : unitPoint z) (u : ℝ) : Higgs.size (u • z) = u^2 := by
  have e := (unit_iff z).mp h
  simp only [Higgs.size,Pi.smul_apply,Complex.real_smul,Complex.normSq_mul,
    Complex.normSq_ofReal] at *
  rw [← mul_add,e]
  ring

def force (r : ℝ) := (r^2-1/4)*r

theorem stiffness (r : ℝ) :
    HasDerivAt force (3*r^2-1/4) r ∧ (r^2=1/4 → HasDerivAt force (1/2) r) := by
  have e : HasDerivAt force (3*r^2-1/4) r := by
    convert ((((hasDerivAt_id' r).pow 2).sub_const (1/4:ℝ)).mul (hasDerivAt_id' r)) using 1
    · rfl
    norm_num
    ring
  exact ⟨e,fun h => by rwa [show 1/2 = 3*r^2-1/4 by linarith]⟩

def radial := GaugePulse.sech (Real.sqrt 2/2) (1/2)
def speed := GaugePulse.velocity (Real.sqrt 2/2) (1/2)

theorem rescale (t : ℝ) : radial t = GaugePulse.φ (t/(2*Real.sqrt 2)) / 2 := by
  unfold radial GaugePulse.φ GaugePulse.sech
  rw [show Real.sqrt 2 * (t / (2 * Real.sqrt 2)) = 1 / 2 * t by field_simp]
  ring

theorem motion (t : ℝ) :
    HasDerivAt radial (speed t) t ∧ HasDerivAt speed (-force (radial t)) t := by
  refine ⟨GaugePulse.dsech _ _ _,?_⟩
  have e : radial t ^ 2 = 1/2 / Real.cosh (1/2*t)^2 := by
    rw [radial,GaugePulse.sech,div_pow,div_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  have h := GaugePulse.dvelocity (Real.sqrt 2/2) (1/2) t
  change HasDerivAt speed ((1/2:ℝ)^2 * radial t * (1-2/Real.cosh (1/2*t)^2)) t at h
  rw [show -force (radial t) = (1/2:ℝ)^2 * radial t * (1-2/Real.cosh (1/2*t)^2) by
    rw [force,e]; ring]
  exact h

def field (z : Pair) (t : ℝ) := radial t • z
def velocity (z : Pair) (t : ℝ) := speed t • z
def acceleration (z : Pair) (t : ℝ) := (-force (radial t)) • z

theorem solves {z : Pair} (h : unitPoint z) (t : ℝ) :
    HasDerivAt (field z) (velocity z t) t ∧ HasDerivAt (velocity z) (acceleration z t) t ∧
    Higgs.balance energy (field z t) (acceleration z t) := by
  exact ⟨(motion t).1.smul_const z,(motion t).2.smul_const z,by
    rw [balance,field,size h,acceleration,force,smul_smul,neg_smul,neg_add_cancel]⟩

/-- The index is 1 if the last slot of the occupation pattern is set, and 0 otherwise. By `channel`
it is the only index `k` for which `weight k` cancels the total hypercharge of the pattern and its
partner. -/
def column (x : Family.EvenFive) : Fin 2 := if x.val 4 then 1 else 0
def weight : Fin 2 → ℤ := ![Gauge.hypercharge 4,-Gauge.hypercharge 4]

theorem channel (x : Family.EvenFive) (k : Fin 2) :
    Gauge.total Gauge.hypercharge x + Gauge.total Gauge.hypercharge (Yukawa.partner x) +
      weight k = 0 ↔ k = column x := by
  rw [(Yukawa.pairing x).2.2.2]
  fin_cases k <;> cases e : x.val 4 <;> norm_num [weight,column,Gauge.hypercharge,e]

open DoubletMap SignedMass
theorem diagonal {A : V} (g : Aᴴ * A = (2:ℂ) • (1:F))
    {z : Pair} (h : unitPoint z) (t : ℝ) :
    (insert A (field z t))ᴴ * insert A (field z t) =
      (2*(radial t:ℂ)^2) • (1:Square) ∧
    (insert A z)ᴴ * insert A z = (2:ℂ) • (1:Square) ∧
    ∀ w, Higgs.balance energy w 0 → w ≠ 0 →
      (insert A w)ᴴ * insert A w = (1/2:ℂ) • (1:Square) := by
  rw [DoubletMap.diagonal g,DoubletMap.diagonal g,field,size h,(unit_iff z).mp h]
  refine ⟨by push_cast; rfl,by simp,?_⟩
  intro w eq nz
  rw [DoubletMap.diagonal g,((stationary w).mp eq).resolve_right nz]
  norm_num

end
end Physics.DoubletFlow
