module

public import Limits.BellWindows
public import Limits.ModeAverage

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
variable {φ : St} {a b c d w : A}

private def defect (x y : A) := (↑(Real.sqrt 2) : ℂ) • x - y

private theorem evaluate (u : φ 1 = 1) (hx : binary a)
    (hy : star w = w) (p : Commute a w) :
    (φ (star (defect a w) * defect a w)).re =
      2 + (φ (w*w)).re - 2*Real.sqrt 2 * (φ (a*w)).re := by
  let t : ℂ := ↑(Real.sqrt 2)
  have t2 : t*t = 2 := by
    unfold t
    rw [←Complex.ofReal_mul,←sq,Real.sq_sqrt (by norm_num)];norm_num
  have s : star (defect a w) = defect a w := by
    simp [defect,hx.1,hy]
  rw [s]
  change (φ ((t • a - w)*(t • a - w))).re = _
  rw [sub_mul,mul_sub,mul_sub,smul_mul_assoc,mul_smul_comm,smul_smul,t2,hx.2,
    smul_mul_assoc,mul_smul_comm,←p.eq,map_sub,map_sub,map_sub,map_smul,map_smul,u]
  simp only [smul_eq_mul,mul_one,t,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,Complex.re_ofNat]
  ring

private theorem sos (s : Settings a b c d) (u : φ 1 = 1) :
    (φ (star (defect a (c+d)) * defect a (c+d))).re +
    (φ (star (defect b (c-d)) * defect b (c-d))).re =
    8 - 2 * Real.sqrt 2 * (φ (chsh a b c d)).re := by
  have h : (c+d)*(c+d)+(c-d)*(c-d) = 1+1+(1+1) := by
    rw [add_mul,mul_add,mul_add,sub_mul,mul_sub,mul_sub,s.binary_c.2,s.binary_d.2]
    abel
  have e := congrArg (fun z => (φ z).re) h
  simp only [map_add,u,Complex.add_re,Complex.one_re] at e
  rw [evaluate u s.binary_a (by rw [star_add,s.binary_c.1,s.binary_d.1]) (s.ac.add_right s.ad),
    evaluate u s.binary_b (by rw [star_sub,s.binary_c.1,s.binary_d.1]) (s.bc.sub_right s.bd),
    chsh,map_add,Complex.add_re]
  linarith

private theorem nonneg_sq (φ : St) (w : A) : 0 ≤ φ (star w*w) := by
  have h : φ 0 ≤ φ (star w*w) := φ.monotone (star_mul_self_nonneg w)
  rwa [map_zero] at h

private theorem detect (φ : St) (w : A) (e : (φ (star w*w)).re = 0) :
    φ (star w*w) = 0 := by
  exact Complex.ext e (nonneg_sq φ w).2.symm

/-- For strictly positive exchange odds every *fixed* set of commuting
binary observables falls strictly short of the quantum upper bound. -/
theorem Settings.strict_bound (s : Settings a b c d) {q : Mode → ℝ}
    (h : Fits q φ) (pos : ∀ i, 0 < q i) :
    (φ (chsh a b c d)).re < 2 * Real.sqrt 2 := by
  refine lt_of_le_of_ne (s.bound h.1) ?_
  intro eq
  have e := sos s h.1
  rw [eq,show 8 - 2 * Real.sqrt 2 * (2 * Real.sqrt 2) = 0 by
    nlinarith [Real.sq_sqrt (show (2:ℝ) ≥ 0 by norm_num)]] at e
  obtain ⟨l,r⟩ := (add_eq_zero_iff_of_nonneg
    (show 0 ≤ (φ (star (defect a (c+d)) * defect a (c+d))).re from (nonneg_sq _ _).1)
    (show 0 ≤ (φ (star (defect b (c-d)) * defect b (c-d))).re from (nonneg_sq _ _).1)).mp e
  have v := sos s (spec 0).1
  rw [trace_zero h pos (detect φ _ l),trace_zero h pos (detect φ _ r),Complex.zero_re] at v
  have m := s.trace_bound ((trace_iff (state 0)).mpr rfl)
  have g := mul_le_mul_of_nonneg_left m (Real.sqrt_nonneg 2)
  have f : Real.sqrt 2 < 2 := by
    nlinarith [Real.sq_sqrt (show (2:ℝ) ≥ 0 by norm_num)]
  linarith

/-- Values over the full set of commuting binary settings in the same algebra. -/
def scores (φ : St) : Set ℝ := {x | ∃ a b c d, Settings a b c d ∧
  (φ (chsh a b c d)).re = x}

theorem vacuum_max : IsGreatest (scores completedWeylState) (2*Real.sqrt 2) := by
  constructor
  · refine ⟨_,_,_,_,(window 0).1,?_⟩
    exact congrArg Complex.re (vacuum _ _ _)
  · rintro _ ⟨a,b,c,d,s,rfl⟩
    exact s.bound vacuumCyclic.1

theorem trace_max (u : TraceLaw φ) : IsGreatest (scores φ) 2 := by
  constructor
  · have b : binary 1 := ⟨star_one _,one_mul _⟩
    have c := Commute.refl (1:A)
    refine ⟨1,1,1,1,⟨b,b,b,b,c,c,c,c⟩,?_⟩
    simp only [chsh,one_mul,sub_self,add_zero,map_add,u.1,Complex.add_re,Complex.one_re]
    norm_num
  · rintro _ ⟨a,b,c,d,s,rfl⟩
    exact s.trace_bound u

theorem thermal_sup {t : ℝ} (pos : 0 < t) :
    IsLUB (scores (state t)) (2*Real.sqrt 2) ∧ 2*Real.sqrt 2 ∉ scores (state t) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro _ ⟨a,b,c,d,s,rfl⟩
    exact s.bound (spec t).1
  · intro u hu
    refine le_of_tendsto (ultraviolet pos) (Eventually.of_forall fun n => ?_)
    exact hu (show scan t n ∈ scores (state t) from ⟨_,_,_,_,(window n).1,(window n).2 t⟩)
  · rintro ⟨a,b,c,d,s,h⟩
    exact (s.strict_bound (spec t) (odds_pos t)).ne h

end
end Physics.ModeBell
