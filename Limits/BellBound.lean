module

public import Limits.BellSettings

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

open MeasureTheory
variable {a b c d : A} {φ : St}

/-- A comparison with a single probability space and bounded local response
functions. This restates the obstruction of #10 using only the score inequality. -/
theorem excludes (v : 2 < (φ (chsh a b c d)).re)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (x y z w : VacuumBell.Response μ) :
    ¬ VacuumBell.Reproduces φ a b c d x y z w := by
  rintro ⟨ac,ad,bc,bd⟩
  rw [chsh,mul_add,mul_sub,map_add,map_add,map_sub,Complex.add_re,Complex.add_re,
    Complex.sub_re,ac,ad,bc,bd] at v
  exact (not_lt_of_ge ((le_abs_self _).trans (VacuumBell.mixture x y z w))) v

theorem sq_nonneg (φ : St) {w : A} (h : star w = w) : 0 ≤ (φ (w*w)).re := by
  have g : φ 0 ≤ φ (star w * w) := φ.monotone (star_mul_self_nonneg w)
  rw [h,map_zero] at g
  exact g.1

private theorem sq_diff (u : φ 1 = 1) {x y : A} (hx : binary x)
    (hy : star y = y) (c : Commute x y) :
    2 * Real.sqrt 2 * (φ (x*y)).re ≤ 2 + (φ (y*y)).re := by
  let t : ℂ := ↑(Real.sqrt 2)
  have t2 : t*t = 2 := by
    unfold t
    rw [←Complex.ofReal_mul,←sq,Real.sq_sqrt (by norm_num)];norm_num
  have s : star (t • x - y) = t • x - y := by
    simp only [star_sub,star_smul,hx.1,hy]
    simp [t]
  have p := sq_nonneg φ s
  rw [sub_mul,mul_sub,mul_sub,smul_mul_assoc,mul_smul_comm,smul_smul,t2,hx.2,
    smul_mul_assoc,mul_smul_comm,←c.eq,map_sub,map_sub,map_sub,map_smul,map_smul,u] at p
  simp only [smul_eq_mul,mul_one,t,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    Complex.re_ofNat] at p
  linarith

private theorem sum_squares (hc : binary c) (hd : binary d) :
    (c+d)*(c+d)+(c-d)*(c-d) = 1+1+(1+1) := by
  rw [add_mul,mul_add,mul_add,sub_mul,mul_sub,mul_sub,hc.2,hd.2]
  abel

/-- Tsirelson's bound for all commuting binary CAR measurements.
Only positivity and normalization are required of the state. -/
theorem Settings.bound (s : Settings a b c d) (u : φ 1 = 1) :
    (φ (chsh a b c d)).re ≤ 2 * Real.sqrt 2 := by
  have l := sq_diff u s.binary_a (show star (c+d) = c+d by
    rw [star_add,s.binary_c.1,s.binary_d.1]) (s.ac.add_right s.ad)
  have r := sq_diff u s.binary_b (show star (c-d) = c-d by
    rw [star_sub,s.binary_c.1,s.binary_d.1]) (s.bc.sub_right s.bd)
  have h := congrArg (fun z => (φ z).re) (sum_squares s.binary_c s.binary_d)
  simp only [map_add,u,Complex.add_re,Complex.one_re] at h
  rw [chsh,map_add,Complex.add_re]
  apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2))
  nlinarith [Real.sq_sqrt (show (2:ℝ) ≥ 0 by norm_num)]

private theorem trace_cancel (u : TraceLaw φ) {x : A} (e : Commute x c) :
    φ (x*(c*d)) = φ (x*(d*c)) := by
  rw [←mul_assoc,e.eq,mul_assoc,u.2 c (x*d),mul_assoc]

private theorem zero_cross (u : TraceLaw φ) {x y : A} (a : Commute x c)
    (b : Commute y c) (k : Commute y d) (hc : binary c) (hd : binary d) :
    φ ((x*(c+d))*(y*(c-d))) = 0 := by
  rw [←mul_assoc,mul_assoc x,←(b.add_right k).eq,←mul_assoc x,mul_assoc,
    add_mul,mul_sub,mul_sub,hc.2,hd.2]
  have eq : 1 - c*d + (d*c-1) = d*c-c*d := by abel
  rw [eq,mul_sub,map_sub,trace_cancel u (a.mul_left b),sub_self]

private theorem diag_term {x y : A} (hx : binary x) (p : Commute x y) :
    x*y*(x*y) = y*y := by
  rw [←mul_assoc,mul_assoc x y,←p.eq,←mul_assoc,hx.2,one_mul]

theorem Settings.trace_sq (s : Settings a b c d) (u : TraceLaw φ) :
    φ (chsh a b c d * chsh a b c d) = 4 := by
  have q := zero_cross u s.ac s.bc s.bd s.binary_c s.binary_d
  have r : φ (b*(c-d)*(a*(c+d))) = 0 := (u.2 _ _).trans q
  rw [chsh,add_mul,mul_add (a*(c+d)),mul_add (b*(c-d)),map_add,map_add,map_add,q,r,add_zero,zero_add,
    diag_term s.binary_a (s.ac.add_right s.ad),diag_term s.binary_b (s.bc.sub_right s.bd),
    ←map_add,sum_squares s.binary_c s.binary_d,map_add,map_add,u.1]
  norm_num

/-- In the tracial endpoint even unrestricted commuting binary settings
obey the classical score bound. -/
theorem Settings.trace_bound (s : Settings a b c d) (u : TraceLaw φ) :
    (φ (chsh a b c d)).re ≤ 2 := by
  let y := chsh a b c d
  have h : star y = y := by
    unfold y chsh
    rw [star_add,star_mul,star_mul,star_add,star_sub,s.binary_c.1,s.binary_d.1,
      s.binary_a.1,s.binary_b.1,(s.ac.add_right s.ad).eq,(s.bc.sub_right s.bd).eq]
  have p := sq_nonneg φ (show star (y-(1+1)) = y-(1+1) by rw [star_sub,h,star_add,star_one])
  have z : φ (y*y) = 4 := s.trace_sq u
  simp only [sub_mul,mul_sub,add_mul,mul_add,mul_one,one_mul,map_sub,map_add,z,u.1,
    Complex.add_re,Complex.sub_re,Complex.one_re,Complex.re_ofNat] at p
  change (φ y).re ≤ 2
  linarith

end
end Physics.ModeBell
