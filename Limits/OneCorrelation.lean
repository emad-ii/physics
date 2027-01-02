module

public import Limits.CurrentMoment

@[expose] public section

namespace Physics.CurrentPurity
noncomputable section
open EightCurrent Matrix
open scoped ComplexOrder
open EventPairs (Signal)
open Complex (I)
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 140000

open EventPairs (Site)
open FieldTheory.Vacuum FieldTheory.Vacuum.ConcreteWeyl FieldTheory.Vacuum.Geometry

def opposite (x : Site) : Site :=
  ⟨-x.val,mem_sphere_zero_iff_norm.mpr (by rw [norm_neg];exact mem_sphere_zero_iff_norm.mp x.2)⟩

theorem chart_opp (x : Site) : Affine.chart (opposite x).val = -Affine.chart x.val := by
  funext i
  fin_cases i <;> simp [Affine.chart,opposite] <;> ring

theorem add_T (r : ℂ) (z : Gauge.Pair) : T r z + T r (-z) = (2:ℂ) • T 0 z := by
  have e : Affine.mate (-z) = -Affine.mate z := by
    funext i
    fin_cases i <;> simp [Affine.mate]
  ext i j
  fin_cases j <;> simp [T,e,Matrix.mulVec_neg] <;> ring

theorem central (r : ℂ) (z : Gauge.Pair) (D : Three) :
    T r z * K D * (T 0 z)ᴴ = low D := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [T,K,Matrix.mul_apply,Fin.sum_univ_succ]

theorem paired (t : ℝ) (x : Site) (D : Three) :
    waves t x * K D * (waves t (opposite x))ᴴ = (2:ℂ) • low D := by
  have h : silent (K D) := (silent_iff _).mpr
    ⟨D,rfl,fun _ e => determination.{0,0}.eightCurrent.injectiveK e.symm⟩
  have l := EventPairs.diagonal_zero h t x
  have u : Evolution.phase (-3/2) t * star (Evolution.phase (-3/2) t) = 1 := by
    rw [Complex.star_def, Complex.mul_conj,Complex.normSq_eq_norm_sq,Evolution.norm_phase]
    norm_num
  have a := determination.{0,0}.eightCurrent.waves
  rw [←zero_add (waves t x * K D * (waves t (opposite x))ᴴ),←l,←Matrix.mul_add,
    ←conjTranspose_add,a,a,chart_opp,←smul_add,add_T,conjTranspose_smul,conjTranspose_smul,
    Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_smul,smul_smul,u,one_smul,
    central]
  simp

def scalar (t : ℝ) (x : Site) (M : Eight) :=
  (waves t x * M * (waves t (opposite x))ᴴ).trace.re

theorem change_scalar (t : ℝ) (x : Site) {M N : Eight} (h : Same M N) :
    scalar t x M - scalar t x N = -2 * (moment M - moment N) := by
  have e : scalar t x M - scalar t x N = scalar t x (M-N) := by
    simp [scalar,Matrix.mul_sub,Matrix.sub_mul]
  obtain ⟨D,f,_⟩ := (silent_iff _).mp ((readings _ _).mp h)
  rw [e,←moment_sub,f,scalar,paired,increment,Matrix.trace_smul]
  simp [low,trace,Fin.sum_univ_two]
  ring

theorem one (t : ℝ) (x : Site) (w : Signal) (M : Eight) (p : M.PosSemidef) :
    Same M (outer w) ∧ scalar t x M = scalar t x (outer w) ↔ M = outer w := by
  rw [←mixed w M p]
  apply and_congr_right
  intro h
  exact ⟨fun e => by linarith [change_scalar t x h],
    fun e => by linarith [change_scalar t x h]⟩

theorem same_segment (t : ℝ) (x : Site) (w : Signal) {M N : Eight}
    (p : M.PosSemidef) (q : N.PosSemidef) (l : Same M (outer w)) (r : Same N (outer w)) :
    scalar t x M = scalar t x N ↔ M = N := by
  refine ⟨fun e => ?_,fun g => congrArg (scalar t x) g⟩
  have m : moment M = moment N := by
    linarith only [e,change_scalar t x l,change_scalar t x r]
  by_cases a : M = outer w
  · exact a.trans ((mixed w N q).mp ⟨r,m.symm.trans (congrArg moment a)⟩).symm
  by_cases b : N = outer w
  · exact ((mixed w M p).mp ⟨l,m.trans (congrArg moment b)⟩).trans b.symm
  obtain ⟨u,v,z,rfl⟩ := split w
  have fixed (P : Eight) (pos : P.PosSemidef) (obs : Same P (outer (assemble8 u v z)))
      (diff : P ≠ outer (assemble8 u v z)) :
      P - outer (assemble8 u v z) =
        K ((((moment P - moment (outer (assemble8 u v z)))/2 / (2 * size v^2):ℝ):ℂ)
        • outer (direction v)) := by
    obtain ⟨D,h,_⟩ := (silent_iff _).mp ((readings _ _).mp obs)
    have nz : D ≠ 0 := by
      rintro rfl
      rw [show K 0 = 0 from map_zero invisibleMap] at h
      exact diff (sub_eq_zero.mp h)
    rw [sub_eq_iff_eq_add'.mp h] at pos
    rw [←moment_sub,h,increment,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact congrArg K (ray pos nz)
  have h := fixed M p l a
  rw [m,←fixed N q r b] at h
  exact sub_left_inj.mp h

end
end Physics.CurrentPurity
