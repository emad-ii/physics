module

public import Physics.Cascade.EightLinear
public import Physics.Cascade.Vacuum

@[expose] public section

/-! Recovering the evaluation planes and their null relation from the current kernel. -/
namespace Physics.EightEvent
noncomputable section
open Matrix EightCurrent FieldTheory.Vacuum.Geometry FieldTheory.Vacuum.ConcreteWeyl
open Gauge (Pair Two unitPoint)
open Complex (I)
open scoped ComplexOrder
set_option maxHeartbeats 3800000

variable {n : ℕ}
abbrev Frame (n : ℕ) := Matrix (Fin 8) (Fin n) ℂ
abbrev Rows (n : ℕ) := Matrix (Fin 2) (Fin n) ℂ

def base (X : Frame n) : Rows n := fun i => ![X 3,X 4] i
def block (X : Frame n) (i : Fin 3) : Rows n := fun k => ![![X 0,X 1,X 2] i,![X 5,X 6,X 7] i] k

/-- Every matrix K D hidden from the currents has zero compression to the columns of X. An
invertible change of basis of these columns preserves the condition. -/
def Null (X : Frame n) : Prop := ∀ D, Xᴴ * K D * X = 0

/-- Use the unitary on the evaluation side. The graph therefore contains its adjoint. -/
def graph (U : Two) : Frame 2 := fun k =>
  ![(clifford 0 * U)ᴴ 0,(clifford 1 * U)ᴴ 0,(clifford 2 * U)ᴴ 0,
    (1 : Two) 0,(1 : Two) 1,(clifford 0 * U)ᴴ 1,(clifford 1 * U)ᴴ 1,(clifford 2 * U)ᴴ 1] k

def chart (r : ℂ) (z : Pair) : Two := !![r*z 0,-(r*star (z 1));r*z 1,r*star (z 0)]

private theorem chart_graph (r : ℂ) (z : Pair) : graph (chart r z) = (T r z)ᴴ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [graph,chart,T,Affine.mate,mul_apply,mulVec,dotProduct,Fin.sum_univ_two] <;> ring

private theorem gram (X : Frame n) (h : Null X) (i j : Fin 3) :
    (block X i)ᴴ * block X j = (base X)ᴴ * (clifford i * (clifford j)ᴴ) * base X := by
  have eq : Xᴴ * K (single i j 1) * X =
      (block X i)ᴴ * block X j - (base X)ᴴ * (clifford i * (clifford j)ᴴ) * base X := by
    ext u v
    fin_cases i <;> fin_cases j <;>
      norm_num [K,low,trace,block,base,clifford,spinA,spinB,spinC,vecMul,dotProduct,mul_apply,Fin.sum_univ_succ,
        single_apply,Complex.star_def,Complex.conj_I,Complex.I_mul_I] <;> ring
  exact sub_eq_zero.mp (eq.symm.trans (h _))

private theorem injective {X : Frame n} (h : Null X) (m : Function.Injective X.mulVec) :
    Function.Injective (base X).mulVec := by
  intro v w e
  let t := v-w
  have b : base X *ᵥ t = 0 := by rw [show t = v-w from rfl,mulVec_sub,e,sub_self]
  have a (i) : block X i *ᵥ t = 0 := by
    rw [← conjTranspose_mul_self_mulVec_eq_zero,gram X h i i,← mulVec_mulVec,b,mulVec_zero]
  apply m
  rw [← sub_eq_zero,← mulVec_sub]
  change X *ᵥ t = 0
  funext k
  fin_cases k
  · exact congrFun (a 0) 0
  · exact congrFun (a 1) 0
  · exact congrFun (a 2) 0
  · exact congrFun b 0
  · exact congrFun b 1
  · exact congrFun (a 0) 1
  · exact congrFun (a 1) 1
  · exact congrFun (a 2) 1

private theorem size {X : Frame n} (h : Null X) (m : Function.Injective X.mulVec) : n ≤ 2 := by
  have r := LinearMap.finrank_le_finrank_of_injective (f := (base X).mulVecLin) (injective h m)
  simpa using r

private theorem graph_base (U : Two) : base (graph U) = 1 := by
  ext i j
  fin_cases i <;> rfl

private theorem graph_inj : Function.Injective graph := by
  intro U V e
  have g (A : Two) : block (graph A) 0 = (clifford 0 * A)ᴴ := by
    ext i j
    fin_cases i <;> rfl
  have eq := congrArg (fun X => block X 0) e
  simp only [g,conjTranspose_inj] at eq
  have neg := congrArg (fun X => clifford 0 * X) eq
  have sq : clifford 0 * clifford 0 = -1 := spin_clifford_table.1
  simpa only [← Matrix.mul_assoc,sq,neg_mul,one_mul,neg_inj] using neg

private theorem normalizeFrame (X : Frame 2) (h : Null X) (b : base X = 1) :
    ∃! U : Two, Uᴴ * U = 1 ∧ X = graph U := by
  have q (i j) : (block X i)ᴴ * block X j = clifford i * (clifford j)ᴴ := by
    simpa only [b,conjTranspose_one,one_mul,mul_one] using gram X h i j
  have a : (clifford 0)ᴴ * clifford 0 = 1 := by
    have s : (clifford 0)ᴴ = -clifford 0 := by
      ext i j
      exact clifford_skew 0 j i
    rw [s,neg_mul,show clifford 0 * clifford 0 = -1 from spin_clifford_table.1,neg_neg]
  let U := (clifford 0)ᴴ * (block X 0)ᴴ
  have u : U * Uᴴ = 1 := by
    unfold U
    rw [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_conjTranspose,
      Matrix.mul_assoc,← Matrix.mul_assoc (block X 0)ᴴ,q,Matrix.mul_assoc,a,mul_one,a]
  have l := mul_eq_one_comm.mp u
  have z (i) : block X i = (clifford i * U)ᴴ := by
    have e : U * block X i = (clifford i)ᴴ := by
      unfold U
      rw [Matrix.mul_assoc,q,← Matrix.mul_assoc,a,one_mul]
    rw [conjTranspose_mul,← e,← Matrix.mul_assoc,l,one_mul]
  have e : X = graph U := by
    ext i j
    fin_cases i
    · exact congrFun (congrFun (z 0) 0) j
    · exact congrFun (congrFun (z 1) 0) j
    · exact congrFun (congrFun (z 2) 0) j
    · exact congrFun (congrFun b 0) j
    · exact congrFun (congrFun b 1) j
    · exact congrFun (congrFun (z 0) 1) j
    · exact congrFun (congrFun (z 1) 1) j
    · exact congrFun (congrFun (z 2) 1) j
  exact ⟨U,⟨l,e⟩,fun _ h => graph_inj (h.2.symm.trans e)⟩

private theorem normalize (X : Frame 2) (h : Null X) (m : Function.Injective X.mulVec) :
    ∃! U : Two, Uᴴ * U = 1 ∧ X = graph U * base X := by
  let C := base X
  have d := (isUnit_iff_isUnit_det C).mp (mulVec_injective_iff_isUnit.mp (injective h m))
  have a : base (X * C⁻¹) = 1 := by
    have y : base (X * C⁻¹) = C * C⁻¹ := by
      ext i j
      fin_cases i <;> rfl
    exact y.trans (mul_nonsing_inv _ d)
  have b : Null (X * C⁻¹) := by
    intro D
    calc
      _ = C⁻¹ᴴ * (Xᴴ * K D * X) * C⁻¹ := by simp only [conjTranspose_mul,Matrix.mul_assoc]
      _ = 0 := by rw [h D,Matrix.mul_zero,Matrix.zero_mul]
  obtain ⟨U,⟨u,e⟩,uniq⟩ := normalizeFrame _ b a
  refine ⟨U,⟨u,?_⟩,fun V v => uniq V ⟨v.1,?_⟩⟩
  · rw [← e,Matrix.mul_assoc,nonsing_inv_mul _ d,Matrix.mul_one]
  · rw [v.2,Matrix.mul_assoc,mul_nonsing_inv _ d,Matrix.mul_one]

private theorem chart_unit {r : ℂ} {z : Pair} (hr : r * star r = 1) (hz : unitPoint z) :
    (chart r z)ᴴ * chart r z = 1 := by
  rw [unitPoint, Fin.sum_univ_two] at hz
  simp at hr hz
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [chart,mul_apply,Fin.sum_univ_two] <;>
    first | ring1 | linear_combination (r * starRingEnd ℂ r) * hz + hr

private theorem phase_unit (t : ℝ) : Clock.phase t * star (Clock.phase t) = 1 := by
  simp [Clock.phase,← Complex.exp_conj,← Complex.exp_add]

private theorem chart_surj (U : Two) (h : Uᴴ * U = 1) :
    ∃ (r : ℂ) (z : Pair), r * star r = 1 ∧ unitPoint z ∧ U = chart r z := by
  have e : star U.det * U.det = 1 := by
    rw [← det_conjTranspose,← det_mul,h,det_one]
  have m := congrArg norm e
  rw [norm_mul,norm_star,norm_one] at m
  have u : ‖U.det‖ = 1 := by nlinarith [norm_nonneg U.det]
  let t := U.det.arg/2
  let r := Clock.phase t
  have hr : r * star r = 1 := phase_unit t
  have rr : r*r = U.det := by
    have a := Complex.norm_mul_exp_arg_mul_I U.det
    rw [u,Complex.ofReal_one,one_mul] at a
    unfold r Clock.phase t
    rw [← Complex.exp_add,← add_mul,← Complex.ofReal_add,add_halves,a]
  have g : U.adjugate = U.det • Uᴴ := by
    calc
      _ = (U.adjugate * U) * Uᴴ := by rw [Matrix.mul_assoc,mul_eq_one_comm.mp h,mul_one]
      _ = _ := by rw [adjugate_mul,Matrix.smul_mul,one_mul]
  have a := congrFun (congrFun g 0) 0
  have b := congrFun (congrFun g 0) 1
  simp [adjugate_fin_two] at a b
  let z : Pair := fun i => star r * U i 0
  have p := congrFun (congrFun h 0) 0
  simp [mul_apply,Fin.sum_univ_two] at p
  refine ⟨r,z,hr,?_,?_⟩
  · simp at hr
    simp [unitPoint,Fin.sum_univ_two,z]
    linear_combination (r * starRingEnd ℂ r) * p + hr
  · simp at hr
    ext i j
    fin_cases i <;> fin_cases j <;> simp [chart,z]
    · rw [← mul_assoc,hr,one_mul]
    · linear_combination -b + starRingEnd ℂ (U 1 0) * rr
    · rw [← mul_assoc,hr,one_mul]
    · linear_combination a - starRingEnd ℂ (U 0 0) * rr

/-- A nonzero vector labels a triplet. The two constant columns complete the five-mode evaluation. -/
def visible (U : Two) (v : Pair) := Gauge.T (U *ᵥ v)

private theorem reads (U V : Two) (v : Pair) :
    visible U v = visible V v ↔ U *ᵥ v = V *ᵥ v := by
  refine ⟨fun e => ?_,fun e => by rw [visible,visible,e]⟩
  have g : clifford 0 *ᵥ (U *ᵥ v) = clifford 0 *ᵥ (V *ᵥ v) :=
    funext fun i => congrFun (congrFun e i) 0
  have a := congrArg (clifford 0 *ᵥ ·) g
  have sq : clifford 0 * clifford 0 = -1 := spin_clifford_table.1
  simpa only [mulVec_mulVec,← Matrix.mul_assoc,sq,Matrix.neg_mul,Matrix.one_mul,neg_mulVec,one_mulVec,neg_inj] using a

private theorem separation (U V : Two) :
    (∃ v : Pair, v ≠ 0 ∧ visible U v = visible V v) ↔ (U-V).det = 0 := by
  simp_rw [reads,← Matrix.exists_mulVec_eq_zero_iff,Matrix.sub_mulVec,sub_eq_zero]

def overlap (z w : Pair) := (star (z 0)*w 0 + star (z 1)*w 1).re

private theorem chord {z w : Pair} (h : unitPoint z) (g : unitPoint w) (r s : ℂ) :
    (chart r z - chart s w).det = r^2 + s^2 - 2*r*s*(overlap z w:ℂ) := by
  rw [unitPoint,Fin.sum_univ_two] at h g
  rw [overlap,Complex.re_eq_add_conj]
  simp [det_fin_two,chart] at *
  linear_combination r^2*h+s^2*g

private theorem cone {z w : Pair} (h : unitPoint z) (g : unitPoint w) (t s : ℝ) :
    (∃ v : Pair, v ≠ 0 ∧ visible (chart (Clock.phase t) z) v =
      visible (chart (Clock.phase s) w) v) ↔ Real.cos (t-s) = overlap z w := by
  rw [separation,chord h g]
  have a : Clock.phase t ^ 2 + Clock.phase s ^ 2 =
      2 * Clock.phase t * Clock.phase s * (Real.cos (t-s):ℂ) := by
    have q : Clock.phase t * Clock.phase s * Clock.phase (t-s) = Clock.phase t ^ 2 := by
      unfold Clock.phase
      rw [← Complex.exp_add,← Complex.exp_add,pow_two,← Complex.exp_add]
      push_cast
      congr 1
      ring
    have p : Clock.phase t * Clock.phase s * Clock.phase (s-t) = Clock.phase s ^ 2 := by
      unfold Clock.phase
      rw [← Complex.exp_add,← Complex.exp_add,pow_two,← Complex.exp_add]
      push_cast
      congr 1
      ring
    have eq : Clock.phase (t-s)+Clock.phase (s-t) = 2 * (Real.cos (t-s):ℂ) := by
      rw [show s-t = -(t-s) by ring]
      rw [Clock.phase,Clock.phase,Complex.exp_ofReal_mul_I,Complex.exp_ofReal_mul_I,
        Real.cos_neg,Real.sin_neg,Complex.ofReal_neg]
      ring
    rw [← q,← p,← mul_add,eq]
    ring
  have nz : 2 * Clock.phase t * Clock.phase s ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.exp_ne_zero _)) (Complex.exp_ne_zero _)
  rw [a,sub_eq_zero,mul_right_inj' nz,Complex.ofReal_inj]

def tangent (t x y z : ℝ) : Two := (I*t) • (1 : Two) + (x:ℂ) • clifford 0 +
  (y:ℂ) • clifford 1 + (z:ℂ) • clifford 2

private theorem signature (t x y z : ℝ) :
    (tangent t x y z).det = ((-(t^2)+x^2+y^2+z^2 : ℝ) : ℂ) := by
  norm_num [tangent,det_fin_two,clifford,spinA,spinB,spinC]
  ring_nf
  simp [Complex.I_sq]
  ring

private theorem denominator {z w : Pair} (h : unitPoint z) (g : unitPoint w) (r : ℝ) :
    (1 - (r:ℂ) • ((chart 1 z)ᴴ * chart 1 w)).det =
      ((1 - 2*r*overlap z w + r^2 : ℝ) : ℂ) := by
  have a : (chart 1 z).det = 1 := by
    rw [unitPoint,Fin.sum_univ_two] at h
    simp [det_fin_two,chart] at *
    linear_combination h
  have b : (chart 1 z)ᴴ * (chart 1 z - chart r w) = 1 - (r:ℂ) • ((chart 1 z)ᴴ * chart 1 w) := by
    have e : chart (r:ℂ) w = (r:ℂ) • chart 1 w := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [chart]
    rw [mul_sub,chart_unit (by simp) h,e,Matrix.mul_smul]
  rw [← b,det_mul,det_conjTranspose,a,star_one,one_mul,chord h g]
  push_cast
  ring

private theorem compatible (k : Kernel) {U : Two} (h : Uᴴ * U = 1) :
    Null (graph U) ∧ Function.Injective (graph U).mulVec := by
  constructor
  · intro D
    have blind : Invisible (K D) := (k.kernel _).mpr
      ⟨D,rfl,fun E e => (k.spare_K E).symm.trans ((congrArg spare e.symm).trans (k.spare_K D))⟩
    obtain ⟨r,z,a,b,rfl⟩ := chart_surj U h
    rw [chart_graph,conjTranspose_conjTranspose]
    exact blind r a z b
  · intro x y e
    have q : base (graph U) *ᵥ x = base (graph U) *ᵥ y := by
      funext i
      fin_cases i
      · exact congrFun e 3
      · exact congrFun e 4
    simpa only [graph_base,one_mulVec] using q

/-- Keep the constants and restrict all three doublets to the same line. -/
def restrict (Y : Columns) (v : Pair) : Gauge.Rows := fun j =>
  ![Y j 0*v 0+Y j 5*v 1,Y j 1*v 0+Y j 6*v 1,Y j 2*v 0+Y j 7*v 1,Y j 3,Y j 4]

private theorem projection (U : Two) (v : Pair) : restrict (graph U)ᴴ v = visible U v := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [restrict,graph,visible,Gauge.T,Matrix.one_apply,mulVec,dotProduct,mul_apply,Fin.sum_univ_two] <;> ring

private theorem line (U V : Two) (ne : U ≠ V) (eq : (U-V).det = 0) :
    Module.finrank ℂ (LinearMap.ker (U-V).mulVecLin) = 1 := by
  let L := (U-V).mulVecLin
  have r := LinearMap.finrank_range_add_finrank_ker L
  have a : Module.finrank ℂ (LinearMap.ker L) ≠ 0 := by
    intro zero
    have q := LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp zero)
    have d := (isUnit_iff_isUnit_det (U-V)).mp (mulVec_injective_iff_isUnit.mp q)
    exact d.ne_zero eq
  have b : Module.finrank ℂ (LinearMap.range L) ≠ 0 := by
    intro zero
    have q := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp zero)
    apply ne
    apply sub_eq_zero.mp
    ext i j
    have e := congrFun (DFunLike.congr_fun q (Pi.single j 1)) i
    simpa [L] using e
  simp only [Module.finrank_pi,Fintype.card_fin] at r
  change Module.finrank ℂ (LinearMap.ker L) = 1
  omega

open Real in
structure Facts : Prop where
  size : ∀ {n : ℕ} {X : Frame n}, Null X → Function.Injective X.mulVec → n ≤ 2
  events : ∀ X : Frame 2, Null X → Function.Injective X.mulVec →
    ∃! U : Two, Uᴴ * U = 1 ∧ X = graph U * base X
  planes : ∀ {U : Two}, Uᴴ * U = 1 → Null (graph U) ∧ Function.Injective (graph U).mulVec
  evaluation : ∀ r z, graph (chart r z) = (T r z)ᴴ
  unitary : ∀ {r : ℂ} {z : Pair}, r * star r = 1 → unitPoint z → (chart r z)ᴴ * chart r z = 1
  cover : ∀ U : Two, Uᴴ * U = 1 → ∃ (r : ℂ) (z : Pair), r * star r = 1 ∧ unitPoint z ∧ U = chart r z
  projection : ∀ U v, restrict (graph U)ᴴ v = visible U v
  identical : ∀ U V v, visible U v = visible V v ↔ U *ᵥ v = V *ᵥ v
  separation : ∀ U V, (∃ v : Pair, v ≠ 0 ∧ visible U v = visible V v) ↔ (U-V).det = 0
  uniqueLine : ∀ U V : Two, U ≠ V → (U-V).det = 0 →
    Module.finrank ℂ (LinearMap.ker (U-V).mulVecLin) = 1
  cone : ∀ {z w}, unitPoint z → unitPoint w → ∀ t s,
    (∃ v : Pair, v ≠ 0 ∧ visible (chart (Clock.phase t) z) v =
      visible (chart (Clock.phase s) w) v) ↔ cos (t-s) = overlap z w
  signature : ∀ t x y z, (tangent t x y z).det = ((-(t^2)+x^2+y^2+z^2 : ℝ) : ℂ)
  denominator : ∀ {z w}, unitPoint z → unitPoint w → ∀ r : ℝ,
    (1 - (r:ℂ) • ((chart 1 z)ᴴ * chart 1 w)).det = ((1 - 2*r*overlap z w + r^2 : ℝ) : ℂ)
  vacuum : ∀ {z w}, unitPoint z → unitPoint w → ∀ {a : ℂ}, ‖a‖ = 1 → a.re = overlap z w →
    ∀ {r : ℝ}, |r| < 1 → HasSum (fun n => (r:ℂ)^n * Zonal.weight n * Zonal.projected n a)
      (1 / (4*(π:ℂ)^2*(1 - (r:ℂ) • ((chart 1 z)ᴴ * chart 1 w)).det))

theorem facts (k : Kernel) (vac : Zonal.Facts) : Facts := by
  refine ⟨size,normalize,compatible k,chart_graph,chart_unit,chart_surj,projection,reads,
    separation,line,cone,signature,denominator,?_⟩
  intro z w h g a ha he r hr
  rw [denominator h g,← he]
  simpa only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_mul,
    Complex.ofReal_pow,Complex.ofReal_ofNat] using vac.generating ha hr

end
end Physics.EightEvent
