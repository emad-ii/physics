module

public import Physics.Cascade.Response

@[expose] public section

/-! ## Maxwell equations and the five-mode current -/

namespace Physics.Maxwell
noncomputable section
open Physics.Affine FieldTheory.Vacuum FieldTheory.Vacuum.Geometry
open ConcreteWeyl WeylBridge
open Complex (I)
set_option maxHeartbeats 1200000

/-- Entries d i j are ordinary frame derivatives of the j-th component in direction i. -/
def div {R : Type} [Ring R] (d : Fin 3 → Fin 3 → R) := d 0 0 + d 1 1 + d 2 2

def curl {R : Type} [Ring R] (z : Fin 3 → R) (d : Fin 3 → Fin 3 → R) (i : Fin 3) :=
  d (i+1) (i+2) - d (i+2) (i+1) - 2*z i

/-- The Dirac operator on spin endomorphisms over the unit three-sphere, with the connection acting
by the commutator. A and dA are the value and the three frame derivatives at a point. -/
def Dend (A : Mat) (dA : Fin 3 → Mat) : Mat :=
  ∑ i, let L := leftLift 1 0 (s i)
       clifford i * (dA i + (L * A - A * L))

local notation "V" => Fin 3 → ℂ
local notation "R₃" => Fin 3 → ℝ

private theorem decompose (z : V) (d : Fin 3 → V) :
    Dend (triplet z) (fun i => triplet (d i)) =
      (-div d) • (1:Mat) + triplet (curl z d) := by
  have lift (i : Fin 3) : leftLift 1 0 (s i) = (1/2:ℂ) • clifford i := by
    rw [leftLift_space,KoszulFrame.lift_half_clifford]
    change (1/8:ℂ) • (4:ℂ) • clifford i + _ = _
    module
  obtain ⟨aa,bb,cc,ab,bc,ca,ba,cb,ac⟩ := spin_clifford_table
  simp [Dend,lift,triplet,clifford,Fin.sum_univ_three,Matrix.mul_add,Matrix.mul_sub,
    Matrix.add_mul,aa,bb,cc,ab,bc,ca,ba,cb,ac,div,curl,
    show (1:Fin 3)+2=0 from rfl,show (2:Fin 3)+1=0 from rfl,show (2:Fin 3)+2=1 from rfl]
  module

def Equation (z dt : V) (d : Fin 3 → V) (ρ : ℂ) (j : V) : Prop :=
  I • triplet dt = Dend (triplet z) (fun i => triplet (d i)) + ρ • (1:Mat) - I • triplet j

private theorem complex_eq (z dt : V) (d : Fin 3 → V) (ρ : ℂ) (j : V) :
    Equation z dt d ρ j ↔ div d = ρ ∧ I • dt = curl z d - I • j := by
  have tr (v : V) : (triplet v).trace = 0 := by simp [Matrix.trace_fin_two,triplet,clifford,spinA,spinB,spinC]
  have t (v : V) : triplet (I • v) = I • triplet v := by simp only [triplet,Pi.smul_apply,smul_eq_mul]; module
  have m (v w : V) : triplet (v - I • w) = triplet v - I • triplet w := by
    simp only [triplet,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]; module
  rw [Equation,decompose]
  constructor
  · intro h
    have e := congrArg Matrix.trace h
    simp only [Matrix.trace_smul,Matrix.trace_sub,Matrix.trace_add,tr,Matrix.trace_one,
      Fintype.card_fin,smul_eq_mul] at e
    have a : div d = ρ := by
      norm_num at e
      linear_combination e/2
    refine ⟨a,((traceless _).mp (tr (I • dt))).unique rfl ?_⟩
    rw [m,t,h,a]
    module
  · rintro ⟨a,b⟩
    rw [← t,b,m,a]
    module

def pair (e b : R₃) : V := fun i => ⟨e i,b i⟩

private theorem real_eq (e b et bt : R₃) (de db : Fin 3 → R₃) (ρ : ℝ) (j : R₃) :
    Equation (pair e b) (pair et bt) (fun i => pair (de i) (db i)) ρ (pair j 0) ↔
      div de = ρ ∧ div db = 0 ∧ et = curl b db - j ∧ bt = -curl e de := by
  rw [complex_eq]
  have a : div (fun i => pair (de i) (db i)) = (ρ:ℂ) ↔ div de = ρ ∧ div db = 0 := by
    rw [Complex.ext_iff]; simp [div,pair]
  rw [a,and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  simp only [funext_iff,← forall_and,Complex.ext_iff,Pi.smul_apply,smul_eq_mul,pair,
    Pi.sub_apply,Pi.neg_apply,curl]
  apply forall_congr'
  intro i
  simp [sub_eq_add_neg]
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

open PolynomialSymmetry
open scoped Matrix.Norms.Operator
abbrev Point := Sphere E
def orbit (x : Point) (i : Fin 3) (u : ℝ) : Point :=
  sphereAction (quaternionRotation (axis i) (axis_sq i) (axis_norm i) (axis_orth i) u) x

def Jet {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (z : ℝ → Point → A) (t : ℝ) (x : Point) (dt : A) (d : Fin 3 → A) : Prop :=
  HasDerivAt (fun u => z u x) dt t ∧ ∀ i, HasDerivAt (fun u => z t (orbit x i u)) (d i) 0

def EndEquation (A : ℝ → Point → Mat) (t : ℝ) (x : Point) (ρ : ℂ) (j : V) : Prop :=
  I • _root_.deriv (fun u => A u x) t = Dend (A t x)
    (fun i => _root_.deriv (fun u => A t (orbit x i u)) 0) + ρ • (1:Mat) - I • triplet j

private theorem derivative (z : ℝ → V) (dt : V) (t : ℝ) (h : HasDerivAt z dt t) :
    _root_.deriv (fun u => triplet (z u)) t = triplet dt := by
  let L : (Fin 3 → ℂ) →ₗ[ℂ] Mat :=
    { toFun := triplet
      map_add' := by intro v w; simp only [triplet,Pi.add_apply]; module
      map_smul' := by intro c v; simp only [triplet,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; module }
  exact ((L.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h).deriv

private theorem field_eq (z : ℝ → Point → V) (t : ℝ) (x : Point) (dt : V) (d : Fin 3 → V)
    (h : Jet z t x dt d) (ρ : ℂ) (j : V) :
    EndEquation (fun u y => triplet (z u y)) t x ρ j ↔ div d = ρ ∧ I • dt = curl (z t x) d - I • j := by
  have a := derivative _ _ _ h.1
  have b (i) := derivative _ _ _ (h.2 i)
  simp only [EndEquation,a,b]
  exact complex_eq _ _ _ _ _

def energy (e b : R₃) : ℝ := (e ⬝ᵥ e + b ⬝ᵥ b)/2
def flux (e b : R₃) (i : Fin 3) : ℝ := e (i+1)*b (i+2) - e (i+2)*b (i+1)

def Balance : Prop := ∀ (e b : ℝ → Point → R₃) (t : ℝ) (x : Point) (et bt : R₃)
    (de db : Fin 3 → R₃) (ρ : ℝ) (j : R₃), Jet e t x et de → Jet b t x bt db →
    Equation (pair (e t x) (b t x)) (pair et bt) (fun i => pair (de i) (db i)) ρ (pair j 0) →
    HasDerivAt (fun u => energy (e u x) (b u x))
      (-(j ⬝ᵥ e t x) - div (fun i =>
        _root_.deriv (fun v => flux (e t (orbit x i v)) (b t (orbit x i v))) 0)) t

private theorem balance : Balance := by
  intro e b t x et bt de db ρ j he hb eq
  have change (a : ℝ → R₃) (w : R₃) (ha : HasDerivAt a w t) :
      HasDerivAt (fun u => a u ⬝ᵥ a u) (2 * (a t ⬝ᵥ w)) t := by
    have d := hasDerivAt_pi.mp ha
    simp only [dotProduct,Fin.sum_univ_three]
    convert! ((((d 0).mul (d 0)).add ((d 1).mul (d 1))).add ((d 2).mul (d 2))) using 1
    ring
  have slope (i : Fin 3) :
      _root_.deriv (fun v => flux (e t (orbit x i v)) (b t (orbit x i v))) 0 =
      flux (de i) (b t x) + flux (e t x) (db i) := by
    apply HasDerivAt.deriv
    apply hasDerivAt_pi.mpr
    intro k
    have u := hasDerivAt_pi.mp (he.2 i)
    have v := hasDerivAt_pi.mp (hb.2 i)
    convert! ((u (k+1)).mul (v (k+2))).sub ((u (k+2)).mul (v (k+1))) using 1
    simp only [Pi.add_apply,flux,orbit,quaternionRotation_zero]
    ring
  obtain ⟨-,-,a,c⟩ := (real_eq _ _ _ _ _ _ _ _).mp eq
  simp only [slope]
  convert! ((change _ _ he.1).add (change _ _ hb.1)).div_const 2 using 1
  simp [dotProduct,Fin.sum_univ_three,div,flux,a,c,curl,
    show (1:Fin 3)+2=0 from rfl,show (2:Fin 3)+1=0 from rfl,show (2:Fin 3)+2=1 from rfl]
  ring

/-- A source-free null field on the whole cylinder, read in the round frame. -/
def wave (t : ℝ) : V := Evolution.phase (-2) t • ![1,I,0]

def NullWave : Prop := ∀ t : ℝ,
  let e := fun i => (wave t i).re
  let b := fun i => (wave t i).im
  (∀ x, EndEquation (fun u _ => triplet (wave u)) t x 0 0) ∧
    e ⬝ᵥ e = 1 ∧ b ⬝ᵥ b = 1 ∧ e ⬝ᵥ b = 0 ∧ flux e b = ![0,0,1]

private theorem radiates : NullWave := by
  intro t e b
  have h : Complex.normSq (Evolution.phase (-2) t) = 1 := by
    rw [Complex.normSq_eq_norm_sq,Evolution.norm_phase,one_pow]
  rw [Complex.normSq_apply] at h
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro x
    let a := (-(↑(-2:ℝ) : ℂ)*I)
    have jets : Jet (fun u _ => wave u) t x (a • wave t) 0 := by
      constructor
      · apply hasDerivAt_pi.mpr
        exact fun i => Evolution.mode_derivative (-2) t (![1,I,0] i)
      · exact fun _ => hasDerivAt_const 0 _
    apply (field_eq _ _ _ _ _ jets 0 0).mpr
    constructor
    · simp [div]
    · funext i
      simp [a,curl,← mul_assoc]
      ring_nf; simp [Complex.I_sq]
  · simpa [e,wave,dotProduct,Fin.sum_univ_three] using h
  · simpa [b,wave,dotProduct,Fin.sum_univ_three,add_comm] using h
  · simp [e,b,wave,dotProduct,Fin.sum_univ_three]
    ring
  · funext i
    fin_cases i <;> simp [e,b,wave,flux,show (1:Fin 3)+2=0 from rfl,
      show (2:Fin 3)+1=0 from rfl,show (2:Fin 3)+2=1 from rfl]
    linarith

structure Facts : Prop where
  radiation : NullWave
  poynting : Balance
  split : ∀ (z : V) (d : Fin 3 → V), Dend (triplet z) (fun i => triplet (d i)) =
    (-div d) • (1:Mat) + triplet (curl z d)
  source : ∀ (z dt : V) (d : Fin 3 → V) (ρ : ℂ) (j : V),
    Equation z dt d ρ j ↔ div d = ρ ∧ I • dt = curl z d - I • j
  real : ∀ (e b et bt : R₃) (de db : Fin 3 → R₃) (ρ : ℝ) (j : R₃),
    Equation (pair e b) (pair et bt) (fun i => pair (de i) (db i)) ρ (pair j 0) ↔
      div de = ρ ∧ div db = 0 ∧ et = curl b db - j ∧ bt = -curl e de
  cylinder : ∀ (z : ℝ → Point → V) (t : ℝ) (x : Point) (dt : V) (d : Fin 3 → V),
    Jet z t x dt d → ∀ (ρ : ℂ) (j : V),
    EndEquation (fun u y => triplet (z u y)) t x ρ j ↔ div d = ρ ∧ I • dt = curl (z t x) d - I • j

theorem facts : Facts := ⟨radiates,balance,decompose,complex_eq,real_eq,field_eq⟩

end
end Physics.Maxwell

/-! ## Local charge balance on the five Weyl modes -/
namespace Physics.MaxCurrent
noncomputable section
open Gauge Matrix Response
open Complex (I)
open FieldTheory.Vacuum.Geometry FieldTheory.Vacuum.ConcreteWeyl
open FieldTheory.Vacuum.PolynomialSymmetry FieldTheory.Vacuum.PolynomialDensity
open scoped Matrix.Norms.Operator
set_option maxHeartbeats 1200000

def lifted (M : Five) (z : Pair) := T z * M * (T z)ᴴ
def density (M : Five) (z : Pair) := (lifted M z).trace
def flux (M : Five) (z : Pair) (i : Fin 3) := I * (clifford i * lifted M z).trace
def dT (z : Pair) (i : Fin 3) := T (-(clifford i *ᵥ z)) - constRows
def time (M : Five) (z : Pair) :=
  I • ((T z - constRows) * M * constRowsᴴ - constRows * M * (T z - constRows)ᴴ)
def spatial (M : Five) (z : Pair) (i : Fin 3) :=
  dT z i * M * (T z)ᴴ + T z * M * (dT z i)ᴴ

private theorem weyl (z : Pair) : ∑ i, clifford i * dT z i = constRows - T z := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.sum_apply,dT,T,constRows,Matrix.mul_apply,Fin.sum_univ_three,Fin.sum_univ_two,
      Matrix.mulVec,dotProduct,clifford,spinA,spinB,spinC] <;>
    ring_nf <;> (try simp [Complex.I_sq]) <;> ring

private theorem pointwise (M : Five) (z : Pair) :
    (time M z).trace + ∑ i, I * (clifford i * spatial M z i).trace = 0 := by
  let U := fun i => clifford i * dT z i
  have item (i) : (clifford i * spatial M z i).trace =
      (U i * M * (T z)ᴴ).trace - (T z * M * (U i)ᴴ).trace := by
    have sk : (clifford i)ᴴ = -clifford i := by
      ext k l
      exact clifford_skew i l k
    rw [spatial,Matrix.mul_add,trace_add,← Matrix.mul_assoc,← Matrix.mul_assoc,
      trace_mul_comm (clifford i) (T z * M * _), Matrix.mul_assoc (T z * M)]
    simp [U,sk]
  rw [← Finset.mul_sum]
  simp_rw [item]
  rw [Finset.sum_sub_distrib,← Matrix.trace_sum,← Matrix.trace_sum,← Matrix.sum_mul,
    ← Matrix.sum_mul,← Matrix.mul_sum,← Matrix.conjTranspose_sum]
  change (time M z).trace + I * (((∑ i, clifford i * dT z i) * M * (T z)ᴴ).trace -
    (T z * M * (∑ i, clifford i * dT z i)ᴴ).trace) = 0
  rw [weyl]
  simp only [time,conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,trace_smul,smul_eq_mul,trace_sub]
  ring

private theorem axes (x : Round 4 1) (i : Fin 3) :
    Affine.chart (axis i x.val) = -(clifford i *ᵥ Affine.chart x.val) := by
  funext j
  fin_cases i <;> fin_cases j <;>
    simp [Affine.chart,axis_apply,axisTable,roundX,roundY,roundZ,clifford,spinA,spinB,spinC] <;>
    ring_nf <;> simp [Complex.I_sq]

def evolve (M : Five) (t : ℝ) := Connection.orbit W M (-t)

private theorem rate (c : Connection.Facts) (M : Five) (z : Pair) (t : ℝ) :
    HasDerivAt (fun s => density (evolve M s) z) (time (evolve M t) z).trace t := by
  let L : Five →ₗ[ℂ] ℂ := {
    toFun := fun X => density X z
    map_add' := by intros; simp [density,lifted,Matrix.mul_add,Matrix.add_mul]
    map_smul' := by intros; simp [density,lifted,Matrix.mul_smul,Matrix.smul_mul] }
  have h := (c.time w2 M (-t)).scomp t (hasDerivAt_id' t).fun_neg
  have r := (L.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h
  have tw : T z * W = constRows := by
    rw [W,← Matrix.mul_assoc,right,Matrix.one_mul]
  have wt : W * (T z)ᴴ = constRowsᴴ := by simpa [W] using congrArg conjTranspose tw
  change HasDerivAt (fun s => density (evolve M s) z)
    (L ((-(1:ℝ)) • I • Connection.comm W (evolve M t))) t at r
  rw [neg_smul, one_smul,map_neg,map_smul] at r
  change HasDerivAt _ (-(I * density (Connection.comm W (evolve M t)) z)) t at r
  have e (A : Five) : (time A z).trace = -(I * density (Connection.comm W A) z) := by
    rw [density,lifted,Connection.comm,Matrix.mul_sub,Matrix.sub_mul,← Matrix.mul_assoc (T z) W,
      tw,Matrix.mul_assoc (T z) (A * W), Matrix.mul_assoc A W,wt]
    simp only [time,conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,trace_smul,smul_eq_mul,
      Matrix.mul_assoc,trace_sub]
    ring
  rw [e]
  exact r

private theorem space (M : Five) (z : Pair) (i : Fin 3) :
    HasDerivAt (fun t : ℝ => flux M (z + (t:ℂ) • -(clifford i *ᵥ z)) i)
      (I * (clifford i * spatial M z i).trace) 0 := by
  have add (t : ℝ) : T (z + (t:ℂ) • -(clifford i *ᵥ z)) = T z + (t:ℂ) • dT z i := by
    ext a b
    unfold dT
    generalize -(clifford i *ᵥ z) = v
    fin_cases b <;> simp [T,constRows,mulVec_add,Matrix.mulVec_smul]
  let q := (clifford i * (dT z i * M * (dT z i)ᴴ)).trace
  let p := (clifford i * spatial M z i).trace
  have h := (hasDerivAt_id' (0:ℝ)).ofReal_comp
  have d := (((h.mul_const p).add ((h.mul h).mul_const q)).const_add
    (clifford i * lifted M z).trace).const_mul I
  have eq (t : ℝ) : flux M (z + (t:ℂ) • -(clifford i *ᵥ z)) i =
      I * ((clifford i * lifted M z).trace + ((t:ℂ) * p + t * (t:ℂ) * q)) := by
    simp only [q,p,flux,lifted,add,spatial,conjTranspose_add,conjTranspose_smul,
      Complex.star_def,Complex.conj_ofReal,Matrix.mul_add,Matrix.add_mul,Matrix.smul_mul,
      Matrix.mul_smul,trace_add,trace_smul,smul_eq_mul]
    ring
  simp_rw [eq]
  simpa [p] using d

def average (M : Five) (z : Pair) := (density M z + density M (-z) +
  density M (Affine.mate z) + density M (-Affine.mate z)) / 4

private theorem quadrature (M : Five) (z : Pair) (hz : unitPoint z) : average M z = M.trace := by
  have gram : R z + R (-z) + R (Affine.mate z) + R (-Affine.mate z) = (4:ℂ) • (1:Five) := by
    simp only [unitPoint,Fin.sum_univ_two,Complex.star_def] at hz
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [R,T,Affine.mate,Matrix.mul_apply,Fin.sum_univ_two,
        Matrix.mulVec,dotProduct,clifford,spinA,spinB,spinC,Matrix.one_apply] <;>
      ring_nf <;> (try simp [Complex.I_sq]) <;> linear_combination 4*hz
  have read (x : Pair) : density M x = (R x * M).trace := trace_mul_cycle _ _ _
  simp only [average,read,← trace_add,← Matrix.add_mul,gram,Matrix.smul_mul,Matrix.one_mul,
    trace_smul,smul_eq_mul]
  ring

private theorem constantTrace (M : Five) (t : ℝ) : (evolve M t).trace = M.trace := by
  have a : Connection.phase W t * Connection.phase W (-t) = 1 := by
    have k : W * (1-W) = 0 := by rw [mul_sub,mul_one,w2,sub_self]
    have j : (1-W) * W = 0 := by rw [sub_mul,one_mul,w2,sub_self]
    have b : Complex.exp (↑(-t) * I) * Complex.exp (↑t * I) = 1 := by
      rw [← Complex.exp_add, Complex.ofReal_neg,neg_mul,neg_add_cancel, Complex.exp_zero]
    simp only [Connection.phase,mul_add,add_mul,Matrix.smul_mul,Matrix.mul_smul,j,k,w2,
      smul_smul,b,one_smul,smul_zero,add_zero,zero_add]
    rw [mul_sub,mul_one,j,sub_zero,sub_add_cancel]
  rw [evolve,Connection.orbit,neg_neg,trace_mul_cycle,a,Matrix.one_mul]

def preserves (n : ℕ) (M : Five) : Prop :=
  (Closure.action n M)ᵀ * Closure.form (5+n) + Closure.form (5+n) * Closure.action n M = 0

structure Facts : Prop where
  pointwise : ∀ (M : Five) (z : Pair), (time M z).trace +
    ∑ i, I * (clifford i * spatial M z i).trace = 0
  continuity : ∀ (M : Five) (t : ℝ) (x : Round 4 1),
    let z := Affine.chart x.val
    _root_.deriv (fun s => density (evolve M s) z) t +
      ∑ i, _root_.deriv (fun u : ℝ =>
        flux (evolve M t) (z + (u:ℂ) • Affine.chart (axis i x.val)) i) 0 = 0
  transport : ∀ M t, FieldTheory.Vacuum.FieldEvolution.fieldEvolution t
    (Response.count (1-M)) = Response.count (1-evolve M t)
  net : ∀ M t z, unitPoint z → average (evolve M t) z = M.trace ∧
    (average (evolve M t) z = 0 ↔ preserves 3 M)

theorem facts (a : Affine.Facts) (g : Gauge.Facts) (c : Connection.Facts)
    (l : Closure.GaugeLift 3) : Facts where
  pointwise := pointwise
  continuity := by
    intro M t x z
    rw [(rate c M z t).deriv]
    refine Eq.trans (congrArg (_ + ·) (Finset.sum_congr rfl ?_)) (pointwise (evolve M t) z)
    intro i _
    rw [axes]
    exact (space (evolve M t) z i).deriv
  transport := later a g
  net := by
    intro M t z hz
    rw [quadrature _ _ hz,constantTrace]
    exact ⟨rfl,(l M).2.1.symm⟩

end
end Physics.MaxCurrent
