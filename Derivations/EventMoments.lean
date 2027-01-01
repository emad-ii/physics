module

public import Derivations.Stress
import Batteries.Tactic.OpenPrivate
import all Physics.Cascade.Affine
import all Physics.Cascade.Maxwell
import all Physics.Cascade.EightCurrent

@[expose] public section

/-! First moments over the entire unit round cylinder. The unit spinor and its mate rotate the two
triplets together. Their common phase and that of the constant pair commute with each coefficient
hidden from the currents. Its one-argument first moments are therefore constant in the left frame. A
tensor varying in that frame requires different such coefficients at different events, even at
constant energy density. -/
open private Physics.Affine.derivative Physics.Affine.otherD from Physics.Cascade.Affine
open private Physics.MaxCurrent.axes from Physics.Cascade.Maxwell
open private Physics.EightCurrent.chart_onto from Physics.Cascade.EightCurrent

namespace Physics.EventMoments
noncomputable section
open EightCurrent Moments
open FieldTheory.Vacuum FieldTheory.Vacuum.ConcreteWeyl FieldTheory.Vacuum.Geometry
open scoped Matrix
open Complex (I)
set_option maxHeartbeats 4000000

/-- Right action of (z, mate z) on each pair of corresponding high columns. -/
def turn (z : Gauge.Pair) : Eight :=
  !![z 0,0,0,0,0,-star (z 1),0,0;
     0,z 0,0,0,0,0,-star (z 1),0;
     0,0,z 0,0,0,0,0,-star (z 1);
     0,0,0,1,0,0,0,0;
     0,0,0,0,1,0,0,0;
     z 1,0,0,0,0,star (z 0),0,0;
     0,z 1,0,0,0,0,star (z 0),0;
     0,0,z 1,0,0,0,0,star (z 0)]

def phases (t : ℝ) : Eight :=
  Matrix.diagonal (fun j => Evolution.phase (frequency j) t)

def omega : Eight := Matrix.diagonal (fun j => (frequency j:ℂ))

private theorem turn_unit {z : Gauge.Pair} (hz : Gauge.unitPoint z) :
    turn z * (turn z)ᴴ = 1 := by
  simp only [Gauge.unitPoint,Fin.sum_univ_two,Complex.star_def] at hz
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [turn,Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_succ] <;>
    first | ring1 | linear_combination hz

private theorem phase_unit (t : ℝ) : phases t * (phases t)ᴴ = 1 := by
  ext a b
  rw [phases,Matrix.diagonal_mul,Matrix.conjTranspose_apply]
  by_cases h : a = b
  · subst b
    rw [Matrix.diagonal_apply_eq,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,
      Evolution.norm_phase,one_pow,Complex.ofReal_one,Matrix.one_apply_eq]
  · simp [Matrix.diagonal,h,Ne.symm h]

private theorem commute (D : Three) (z : Gauge.Pair) :
    turn z * K D = K D * turn z := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [turn,K,Matrix.mul_apply,Fin.sum_univ_succ] <;> ring

private theorem phase_commute (D : Three) (t : ℝ) :
    phases t * K D = K D * phases t := by
  ext i j
  rw [phases,Matrix.diagonal_mul,Matrix.mul_diagonal]
  fin_cases i <;> fin_cases j <;> simp [K,frequency,mul_comm]

private theorem omega_commute (z : Gauge.Pair) :
    turn z * omega = omega * turn z := by
  ext i j
  rw [omega,Matrix.mul_diagonal,Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp [turn,frequency,mul_comm]

def path (x : FrameBoost.S) (t : ℝ) := turn (Affine.chart x.val) * phases t

private theorem fix (a : Affine.Facts) (D : Three) (x : FrameBoost.S) (t : ℝ) :
    path x t * K D * (path x t)ᴴ = K D := by
  have u := turn_unit (z := Affine.chart x.val) (a.unit x)
  have e : path x t * K D = K D * path x t := by
    rw [path,Matrix.mul_assoc,phase_commute,← Matrix.mul_assoc,commute,Matrix.mul_assoc]
  rw [e,Matrix.mul_assoc,path,Matrix.conjTranspose_mul,Matrix.mul_assoc (turn _),
    ← Matrix.mul_assoc (phases t),phase_unit,Matrix.one_mul,u,Matrix.mul_one]

private theorem rotate_value (z : Gauge.Pair) :
    value * turn z = T 1 z := by
  ext a j
  fin_cases a <;> fin_cases j <;>
    norm_num [value,Matrix.one_apply,turn,Moments.pole,T,Affine.mate,Matrix.mul_apply,Fin.sum_univ_succ,
      Matrix.mulVec,dotProduct,clifford,spinA,spinB,spinC]

private theorem rotate_frame (z : Gauge.Pair) (i : Fin 3) :
    frame i * turn z = T 1 (-(clifford i *ᵥ z)) - T 0 z := by
  ext a j
  fin_cases i <;> fin_cases a <;> fin_cases j <;>
    norm_num [frame,turn,Moments.pole,T,Affine.mate,Matrix.mul_apply,Fin.sum_univ_succ,
      Matrix.mulVec,dotProduct,clifford,spinA,spinB,spinC] <;>
    ring_nf <;> simp [Complex.I_sq]

def spatialJet (t : ℝ) (x : FrameBoost.S) (i : Fin 3) : Columns :=
  fun a j => Evolution.phase (frequency j) t *
    Affine.atPoint x (ConcreteWeyl.deriv i (Affine.eight j)) a

def timeJet (t : ℝ) (x : FrameBoost.S) : Columns := waves t x * omega

theorem time_derivative (t : ℝ) (x : FrameBoost.S) (a : Fin 2) (j : Fin 8) :
    HasDerivAt (fun s => waves s x a j) (-I * timeJet t x a j) t := by
  rw [timeJet,omega,Matrix.mul_diagonal]
  unfold waves
  convert Evolution.mode_derivative (frequency j) t (Affine.atPoint x (Affine.eight j) a) using 1
  ring

private theorem rotate_waves (facts : EightCurrent.Facts) (t : ℝ) (x : FrameBoost.S) :
    waves t x = value * path x t := by
  have e : waves 0 x = T 1 (Affine.chart x.val) := by
    simp [facts.waves,Evolution.phase_zero]
  rw [path,← Matrix.mul_assoc,rotate_value,← e]
  ext a j
  rw [phases,Matrix.mul_diagonal]
  simp [waves,Evolution.phase_zero,mul_comm]

private theorem rotate_time (facts : EightCurrent.Facts) (t : ℝ) (x : FrameBoost.S) :
    timeJet t x = weighted * path x t := by
  have h : weighted = value * omega := by
    ext a j
    rw [omega,Matrix.mul_diagonal]
    simp [weighted,mul_comm]
  have d : phases t * omega = omega * phases t := by
    ext i j
    rw [omega,Matrix.mul_diagonal,Matrix.diagonal_mul]
    by_cases e : i = j <;> simp [phases,Matrix.diagonal,e,mul_comm]
  rw [timeJet,rotate_waves facts,h,path,Matrix.mul_assoc,Matrix.mul_assoc (turn _),d,
    ← Matrix.mul_assoc (turn _),omega_commute,Matrix.mul_assoc,Matrix.mul_assoc]

private theorem rotate_space (t : ℝ) (x : FrameBoost.S) (i : Fin 3) :
    spatialJet t x i = frame i * path x t := by
  rw [path,← Matrix.mul_assoc,rotate_frame]
  ext a j
  rw [spatialJet,phases,Matrix.mul_diagonal,mul_comm _ (Evolution.phase _ _)]
  apply congrArg (Evolution.phase (frequency j) t * ·)
  cases j using Fin.addCases (m:=5) (n:=3) with
  | left k =>
    rw [Affine.eight,Fin.addCases_left]
    cases k using Fin.addCases (m:=3) (n:=2) with
    | left j =>
      rw [Affine.mode,Fin.addCases_left,Physics.Affine.derivative,Physics.MaxCurrent.axes]
      fin_cases j <;> simp [T]
    | right j =>
      rw [Affine.mode,Fin.addCases_right,Physics.Affine.derivative]
      fin_cases j <;> simp [T]
  | right j =>
    rw [Affine.eight,Fin.addCases_right,Physics.Affine.otherD,Physics.MaxCurrent.axes]
    fin_cases j <;> simp [T]

def timeMatrix (M : Eight) (t : ℝ) (x : FrameBoost.S) : Gauge.Two :=
  timeJet t x * M * (waves t x)ᴴ

def spaceMatrix (M : Eight) (t : ℝ) (x : FrameBoost.S) (i : Fin 3) : Gauge.Two :=
  spatialJet t x i * M * (waves t x)ᴴ

theorem constant (a : Affine.Facts) (d : EightCurrent.Facts)
    {M : Eight} (s : silent M) (t : ℝ) (x : FrameBoost.S) :
    timeMatrix M t x = temporal M ∧ ∀ i, spaceMatrix M t x i = moment M i := by
  obtain ⟨D,rfl,_⟩ := (d.reduction.kernel _).mp ((d.physical _).mp s)
  have e (X : Columns) :
      X * path x t * K D * (value * path x t)ᴴ = X * K D * valueᴴ := by
    rw [Matrix.conjTranspose_mul,Matrix.mul_assoc X (path x t),Matrix.mul_assoc X,
      ← Matrix.mul_assoc (path x t * K D),fix a,Matrix.mul_assoc]
  constructor
  · rw [timeMatrix,rotate_time d,rotate_waves d,e,temporal]
  · intro i
    rw [spaceMatrix,rotate_space,rotate_waves d,e,moment]

/-- All entries are measured at this event, prior to identifying the two
arguments of the wave kernel. -/
def ReadsAt (M : Eight) (t : ℝ) (x : FrameBoost.S) (U : Stress.Form) : Prop :=
  silent M ∧ (timeMatrix M t x).trace = U 0 0 ∧
    (∀ i, I * (clifford i * timeMatrix M t x).trace = Stress.flow U i ∧
      (spaceMatrix M t x i).trace = I * U i.succ 0) ∧
    ∀ i j, (clifford j * spaceMatrix M t x i).trace = Stress.spatial U i j

theorem reads_iff (a : Affine.Facts) (d : EightCurrent.Facts) (M : Eight)
    (t : ℝ) (x : FrameBoost.S) (U : Stress.Form) :
    ReadsAt M t x U ↔ Stress.Reads M U := by
  unfold ReadsAt Stress.Reads
  apply and_congr_right
  intro s
  obtain ⟨time,space⟩ := constant a d s t x
  have b := balance d M s
  simp only [time,space,b.1,b.2.2.2,stress,momentum]
  have eq (x y : ℂ) : -I*x = y ↔ x = I*y := by
    constructor
    · rintro rfl
      rw [← mul_assoc,mul_neg,Complex.I_mul_I,neg_neg,one_mul]
    · rintro rfl
      rw [← mul_assoc,neg_mul,Complex.I_mul_I,neg_neg,one_mul]
  simp only [eq]

def Matches (M : Eight) (U : ℝ → FrameBoost.S → Stress.Form) :=
  ∀ t x, ReadsAt M t x (U t x)

/-- The entire tensor field must be constant in the left frame. Constancy
of energy density alone does not suffice. -/
theorem global_iff (a : Affine.Facts) (d : EightCurrent.Facts)
    (U : ℝ → FrameBoost.S → Stress.Form) :
    (∃! M : Eight, Mᴴ = M ∧ Matches M U) ↔
    ∃ B, TraceResponse.Stress B ∧ ∀ t x, U t x = B := by
  obtain ⟨p,_⟩ := Physics.EightCurrent.chart_onto Moments.pole
    (by simp [Gauge.unitPoint,Moments.pole,Fin.sum_univ_two])
  constructor
  · rintro ⟨M,⟨h,e⟩,_⟩
    have read (t x) := (reads_iff a d M t x _).mp (e t x)
    obtain ⟨B,b,u⟩ := Stress.real_slice d M h (read 0 p).1
    have q := Stress.necessary d b
    exact ⟨B,(Stress.characterization d B).mp (Stress.unique d B q.1 q.2),
      fun t x => u _ (read t x)⟩
  · rintro ⟨B,b,e⟩
    obtain ⟨M,⟨h,r⟩,u⟩ := (Stress.characterization d B).mpr b
    refine ⟨M,⟨h,fun t x => (reads_iff a d M t x _).mpr (by rw [e]; exact r)⟩,?_⟩
    rintro N ⟨k,f⟩
    have j := (reads_iff a d N 0 p _).mp (f 0 p)
    rw [e] at j
    exact u N ⟨k,j⟩

def field (x : FrameBoost.S) : Stress.Form :=
  Stress.magneticForm (SpinProjection.magnetic (Affine.chart x.val))

theorem varies : ∃ x y : FrameBoost.S, field x ≠ field y := by
  let z : Gauge.Pair := ![1/2+I/2,1/2+I/2]
  have unit : Gauge.unitPoint z := by
    norm_num [Gauge.unitPoint,z,Fin.sum_univ_two]
    ring_nf
    simp [Complex.I_sq,map_ofNat]
    norm_num
  obtain ⟨x,h⟩ := Physics.EightCurrent.chart_onto Moments.pole
    (by simp [Gauge.unitPoint,Moments.pole,Fin.sum_univ_two])
  obtain ⟨y,k⟩ := Physics.EightCurrent.chart_onto z unit
  refine ⟨x,y,?_⟩
  intro eq
  have e := congrArg (fun U => Stress.encode U 0 0) eq
  dsimp only [field] at e
  rw [h,k,Stress.pole_axis,(Stress.magnetic _).2.2] at e
  norm_num [BeforeProjection.axis,SpinProjection.magnetic,SpinProjection.n,
    SpinProjection.hopf,Radiation.read,z] at e

/-- The Hopf field has a unique matching Hermitian coefficient at every
event. Even dropping Hermiticity cannot make one coefficient work globally. -/
theorem hopf (a : Affine.Facts) (d : EightCurrent.Facts) :
    (∀ t x, ∃! M : Eight, Mᴴ = M ∧ ReadsAt M t x (field x)) ∧
    ¬ ∃ M, Matches M (fun _ x => field x) := by
  constructor
  · intro t x
    simp only [reads_iff a d]
    have h := Stress.magnetic (SpinProjection.magnetic (Affine.chart x.val))
    exact Stress.unique d (field x) h.1 h.2.1
  · rintro ⟨M,h⟩
    obtain ⟨x,y,ne⟩ := varies
    have e (p) := (reads_iff a d M 0 p _).mp (h 0 p)
    apply ne
    funext i j
    apply Complex.ofReal_injective
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact (e x).2.1.symm.trans (e y).2.1
      | succ j =>
        exact mul_left_cancel₀ Complex.I_ne_zero (((e x).2.2.1 j).1.symm.trans ((e y).2.2.1 j).1)
    | succ i =>
      cases j using Fin.cases with
      | zero =>
        exact mul_left_cancel₀ Complex.I_ne_zero (((e x).2.2.1 i).2.symm.trans ((e y).2.2.1 i).2)
      | succ j => exact ((e x).2.2.2 i j).symm.trans ((e y).2.2.2 i j)

end
end Physics.EventMoments
