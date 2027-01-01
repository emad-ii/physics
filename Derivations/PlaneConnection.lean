module

public import Derivations.GaugeFeedback

@[expose] public section

/-! Evaluating a few Weyl modes at an event spans a plane, and the projector onto that plane fixes
one connection as the event moves. The lowest pair of each sign together gives the spin lift, which
solves the source-free Yang–Mills equation, while the lowest pair of one sign alone gives a flat
connection. The eight modes of `EightCurrent.T`, which use two levels of one sign, give another
connection, which does not solve that equation. -/
namespace Physics.PlaneConnection
noncomputable section
open RoundGauge SpinProjection EightEvent Matrix
open Gauge (Pair Two unitPoint)
open FieldTheory.Vacuum.Geometry FieldTheory.Vacuum.ConcreteWeyl
open Complex (I)
set_option maxHeartbeats 1200000

/-- The i-th frame direction at z, in the convention of the polynomial spinors. -/
def step (z : Pair) (i : Fin 3) : Pair := -(clifford i *ᵥ z)

section Plane
variable {ι : Type} [Fintype ι]

/-- For rows E spanning a plane with constant E Eᴴ = c, where c is real and nonzero, the projector
P = Eᴴ E / c and its derivative X fix [P,X], the connection of `Connection.Facts.unique`. Its
covariant derivative acts on the rows of the plane by E dEᴴ / c. -/
theorem transport {c : ℂ} (hc : c ≠ 0) (hr : star c = c) {E D : Matrix (Fin 2) ι ℂ}
    (unit : E * Eᴴ = c • 1) (still : D * Eᴴ + E * Dᴴ = 0) :
    let P := c⁻¹ • (Eᴴ * E)
    let X := c⁻¹ • (Dᴴ * E + Eᴴ * D)
    P * P = P ∧ Pᴴ = P ∧ P * X + X * P = X ∧
      Dᴴ + (P * X - X * P) * Eᴴ = Eᴴ * (c⁻¹ • (E * Dᴴ)) := by
  intro P X
  have cc : c⁻¹ * c = 1 := inv_mul_cancel₀ hc
  have pe : P * Eᴴ = Eᴴ := by
    simp only [P,Matrix.smul_mul,Matrix.mul_assoc,unit,Matrix.mul_smul,Matrix.mul_one,smul_smul,cc,one_smul]
  have ep : E * P = E := by
    simp only [P,Matrix.mul_smul,← Matrix.mul_assoc,unit,Matrix.smul_mul,Matrix.one_mul,smul_smul,cc,one_smul]
  have sym : D * Eᴴ = -(E * Dᴴ) := eq_neg_of_add_eq_zero_left still
  have xe : X * Eᴴ = Dᴴ - c⁻¹ • (Eᴴ * (E * Dᴴ)) := by
    simp only [X,Matrix.smul_mul,Matrix.add_mul,Matrix.mul_assoc,unit,sym,Matrix.mul_smul,Matrix.mul_one,
      Matrix.mul_neg,smul_add,smul_smul,cc,one_smul,smul_neg,sub_eq_add_neg]
  have pd : P * Dᴴ = c⁻¹ • (Eᴴ * (E * Dᴴ)) := by
    simp only [P,Matrix.smul_mul,Matrix.mul_assoc]
  have zero : P * (X * Eᴴ) = 0 := by
    rw [xe,Matrix.mul_sub,pd,Matrix.mul_smul,← Matrix.mul_assoc P,pe,sub_self]
  have ex : E * X * Eᴴ = 0 := by
    calc E * X * Eᴴ = (E * P) * X * Eᴴ := by rw [ep]
      _ = 0 := by rw [Matrix.mul_assoc,Matrix.mul_assoc,zero,Matrix.mul_zero]
  have px : P * X = c⁻¹ • (Eᴴ * D) + c⁻¹ • (P * Dᴴ * E) := by
    simp only [X,Matrix.mul_smul,Matrix.mul_add,← Matrix.mul_assoc,pe,smul_add]
    abel
  have xp : X * P = c⁻¹ • (Dᴴ * E) + c⁻¹ • (Eᴴ * (D * P)) := by
    simp only [X,Matrix.smul_mul,Matrix.add_mul,Matrix.mul_assoc,ep,smul_add]
  have dp : D * P = -(c⁻¹ • (E * Dᴴ * E)) := by
    simp only [P,Matrix.mul_smul,← Matrix.mul_assoc,sym,Matrix.neg_mul,smul_neg]
  refine ⟨?_,?_,?_,?_⟩
  · change P * (c⁻¹ • (Eᴴ * E)) = P
    rw [Matrix.mul_smul,← Matrix.mul_assoc,pe]
  · simp only [P,conjTranspose_smul,conjTranspose_mul,conjTranspose_conjTranspose,star_inv₀,hr]
  · rw [px,xp,pd,dp]
    simp only [X,Matrix.smul_mul,Matrix.mul_neg,Matrix.mul_smul,Matrix.mul_assoc,smul_add,smul_neg]
    abel
  · rw [Matrix.sub_mul,Matrix.mul_assoc P,zero,Matrix.mul_assoc X,pe,xe,Matrix.mul_smul]
    abel
end Plane

/-- The rows evaluate the constants and the pair z, mate z. -/
def plane (z : Pair) : Matrix (Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  Matrix.of fun a => Sum.elim ((1 : Two) a) (chart 1 z a)
def turn (z : Pair) (i : Fin 3) : Matrix (Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  Matrix.of fun a => Sum.elim ((0 : Two) a) (chart 1 (step z i) a)

/-- `turn` is the derivative of the plane along the frame direction. -/
theorem derivative (z : Pair) (i : Fin 3) (a : Fin 2) (b : Fin 2 ⊕ Fin 2) :
    HasDerivAt (fun t : ℝ => plane (z + (t:ℂ) • step z i) a b) (turn z i a b) 0 := by
  have e : (fun t : ℝ => plane (z + (t:ℂ) • step z i) a b) =
      fun t : ℝ => plane z a b + (t:ℂ) * turn z i a b := by
    funext t
    rcases b with b | b
    · simp [plane,turn]
    · fin_cases a <;> fin_cases b <;> (simp [plane,turn,chart]; try ring)
  rw [e]
  simpa using ((hasDerivAt_id' (0:ℝ)).ofReal_comp.mul_const (turn z i a b)).const_add (plane z a b)

private theorem half {z : Pair} (hz : unitPoint z) (i : Fin 3) :
    chart 1 z * (chart 1 z)ᴴ = 1 ∧ chart 1 z * (chart 1 (step z i))ᴴ = clifford i ∧
      chart 1 (step z i) * (chart 1 z)ᴴ = -clifford i := by
  simp only [unitPoint,Fin.sum_univ_two,Complex.star_def] at hz
  refine ⟨?_,?_,?_⟩
  · ext a b
    fin_cases a <;> fin_cases b <;>
      simp [chart,Matrix.mul_apply,Fin.sum_univ_two] <;> first | linear_combination hz | ring1
  all_goals
    ext a b
    fin_cases i <;> fin_cases a <;> fin_cases b <;>
      simp [step,chart,Matrix.mul_apply,Fin.sum_univ_two,clifford,spinA,spinB,spinC,dotProduct] <;>
      first | ring1 | linear_combination hz | linear_combination -hz |
        linear_combination I*hz | linear_combination -I*hz

private theorem product (X Y B D : Two) :
    (Matrix.of fun a => Sum.elim (X a) (B a)) * (Matrix.of fun a => Sum.elim (Y a) (D a))ᴴ
      = X*Yᴴ + B*Dᴴ := by
  ext a b
  simp [Matrix.mul_apply,Fintype.sum_sum_type]

/-- One pair of each sign, with equal weight. The constants alone have a = 0 and
the pair z, mate z alone has a = 1. Both are flat. Together they give the
midpoint a = 1/2, which is the spin lift and is not flat. -/
theorem balanced {z : Pair} (hz : unitPoint z) :
    plane z * (plane z)ᴴ = (2:ℂ) • 1 ∧
    (∀ i, turn z i * (plane z)ᴴ + plane z * (turn z i)ᴴ = 0) ∧
    (fun i => (2:ℂ)⁻¹ • (plane z * (turn z i)ᴴ)) = spin ∧
    (fun i => chart 1 z * (chart 1 (step z i))ᴴ) = frame 1 ∧ magnetic (frame 1) = 0 ∧
    vacuum spin 0 0 ∧ magnetic spin ≠ 0 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [plane,product,(half hz 0).1]
    simp [two_smul]
  · intro i
    rw [plane,turn,product,product,(half hz i).2.1,(half hz i).2.2]
    simp
  · funext i
    rw [plane,turn,product,(half hz i).2.1,actual]
    simp [frame]
  · funext i
    rw [(half hz i).2.1,frame,one_smul]
  · rw [curvature]
    funext i
    simp [frame]
  · have h := (distinguished (1/2)).mpr actual.symm
    rwa [← actual] at h

/-- The covariant derivative along any frame direction acts on the balanced
plane by the spin lift. The connection used is the unique one of the moving projector. -/
theorem lift {z : Pair} (hz : unitPoint z) (i : Fin 3) :
    let P := (2:ℂ)⁻¹ • ((plane z)ᴴ * plane z)
    let X := (2:ℂ)⁻¹ • ((turn z i)ᴴ * plane z + (plane z)ᴴ * turn z i)
    P * P = P ∧ P * X + X * P = X ∧
      (turn z i)ᴴ + (P * X - X * P) * (plane z)ᴴ = (plane z)ᴴ * spin i := by
  obtain ⟨u,s,e,_⟩ := balanced hz
  have t := transport two_ne_zero (by simp) u (s i)
  refine ⟨t.1,t.2.2.1,t.2.2.2.trans ?_⟩
  rw [← congrFun e i]

/-- The eight modes of `EightCurrent.T` use two levels of a single sign. Their plane carries the
coefficient a = -1/4 of `frame`, which does not solve the source-free equation. That equation
therefore holds for the balanced plane but not for every plane. -/
theorem eight {z : Pair} (hz : unitPoint z) :
    (fun i => (4:ℂ)⁻¹ • (EightCurrent.T 1 z *
      (EightCurrent.T 1 (step z i) - EightCurrent.T 1 0)ᴴ)) = frame (-1/4) ∧
    ¬ vacuum (frame (-1/4)) 0 0 := by
  simp only [unitPoint,Fin.sum_univ_two,Complex.star_def] at hz
  constructor
  · funext i
    have h : EightCurrent.T 1 z * (EightCurrent.T 1 (step z i) - EightCurrent.T 1 0)ᴴ = -clifford i := by
      ext a b
      fin_cases i <;> fin_cases a <;> fin_cases b <;>
        simp [EightCurrent.T,step,Affine.mate,Matrix.mul_apply,Fin.sum_univ_succ,
          clifford,spinA,spinB,spinC,dotProduct,mulVec] <;>
        ring_nf <;> (try simp only [Complex.I_sq]) <;>
        first | linear_combination hz | linear_combination -hz |
          linear_combination I*hz | linear_combination -I*hz
    rw [h,frame]
    module
  · rw [static]
    norm_num

/-! ## The field's own current -/

/-- Maxwell's curl on constant frame components, entry by entry. -/
def curl (A : Triple) : Triple := fun i => -((2:ℂ) • A i)
/-- The self-interaction terms, moved to the source side of Maxwell's equation. -/
def own (A : Triple) : Triple := fun i => curl (curl A) i - covCurl A (magnetic A) i

theorem split (A : Triple) :
    vacuum A 0 0 ↔ ∀ i, curl (curl A) i = own A i := by
  have g : gauss A 0 = 0 := by simp [gauss,bracket]
  rw [vacuum,and_iff_right g,zero_add,funext_iff]
  simp only [own]
  exact forall_congr' fun i => ⟨fun h => by rw [h]; simp, fun h => by simpa using h.symm⟩

/-- For the spin lift the current `own` is four times the spin lift. Projected at any event it is
the current part of `Radiation.source Y`, the Maxwell source of the five-mode hypercharge Y. -/
theorem shadow (g : Gauge.Facts) (z : Pair) :
    own spin = (fun i => (4:ℂ) • spin i) ∧
    project z (own spin) = fun i => Radiation.read z ((Radiation.source Y).2 i) := by
  have s : own spin = fun i => (4:ℂ) • spin i := by
    funext i
    have h : covCurl spin (magnetic spin) i = 0 := by
      rw [actual,curvature,curl_frame]; norm_num [frame]
    rw [own,h]
    simp only [curl]
    module
  refine ⟨s,?_⟩
  have p := (projection z).1
  rw [s,(Physics.SpinProjection.source g).2]
  have e : project z (fun i => (4:ℂ) • spin i) = (4:ℂ) • project z spin := by
    funext i
    simp only [project,Matrix.smul_mul,Matrix.trace_smul,Pi.smul_apply,smul_eq_mul]
    ring
  rw [e,← p]
  funext i
  fin_cases i <;> norm_num [potential,A,hopf,Radiation.read] <;> ring

/-- The minimal-coupling term is half the five-mode hypercharge, compressed to the fibre at the
event. -/
theorem coupling (g : Gauge.Facts) {z : Pair} (hz : unitPoint z) :
    I • Affine.triplet (potential z) = (1/2:ℂ) • MaxCurrent.lifted Y z := by
  rw [compressed g hz,spin_matrix]

end
end Physics.PlaneConnection
