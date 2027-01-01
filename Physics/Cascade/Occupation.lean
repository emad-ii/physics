module

public import Mathlib.RingTheory.SimpleRing.Matrix
public import Physics.Quantum.Occupation

@[expose] public section

/-! ## The form on occupation patterns and the bracket it determines -/
namespace Physics.Closure
noncomputable section
open FieldTheory.Vacuum.Finite Matrix
set_option maxHeartbeats 1400000

/-- Complement the occupation pattern. Signs alternate from the last slot. -/
def form : (n : ℕ) → Mat n
  | 0 => 1
  | n+1 => fromBlocks 0 (form n) (((-1:ℂ)^n) • form n) 0

theorem dual (n : ℕ) (i : Fin n) (b : Bool) :
    (mode n i b)ᵀ * form n = -((-1:ℂ)^n) • (form n * mode n i b) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    have e : (-1:ℂ)^n * (-1:ℂ)^n = 1 := by rw [← mul_pow]; simp
    refine Fin.cases ?_ (fun i => ?_) i
    · cases b <;> simp [head,form,fromBlocks_transpose,fromBlocks_multiply,
        pow_succ,fromBlocks_smul,smul_smul,e]
    · simp [tail,form,fromBlocks_transpose,fromBlocks_multiply,pow_succ,
        fromBlocks_smul,ih]

theorem metric (n : ℕ) : (form n)ᵀ * form n = 1 ∧
    (form n)ᵀ = (-1:ℂ)^(n*(n-1)/2) • form n ∧
    grading n * form n = (-1:ℂ)^n • (form n * grading n) := by
  induction n with
  | zero => simp [form]
  | succ n ih =>
    have e : (-1:ℂ)^n * (-1:ℂ)^n = 1 := by rw [← mul_pow]; simp
    have d : (n+1)*(n+1-1)/2 = n + n*(n-1)/2 := by
      cases n with
      | zero => rfl
      | succ n =>
        rw [Nat.add_sub_cancel,Nat.add_sub_cancel,
          show (n+1+1)*(n+1) = 2*(n+1)+(n+1)*n by ring]
        omega
    refine ⟨?_,?_,?_⟩
    · simp [form,fromBlocks_transpose,fromBlocks_multiply,
         smul_smul,e,ih.1,fromBlocks_one]
    · rw [form,fromBlocks_transpose,d,pow_add]
      simp [ih.2.1,fromBlocks_smul,smul_smul,mul_assoc]
      rw [mul_left_comm,e,mul_one]
    · rw [grading_succ,form]
      simp [tail,fromBlocks_multiply,
        fromBlocks_smul,fromBlocks_neg,ih.2.2,pow_succ,smul_smul,e]

abbrev Slot (n : ℕ) := Fin n × Bool
variable {n : ℕ}
def rev (a : Slot n) : Slot n := (a.1,!a.2)
def c (a : Slot n) := mode n a.1 a.2
def D (a b : Slot n) := (1/2:ℂ) • (c a * c b - c b * c a)

private theorem toggle (i : Fin n) :
    (c (i,true) + c (i,false)) * (c (i,true) + c (i,false)) = 1 := by
    have z (b : Bool) : mode n i b * mode n i b = 0 := by
      have q := exchange n i i b b
      simp only [bne_self_eq_false,Bool.false_and,Bool.false_eq_true,ite_false,← two_smul ℂ] at q
      exact (smul_eq_zero.mp q).resolve_left two_ne_zero
    unfold c
    rw [add_mul,mul_add,mul_add,z,z,zero_add,add_zero,exchange]
    simp

/-- Commuting with all quadratic products leaves one scalar on each parity. -/
private theorem even (i : Fin n) (A : Mat n)
    (h : ∀ a b : Slot n, Commute A (c a * c b)) :
    ∃ r s : ℂ, A = r • (1 : Mat n) + s • grading n := by
  have scalar (J : Mat n) (t : ∀ a : Slot n, J * c a = c a * J) :
      ∃ z : ℂ, J = z • (1 : Mat n) := by
    have comm (X : Mat n) : J * X = X * J := by
      have m := gen_full n (Subalgebra.centralizer ℂ {J}) (fun j b =>
        (Subalgebra.mem_centralizer_iff ℂ).mpr (by simpa [c] using t (j,b))) X
      exact (Subalgebra.mem_centralizer_iff ℂ).mp m J rfl
    obtain ⟨z,hz⟩ := mem_range_scalar_of_commute_single (M := J)
      (fun _ _ _ => (comm _).symm)
    rw [scalar_apply,← smul_one_eq_diagonal] at hz
    exact ⟨z,hz.symm⟩
  let T := c (i,true) + c (i,false)
  have unit : T * T = 1 := toggle i
  let B := T * A * T
  have left (a : Slot n) : A * c a = c a * B := by
    have t : Commute A (c a * T) := by
      rw [show c a * T = c a * c (i,true) + c a * c (i,false) from mul_add _ _ _]
      exact (h _ _).add_right (h _ _)
    unfold B
    rw [← mul_assoc,← mul_assoc,← t.eq,mul_assoc,mul_assoc,unit,mul_one]
  have right (a : Slot n) : B * c a = c a * A := by
    have t : Commute A (T * c a) := by
      rw [show T * c a = c (i,true) * c a + c (i,false) * c a from add_mul _ _ _]
      exact (h _ _).add_right (h _ _)
    unfold B
    rw [mul_assoc,mul_assoc,t.eq,← mul_assoc,← mul_assoc,unit,one_mul]
  obtain ⟨x,hx⟩ := scalar (A + B) (fun a => by rw [add_mul,left,right,add_comm,mul_add])
  obtain ⟨y,hy⟩ := scalar ((A - B) * grading n) (fun a => by
    have t : grading n * c a = -(c a * grading n) :=
      eq_neg_of_add_eq_zero_left (grading_anticomm _ _ _)
    rw [mul_assoc,t,mul_neg,← mul_assoc,sub_mul,left,right,← neg_mul,
      neg_sub,← mul_sub,mul_assoc])
  have v := congrArg (· * grading n) hy
  simp only [mul_assoc,grading_sq,mul_one,Matrix.smul_mul,one_mul] at v
  exact ⟨x/2,y/2,by linear_combination (norm := module) (1/2:ℂ) • hx + (1/2:ℂ) • v⟩

/-- The quadratic metric pairs a slot with its opposite. The minus sign
comes from reversing the two slots in the trace pairing. -/
def invariant (B : Slot n → Slot n → Mat n) : Prop :=
  ∀ a b, -(B (rev a) (rev b)) = (D a b)ᵀ * form n

def bracket (a b : Slot n) := form n * D (rev a) (rev b)

theorem skew (anti : ∀ a : Slot n, (c a)ᵀ * form n = -(form n * c a))
    (a b : Slot n) : (D a b)ᵀ * form n = -(form n * D a b) := by
  have t (x y : Slot n) : (c x * c y)ᵀ * form n = form n * (c y * c x) := by
    rw [transpose_mul,mul_assoc,anti,mul_neg,← mul_assoc,anti,neg_mul,neg_neg,mul_assoc]
  rw [D,transpose_smul,transpose_sub,Matrix.smul_mul,sub_mul,t,t,Matrix.mul_smul,
    mul_sub,← smul_neg,neg_sub]

def δ (a b : Slot n) : ℂ := if (a.2 != b.2) && decide (a.1 = b.1) then 1 else 0

private theorem linear (a b d : Slot n) :
    D a b * c d - c d * D a b = δ b d • c a - δ a d • c b := by
  have t (x : Slot n) : c x * c d + c d * c x = δ x d • (1 : Mat n) := by
    unfold c δ
    rw [exchange]
    split <;> simp
  have z (x y : Slot n) :
      (c x * c y) * c d - c d * (c x * c y) = δ y d • c x - δ x d • c y := by
    rw [show δ y d • c x = c x * (δ y d • (1 : Mat n)) by rw [Matrix.mul_smul,mul_one],
      show δ x d • c y = (δ x d • (1 : Mat n)) * c y by rw [Matrix.smul_mul,one_mul],
      ← t,← t,mul_add,add_mul,mul_assoc,mul_assoc,mul_assoc]
    abel
  rw [D,Matrix.smul_mul,Matrix.mul_smul,sub_mul,mul_sub]
  linear_combination (norm := module) (1/2:ℂ) • z a b - (1/2:ℂ) • z b a

private theorem quadratic (a b d e : Slot n) :
    D a b * D d e - D d e * D a b =
      δ b d • D a e - δ a d • D b e + (δ b e • D d a - δ a e • D d b) := by
  have p (x y : Slot n) : D a b * (c x * c y) - c x * c y * D a b =
      (δ b x • c a - δ a x • c b) * c y + c x * (δ b y • c a - δ a y • c b) := by
    rw [← linear,← linear,sub_mul,mul_sub,mul_assoc,mul_assoc,mul_assoc]
    abel
  have q := p d e
  have r := p e d
  generalize D a b = X at q r ⊢
  simp only [D,sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul] at q r ⊢
  linear_combination (norm := module) (1/2:ℂ) • q - (1/2:ℂ) • r

private theorem fixed (i : Fin n) (u : form n * form n = 1)
    (sk : ∀ a b : Slot n, (D a b)ᵀ * form n = -(form n * D a b))
    (B : Mat n) (h : ∀ a b, (D a b)ᵀ * B = -(B * D a b)) :
    ∃ r s : ℂ, B = r • form n + s • (form n * grading n) := by
  have t (a b : Slot n) : Commute (form n * B) (D a b) := by
    have k := congrArg (fun M => form n * M * form n) (sk a b)
    have e : form n * (D a b)ᵀ = -(D a b * form n) := by
      simpa only [mul_neg,neg_mul,← mul_assoc,u,one_mul,
        show ∀ X : Mat n, X * form n * form n = X from fun X => by rw [mul_assoc,u,mul_one]] using k
    rw [Commute,SemiconjBy,mul_assoc,← neg_neg (B * D a b),← h,mul_neg,
      ← mul_assoc,e,neg_mul,neg_neg,mul_assoc]
  obtain ⟨r,s,v⟩ := even i (form n * B) (fun a b => by
    have e : c a * c b = D a b + (1/2:ℂ) • (c a * c b + c b * c a) := by
      unfold D
      module
    rw [e]
    apply (t a b).add_right
    unfold c
    rw [exchange]
    split <;> simp [Commute,SemiconjBy])
  refine ⟨r,s,?_⟩
  simpa only [← mul_assoc,u,one_mul,mul_add,Matrix.mul_smul,mul_one] using
    congrArg (fun X => form n * X) v

structure Facts (n : ℕ) : Prop where
  symmetric : (form n)ᵀ = form n
  perfect : form n * form n = 1
  parity : Commute (grading n) (form n)
  signed : ∀ a : Slot n, (c a)ᵀ * form n = -(form n * c a)
  unique : ∀ B : Mat n, (∀ a b, (D a b)ᵀ * B = -(B * D a b)) →
    ∃ r s : ℂ, B = r • form n + s • (form n * grading n)
  quadratics : ∀ a b d e : Slot n, D a b * D d e - D d e * D a b =
    δ b d • D a e - δ a d • D b e + (δ b e • D d a - δ a e • D d b)
  extension : ∀ B : Slot n → Slot n → Mat n, invariant B ↔ B = bracket
  alternating : ∀ a b : Slot n, (bracket a b)ᵀ = -(bracket a b) ∧ bracket b a = -(bracket a b)

theorem facts (hn : n = 8) : Facts n := by
  obtain ⟨u,t,g⟩ := metric n
  have e : (-1:ℂ)^n = 1 := by rw [hn]; norm_num
  have f : (-1:ℂ)^(n*(n-1)/2) = 1 := by rw [hn]; norm_num
  rw [f,one_smul] at t
  rw [t] at u
  rw [e,one_smul] at g
  have anti (a : Slot n) : (c a)ᵀ * form n = -(form n * c a) := by
    simpa only [c,e,neg_one_smul] using dual n a.1 a.2
  have r (a : Slot n) : rev (rev a) = a := by simp [rev]
  refine ⟨t,u,g,anti,fixed ⟨0,by omega⟩ u (skew anti),quadratic,?_,?_⟩
  · intro B
    constructor
    · intro h
      funext a b
      simpa only [r,skew anti,neg_inj,bracket] using h (rev a) (rev b)
    · rintro rfl a b
      rw [bracket,r,r,skew anti]
  · intro a b
    constructor
    · rw [bracket,transpose_mul,t,skew anti]
    · rw [bracket,bracket,D,D,← mul_neg,← smul_neg,neg_sub]
end
end Physics.Closure

/-! ## Signed normals on the five-mode occupation cube -/
namespace Physics.Word
noncomputable section
open FieldTheory.Vacuum.Finite Matrix
open scoped MatrixOrder ComplexOrder
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000

def R (i : Fin 5) := mode 5 i true + mode 5 i false
/-- Apply the CAR toggle, then the negative of output parity. -/
def M (i : Fin 5) := -grading 5 * R i

structure Facts : Prop where
  split : ∀ s : ℂ, s^2 = 1 → Fintype.card {w : Bits 5 // parity 5 w = s} = 16
  parityFlip : ∀ i, M i * grading 5 = -(grading 5 * M i)
  square : ∀ i, M i ^ 2 = -1
  anticomm : ∀ i j, i ≠ j → M i * M j + M j * M i = 0
  ordinary : ∀ i, Commute (Complex.I • (1 : Mat 5)) (M i)
  graded : ∀ i, M i * (Complex.I • grading 5) = -((Complex.I • grading 5) * M i)
  state : ∀ p : Fin 5 → Bool, ∃! φ : Mat 5 →ₚ[ℂ] ℂ, φ 1 = 1 ∧ ∀ i,
    φ (mode 5 i false * (mode 5 i false)ᴴ) = if p i then 1 else 0

theorem facts : Facts := by
  have a (i : Fin 5) : R i * grading 5 = -(grading 5 * R i) := by
    unfold R
    rw [add_mul,mul_add,neg_add]
    exact congrArg₂ (· + ·) (eq_neg_of_add_eq_zero_right (grading_anticomm 5 i true))
      (eq_neg_of_add_eq_zero_right (grading_anticomm 5 i false))
  have f (i : Fin 5) : M i * grading 5 = -(grading 5 * M i) := by
    rw [M,mul_assoc,a,neg_mul_neg,neg_mul,mul_neg,neg_neg]
  have d (i j : Fin 5) : M i * M j = -(R i * R j) := by
    change M i * (-grading 5 * R j) = _
    rw [← mul_assoc,mul_neg,f,neg_neg,M,neg_mul,mul_neg,← mul_assoc,
      grading_sq,one_mul,neg_mul]
  refine ⟨?_,f,?_,?_,?_,?_,finite_determination 5⟩
  · intro s hs
    rw [Fintype.card_subtype]
    refine Eq.trans (Finset.sum_boole (R := ℕ)
      (fun w : Bits 5 => parity 5 w = s) Finset.univ).symm ?_
    rw [Fintype.sum_sum_type,← Finset.sum_add_distrib]
    have c : ∑ _ : Bits 4, (1 : ℕ) = 16 := by
      simp [show Fintype.card (Bits 4) = 16 by decide +kernel]
    refine Eq.trans (Finset.sum_congr rfl fun w _ => ?_) c
    have h := sq_eq_one_iff.mp (show parity 4 w ^ 2 = 1 by rw [sq,parity_squared])
    rcases sq_eq_one_iff.mp hs with rfl|rfl <;> rcases h with h|h <;> norm_num [parity,h]
  · intro i
    rw [sq,d]
    exact congrArg Neg.neg (Closure.toggle i)
  · intro i j h
    rw [d,d,← neg_add]
    have u (b c) := eq_neg_of_add_eq_zero_left
      (show mode 5 i b * mode 5 j c + mode 5 j c * mode 5 i b = 0 by
        simpa [h] using exchange 5 i j b c)
    simp only [R,add_mul,mul_add,u]
    abel
  · intro i
    simp [Commute,SemiconjBy]
  · intro i
    rw [mul_smul_comm,smul_mul_assoc,f,smul_neg]

set_option maxHeartbeats 1600000 in
/-- One signed normal and even CAR products fix the complex structure up to sign. -/
private theorem twist (J : Mat 5) (h : J^2 = -1)
    (ev : ∀ i j b c, Commute J (mode 5 i b * mode 5 j c))
    (ha : J * M 4 = -(M 4 * J)) :
    J = Complex.I • grading 5 ∨ J = -(Complex.I • grading 5) := by
  obtain ⟨a,r,p⟩ := Closure.even 0 J (fun i j => ev i.1 j.1 i.2 j.2)
  let G := grading 5
  have g : G * G = 1 := grading_sq 5
  have z : a = 0 := by
    have m : M 4 ≠ 0 := by
      intro v
      have t := facts.square 4
      rw [v,zero_pow (by decide)] at t
      exact neg_ne_zero.mpr one_ne_zero t.symm
    have q : a • M 4 = 0 := by
      rw [p,add_mul,mul_add,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,
        Matrix.mul_smul,one_mul,mul_one,facts.parityFlip,smul_neg] at ha
      linear_combination (norm := module) (1/2:ℂ) • ha
    exact (smul_eq_zero.mp q).resolve_right m
  have e : J = r • G := by simpa only [z,zero_smul,zero_add] using p
  have s : r^2 = Complex.I^2 := by
    rw [e,sq,smul_mul_assoc,mul_smul_comm,smul_smul,g] at h
    let w := occupation 5 (fun _ => true)
    simpa [sq] using congrArg (fun B : Mat 5 => B w w) h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp s with p|p <;> simp [e,p,G]

def evenAction (J : Mat 5) : Prop :=
  ∀ i j b c, Commute J (mode 5 i b * mode 5 j c)

/-- Complex structures commuting with quadratic products and reversing the marked normal. -/
def Compatible (J : Mat 5) : Prop :=
  J^2 = -1 ∧ evenAction J ∧
    J * M 4 = -(M 4 * J)

theorem convention (J : Mat 5) :
    Compatible J ↔ J = Complex.I • grading 5 ∨ J = -(Complex.I • grading 5) := by
  refine ⟨fun h => twist J h.1 h.2.1 h.2.2, ?_⟩
  have g (i b) : grading 5 * mode 5 i b = -(mode 5 i b * grading 5) :=
    eq_neg_of_add_eq_zero_left (grading_anticomm 5 i b)
  have z : Compatible (Complex.I • grading 5) := by
    refine ⟨?_,?_,by rw [facts.graded,neg_neg]⟩
    · rw [sq,smul_mul_assoc,mul_smul_comm,smul_smul,grading_sq,Complex.I_mul_I,neg_smul,one_smul]
    · intro i j b c
      rw [Commute,SemiconjBy,smul_mul_assoc,mul_smul_comm,← mul_assoc,g,neg_mul,
        mul_assoc,g,mul_neg,neg_neg,mul_assoc]
  rintro (rfl|rfl)
  · exact z
  · exact ⟨by rw [neg_sq,z.1],fun i j b c => (z.2.1 i j b c).neg_left,
      by rw [neg_mul,mul_neg,z.2.2]⟩

/-- The first-order operator on occupation patterns -w*J + m*M 4 squares to -(w² + s). For s > 0 and
J commuting with quadratic products, `Spectrum` states that this holds at every w exactly when J is
i or -i times the grading and m² = s, and the theorem `spectrum` proves it. -/
def dispersion (J : Mat 5) (m s w : ℝ) : Prop :=
  (-(w:ℂ) • J + (m:ℂ) • M 4)^2 = -(((w^2+s:ℝ):ℂ) • (1 : Mat 5))

private theorem mirror (J : Mat 5) (m s w : ℝ) (ev : evenAction J) :
    dispersion J m s w → dispersion J m s (-w) := by
  let T := M 0 * M 4
  have r : T = -(R 0 * R 4) := by
    change M 0 * (-grading 5 * R 4) = _
    rw [← mul_assoc,mul_neg,facts.parityFlip,neg_neg,M,neg_mul,mul_neg,← mul_assoc,
      grading_sq,one_mul,neg_mul]
  have j : Commute J T := by
    rw [r,R,R,add_mul,mul_add,mul_add]
    exact (((ev 0 4 true true).add_right (ev 0 4 true false)).add_right
      ((ev 0 4 false true).add_right (ev 0 4 false false))).neg_right
  have d : M 4 * T = -(T * M 4) := by
    change M 4 * (M 0 * M 4) = -(_ * _)
    rw [← mul_assoc,eq_neg_of_add_eq_zero_left (facts.anticomm 4 0 (by decide)),neg_mul]
  have u (i : Fin 5) : IsUnit (M i) := by
    rw [← isUnit_pow_iff (show (2:ℕ) ≠ 0 by decide),facts.square]
    exact isUnit_one.neg
  have t : SemiconjBy T (-(w:ℂ) • J + (m:ℂ) • M 4) (-(-((-w:ℝ):ℂ) • J + (m:ℂ) • M 4)) := by
    rw [SemiconjBy,mul_add,neg_mul,add_mul,mul_smul_comm,mul_smul_comm,
      smul_mul_assoc,smul_mul_assoc,d,j.eq]
    simp [add_comm]
  intro h
  unfold dispersion at h ⊢
  have e := (t.pow_right 2).eq
  rw [h,neg_sq] at e
  apply ((u 0).mul (u 4)).mul_right_cancel
  change _ * T = _ * T
  rw [← e,neg_sq,mul_neg,neg_mul,mul_smul_comm,smul_mul_assoc,mul_one,one_mul]

/-- The two signed frequencies over scalar levels zero and four suffice.
Agreement then holds at every real frequency. -/
def Spectrum : Prop :=
  ∀ (J : Mat 5) (m s : ℝ), 0 < s →
    ((evenAction J ∧ ∀ w, dispersion J m s w) ↔
      (J = Complex.I • grading 5 ∨ J = -(Complex.I • grading 5)) ∧ m^2 = s) ∧
    (evenAction J → dispersion J m s (-3/2) → dispersion J m s (-5/2) →
      ∀ w, dispersion J m s w)

set_option maxHeartbeats 2200000 in
theorem spectrum : Spectrum := by
  intro J m s hs
  let A := J^2 + 1
  let B := (m:ℂ) • (J * M 4 + M 4 * J)
  let C := (((s - m^2:ℝ):ℂ) • (1 : Mat 5))
  have poly (w : ℝ) : dispersion J m s w ↔ (w:ℂ)^2 • A - (w:ℂ) • B + C = 0 := by
    unfold dispersion A B C
    rw [eq_neg_iff_add_eq_zero, sq, add_mul, mul_add, mul_add]
    simp only [smul_mul_assoc, mul_smul_comm, ← sq (M 4), ← sq J, facts.square, Complex.ofReal_add,
      Complex.ofReal_sub, Complex.ofReal_pow]
    apply iff_of_eq
    congr 1
    module
  have recover (ev : evenAction J) (x : dispersion J m s (-3/2)) (y : dispersion J m s (-5/2)) :
      A = 0 ∧ B = 0 ∧ C = 0 := by
    have z : dispersion J m s (3/2) := by
      simpa only [neg_div, neg_neg] using mirror J m s _ ev x
    simp only [poly, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_ofNat] at x y z
    refine ⟨?_,?_,?_⟩
    · linear_combination (norm := module) (-1/3:ℂ) • x + (1/4:ℂ) • y + (1/12:ℂ) • z
    · linear_combination (norm := module) (1/3:ℂ) • x - (1/3:ℂ) • z
    · linear_combination (norm := module) (5/4:ℂ) • x - (9/16:ℂ) • y + (5/16:ℂ) • z
  have all (a : A = 0) (b : B = 0) (c : C = 0) (w : ℝ) : dispersion J m s w := by
    rw [poly,a,b,c,smul_zero,smul_zero,sub_zero,add_zero]
  refine ⟨⟨?_,?_⟩, fun ev x y => let e := recover ev x y; all e.1 e.2.1 e.2.2⟩
  · rintro ⟨ev,h⟩
    obtain ⟨a,b,c⟩ := recover ev (h _) (h _)
    have ms : m^2 = s := by
      have q := (smul_eq_zero.mp c).resolve_right one_ne_zero
      exact (sub_eq_zero.mp (Complex.ofReal_eq_zero.mp q)).symm
    have nz : (m:ℂ) ≠ 0 := by
      rw [Ne, Complex.ofReal_eq_zero]
      intro z
      rw [z,zero_pow (by decide)] at ms
      exact hs.ne ms
    exact ⟨(convention _).mp ⟨eq_neg_of_add_eq_zero_left a,ev,
      eq_neg_of_add_eq_zero_left ((smul_eq_zero.mp b).resolve_left nz)⟩,ms⟩
  · rintro ⟨j,ms⟩
    obtain ⟨q,ev,anti⟩ := (convention _).mpr j
    exact ⟨ev,all (by simp [A,q]) (by simp [B,anti]) (by simp [C,ms])⟩

end
end Physics.Word

/-! ## Order-three charges on quadratic operators and even occupation patterns -/
namespace Physics.Family
noncomputable section
set_option maxHeartbeats 1000000

/-- Orient the r moving slots alike. A charged occupation pattern has holes S on that block with
doubled weight 2|S|−r congruent to 2 modulo three. One of the m fixed slots stores the parity of the
remaining bits. -/
abbrev Holes (r : ℕ) := {S : Finset (Fin r) // (2 * (S.card : ℤ) - r) % 3 = 2}
abbrev Words (r m : ℕ) := Holes r × (Fin (m-1) → Bool)
/-- Two signs for each moving/fixed pair, and one sign per moving pair. -/
abbrev Operators (r m : ℕ) := Fin (2*r*m) ⊕ Fin (r.choose 2)
abbrev Vertex (r m : ℕ) := Operators r m ⊕ Words r m

def weight {r m : ℕ} : Vertex r m → ℤ
  | .inl (.inl _) => 2
  | .inl (.inr _) => -4
  | .inr w => 2 * (w.1.1.card : ℤ) - r

/-- A quadratic operation can change at most two positions in the moving block. -/
def step {r : ℕ} (a b : Holes r) : Prop :=
  (a.1 \ b.1).card + (b.1 \ a.1).card ≤ 2

structure Comparison (r m : ℕ) (T : Vertex r m → Vertex r m → Vertex r m → ℂ) : Prop where
  connected : ∀ a b : Holes r, Relation.ReflTransGen step a b
  operators : ∃ i j k, T (.inl i) (.inl j) (.inl k) ≠ 0
  conserved : ∀ i j k, T i j k ≠ 0 → weight i + weight j + weight k = 0
  cyclic : ∀ i j k, T i j k = T j k i
  score : ∃ c : ℝ, 0 < c ∧ ∀ i, ∑ j, ∑ k, ‖T i j k‖ ^ 2 = c

variable {r m : ℕ} {T : Vertex r m → Vertex r m → Vertex r m → ℂ}

private theorem moment (h : Comparison r m T) : ∑ i : Vertex r m, weight i = 0 := by
  obtain ⟨c,hc,t⟩ := h.score
  -- Sum the weight conservation law against squared amplitudes.
  let w (i : Vertex r m) : ℝ := weight i
  have rot (f : Vertex r m → Vertex r m → Vertex r m → ℝ) :
      ∑ i, ∑ j, ∑ k, f i j k * ‖T i j k‖ ^ 2 =
      ∑ i, ∑ j, ∑ k, f k i j * ‖T i j k‖ ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [h.cyclic k i j]
  have a : (∑ i, ∑ j, ∑ k, w i * ‖T i j k‖ ^ 2) = (∑ i, w i) * c := by
    simp_rw [← Finset.mul_sum,t,Finset.sum_mul]
  have p (i j k : Vertex r m) : (w i + w j + w k) * ‖T i j k‖ ^ 2 = 0 := by
    by_cases e : T i j k = 0
    · simp [e]
    exact mul_eq_zero_of_left (by unfold w; exact_mod_cast h.conserved i j k e) _
  have z : ∑ i, ∑ j, ∑ k, (w i + w j + w k) * ‖T i j k‖ ^ 2 = 0 := by simp [p]
  simp only [add_mul, Finset.sum_add_distrib] at z
  have e : (∑ i, w i) * c = 0 := by
    linarith only [a,rot (fun i _ _ => w i),rot (fun _ _ k => w k),z]
  have u := (mul_eq_zero.mp e).resolve_right hc.ne'
  unfold w at u
  exact_mod_cast u

private theorem range (h : Comparison r m T) : 0 < m ∧ (r = 2 ∨ r = 3) := by
  obtain ⟨i,j,k,v⟩ := h.operators
  have s := h.conserved _ _ _ v
  have d (x : Operators r m) :
      (0 < m ∧ weight (r := r) (m := m) (.inl x) = 2) ∨
      (2 ≤ r ∧ weight (r := r) (m := m) (.inl x) = -4) := by
    rcases x with x|x
    · left
      exact ⟨Nat.pos_of_ne_zero fun e => by have := x.isLt; simp [e] at this,rfl⟩
    right
    refine ⟨?_,rfl⟩
    by_contra! e
    have := x.isLt
    simp [Nat.choose_eq_zero_of_lt e] at this
  have dm := d i
  have dn := d j
  have dk := d k
  -- A jump by three holes cannot be generated by a two-slot operation.
  have eq (x y : Holes r) : x.1.card = y.1.card := by
    induction h.connected x y with
    | refl => rfl
    | @tail a b _ l ih =>
      have := a.2
      have := b.2
      have := Finset.card_le_card_sdiff_add_card (s := a.1) (t := b.1)
      have := Finset.card_le_card_sdiff_add_card (s := b.1) (t := a.1)
      unfold step at l
      omega
  have cap : r ≤ 3 := by
    by_contra! e
    obtain ⟨n,h₁,h₂⟩ : ∃ n : ℕ, n+3 ≤ r ∧ (2 * (n:ℤ) - r) % 3 = 2 := by
      by_cases a : (r:ℤ) % 3 = 1
      · exact ⟨0,by omega,by omega⟩
      by_cases b : (r:ℤ) % 3 = 0
      · exact ⟨1,by omega,by omega⟩
      exact ⟨2,by omega,by omega⟩
    have pick (u : ℕ) (hu : u ≤ r) : ∃ S : Finset (Fin r), S.card = u := by
      obtain ⟨S,_,hs⟩ := Finset.exists_subset_card_eq (show u ≤ (Finset.univ : Finset (Fin r)).card by simpa)
      exact ⟨S,hs⟩
    obtain ⟨a,ha⟩ := pick n (by omega)
    obtain ⟨b,hb⟩ := pick (n+3) h₁
    have hh := eq ⟨a,by omega⟩ ⟨b,by omega⟩
    change a.card = b.card at hh
    omega
  omega

private theorem selected (h : Comparison r m T) : r = 3 ∧ m = 5 := by
  obtain ⟨p,q⟩ := range h
  have z := moment h
  rcases q with rfl|rfl
  · have e (x : Words 2 m) : weight (.inr x : Vertex 2 m) = 2 := by
      have := x.1.2
      have := Finset.card_le_univ x.1.1
      simp only [Fintype.card_fin] at this
      change 2 * (x.1.1.card : ℤ) - 2 = 2
      omega
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type] at z
    simp only [e] at z
    norm_num [weight, Finset.sum_const, Nat.choose_two_right] at z
    exfalso
    have u : 0 ≤ (Fintype.card (Holes 2) : ℤ) * 2 ^ (m - 1) := by positivity
    linarith only [u,z,show (1:ℤ) ≤ m by exact_mod_cast p]
  · have e (x : Words 3 m) : weight (.inr x : Vertex 3 m) = -1 := by
      have := x.1.2
      have := Finset.card_le_univ x.1.1
      simp only [Fintype.card_fin] at this
      change 2 * (x.1.1.card : ℤ) - 3 = -1
      omega
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type] at z
    simp only [e] at z
    have n : Fintype.card (Holes 3) = 3 := by decide +kernel
    norm_num [weight, Nat.choose_two_right,Fintype.card_prod,Fintype.card_fun,n] at z
    rcases m with _|l
    · omega
    simp only [Nat.add_sub_cancel] at z
    -- With l = m−1 free bits, vanishing of the block moment gives 4l = 2^l.
    have a : 4*l = 2^l := by
      have w : 4*(l:ℤ) = 2^l := by push_cast at z; linarith only [z]
      exact_mod_cast w
    have bound (k : ℕ) : 5 ≤ k → 4*k < 2^k := by
      intro u
      induction k, u using Nat.le_induction with
      | base => decide
      | succ k _ ih => rw [pow_succ]; omega
    have lt : l < 5 := by by_contra! t; have := bound l t; omega
    interval_cases l <;> norm_num at a
    norm_num

/-- Five-slot occupation patterns with an even number of set bits. `packet` drops the first bit,
which parity determines, and marks the copy by a single hole. -/
abbrev EvenFive := {x : Fin 5 → Bool // (Finset.univ.filter (fun i => x i)).card % 2 = 0}

def packet (x : Fin 3 × EvenFive) : Words 3 5 :=
  (⟨{x.1},by norm_num⟩, Fin.tail x.2.1)

set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 512
abbrev V := Vertex 3 5

/-- One family coordinate and one of 27 labels. The pair root omits its family coordinate. The spin
occupation pattern has a hole there. -/
def slot : V → Fin 3 × Fin 27
  | .inl (.inl a) => (⟨a.val / 10,by omega⟩,⟨a.val % 10 + 1,by omega⟩)
  | .inl (.inr b) => (b,0)
  | .inr (⟨u,_⟩,x) => (if 0 ∈ u then 0 else if 1 ∈ u then 1 else 2,
      ⟨11 + (x 0).toNat + 2*(x 1).toNat + 4*(x 2).toNat + 8*(x 3).toNat,by
        have h (i : Fin 4) : (x i).toNat ≤ 1 := by cases x i <;> decide
        have := h 0; have := h 1; have := h 2; have := h 3; omega⟩)

/-- Pack doubled block weight and five doubled fixed coordinates into
balanced base 8. Each fixed digit has magnitude at most two, so triple sums have no carries. -/
def code (i : Fin 27) : ℤ :=
  if i.val = 0 then -4 * 8^5
  else if i.val ≤ 10 then 2 * 8^5 + (if i.val % 2 = 1 then 2 else -2) * 8^((i.val - 1)/2)
  else
    let w := i.val - 11
    let x (j : ℕ) : ℤ := if w.testBit j then 1 else -1
    x 0 + 8*x 1 + 64*x 2 + 512*x 3 - 4096 * (x 0*x 1*x 2*x 3) - 8^5

/-- A vanishing sum of three tags requires all three distinct family labels. -/
def tag (i : Fin 3) : ℤ := if i = 0 then 1 else if i = 1 then 2 else -3
def key (i : V) := (tag (slot i).1,code (slot i).2)

/-- Unit magnitude on the zero-sum triples. -/
def incidence (i j k : V) : ℂ :=
  if key i + key j + key k = 0 then (if (slot i).1 + 1 = (slot j).1 then 1 else -1) else 0

private theorem order {i j k : V} (e : key i + key j + key k = 0) :
    ((slot i).1 + 1 = (slot j).1 ↔ (slot j).1 + 1 = (slot k).1) ∧
    ((slot i).1 + 1 = (slot j).1 ↔ (slot j).1 + 1 ≠ (slot i).1) := by
  have t : ∀ a b c : Fin 3, tag a + tag b + tag c = 0 →
      (a + 1 = b ↔ b + 1 = c) ∧ (a + 1 = b ↔ b + 1 ≠ a) := by decide +kernel
  exact t _ _ _ (congrArg Prod.fst e)

theorem skew (i j k : V) : incidence i j k = -incidence j i k := by
  unfold incidence
  rw [add_comm (key j)]
  split
  · rename_i e
    simp only [(order e).2]
    by_cases h : (slot j).1 + 1 = (slot i).1 <;> simp [h]
  · simp

theorem slot_bijective : Function.Bijective slot := by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨by unfold Function.Injective; decide +kernel, by decide +kernel⟩

theorem diagonal (i : V) : ∑ j, ∑ k, ‖incidence i j k‖ ^ 2 = 20 := by
  let pairs {n : ℕ} (v : Fin n → ℤ) (a : Fin n) :=
    (Finset.univ : Finset (Fin n × Fin n)).filter fun p => v a + v p.1 + v p.2 = 0
  have d : ∀ a, (pairs code a).card = 10 := by unfold pairs; decide +kernel
  have t : ∀ a, (pairs tag a).card = 2 := by unfold pairs; decide +kernel
  let s := Equiv.ofBijective slot slot_bijective
  let e := (Equiv.prodCongr s s).trans (Equiv.prodProdProdComm _ _ _ _)
  let U := pairs tag (slot i).1 ×ˢ pairs code (slot i).2
  rw [← Fintype.sum_prod_type']
  have z : ∑ p : V × V, ‖incidence i p.1 p.2‖ ^ 2 =
      ∑ q, if q ∈ U then (1:ℝ) else 0 := by
    refine Fintype.sum_equiv e _ _ fun p => ?_
    change ‖incidence i p.1 p.2‖ ^ 2 = if (((slot p.1).1, (slot p.2).1),
      ((slot p.1).2, (slot p.2).2)) ∈ U then (1:ℝ) else 0
    simp [U,pairs,incidence,key,Prod.ext_iff,apply_ite]
  rw [z,Finset.sum_boole]
  rw [Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.card_product,t,d]
  norm_num

theorem witness : Comparison 3 5 incidence := by
  refine ⟨?_,?_,?_,?_,⟨20,by norm_num,diagonal⟩⟩
  · intro i j
    have u : ∀ a b : Holes 3, step a b := by unfold step; decide +kernel
    exact Relation.ReflTransGen.single (u i j)
  · exact ⟨.inr (0 : Fin 3),.inl 10,.inl 21,by unfold incidence; norm_num [key,slot,tag,code]⟩
  · intro i j k h
    have bound : ∀ a : V, |(key a).2 - 8^5 * weight a| ≤ 2 * 8^4 := by decide +kernel
    have z : key i + key j + key k = 0 := by by_contra e; simp [incidence,e] at h
    have s := congrArg Prod.snd z
    change (key i).2 + (key j).2 + (key k).2 = 0 at s
    have := abs_le.mp (bound i); have := abs_le.mp (bound j); have := abs_le.mp (bound k)
    omega
  · intro i j k
    unfold incidence
    rw [show key j + key k + key i = key i + key j + key k by abel]
    split
    · rename_i e
      simp only [(order e).1]
    · rfl

/-- The full contraction is unchanged by arbitrary phases on the incidence triples. -/
def Uniform : Prop :=
  ∀ (F : V → V → V → ℂ), (∀ i j k, ‖F i j k‖ = ‖incidence i j k‖) →
  ∀ x : V → ℂ, (∑ j, ∑ k, ‖∑ i, x i * F i j k‖ ^ 2) = 20 * ∑ i, ‖x i‖ ^ 2

theorem uniform : Uniform := by
  have inj : Function.Injective key := by
    have t : Function.Injective tag := by unfold Function.Injective; decide +kernel
    have c : Function.Injective code := by unfold Function.Injective; decide +kernel
    exact fun i j h => slot_bijective.1 (Prod.ext (t (congrArg Prod.fst h)) (c (congrArg Prod.snd h)))
  intro F h x
  have row (j k : V) : ‖∑ i, x i * F i j k‖ ^ 2 =
      ∑ i, ‖x i‖ ^ 2 * ‖incidence i j k‖ ^ 2 := by
    simp_rw [← h, ← mul_pow, ← norm_mul]
    have e (a : V) (ha : key a + key j + key k ≠ 0) : F a j k = 0 :=
      norm_eq_zero.mp (by rw [h]; simp [incidence,ha])
    by_cases u : ∃ i, key i + key j + key k = 0
    · obtain ⟨i,hi⟩ := u
      have z (a : V) (_ : a ∈ Finset.univ) (n : a ≠ i) : x a * F a j k = 0 := by
        rw [e a (fun p => n (inj (add_right_cancel (add_right_cancel (p.trans hi.symm))))),mul_zero]
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) z,
        Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
      intro a ha n
      simp [z a ha n]
    push Not at u
    simp [fun a => e a (u a)]
  simp_rw [row]
  conv_lhs => enter [2,k]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum,diagonal,mul_comm _ (20:ℝ),Finset.mul_sum]

/-- A cyclic coupling as in `Family.Comparison` that conserves charge and has equal positive row
norms exists exactly for three moving and five fixed slots. Its 48 charged occupation patterns are
three copies of the 16 even patterns on five slots. -/
structure Facts : Prop where
  selection : ∀ {r m} {T}, Comparison r m T → r = 3 ∧ m = 5
  existence : ∀ r m, (∃ T, Comparison r m T ∧ ∀ i j k, T i j k = -T j i k) ↔ r = 3 ∧ m = 5
  contraction : Uniform
  packets : Function.Bijective packet
  count : Fintype.card EvenFive = 16 ∧ Fintype.card (Words 3 5) = 48 ∧
    Fintype.card (Operators 3 5) = 33 ∧ Fintype.card (Vertex 3 5) = 81

theorem facts : Facts := by
  have size : Fintype.card EvenFive = 16 := by decide +kernel
  have n : Fintype.card (Holes 3) = 3 := by decide +kernel
  refine ⟨selected,?_,uniform,?_,size,?_,?_,?_⟩
  · intro r m
    refine ⟨fun ⟨_,h,_⟩ => selected h, ?_⟩
    rintro ⟨rfl,rfl⟩
    exact ⟨incidence,witness,skew⟩
  · rw [Fintype.bijective_iff_injective_and_card]
    constructor
    · have inj : Function.Injective (fun x : EvenFive => Fin.tail x.1) := by
        unfold Function.Injective
        decide +kernel
      rintro ⟨i,x⟩ ⟨j,y⟩ h
      have eq := congrArg (fun t : Words 3 5 => t.1.1) h
      exact Prod.ext (Finset.singleton_injective eq) (inj (congrArg Prod.snd h))
    · simp [Words,n,size]
  all_goals norm_num [Vertex,Operators,Words,Fintype.card_fun,n,Nat.choose_two_right]

end
end Physics.Family

/-! ## The order-three action on the charged even occupation patterns -/
namespace Physics.Grade
noncomputable section
set_option maxHeartbeats 1200000

def omega3 : ℂ := (-1 + (Real.sqrt 3 : ℂ) * Complex.I) / 2
abbrev Bits (n : ℕ) := Fin n → Bool
def count {n : ℕ} (x : Bits n) := (Finset.univ.filter fun i => x i).card
def odd {n : ℕ} (x : Bits n) := decide (count x % 2 = 1)
def flip {n : ℕ} (x a : Bits n) : Bits n := fun i => x i != a i
abbrev charged (x : Bits 5) (b : Bits 3) : Prop :=
  odd x = odd b ∧ (count b = 1 ∨ count b = 2)
def preserves (a : Bits 5) (d : Bits 3) : Prop :=
  ∀ x b, charged x b → charged (flip x a) (flip b d)

/-- For odd occupation patterns, copy f occupies only slot f of the three. For even patterns, it
leaves only slot f empty. -/
def copy (p : Bool) (f : Fin 3) : Bits 3 := fun j => if j = f then p else !p

/-- Toggle the three complementary slots b 2, b 1 and b 0 in order and multiply the signs. Each sign
is −1 when the number of occupied slots below it is odd, and p is the parity of the five other
slots. -/
def carry (p : Bool) (b : Bits 3) : ℤ :=
  (if ((p != b 0) != b 1) then -1 else 1) *
  (if (p != b 0) then -1 else 1) * (if p then -1 else 1)
def phase (p : Bool) (f : Fin 3) : ℤ := if p && f != 1 then -1 else 1

structure Facts : Prop where
  root : omega3 ^ 3 = 1 ∧ omega3 ≠ 1
  copies : ∀ x b, charged x b ↔ ∃! f, copy (odd x) f = b
  size : Fintype.card {z : Bits 5 × Bits 3 // charged z.1 z.2} = 96
  partner : ∀ p f, flip (copy p f) (fun _ => true) = copy (!p) f
  packet : ∀ x : Family.EvenFive, ∀ f, count (copy (odd x.1) f) = 2 ∧
    (Family.packet (f,x)).1.1 = Finset.univ.filter (fun j => !(copy (odd x.1) f j))
  signs : ∀ p f, phase p f * carry p (copy p f) = phase (!p) f
  grading : ∀ x b, charged x b →
    ((omega3 ^ count b)⁻¹ - omega3 ^ count b) / (Real.sqrt 3 : ℂ) =
      Complex.I * (if odd x then -1 else 1)
  masks : ∀ a d, preserves a d ↔ d = fun _ => odd a
  lift : ∀ i : Fin 5, ∀ d, preserves (fun j => decide (j = i)) d ↔ d = fun _ => true

theorem facts : Facts := by
  have s : (Real.sqrt 3 : ℂ)^2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have w : omega3 ^ 2 = (-1 - (Real.sqrt 3 : ℂ) * Complex.I) / 2 := by
    unfold omega3
    linear_combination (norm := ring) (Complex.I^2 / 4) * s + (3/4:ℂ) * Complex.I_sq
  have c : omega3 ^ 3 = 1 := by
    rw [pow_succ,w,omega3]
    linear_combination (norm := ring) -(Complex.I^2 / 4) * s - (3/4:ℂ) * Complex.I_sq
  have xor : ∀ x a : Bits 5, odd (flip x a) = (odd x != odd a) := by decide +kernel
  have t : ∀ a d, preserves a d ↔ d = fun _ => odd a := by
    have key : ∀ (p : Bool) (d : Bits 3),
        (∀ b, (count b = 1 ∨ count b = 2) →
          ((odd b != p) = odd (flip b d) ∧ (count (flip b d) = 1 ∨ count (flip b d) = 2))) ↔
        d = fun _ => p := by decide +kernel
    intro a d
    rw [← key]
    constructor
    · intro h b hb
      have q : ∀ b : Bits 3, ∃ x : Bits 5, odd x = odd b := by decide +kernel
      obtain ⟨x,hx⟩ := q b
      simpa only [charged,xor,hx] using h x b ⟨hx,hb⟩
    · rintro h x b ⟨e,hb⟩
      simpa only [charged,xor,e] using h b hb
  refine ⟨⟨c,?_⟩,?_,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,?_,t,?_⟩
  · intro e
    have z := congrArg Complex.re e
    norm_num [omega3] at z
  · have u : ∀ (p : Bool) (b : Bits 3),
        (p = odd b ∧ (count b = 1 ∨ count b = 2)) ↔ ∃! f, copy p f = b := by
      unfold ExistsUnique
      decide +kernel
    exact fun x b => u (odd x) b
  · rintro x b ⟨e,h⟩
    have nz : (Real.sqrt 3 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : Real.sqrt 3 ≠ 0)
    rw [e,odd,div_eq_iff nz]
    have h₁ : omega3⁻¹ = omega3 ^ 2 := inv_eq_of_mul_eq_one_right (by rw [← pow_succ',c])
    have h₂ : (omega3 ^ 2)⁻¹ = omega3 := inv_eq_of_mul_eq_one_right (by rw [← pow_succ,c])
    rcases h with h|h
    · rw [h,pow_one,h₁,w,omega3]; norm_num; ring
    · rw [h,h₂,w,omega3]; norm_num; ring
  · intro i d
    rw [t,show odd (fun j => decide (j = i)) = true from
      (show ∀ k : Fin 5, odd (fun j => decide (j = k)) = true by decide +kernel) i]

end
end Physics.Grade

namespace Physics.Closure
noncomputable section
open FieldTheory.Vacuum FieldTheory.Vacuum.Finite Module
open scoped Matrix
set_option maxHeartbeats 900000
variable {n : ℕ}

/-- For operators satisfying the exchange relations h and any finite set s of them, some subspace of
dimension at most 2^|s| contains 1 and is closed under left multiplication by the operators in s. -/
private theorem bound {B : Type*} [Ring B] [Algebra ℂ B]
    (x : Bool × Fin n → B)
    (h : ∀ i j, x i*x j + x j*x i = if (i.1 != j.1) && decide (i.2 = j.2) then 1 else 0)
    (s : Finset (Bool × Fin n)) :
    ∃ V : Submodule ℂ B, FiniteDimensional ℂ V ∧ finrank ℂ V ≤ 2^s.card ∧
      1 ∈ V ∧ ∀ i ∈ s, ∀ y ∈ V, x i * y ∈ V := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨Submodule.span ℂ {1},inferInstance,?_,Submodule.subset_span rfl,by simp⟩
    exact (finrank_span_le_card {(1:B)}).trans (by simp)
  | @insert i s hi ih =>
    obtain ⟨V,hV,d,o,a⟩ := ih
    let W := V.map (LinearMap.mulLeft ℂ (x i))
    have left (y : B) (hy : y ∈ V) : x i * y ∈ W := Submodule.mem_map.mpr ⟨y,hy,rfl⟩
    refine ⟨V ⊔ W,inferInstance,?_,Submodule.mem_sup_left o,?_⟩
    · rw [Finset.card_insert_of_notMem hi,pow_succ,mul_two]
      exact (V.finrank_add_le_finrank_add_finrank W).trans
        (Nat.add_le_add d ((Submodule.finrank_map_le _ V).trans d))
    · intro j hj y hy
      obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.mem_sup.mp hy
      obtain ⟨z,hz,rfl⟩ := Submodule.mem_map.mp hw
      change x j * (v + x i*z) ∈ V ⊔ W
      rw [mul_add,← mul_assoc]
      rcases Finset.mem_insert.mp hj with rfl|hj
      · have sq : x j*x j = 0 := by
          have q := h j j
          simp only [bne_self_eq_false,Bool.false_and,Bool.false_eq_true,ite_false,
            ← two_smul ℂ] at q
          exact (smul_eq_zero.mp q).resolve_left two_ne_zero
        rw [sq,zero_mul,add_zero]
        exact Submodule.mem_sup_right (left _ hv)
      · apply Submodule.add_mem _ (Submodule.mem_sup_left (a j hj _ hv))
        rw [eq_sub_of_add_eq (h j i),sub_mul,mul_assoc]
        refine Submodule.sub_mem _ (Submodule.mem_sup_left ?_)
          (Submodule.mem_sup_right (left _ (a j hj _ hz)))
        split <;> simp [hz]

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]

def Realizes (f : Fin n → A) : Prop :=
  ∃! φ : Mat n →ₐ[ℂ] A, Function.Injective φ ∧
    (∀ i b, φ (mode n i b) = letter f (b,i)) ∧
    (∀ M, φ (star M) = star (φ M)) ∧ φ.range = Algebra.adjoin ℂ (Set.range (letter f))

/-- The paired operators generate a graph. Their first projection is onto the full occupation
algebra and the dimension bound makes it one-to-one. -/
theorem realizes [StarModule ℂ A] [Nontrivial A] (f : Fin n → A) (h : FermionExchange f) :
    Realizes f := by
  let x := fun i : Bool × Fin n => (mode n i.2 i.1,letter f i)
  have q (i j) : x i*x j + x j*x i =
      if (i.1 != j.1) && decide (i.2 = j.2) then 1 else 0 := by
    apply Prod.ext
    · change mode n i.2 i.1 * mode n j.2 j.1 + mode n j.2 j.1 * mode n i.2 i.1 = _
      rw [exchange]
      split <;> rfl
    · change letter f i * letter f j + letter f j * letter f i = _
      rw [h]
      split <;> rfl
  obtain ⟨V,hV,d,o,a⟩ := bound x q Finset.univ
  let S := Algebra.adjoin ℂ (Set.range x)
  have le : S.toSubmodule ≤ V := by
    intro y hy
    change y ∈ Algebra.adjoin ℂ (Set.range x) at hy
    have keep : ∀ z ∈ V, y*z ∈ V := by
      induction hy using Algebra.adjoin_induction with
      | mem y hy =>
        obtain ⟨i,rfl⟩ := hy
        exact a i (Finset.mem_univ _)
      | algebraMap r =>
        intro z hz
        rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
        exact V.smul_mem _ hz
      | add x y _ _ u v =>
        intro z hz
        rw [add_mul]
        exact V.add_mem (u z hz) (v z hz)
      | mul x y _ _ u v =>
        intro z hz
        rw [mul_assoc]
        exact u _ (v z hz)
    simpa only [mul_one] using keep 1 o
  let π := (AlgHom.fst ℂ (Mat n) A).comp S.val
  have mem (i) : x i ∈ S := Algebra.subset_adjoin (Set.mem_range_self i)
  have onto : Function.Surjective π :=
    gen_full n π.range (fun i b => ⟨⟨x (b,i),mem _⟩,rfl⟩)
  have bits (m : ℕ) : Fintype.card (Bits m) = 2^m := by
    induction m with
    | zero => rfl
    | succ m ih =>
      change Fintype.card (Bits m ⊕ Bits m) = _
      rw [Fintype.card_sum,ih,pow_succ,mul_two]
  have : Module.Finite ℂ S :=
    Module.Finite.of_injective (Submodule.inclusion le) (Submodule.inclusion_injective le)
  have dim : finrank ℂ S = finrank ℂ (Mat n) := by
    refine le_antisymm ((Submodule.finrank_mono le).trans (d.trans ?_))
      (LinearMap.finrank_le_finrank_of_surjective (f := π.toLinearMap) onto)
    rw [finrank_matrix,bits,finrank_self,mul_one,Finset.card_univ,Fintype.card_prod,
      Fintype.card_bool,Fintype.card_fin,two_mul,pow_add]
  let e := AlgEquiv.ofBijective π
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim (f := π.toLinearMap)).mpr onto,onto⟩
  let φ := ((AlgHom.snd ℂ (Mat n) A).comp S.val).comp e.symm.toAlgHom
  have img (i b) : φ (mode n i b) = letter f (b,i) := by
    let z : S := ⟨x (b,i), mem _⟩
    change (e.symm (e z)).val.2 = _
    rw [e.symm_apply_apply]
  have : Nonempty (Bits n) := ⟨occupation n fun _ => true⟩
  let T : Subalgebra ℂ (Mat n) := {
    carrier := {M | φ (star M) = star (φ M)}
    add_mem' := by
      intro X Y hx hy
      simp only [Set.mem_ofPred_eq] at hx hy ⊢
      rw [star_add,map_add,hx,hy,map_add,star_add]
    mul_mem' := by
      intro X Y hx hy
      simp only [Set.mem_ofPred_eq] at hx hy ⊢
      rw [star_mul,map_mul,hx,hy,map_mul,star_mul]
    algebraMap_mem' := by
      intro r
      simp only [Set.mem_ofPred_eq,Algebra.algebraMap_eq_smul_one,star_smul,map_smul,map_one,star_one] }
  have adj : ∀ M, φ (star M) = star (φ M) := gen_full n T (by
    intro i b
    change φ ((mode n i b)ᴴ) = star (φ (mode n i b))
    rw [star_mode,img,img]
    cases b <;> simp [letter])
  refine ⟨φ,⟨φ.toRingHom.injective,img,adj,le_antisymm ?_ ?_⟩,?_⟩
  · rintro _ ⟨M,rfl⟩
    exact gen_full n ((Algebra.adjoin ℂ (Set.range (letter f))).comap φ) (by
      intro i b
      change φ (mode n i b) ∈ Algebra.adjoin ℂ (Set.range (letter f))
      rw [img]
      exact Algebra.subset_adjoin (Set.mem_range_self _)) M
  · apply Algebra.adjoin_le
    rintro _ ⟨⟨b,i⟩,rfl⟩
    exact ⟨_,img i b⟩
  · rintro ψ ⟨_,u,_⟩
    exact AlgHom.ext fun M =>
      gen_full n (ψ.equalizer φ) (fun i b => (u i b).trans (img i b).symm) M

end
end Physics.Closure
