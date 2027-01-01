module

public import Physics.Cascade.Occupation
public import Physics.Cascade.Affine

@[expose] public section

/-! ## Orthogonal projection and the relative energy phase -/
namespace Physics.Connection
noncomputable section
open scoped Matrix Matrix.Norms.Operator
open Complex (I)
set_option maxHeartbeats 550000

local notation "M" => Matrix (Fin 5) (Fin 5) ℂ
local notation "E" => Matrix (Fin 2) (Fin 5) ℂ

def comm (A B : M) := A * B - B * A

/-- For a projection W this multiplies the range of W by exp(it) and fixes the range of 1 - W.
`orbit` conjugates P by it. -/
def phase (W : M) (t : ℝ) := 1 - W + Complex.exp (t * I) • W
def orbit (W P : M) (t : ℝ) := phase W t * P * phase W (-t)

private theorem vanishes {P X : M} (p : P*P = P) (x : P*X + X*P = X) :
    P*X*P = 0 := by
  have h := congrArg (P * ·) x
  rw [mul_add, ← mul_assoc, p, ← mul_assoc] at h
  exact add_left_cancel (h.trans (add_zero _).symm)

private theorem product {P X Y : M} (p : P*P = P)
    (x : P*X + X*P = X) (y : P*Y + Y*P = Y) :
    comm P X * comm P Y = -(X*Y) := by
  let S := P + P - 1
  have sq : S*S = 1 := by simp [S, sub_mul, mul_sub, add_mul, mul_add, p]
  have l : comm P X = -(X*S) := by
    rw [comm, show X*S = X*P + X*P - X by simp [S, mul_sub, mul_add],
      eq_sub_of_add_eq x]
    abel
  have r : comm P Y = S*Y := by
    rw [comm, show S*Y = P*Y + P*Y - Y by simp [S, sub_mul, add_mul]]
    rw [eq_sub_of_add_eq' y]
    abel
  rw [l, r, neg_mul, mul_assoc, ← mul_assoc S, sq, one_mul]

private theorem phase_rate {W : M} (w : W*W = W) (t : ℝ) :
    HasDerivAt (phase W) (I • (W * phase W t)) t := by
  have h := (((hasDerivAt_id' t).ofReal_comp.mul_const I).cexp.fun_smul
    (hasDerivAt_const t W)).const_add (1-W)
  unfold phase
  simpa only [Matrix.mul_smul, mul_sub, mul_add, w, smul_smul, mul_comm I,
    mul_one, sub_self, zero_add, smul_zero, Complex.ofReal_one, one_mul] using! h

structure Facts : Prop where
  tangent : ∀ {p : ℝ → M} {X t}, (∀ u, p u * p u = p u) → HasDerivAt p X t →
    p t * X + X * p t = X
  unique : ∀ {P X : M}, P*P = P → P*X + X*P = X → ∀ A : M,
    (X + comm A P = 0 ∧ P*A*P = 0 ∧ (1-P)*A*(1-P) = 0) ↔ A = comm P X
  special : ∀ {P X : M}, Pᴴ = P → Xᴴ = X →
    (comm P X)ᴴ = -comm P X ∧ (comm P X).trace = 0
  projected : ∀ {P X : M} {T U : E}, P*P = P → P*X + X*P = X →
    T*P = T → U*P + T*X = U → U - T * comm P X = U*P
  derivative : ∀ {p y : ℝ → M} {X Z t}, HasDerivAt p X t → HasDerivAt y Z t →
    HasDerivAt (fun u => comm (p u) (y u)) (comm X (y t) + comm (p t) Z) t
  /-- X and Y are the first derivatives. Z is their common mixed derivative. -/
  curvature : ∀ {P X Y : M}, P*P = P → P*X + X*P = X → P*Y + Y*P = Y → ∀ Z,
    (comm X Y + comm P Z) - (comm Y X + comm P Z) + comm (comm P X) (comm P Y) = comm X Y
  time : ∀ {W : M}, W*W = W → ∀ P t,
    HasDerivAt (orbit W P) (I • comm W (orbit W P t)) t
  forcing : ∀ P W, (2*I) • comm P (I • comm W P) = (2:ℂ) • comm P (comm P W)

theorem facts : Facts where
  tangent := by
    intro p X t q d
    have h := d.mul d
    rw [show p * p = p from funext q, add_comm] at h
    exact h.unique d
  unique := by
    intro P X p x A
    constructor
    · rintro ⟨e,f,g⟩
      rw [sub_mul, one_mul, mul_sub, mul_one, sub_mul, f, sub_zero, sub_sub] at g
      have z : X = P*A - A*P := by rw [comm, ← add_sub_assoc] at e; exact eq_sub_of_add_eq (sub_eq_zero.mp e)
      rw [z, comm, mul_sub, ← mul_assoc, p, ← mul_assoc, f, sub_zero,
        sub_mul, f, mul_assoc, p, zero_sub, sub_neg_eq_add]
      exact sub_eq_zero.mp g
    · rintro rfl
      have l : P * comm P X = P*X := by
        rw [comm, mul_sub, ← mul_assoc, p, ← mul_assoc, vanishes p x, sub_zero]
      have r : comm P X * P = -(X*P) := by
        rw [comm, sub_mul, vanishes p x, mul_assoc, p, zero_sub]
      refine ⟨?_, by rw [l, vanishes p x], ?_⟩
      · rw [comm, r, l, sub_eq_add_neg, ← neg_add, add_comm (X*P), x, add_neg_cancel]
      · rw [sub_mul, one_mul, l, mul_sub, mul_one, sub_mul, r, vanishes p x, comm]
        abel
  special := by
    intro P X p x
    simp [comm, Matrix.conjTranspose_mul, p, x, Matrix.trace_mul_comm P X]
  projected := by
    intro P X T U p x a b
    have v : T*X*P = 0 := by
      calc
        _ = T*(P*X*P) := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, a]
        _ = 0 := by rw [vanishes p x, Matrix.mul_zero]
    rw [comm, Matrix.mul_sub, ← Matrix.mul_assoc, a, ← Matrix.mul_assoc, v, sub_zero]
    exact sub_eq_of_eq_add b.symm
  derivative := by
    intro p y X Z t h k
    have d := (h.mul k).sub (k.mul h)
    rw [show X*y t + p t*Z - (Z*p t + y t*X) = comm X (y t) + comm (p t) Z by
      unfold comm; abel] at d
    exact d
  curvature := by
    intro P X Y p x y Z
    have e : comm (comm P X) (comm P Y) = -comm X Y := by
      rw [comm, product p x y, product p y x, comm]
      abel
    rw [e, show comm Y X = -comm X Y from (neg_sub _ _).symm]
    abel
  time := by
    intro W w P t
    have l := (phase_rate w t).mul_const P
    have r := (phase_rate w (-t)).scomp t (hasDerivAt_id' t).fun_neg
    have e : W * phase W (-t) = phase W (-t) * W := by
      simp [phase, mul_add, add_mul, sub_mul, mul_sub]
    rw [e, neg_one_smul] at r
    have d := l.fun_mul r
    rw [Matrix.smul_mul, Matrix.smul_mul, mul_neg, Matrix.mul_smul, ← sub_eq_add_neg,
      ← smul_sub, mul_assoc W, mul_assoc W, ← mul_assoc _ _ W] at d
    exact d
  forcing := by
    intro P W
    rw [show I • comm W P = (-I) • comm P W by rw [neg_smul, ← smul_neg, comm, comm, neg_sub]]
    simp only [comm, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, smul_smul,
      mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, mul_one]
end
end Physics.Connection

/-! ## Charge transport across a signed normal -/
namespace Physics.Gauge
noncomputable section
open FieldTheory.Vacuum.Finite
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 512

def lifted (q : Fin 5 → ℤ) : Mat 5 :=
  ∑ j, (q j : ℂ) • (mode 5 j true * mode 5 j false)

private theorem neutral (q : Fin 5 → ℤ) (i : Fin 5) :
    Commute (lifted q) (Word.M i) ↔ q i = 0 := by
  have g : Commute (lifted q) (-grading 5) := by
    apply Commute.neg_right
    refine Commute.sum_left _ _ _ fun j _ => Commute.smul_left ?_ _
    have a (b) := eq_neg_of_add_eq_zero_right (grading_anticomm 5 j b)
    rw [Commute, SemiconjBy, mul_assoc, a, mul_neg, ← mul_assoc, a, neg_mul, neg_neg, mul_assoc]
  have m : Commute (lifted q) (Word.M i) ↔ Commute (lifted q) (Word.R i) := by
    refine ⟨fun h => ?_, g.mul_right⟩
    have e : -grading 5 * Word.M i = Word.R i := by
      rw [Word.M, ← mul_assoc, neg_mul_neg, grading_sq, one_mul]
    rw [← e]
    exact g.mul_right h
  have car (j b) : mode 5 j b * Word.R i + Word.R i * mode 5 j b =
      if j = i then 1 else 0 := by
    rw [Word.R, mul_add, add_mul, add_add_add_comm, exchange, exchange]
    cases b <;> simp
  have step (j) : mode 5 j true * mode 5 j false * Word.R i -
      Word.R i * (mode 5 j true * mode 5 j false) =
      if j = i then mode 5 i true - mode 5 i false else 0 := by
    rw [mul_assoc, eq_sub_of_add_eq (car j false), ← mul_assoc,
      eq_sub_of_add_eq' (car j true)]
    split
    · subst j
      rw [mul_sub, sub_mul, mul_one, one_mul, mul_assoc]
      abel
    · rw [mul_sub, sub_mul, mul_zero, zero_mul, mul_assoc, sub_self]
  have ne : mode 5 i true - mode 5 i false ≠ 0 := by
    intro e
    have h := exchange 5 i i true false
    rw [sub_eq_zero.mp e, exchange] at h
    simp at h
  rw [m, Commute, SemiconjBy, ← sub_eq_zero, lifted, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  simp only [smul_mul_assoc, mul_smul_comm, ← smul_sub, step, smul_ite, smul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, smul_eq_zero, ne, or_false, Int.cast_eq_zero]

end
end Physics.Gauge

/-! ## The two planes of the five affine modes -/
namespace Physics.Gauge
noncomputable section
open Matrix FieldTheory.Vacuum.Geometry FieldTheory.Vacuum.ConcreteWeyl
set_option maxHeartbeats 1500000

abbrev Pair := Fin 2 → ℂ
abbrev Five := Matrix (Fin 5) (Fin 5) ℂ
abbrev Two := Matrix (Fin 2) (Fin 2) ℂ
abbrev Rows := Matrix (Fin 2) (Fin 5) ℂ

def unitPoint (z : Pair) : Prop := ∑ j, z j * star (z j) = 1

def T (z : Pair) : Rows := fun i =>
  ![(clifford 0 *ᵥ z) i, (clifford 1 *ᵥ z) i, (clifford 2 *ᵥ z) i,
    (1 : Two) i 0, (1 : Two) i 1]

def constRows : Rows := T 0
def W : Five := constRowsᴴ * constRows
def R (z : Pair) : Five := (T z)ᴴ * T z
def P (z : Pair) : Five := (1/6:ℂ) • ((5:ℂ) • R z - R z * R z)
def N (z : Pair) : Five := (1/2:ℂ) • ((3:ℂ) • R z - R z * R z)
def Q (z : Pair) : Five := (4/3:ℂ) • P z - (1/3:ℂ) • (1 : Five) - N z

def line (z : Pair) : Two := fun i j => z i * star (z j)
def basis (z : Pair) : Two := !![star (z 1), z 0; -star (z 0), z 1]
def d (x y : ℂ) : Two := !![x,0;0,y]

private theorem gram {z : Pair} (h : unitPoint z) :
    T z * (T z)ᴴ = (3:ℂ) • (1 : Two) - line z := by
  rw [unitPoint, Fin.sum_univ_two] at h
  simp only [Complex.star_def] at h
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [T,clifford,spinA,spinB,spinC,mul_apply,Fin.sum_univ_succ,
      mulVec,dotProduct,line,Complex.conj_I] <;> ring_nf <;>
    simp only [Complex.I_sq] <;> first | linear_combination 2*h | ring

theorem right (z : Pair) : T z * constRowsᴴ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [T,constRows,Matrix.mul_apply,Fin.sum_univ_succ]

private theorem adapt {z : Pair} (h : unitPoint z) :
    basis z * (basis z)ᴴ = 1 ∧ (basis z).det = 1 ∧
    (basis z)ᴴ * (T z * (T z)ᴴ) * basis z = d 3 2 := by
  have hh := gram h
  rw [unitPoint, Fin.sum_univ_two] at h
  simp only [Complex.star_def] at h
  have u : basis z * (basis z)ᴴ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [basis,mul_apply,Fin.sum_univ_two] <;> first | linear_combination h | ring
  refine ⟨u,by simp [basis,det_fin_two]; linear_combination h,?_⟩
  have e : line z = basis z * d 0 1 * (basis z)ᴴ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [line,basis,d,mul_apply,Fin.sum_univ_two]
  have v := mul_eq_one_comm.mp u
  rw [hh,e,mul_sub,Matrix.mul_smul,mul_one,← Matrix.mul_assoc,
    ← Matrix.mul_assoc,v,one_mul,Matrix.sub_mul,Matrix.smul_mul,
    Matrix.mul_assoc,v,mul_one]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [d]

abbrev SU := Matrix.specialUnitaryGroup (Fin 5) ℂ

private theorem frame (F L : Rows) (k j : Two) (lf : L * Lᴴ = 1) (ff : F * Fᴴ = 1)
    (fl : F * Lᴴ = k) (hk : kᴴ = k) (hj : jᴴ = j) (ji : j * (1-k) = 1) :
    ∃ U ∈ SU, U * Lᴴ = Fᴴ := by
  let D := L-F
  have dl : j * (D * Lᴴ) = 1 := by rw [show D = L-F from rfl,Matrix.sub_mul,lf,fl,ji]
  have df : j * (D * Fᴴ) = -1 := by
    have a := congrArg conjTranspose fl
    rw [conjTranspose_mul,conjTranspose_conjTranspose,hk] at a
    rw [show D = L-F from rfl,Matrix.sub_mul,a,ff,← neg_sub, mul_neg,ji]
  have dd : j * (D * Dᴴ) = 1+1 := by
    rw [show Dᴴ = Lᴴ - Fᴴ by simp [D],Matrix.mul_sub,mul_sub,dl,df,sub_neg_eq_add]
  let U := (1 : Five) - Dᴴ * (j * D)
  have u : Uᴴ = U := by simp [U,hj,Matrix.mul_assoc]
  have l : U * Lᴴ = Fᴴ := by
    simp only [U,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,dl,Matrix.mul_one]
    simp [D]
  have r : U * Fᴴ = Lᴴ := by
    simp only [U,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,df,Matrix.mul_neg,Matrix.mul_one]
    simp [D]
  have b : U * Dᴴ = -Dᴴ := by simp [D,Matrix.mul_sub,l,r]
  refine ⟨U,mem_specialUnitaryGroup_iff.mpr ⟨Matrix.mem_unitaryGroup_iff.mpr ?_,?_⟩,l⟩
  · rw [star_eq_conjTranspose,u]
    change U * (1 - Dᴴ * (j * D)) = 1
    rw [mul_sub,mul_one,← Matrix.mul_assoc,b,Matrix.neg_mul,sub_neg_eq_add]
    exact sub_add_cancel _ _
  · unfold U
    rw [det_one_sub_mul_comm,Matrix.mul_assoc,dd,← sub_sub,sub_self,zero_sub,det_fin_two]
    simp

private theorem rotate {B : Two} (u : B * Bᴴ = 1) (b : B.det = 1) :
    ∃ V ∈ SU, V * constRowsᴴ = constRowsᴴ * B := by
  let E := constRows
  have ee : E * Eᴴ = 1 := right 0
  let V := (1 : Five) - Eᴴ * ((1-B) * E)
  have v : V * Eᴴ = Eᴴ * B := by
    simp [V,Matrix.sub_mul,Matrix.mul_assoc,ee,Matrix.mul_sub]
  refine ⟨V,mem_specialUnitaryGroup_iff.mpr ⟨Matrix.mem_unitaryGroup_iff.mpr ?_,?_⟩,v⟩
  · have a : Vᴴ = 1 - Eᴴ * ((1-Bᴴ) * E) := by simp [V,Matrix.mul_assoc]
    rw [star_eq_conjTranspose,a,mul_sub,mul_one,← Matrix.mul_assoc,v,
      Matrix.mul_assoc,← Matrix.mul_assoc B,mul_sub,mul_one,u,← neg_sub (1 : Two) B]
    rw [Matrix.neg_mul,Matrix.mul_neg,sub_neg_eq_add]; exact sub_add_cancel _ _
  · unfold V
    rw [det_one_sub_mul_comm,Matrix.mul_assoc,ee,mul_one,sub_sub_cancel,b]

def lift (F : Rows) (X : Two) : Five := Fᴴ * X * F

def normal (z : Pair) := (T z)ᴴ *ᵥ ((↑(Real.sqrt (1/2)):ℂ) • z)

private theorem diagonalize {z : Pair} (h : unitPoint z) :
    ∃ F : Rows, F * Fᴴ = 1 ∧ R z = lift F (d 3 2) ∧ F * W * Fᴴ = d (1/3) (1/2) ∧
      ∃ G ∈ SU, F * G = constRows ∧ G.col 4 = normal z := by
  obtain ⟨u,b,t⟩ := adapt h
  have v := mul_eq_one_comm.mp u
  let x : ℂ := ↑(Real.sqrt (1/2))
  let y : ℂ := ↑(Real.sqrt (1/3))
  have xx : x^2 = 1/2 := by unfold x; rw [← Complex.ofReal_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2)]; norm_num
  have yy : y^2 = 1/3 := by unfold y; rw [← Complex.ofReal_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/3)]; norm_num
  let k := d y x
  let j := d (3/2*(1+y)) (2*(1+x))
  have hk : kᴴ = k := by ext i l; fin_cases i <;> fin_cases l <;> simp [k,d,x,y]
  have hj : jᴴ = j := by ext i l; fin_cases i <;> fin_cases l <;> simp [j,d,x,y]
  have ji : j * (1-k) = 1 := by
    ext i l
    fin_cases i <;> fin_cases l <;> norm_num [k,j,d,mul_apply,Fin.sum_univ_two]
    · linear_combination -3/2*yy
    · linear_combination -2*xx
  have kk : k * k = d (1/3) (1/2) := by
    ext i l
    fin_cases i <;> fin_cases l <;> norm_num [k,d,mul_apply,Fin.sum_univ_two,← sq,xx,yy]
  have r : k * d 3 2 * k = 1 := by
    ext i l
    fin_cases i <;> fin_cases l <;> norm_num [k,d,mul_apply,Fin.sum_univ_two]
    · linear_combination 3*yy
    · linear_combination 2*xx
  let L := (basis z)ᴴ * constRows
  let F := k * ((basis z)ᴴ * T z)
  have a : L * Lᴴ = 1 := by
    simp only [L,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc constRows,show constRows * constRowsᴴ = 1 from right 0,one_mul,v]
  have c : F * Lᴴ = k := by
    simp only [F,L,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (T z),right,one_mul,v,mul_one]
  have f : F * Fᴴ = 1 := by
    simp only [F,conjTranspose_mul,conjTranspose_conjTranspose,hk,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (T z),← Matrix.mul_assoc (T z * _),← Matrix.mul_assoc (basis z)ᴴ,
      ← Matrix.mul_assoc (basis z)ᴴ,t,← Matrix.mul_assoc,r]
  refine ⟨F,f,?_,?_,?_⟩
  · simp only [lift,F,conjTranspose_mul,conjTranspose_conjTranspose,hk,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (d 3 2),← Matrix.mul_assoc k,← Matrix.mul_assoc k,r,Matrix.one_mul,
      ← Matrix.mul_assoc (basis z),u,Matrix.one_mul,R]
  · have w : W = Lᴴ * L := by
      simp only [L,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (basis z),u,Matrix.one_mul,W]
    rw [w,← Matrix.mul_assoc,c,Matrix.mul_assoc,
      show L * Fᴴ = k by simpa [hk] using congrArg conjTranspose c,kk]
  · obtain ⟨U,hu,pu⟩ := frame F L k j a f c hk hj ji
    obtain ⟨V,hv,pv⟩ := rotate u b
    have s := SU.mul_mem hu hv
    have l : U * V * constRowsᴴ = Fᴴ := by rw [Matrix.mul_assoc,pv]; simpa [L] using pu
    have m : (U*V)ᴴ * (U*V) = 1 := Matrix.mem_unitaryGroup_iff'.mp (mem_specialUnitaryGroup_iff.mp s).1
    refine ⟨U*V,s,?_,?_⟩
    · rw [← conjTranspose_conjTranspose F,← l,conjTranspose_mul,conjTranspose_conjTranspose,
        Matrix.mul_assoc,m,Matrix.mul_one]
    · have e : constRowsᴴ.col 1 = (1:Five).col 4 := by
        ext i; fin_cases i <;> simp [Matrix.col,constRows,T]
      have t : (basis z * k).col 1 = x • z := by
        ext i; fin_cases i <;> simp [Matrix.col,basis,k,d,mul_comm]
      have q := congrArg (fun A => A.col 1) l
      simp only [F,conjTranspose_mul,conjTranspose_conjTranspose,hk,Matrix.mul_assoc] at q
      rw [← Matrix.mul_assoc U,Matrix.col_mul_eq_mulVec_col,e,← Matrix.col_mul_eq_mulVec_col,mul_one,
        Matrix.col_mul_eq_mulVec_col (M := (T z)ᴴ),t] at q
      exact q

def w : Fin 5 → ℂ := ![0,0,0,1,1]
def energy : Five := diagonal ![5/2,5/2,5/2,3/2,3/2]
def hypercharge : Fin 5 → ℤ := ![-2,-2,-2,3,3]
def charge : Fin 5 → ℤ := ![-1,-1,-1,3,0]

theorem fixed : W = diagonal w := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [W,T,constRows,mul_apply,Fin.sum_univ_two,w,diagonal]

private theorem poly (F : Rows) (f : F * Fᴴ = 1) (X : Two) (a b : ℂ) :
    a • (b • lift F X - lift F X * lift F X) = lift F (a • (b • X - X * X)) := by
  have e : lift F X * lift F X = lift F (X*X) := by
    simp only [lift,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc F,f,Matrix.one_mul]
  rw [e]
  simp only [lift,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sub,Matrix.sub_mul]

/-- Inside SU(5) these are the determinant-one 3+2 blocks. -/
def blocks (U : Five) := ∀ i j, w i ≠ w j → U i j = 0

private theorem central (U : Five) : U * W = W * U ↔ blocks U := by
  rw [fixed]
  constructor
  · intro h i j ne
    have a := congrFun (congrFun h i) j
    rw [mul_diagonal,diagonal_mul] at a
    exact (mul_eq_zero.mp (show U i j * (w i - w j) = 0 by
      rw [mul_sub,mul_comm (U i j) (w i),a,sub_self])).resolve_right (sub_ne_zero.mpr ne)
  · intro h
    ext i j
    rw [mul_diagonal,diagonal_mul]
    by_cases e : w i = w j
    · rw [e,mul_comm]
    · rw [h i j e,mul_zero,zero_mul]

private theorem stabilize {G p : Five} (g : G ∈ SU) (eq : Gᴴ * p * G = W)
    (U : Five) : (U*p = p*U ↔ blocks (Gᴴ*U*G)) ∧
    (U *ᵥ G.col 4 = G.col 4 ↔ (Gᴴ*U*G).col 4 = (1:Five).col 4) := by
  have a : G * Gᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp (mem_specialUnitaryGroup_iff.mp g).1
  have b := mul_eq_one_comm.mp a
  have m (X Y : Five) : Gᴴ*X*G*(Gᴴ*Y*G) = Gᴴ*(X*Y)*G := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc G,a,one_mul]
  have l (X : Five) : G * (Gᴴ * X * G) * Gᴴ = X := by
    simp only [← Matrix.mul_assoc,a,one_mul]
    rw [Matrix.mul_assoc,a,mul_one]
  constructor
  · rw [← central,← eq,m,m]
    exact ⟨fun h => by rw [h],fun h => by simpa only [l] using congrArg (fun A => G*A*Gᴴ) h⟩
  · rw [Matrix.col_mul_eq_mulVec_col,← Matrix.mulVec_mulVec]
    constructor
    · intro h
      rw [h,← Matrix.col_mul_eq_mulVec_col,b]
    · intro h
      have e := congrArg (G *ᵥ ·) h
      rw [Matrix.mulVec_mulVec,a,one_mulVec,← Matrix.col_mul_eq_mulVec_col (M := G),mul_one] at e
      exact e
theorem w2 : W * W = W := by
  rw [W,Matrix.mul_assoc,← Matrix.mul_assoc constRows,
    show constRows * constRowsᴴ = 1 from right 0,Matrix.one_mul]

private theorem overlap {p : Five} {F : Rows} (e : p = Fᴴ * F) (f : F * Fᴴ = 1)
    (k : F * W * Fᴴ = d (1/3) (1/2)) :
    ((Connection.comm W p)ᴴ * Connection.comm W p).trace = 17/18 := by
  have h : Wᴴ = W := by simp [W]
  have g : pᴴ = p := by simp [e]
  have j : p * p = p := by rw [e,Matrix.mul_assoc,← Matrix.mul_assoc F,f,Matrix.one_mul]
  have a : (p*W).trace = 5/6 := by
    rw [e,Matrix.mul_assoc,trace_mul_comm,k]
    norm_num [d,trace_fin_two]
  have b : (p*W*(p*W)).trace = 13/36 := by
    rw [e,Matrix.mul_assoc Fᴴ F W,Matrix.mul_assoc Fᴴ,trace_mul_comm Fᴴ,
      ← Matrix.mul_assoc (F*W),k,Matrix.mul_assoc, k]
    norm_num [d,trace_fin_two,mul_apply,Fin.sum_univ_two]
  have c : (W*p*(W*p)).trace = 13/36 := by
    rw [Matrix.mul_assoc,trace_mul_comm W,Matrix.mul_assoc,Matrix.mul_assoc W,
      ← Matrix.mul_assoc p,b]
  rw [Connection.comm,conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,h,g,
    sub_mul,mul_sub,mul_sub,trace_sub,trace_sub,trace_sub,b,c,
    Matrix.mul_assoc p W,← Matrix.mul_assoc W,w2,← Matrix.mul_assoc p,trace_mul_comm (p*W),← Matrix.mul_assoc,j,a,
    Matrix.mul_assoc W p,← Matrix.mul_assoc p,j,← Matrix.mul_assoc W,trace_mul_comm (W*p),← Matrix.mul_assoc,w2,
    trace_mul_comm W,a]
  norm_num

structure Point (z : Pair) : Prop where
  evaluation : T z * (T z)ᴴ = (3:ℂ) • (1 : Two) - line z
  hermitian : (P z)ᴴ = P z
  projection : P z * P z = P z
  support : T z * P z = T z
  recover : R z = (5:ℂ) • P z - (6:ℂ) • (P z * W * P z)
  reconstruct : constRows * R z = T z
  response : ((Connection.comm W (P z))ᴴ * Connection.comm W (P z)).trace = 17/18
  adapted : ∃ G ∈ SU, G.col 4 = normal z ∧ Gᴴ * R z * G = diagonal ![0,0,0,3,2] ∧
    Gᴴ * P z * G = W ∧ Gᴴ * N z * G = diagonal ![0,0,0,0,1] ∧
    Gᴴ * Q z * G = diagonal (fun i => (charge i : ℂ)/3) ∧ ∀ U : Five,
      (U*P z = P z*U ↔ blocks (Gᴴ*U*G)) ∧
      (U *ᵥ G.col 4 = G.col 4 ↔ (Gᴴ*U*G).col 4 = (1:Five).col 4)

private theorem spectral {z : Pair} (h : unitPoint z) : Point z := by
  obtain ⟨F,f,r,k,G,g,a,vn⟩ := diagonalize h
  have e : constRows * (T z)ᴴ = 1 := by simpa using congrArg conjTranspose (right z)
  have t : constRows * R z = T z := by rw [R,← Matrix.mul_assoc,e,Matrix.one_mul]
  have p : P z = Fᴴ * F := by
    rw [P,r,poly F f,show (1/6:ℂ) • ((5:ℂ) • d 3 2 - d 3 2 * d 3 2) = (1 : Two) by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [d,mul_apply,Fin.sum_univ_two],lift,Matrix.mul_one]
  have n : N z = lift F (d 0 1) := by
    rw [N,r,poly F f,show (1/2:ℂ) • ((3:ℂ) • d 3 2 - d 3 2 * d 3 2) = d 0 1 by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [d,mul_apply,Fin.sum_univ_two]]
  have m : Gᴴ * P z * G = W := by
    rw [p,← Matrix.mul_assoc,← conjTranspose_mul,Matrix.mul_assoc,a,W]
  have c (X : Two) : Gᴴ * lift F X * G = lift constRows X := by
    rw [lift,← Matrix.mul_assoc,← Matrix.mul_assoc,← conjTranspose_mul,Matrix.mul_assoc _ F,a,lift]
  refine ⟨gram h,by simp [p],by rw [p,Matrix.mul_assoc,← Matrix.mul_assoc F,f,Matrix.one_mul],?_,?_,t,
    overlap p f k,G,g,vn,?_,m,?_,?_,stabilize g m⟩
  · rw [← t,r,p,lift,Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc F,f,Matrix.one_mul]
  · have v : P z * W * P z = lift F (d (1/3) (1/2)) := by
      rw [p,← k,lift]; simp only [Matrix.mul_assoc]
    rw [v,p,r,show d 3 2 = (5:ℂ) • (1 : Two) - (6:ℂ) • d (1/3) (1/2) by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [d]]
    simp only [lift,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one]
  · rw [r,c]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [lift,constRows,T,d,mul_apply,Fin.sum_univ_two,diagonal]
  · rw [n,c]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [lift,constRows,T,d,mul_apply,Fin.sum_univ_two,diagonal]
  · have b : Gᴴ * G = 1 := Matrix.mem_unitaryGroup_iff'.mp (mem_specialUnitaryGroup_iff.mp g).1
    simp only [Q,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,m,b,n,c]
    rw [fixed]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [lift,constRows,T,d,mul_apply,Fin.sum_univ_two,diagonal,w,charge]

open Connection

private theorem relative (z : Pair) (t : ℝ) :
    P (Complex.exp (t * Complex.I) • z) = orbit W (P z) t := by
  let a := Complex.exp (t * Complex.I)
  have h : star a = Complex.exp ((↑(-t:ℝ)) * Complex.I) := by
    simp [a,← Complex.exp_conj]
  have b : star a * a = 1 := by rw [h]; simp [a,← Complex.exp_add]
  have l : (phase W t)ᴴ = phase W (-t) := by
    have u : Wᴴ = W := by simp [W]
    simp only [phase,conjTranspose_add,conjTranspose_sub,conjTranspose_one,
      conjTranspose_smul,u,show star (Complex.exp ((t:ℂ)*Complex.I)) = _ from h]
  have o : phase W (-t) * phase W t = 1 := by
    have k : W * (1-W) = 0 := by rw [mul_sub,mul_one,w2,sub_self]
    have j : (1-W) * W = 0 := by rw [sub_mul,one_mul,w2,sub_self]
    rw [phase,phase,← h]
    change (1-W+star a • W)*(1-W+a • W) = 1
    simp only [mul_add,add_mul,Matrix.smul_mul,Matrix.mul_smul,j,k,w2,smul_smul,mul_comm a (star a),b,one_smul,
      smul_zero,add_zero,zero_add]
    rw [mul_sub,mul_one,j,sub_zero,sub_add_cancel]
  have r : T (a • z) = a • (T z * phase W (-t)) := by
    have e : T z * W = constRows := by rw [W,← Matrix.mul_assoc,right,Matrix.one_mul]
    rw [phase,Matrix.mul_add,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,e,← h,
      smul_add,smul_smul,mul_comm a,b,one_smul]
    ext i j
    fin_cases j <;> simp [T,constRows,Matrix.mulVec_smul]
  have q : R (a • z) = phase W t * R z * phase W (-t) := by
    rw [R,r,conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,b,one_smul,
      conjTranspose_mul,← l,conjTranspose_conjTranspose,R]
    simp only [Matrix.mul_assoc]
  change P (a • z) = _
  rw [P,q,orbit,P,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sub,Matrix.sub_mul,
    Matrix.mul_smul,Matrix.smul_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (phase W (-t)),o,one_mul]

/-- The plane P z conjugated by 1 - 2W, the relative phase at π. `turn` proves that it equals P
(-z), and `atHalf` is the projected overlap P z * P (-z) * P z. -/
def halfPlane (z : Pair) := (1 - (2:ℂ) • W) * P z * (1 - (2:ℂ) • W)
def atHalf (z : Pair) := P z * P (-z) * P z

private theorem half {z : Pair} (h : Point z) (p : P (-z) = halfPlane z) :
    N z = P z - (9:ℂ) • atHalf z ∧
    Q z = (9:ℂ) • atHalf z + (1/3:ℂ) • (P z - 1) ∧
    ∀ b s : ℂ, P z * (b • (s • (1:Five) + (4:ℂ) • (1-W))) * P z =
      (b*(s+2)) • P z + (6*b) • atHalf z := by
  have rp : R z * P z = R z := by rw [R, Matrix.mul_assoc, h.support]
  have pr : P z * R z = R z := by
    simpa [R,h.hermitian] using congrArg conjTranspose rp
  have rr : R z * R z = (5:ℂ) • R z - (6:ℂ) • P z := by rw [P]; module
  have pw : P z * W * P z = (1/6:ℂ) • ((5:ℂ) • P z - R z) := by rw [h.recover]; module
  let J := 1 - (2:ℂ) • W
  have a : P z * J * P z = (1/3:ℂ) • (R z - (2:ℂ) • P z) := by
    rw [show J = 1 - (2:ℂ) • W from rfl, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul,
      Matrix.sub_mul, h.projection, Matrix.smul_mul, pw]
    module
  have k : atHalf z = (P z * J * P z) * (P z * J * P z) := by
    rw [show (P z * J * P z) * (P z * J * P z) = (P z * J) * (P z * P z) * (J * P z) by
      simp only [Matrix.mul_assoc], h.projection, atHalf, p]
    simp only [halfPlane, J, Matrix.mul_assoc]
  have t : atHalf z = (1/9:ℂ) • (R z - (2:ℂ) • P z) := by
    rw [k, a]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
      rp, pr, rr, h.projection]
    module
  refine ⟨?_, ?_, ?_⟩
  · rw [N, rr, t]
    module
  · rw [Q, N, rr, t]
    module
  · intro b s
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, h.projection, pw, t]
    module

private theorem turn (z : Pair) : P (-z) = halfPlane z := by
  have a : phase W Real.pi = 1 - (2:ℂ) • W := by
    rw [phase,Complex.exp_pi_mul_I,neg_one_smul,two_smul]
    abel
  have b : phase W (-Real.pi) = phase W Real.pi := by
    simp [phase,Complex.exp_neg,Complex.exp_pi_mul_I]
  have e := relative z Real.pi
  rw [Complex.exp_pi_mul_I,neg_one_smul,orbit,b,a] at e
  exact e

private theorem rate {z : Pair} (h : Point z) (w : W*W = W) (r : T z * constRowsᴴ = 1) :
    let v := Complex.I • Connection.comm W (P z)
    let Y := (1/6:ℂ) • ((2:ℂ) • P z + N z) - Complex.I • (v * P z)
    N z = (36:ℂ) • (P z * (v*v) * P z) - (8:ℂ) • P z ∧ W = Y * R z * Yᴴ := by
  intro v Y
  have rp : R z * P z = R z := by rw [R, Matrix.mul_assoc, h.support]
  have pr : P z * R z = R z := by simpa [R,h.hermitian] using congrArg conjTranspose rp
  have rr : R z * R z = (5:ℂ) • R z - (6:ℂ) • P z := by rw [P]; module
  have pw : P z * W * P z = (1/6:ℂ) • ((5:ℂ) • P z - R z) := by rw [h.recover]; module
  have y : Y = W * P z := by
    simp only [Y,v,Connection.comm,Matrix.smul_mul,smul_smul,Complex.I_mul_I,neg_one_smul,
      Matrix.sub_mul, Matrix.mul_assoc W, h.projection,pw,N,rr]
    module
  constructor
  · have a : P z * (v*v) * P z = P z * W * P z - (P z * W * P z) * (P z * W * P z) := by
      have pp (B : Five) : P z * (P z * B) = P z * B := by rw [← mul_assoc, h.projection]
      have ww (B : Five) : W * (W * B) = W * B := by rw [← mul_assoc,w]
      simp only [v, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I, neg_one_smul]
      simp only [Connection.comm, mul_neg, neg_mul, mul_sub, sub_mul, mul_assoc, pp, ww, h.projection]
      abel
    rw [a,pw,N,rr]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, rp,pr,rr,h.projection]
    module
  · have wh : Wᴴ = W := by simp [W]
    rw [y,conjTranspose_mul,h.hermitian,wh,Matrix.mul_assoc W,pr,← Matrix.mul_assoc,
      Matrix.mul_assoc W,rp,W,Matrix.mul_assoc constRowsᴴ,h.reconstruct,
      Matrix.mul_assoc,← Matrix.mul_assoc (T z),r,Matrix.one_mul]

def total (q : Fin 5 → ℤ) (x : Family.EvenFive) : ℤ := ∑ i, if x.1 i then q i else 0

def counts (q : Fin 5 → ℤ) (values : List ℤ) :=
  values.map fun n => (Finset.univ.filter fun x => total q x = n).card

private theorem levels :
    energy = (5/2:ℂ) • (1 : Five) - W ∧
    (5:ℂ) • ((energy.trace / 5) • (1 : Five) - energy) =
      diagonal (fun i => (hypercharge i : ℂ)) := by
  have t : energy.trace = 21/2 := by norm_num [energy,Matrix.trace,Matrix.diag,Fin.sum_univ_succ]
  rw [fixed,t]
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [energy,w,hypercharge,diagonal]

/-- Integer weights are y = 6Y and q = 3Q, hence t = 6T₃. -/
def RelativeTrace : Prop :=
  let y := total hypercharge
  let q := total charge
  let t := fun x => 2*q x-y x
  let a := ∑ x, t x ^ 2
  let b := ∑ x, q x ^ 2
  a = 72 ∧ (∑ x, y x ^ 2) = 120 ∧ b = 48 ∧ (∑ x, t x * y x) = 0 ∧
  (a:ℚ)/36 = 2 ∧ (↑(∑ x : Fin 3 × Family.EvenFive, t x.2 ^ 2) : ℚ)/36 = 6 ∧
  ((a:ℚ)/36)/(b/9) = 3/8

private theorem relativeTrace : RelativeTrace := by
  unfold RelativeTrace
  decide +kernel

structure Facts : Prop where
  modes : ∀ (x : FieldTheory.Vacuum.PolynomialDensity.Round 4 1) j,
    Affine.atPoint x (Affine.mode j) = (T (Affine.chart x.val)).col j
  spectrum : ∀ {z}, unitPoint z → Point z
  split : W = diagonal w ∧ ∀ U : Five, U*energy = energy*U ↔ blocks U
  scale : energy = (5/2:ℂ) • (1 : Five) - W ∧
    (5:ℂ) • ((energy.trace / 5) • (1 : Five) - energy) =
      diagonal (fun i => (hypercharge i : ℂ))
  hypercharges : counts hypercharge [-4,-3,0,1,2,6] = [3,2,1,6,3,1]
  traceRatio : RelativeTrace
  charges : counts charge [-3,-2,-1,0,1,2,3] = [1,3,3,2,3,3,1]
  signed : ∀ q i, Commute (lifted q) (Word.M i) ↔ q i = 0
  normalCharge : ∀ i, (Commute (lifted charge) (Word.M i) ↔ i = 4) ∧
    ¬ Commute (lifted hypercharge) (Word.M i)
  halfTurn : ∀ z, P (-z) = halfPlane z
  half : ∀ {z}, unitPoint z →
    N z = P z - (9:ℂ) • atHalf z ∧
    Q z = (9:ℂ) • atHalf z + (1/3:ℂ) • (P z - 1) ∧
    ∀ b s : ℂ, P z * (b • (s • (1:Five) + (4:ℂ) • (1-W))) * P z =
      (b*(s+2)) • P z + (6*b) • atHalf z
  recoverR : ∀ z, R z = (3:ℂ) • P z - N z
  rate : ∀ {z}, unitPoint z →
    let v := Complex.I • Connection.comm W (P z)
    let Y := (1/6:ℂ) • ((2:ℂ) • P z + N z) - Complex.I • (v * P z)
    N z = (36:ℂ) • (P z * (v*v) * P z) - (8:ℂ) • P z ∧ W = Y * R z * Yᴴ
  phaseFlow : ∀ z (t : ℝ), HasDerivAt (fun u : ℝ => P (Complex.exp (u * Complex.I) • z))
    (Complex.I • comm W (P (Complex.exp (t * Complex.I) • z))) t

theorem facts : Facts where
  modes := by
    intro x j
    rw [Physics.Affine.facts.columns]
    ext i
    fin_cases j <;> simp [Matrix.col,T,Matrix.one_apply,eq_comm]
  spectrum := spectral
  split := by
    refine ⟨fixed,fun U => ?_⟩
    rw [levels.1,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,
      Matrix.one_mul,sub_right_inj,central]
  scale := levels
  hypercharges := by decide +kernel
  traceRatio := relativeTrace
  charges := by decide +kernel
  signed := neutral
  normalCharge := by
    intro i
    refine ⟨(neutral charge i).trans ?_,mt (neutral hypercharge i).mp ?_⟩
    all_goals fin_cases i <;> norm_num [charge,hypercharge]
  halfTurn := turn
  half := fun h => half (spectral h) (turn _)
  recoverR := by intro z; rw [P,N]; module
  rate := fun h => rate (spectral h) w2 (right _)
  phaseFlow := by
    intro z t
    simp_rw [relative]
    exact Connection.facts.time w2 (P z) t

end
end Physics.Gauge

/-! ## Recovering position from electric charge -/
namespace Physics.Position
noncomputable section
open Matrix Gauge FieldTheory.Vacuum.Geometry FieldTheory.Vacuum.ConcreteWeyl

def gram (A : Five) : Five :=
  (2:ℂ) • (1:Five) + (1/4:ℂ) • ((19:ℂ) • A - (15:ℂ) • (A^2))

def decode (B : Gauge.Rows) : Pair := -(spinB *ᵥ B.col 1)

def point (A : Five) : Pair := decode (constRows * gram A)

structure Facts : Prop where
  inverse : ∀ {z}, unitPoint z → R z = gram (Q z)
  recover : ∀ {z}, unitPoint z → point (Q z) = z
  injective : Set.InjOn Q {z | unitPoint z}
  relative : ∀ {z w}, unitPoint z → unitPoint w →
    star w ⬝ᵥ z = (W * R z * (1-W) * R w).trace / 3

set_option maxHeartbeats 1500000
theorem facts (g : Gauge.Facts) : Facts := by
  have inv {z} (h : unitPoint z) : R z = gram (Q z) := by
    obtain ⟨G,u,_,r,_,_,q,_⟩ := (g.spectrum h).adapted
    have a := Matrix.mem_unitaryGroup_iff.mp (mem_specialUnitaryGroup_iff.mp u).1
    rw [star_eq_conjTranspose] at a
    have b := mul_eq_one_comm.mp a
    suffices e : Gᴴ * R z * G = Gᴴ * gram (Q z) * G by
      have back (M : Five) : G * (Gᴴ * M * G) * Gᴴ = M := by
        rw [← Matrix.mul_assoc,← Matrix.mul_assoc,a,one_mul,Matrix.mul_assoc,a,mul_one]
      simpa only [back] using congrArg (fun M => G * M * Gᴴ) e
    have s : Gᴴ * Q z ^ 2 * G = (Gᴴ * Q z * G) ^ 2 := by
      rw [sq,sq,Matrix.mul_assoc _ G,← Matrix.mul_assoc G,← Matrix.mul_assoc G,a,one_mul]
      simp only [Matrix.mul_assoc]
    simp only [r,gram,Matrix.mul_add,Matrix.add_mul,Matrix.mul_sub,Matrix.sub_mul,
      Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,b,s,q]
    rw [sq,Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases e : i = j
    · subst j
      fin_cases i <;> norm_num [charge]
    · simp [e]
  have raw (z : Pair) : decode (T z) = z := by
    have b : spinB * spinB = -1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [spinB,mul_apply,Fin.sum_univ_two]
    have c : (T z).col 1 = spinB *ᵥ z := rfl
    rw [decode,c,Matrix.mulVec_mulVec,b,Matrix.neg_mulVec,one_mulVec,neg_neg]
  have recov {z} (h : unitPoint z) : point (Q z) = z := by
    exact (congrArg decode ((congrArg (constRows * ·) (inv h).symm).trans
      (g.spectrum h).reconstruct)).trans (raw z)
  refine ⟨inv,recov,fun z hz w hw e => (recov hz).symm.trans ((congrArg point e).trans (recov hw)),?_⟩
  intro z w hz hw
  have d : R w * constRowsᴴ = (T w)ᴴ := by
    simpa [R] using congrArg conjTranspose (g.spectrum hw).reconstruct
  rw [show W = constRowsᴴ * constRows from rfl,Matrix.mul_assoc _ _ (R z),
    (g.spectrum hz).reconstruct,Matrix.mul_assoc constRowsᴴ,Matrix.mul_assoc constRowsᴴ,
    trace_mul_comm constRowsᴴ,Matrix.mul_assoc _ (R w),d,← show W = constRowsᴴ * constRows from rfl,g.split.1]
  norm_num [trace_fin_two,mul_apply,Fin.sum_univ_succ,diagonal,T,Gauge.w,clifford,spinA,
    spinB,spinC,mulVec,dotProduct]
  ring_nf
  simp [Complex.I_sq, Finset.filter_singleton]
  ring

end
end Physics.Position

namespace Physics.Closure
noncomputable section
open FieldTheory.Vacuum.Finite Matrix
set_option maxHeartbeats 900000

/-- The normal-ordered occupation action on the first five slots. -/
def action (n : ℕ) (X : Gauge.Five) : Mat (5+n) :=
  ∑ i, ∑ j, X i j • (c (i.castAdd n,true) * c (j.castAdd n,false))

def emptyWord (n : ℕ) : Bits n → ℂ := Pi.single (occupation n fun _ => true) 1

private theorem lower_empty (n : ℕ) (i : Fin n) :
    c (i,false) *ᵥ emptyWord n = 0 := by
  have h (n : ℕ) (i : Fin n) (x : Bits n) :
      mode n i false x (occupation n fun _ => true) = 0 := by
    induction n with
    | zero => exact Fin.elim0 i
    | succ n ih =>
      refine Fin.cases ?_ (fun j => ?_) i
      · cases x <;> simp [occupation,head]
      · cases x <;> simp [occupation,tail,ih]
  rw [emptyWord,mulVec_single_one]
  exact funext (h n i)

def GaugeLift (n : ℕ) : Prop := ∀ X : Gauge.Five,
  let A := action n X
  let B := form (5+n)
  Aᵀ * B + B * A = X.trace • B ∧
  (Aᵀ * B + B * A = 0 ↔ X.trace = 0) ∧
  A *ᵥ emptyWord (5+n) = 0 ∧
  ∀ z : ℂ, (A + z • 1) *ᵥ emptyWord (5+n) = 0 ↔ z = 0

theorem gaugeLift {n : ℕ} (h : Facts (5+n)) : GaugeLift n := by
  intro X
  let B := form (5+n)
  have e (i j : Fin 5) :
      let a := c (i.castAdd n,true)
      let b := c (j.castAdd n,false)
      (a*b)ᵀ * B + B * (a*b) = if i=j then B else 0 := by
    dsimp only [B]
    rw [transpose_mul,mul_assoc,h.signed,mul_neg,← mul_assoc,h.signed,neg_mul,neg_neg,
      mul_assoc,← mul_add,c,c,exchange]
    have eq : j.castAdd n = i.castAdd n ↔ i=j := by simp [Fin.ext_iff,eq_comm]
    by_cases u : i=j <;> simp [eq,u]
  have t : (action n X)ᵀ * B + B * action n X = X.trace • B := by
    simp only [action,transpose_sum,transpose_smul,Finset.sum_mul,Finset.mul_sum,
      Matrix.smul_mul,Matrix.mul_smul,← Finset.sum_add_distrib,← smul_add,e]
    simp [smul_ite, Matrix.trace, Matrix.diag, Finset.sum_smul]
  have v : action n X *ᵥ emptyWord (5+n) = 0 := by
    simp only [action,sum_mulVec,smul_mulVec,← mulVec_mulVec,lower_empty,
      mulVec_zero,smul_zero,Finset.sum_const_zero]
  have u : B ≠ 0 := by
    intro z
    have k := h.perfect
    rw [show form (5+n) = 0 from z,zero_mul] at k
    have := congrArg (expectation (5+n) fun _ => true) k
    rw [expectation_one] at this
    exact zero_ne_one this
  refine ⟨t,?_,v,?_⟩
  · rw [t,smul_eq_zero,or_iff_left u]
  · intro z
    rw [add_mulVec,v,zero_add,smul_mulVec,one_mulVec,smul_eq_zero,or_iff_left]
    simp [emptyWord]

end
end Physics.Closure

namespace Physics.Connection
noncomputable section
open Matrix
open scoped ComplexOrder
local notation "M" => Matrix (Fin 5) (Fin 5) ℂ

/-- Squared Hilbert–Schmidt length. -/
def lengthSq (A : M) := (Aᴴ*A).trace.re

def Reversible : Prop := ∀ {P X : M}, P*P = P → P*X + X*P = X →
  let R := 1 - (P+P)
  let C := comm P X
  R*R = 1 ∧ R*P*R = P ∧ R*X*R = -X ∧
  (∀ A, (X + comm A P = 0 ∧ R*A*R = -A) ↔ A = C) ∧
  (∀ F : M → M → M, X + comm (F P X) P = 0 → F P (-X) = -F P X →
    F (R*P*R) (R*X*R) = R*F P X*R → F P X = C) ∧
  (Pᴴ = P → ∀ A, X + comm A P = 0 →
    lengthSq A = lengthSq C + lengthSq (A-C) ∧
    lengthSq C ≤ lengthSq A ∧ (lengthSq A = lengthSq C ↔ A = C))

theorem reversible (g : Facts) : Reversible := by
  intro P X p x R C
  have sq : R*R = 1 := by simp [R,sub_mul,mul_sub,add_mul,mul_add,p]; abel
  have fixed : R*P*R = P := by simp [R,sub_mul,mul_sub,add_mul,mul_add,p]
  have l : R*X = -C := by
    simp only [R,C,comm,sub_mul,one_mul,add_mul,eq_sub_of_add_eq x]
    abel
  have r : X*R = C := by
    simp only [R,C,comm,mul_sub,mul_one,mul_add,eq_sub_of_add_eq x]
    abel
  have rev : R*X*R = -X := by rw [l,neg_mul,← r,mul_assoc,sq,mul_one]
  have odd : R*C*R = -C := by rw [← r,← mul_assoc,rev,neg_mul]
  have tc : X + comm C P = 0 := ((g.unique p x C).mpr rfl).1
  have diag (A : M) (a : X + comm A P = 0) : (A-C)*P = P*(A-C) := by
    have eq := add_left_cancel (a.trans tc.symm)
    unfold comm at eq
    rw [sub_mul,mul_sub]
    calc _ = A*P-P*A + (P*A-C*P) := by abel
         _ = _ := by rw [eq]; abel
  have unique (A) : (X + comm A P = 0 ∧ R*A*R = -A) ↔ A = C := by
    refine ⟨fun ⟨a,b⟩ => ?_,by rintro rfl; exact ⟨tc,odd⟩⟩
    have e : R*(A-C) = (A-C)*R := by
      rw [show R = 1-(P+P) from rfl,sub_mul,one_mul,add_mul,mul_sub (A-C) 1 (P+P),mul_one,mul_add,diag A a]
    have d : (A-C) + (A-C) = 0 := by
      have f := congrArg (· * R) e
      rw [mul_sub R A C,sub_mul (R*A) (R*C) R,b,odd,mul_assoc (A-C) R R,sq,mul_one] at f
      calc _ = (A-C) - (-A - -C) := by abel
           _ = _ := by rw [f,sub_self]
    rw [← two_smul ℂ,smul_eq_zero,or_iff_right (by norm_num : (2:ℂ) ≠ 0)] at d
    exact sub_eq_zero.mp d
  refine ⟨sq,fixed,rev,unique,?_,?_⟩
  · intro F t f e
    rw [fixed,rev,f] at e
    exact (unique _).mp ⟨t,e.symm⟩
  intro h A a
  let D := A-C
  have c : D*P = P*D := diag A a
  have ort : (Cᴴ*D).trace = 0 := by
    rw [show Cᴴ = Xᴴ*P-P*Xᴴ by simp [C,comm,h],sub_mul,trace_sub,
      mul_assoc,← c,← mul_assoc,trace_mul_comm _ P,mul_assoc,sub_self]
  have oth : (Dᴴ*C).trace = 0 := by
    have e := congrArg star ort
    rw [← trace_conjTranspose,conjTranspose_mul,conjTranspose_conjTranspose,star_zero] at e
    exact e
  have py : lengthSq A = lengthSq C + lengthSq D := by
    calc lengthSq A = lengthSq (C+D) := by rw [show C+D=A by unfold D;abel]
         _ = _ := by simp [lengthSq,add_mul,mul_add,ort,oth]
  have n := Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self D).trace_nonneg
  refine ⟨py,?_,?_⟩
  · rw [py]; exact le_add_of_nonneg_right n.1
  refine ⟨fun e => ?_,by rintro rfl; rfl⟩
  have d : lengthSq D = 0 := add_left_cancel (py.symm.trans (e.trans (add_zero _).symm))
  exact sub_eq_zero.mp (trace_conjTranspose_mul_self_eq_zero_iff.mp
    (Complex.ext d n.2.symm))
end
end Physics.Connection

noncomputable def Physics.Clock.phase (x : ℝ) := Complex.exp (x * Complex.I)
