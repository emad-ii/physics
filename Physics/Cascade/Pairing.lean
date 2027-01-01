module

public import Physics.Cascade.Clocks

@[expose] public section

/-! ## Neutral exchange, the alternating contraction and scalar matching -/
namespace Physics.Pairing
noncomputable section
open scoped Matrix
set_option maxHeartbeats 900000
local notation "M" => Matrix (Fin 3) (Fin 3) ℂ

abbrev Input := Fin 3 × Fin 5
abbrev Output := ((Fin 3 × Fin 3) × Fin 5) ⊕ Fin 21
abbrev Addr := Input ⊕ Output

/-- The three clock families, in increasing frequency order. -/
def K : M := Matrix.diagonal ![-5,1,4]
def P : M := Matrix.diagonal ![0,1,0]
def Y : M := Matrix.diagonal ![1/6,-5/6,1/6]
def neutral (U : M) := (1-P)*U

/-- Three slices of the alternating family tensor. -/
def alt : Fin 3 → M :=
  ![!![0,0,0; 0,0,1; 0,-1,0], !![0,0,-1; 0,0,0; 1,0,0], !![0,1,0; -1,0,0; 0,0,0]]

/-- The multiplicity factor of the pairing leaves the five mode indices fixed. -/
def L (S : M) : Matrix (Fin 3 × Fin 3) (Fin 3) ℂ :=
  fun ji k => (Sᵀ * alt ji.1) ji.2 k

/-- Positive right normalization of the multiplicity factor. -/
def normal (s : ℝ) : M := Matrix.diagonal ![Real.sqrt s,Real.sqrt (s/2),Real.sqrt s]

private theorem gram_general (S : M) :
    (L S)ᴴ * L S = (S*Sᴴ).trace • (1 : M) - S*Sᴴ := by
  have t : (Sᵀ)ᴴ * Sᵀ = (S*Sᴴ)ᵀ := (Matrix.transpose_mul _ _).symm
  have h : (L S)ᴴ * L S = ∑ i, (Sᵀ * alt i)ᴴ * (Sᵀ * alt i) := by
    ext i j
    rw [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.sum_apply]
    rfl
  rw [h]
  simp_rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ (Sᵀ)ᴴ, t]
  generalize S*Sᴴ = G
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Fin.sum_univ_three,Matrix.mul_apply,alt,Matrix.one_apply,Matrix.trace] <;> abel

theorem gram_iff (S : M) : (L S)ᴴ * L S = 1+P ↔ S*Sᴴ = 1-P := by
  rw [gram_general]
  constructor
  · intro h
    have t := congrArg Matrix.trace h
    rw [Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_add,Matrix.trace_one,
      Fintype.card_fin,smul_eq_mul] at t
    norm_num [P,Matrix.trace_diagonal,Fin.sum_univ_three] at t
    have x : (S*Sᴴ).trace = 2 := by linear_combination t/2
    rw [x,two_smul] at h
    rw [← sub_sub_cancel (1+1) (S*Sᴴ), h]
    abel
  · intro e
    rw [e,show (1-P).trace = 2 by
      norm_num [P,Matrix.trace,Fin.sum_univ_three,Matrix.one_apply], two_smul]
    abel

open scoped ComplexOrder Kronecker
local notation "I₅" => (1 : Matrix (Fin 5) (Fin 5) ℂ)
local notation "F" => Matrix (Fin 3 × Fin 5) (Fin 3 × Fin 5) ℂ

theorem weights : 1+P = Matrix.diagonal ![1,2,1] := by
  rw [P,← Matrix.diagonal_one, Matrix.diagonal_add]
  congr 1; funext i; fin_cases i <;> norm_num

/-- The contraction from the 15 inputs to the 45 outputs, extended by zero to 21 further
coordinates. `skew` is the skew form built from it. -/
def extended (S : M) :
    Matrix (((Fin 3 × Fin 3) × Fin 5) ⊕ Fin 21) (Fin 3 × Fin 5) ℂ :=
  fun | .inl i => (L S ⊗ₖ I₅) i | .inr _ => fun _ => 0

def skew (S : M) := Matrix.fromBlocks 0 (-(extended S)ᵀ) (extended S) 0

open Polynomial (X)

def Spectrum (S : M) : Prop :=
  let G := (skew S)ᴴ * skew S
  G.charpoly = X^51 * (X-1)^20 * (X-2)^10

private theorem block_charpoly {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (A : Matrix J I ℂ) (le : Fintype.card I ≤ Fintype.card J) :
    let K := Matrix.fromBlocks (0 : Matrix I I ℂ) (-Aᵀ) A (0 : Matrix J J ℂ)
    (Kᴴ * K).charpoly =
      X ^ (Fintype.card J - Fintype.card I) * ((Aᴴ * A).charpoly)^2 := by
  let K := Matrix.fromBlocks (0 : Matrix I I ℂ) (-Aᵀ) A (0 : Matrix J J ℂ)
  have c : Kᴴ * K = Matrix.fromBlocks (Aᴴ * A) 0 0 (A * Aᴴ)ᵀ := by
    simp [K,Matrix.fromBlocks_conjTranspose,Matrix.fromBlocks_multiply,Matrix.transpose_mul]
    rfl
  dsimp only
  rw [c,Matrix.charpoly_fromBlocks_zero₁₂,Matrix.charpoly_transpose,
    Matrix.charpoly_mul_comm_of_le A Aᴴ le]
  ring

private theorem extended_gram {S : M} (g : (L S)ᴴ * L S = 1+P) :
    (extended S)ᴴ * extended S = (1+P) ⊗ₖ I₅ := by
  have x : (extended S)ᴴ * extended S = (L S ⊗ₖ I₅)ᴴ * (L S ⊗ₖ I₅) := by
    ext i j
    rw [Matrix.mul_apply,Fintype.sum_sum_type]
    simp [extended,Matrix.mul_apply]
  rw [x,Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,
    Matrix.conjTranspose_one,one_mul,g]

private theorem small_spectrum :
    ((1+P) ⊗ₖ I₅).charpoly = (X-1)^10 * (X-2)^5 := by
  rw [weights,← Matrix.diagonal_one,Matrix.diagonal_kronecker_diagonal,Matrix.charpoly_diagonal,
    Fintype.prod_prod_type,Fin.prod_univ_three]
  norm_num [map_ofNat]
  exact (show ∀ u v : Polynomial ℂ, u^5*v^5*u^5=u^10*v^5 by intros; ring) _ _

private theorem spectrum {S : M} (g : (L S)ᴴ * L S = 1+P) : Spectrum S := by
  have q := block_charpoly (extended S) (by norm_num)
  norm_num only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin] at q
  unfold Spectrum
  dsimp only
  rw [skew,q,extended_gram g,small_spectrum]
  exact (show ∀ u v w : Polynomial ℂ, w^51*(u^10*v^5)^2 = w^51*u^20*v^10 by
    intros;ring) _ _ _

/-- Compute the fixed-size block determinant directly from the three weights. -/
theorem spectrum_direct {S : M} (g : (L S)ᴴ * L S = 1+P) : Spectrum S := by
  let A := extended S
  let T := Aᴴ * A
  let B := A * Aᴴ
  have e : T = (1+P) ⊗ₖ I₅ := by
    have x : T = (L S ⊗ₖ I₅)ᴴ * (L S ⊗ₖ I₅) := by
      ext i j
      rw [show T = Aᴴ*A by rfl, Matrix.mul_apply, Fintype.sum_sum_type]
      simp [A,extended, Matrix.mul_apply]
    rw [x,Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      Matrix.conjTranspose_one,one_mul,g]
  have c : (skew S)ᴴ * skew S = Matrix.fromBlocks T 0 0 Bᵀ := by
    simp [skew,Matrix.fromBlocks_conjTranspose,Matrix.fromBlocks_multiply,
      T,B,A, Matrix.transpose_mul]
    rfl
  unfold Spectrum
  dsimp only
  rw [c]
  have h : T.charpoly = (X-1)^10 * (X-2)^5 := by
    rw [e,weights,← Matrix.diagonal_one,Matrix.diagonal_kronecker_diagonal,Matrix.charpoly_diagonal,
      Fintype.prod_prod_type, Fin.prod_univ_three]
    norm_num [map_ofNat]
    exact (show ∀ u v : Polynomial ℂ, u^5*v^5*u^5=u^10*v^5 by intros; ring) _ _
  have q := Matrix.charpoly_mul_comm_of_le A Aᴴ (by norm_num)
  norm_num only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at q
  rw [Matrix.charpoly_fromBlocks_zero₁₂,Matrix.charpoly_transpose]
  exact Eq.trans (congrArg₂ (· * ·) h (q.trans (congrArg (X^51 * ·) h))) (by
    exact (show ∀ u v w : Polynomial ℂ, u^10*v^5*(w^51*(u^10*v^5))=w^51*u^20*v^10 by
      intros; ring) _ _ _)

open scoped Matrix.Norms.Operator MatrixOrder in
private theorem polar {S : M} (g : (L S)ᴴ * L S = 1+P)
    {s : ℝ} (hs : 0 < s) (X : F) :
    (X.PosSemidef ∧ (L S ⊗ₖ I₅ * X)ᴴ * (L S ⊗ₖ I₅ * X) = (s : ℂ) • (1 : F)) ↔
      X = normal s ⊗ₖ I₅ := by
  have n : (normal s).PosSemidef := by
    rw [normal, Matrix.posSemidef_diagonal_iff]
    intro i
    fin_cases i <;> simp
    positivity
  have f : (1+P).PosDef := by
    rw [weights, Matrix.posDef_diagonal_iff]
    intro i
    fin_cases i <;> norm_num
  have m : normal s * (1+P) * normal s = (s : ℂ) • (1 : M) := by
    rw [weights,normal,Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal,
      ← Matrix.diagonal_one,← Matrix.diagonal_smul,Matrix.diagonal_injective.eq_iff]
    have x : (Real.sqrt s : ℂ)^2 = s := by exact_mod_cast Real.sq_sqrt hs.le
    have y : (Real.sqrt (s/2) : ℂ)^2 = (s : ℂ) / 2 := by
      exact_mod_cast Real.sq_sqrt (by positivity : 0 ≤ s/2)
    funext i
    fin_cases i
    · change (Real.sqrt s : ℂ) * 1 * (Real.sqrt s : ℂ) = (s : ℂ) * 1
      linear_combination x
    · change (Real.sqrt (s/2) : ℂ) * 2 * (Real.sqrt (s/2) : ℂ) = (s : ℂ) * 1
      linear_combination 2*y
    · change (Real.sqrt s : ℂ) * 1 * (Real.sqrt s : ℂ) = (s : ℂ) * 1
      linear_combination x
  have e : (normal s ⊗ₖ I₅) * ((1+P) ⊗ₖ I₅) * (normal s ⊗ₖ I₅) = (s : ℂ) • (1 : F) := by
    rw [← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,m,one_mul, one_mul,
      Matrix.smul_kronecker,Matrix.one_kronecker_one]
  -- Reverse the inverse to place the two copies of B together.
  have turn (B : F) (b : B * ((1+P) ⊗ₖ I₅) * B = (s : ℂ) • (1 : F)) :
      B * B * ((1+P) ⊗ₖ I₅) = (s : ℂ) • (1 : F) := by
    have z : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    have t : ((s : ℂ)⁻¹ • (B * ((1+P) ⊗ₖ I₅))) * B = 1 := by
      rw [Matrix.smul_mul,b,inv_smul_smul₀ z]
    have k := mul_eq_one_comm.mp t
    rw [Matrix.mul_smul, ← mul_assoc] at k
    simpa only [smul_inv_smul₀ z] using congrArg ((s : ℂ) • ·) k
  have p : (normal s ⊗ₖ I₅).PosSemidef := n.kronecker Matrix.PosSemidef.one
  rw [Matrix.conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ (L S ⊗ₖ I₅)ᴴ,
    Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,Matrix.conjTranspose_one,
    one_mul,g]
  constructor
  · rintro ⟨h,a⟩
    rw [h.isHermitian.eq] at a
    have u : ((1+P) ⊗ₖ I₅).PosDef := f.kronecker Matrix.PosDef.one
    have t := u.isUnit.mul_left_inj.mp ((turn X a).trans (turn _ e).symm)
    exact (CFC.sqrt_unique t h.nonneg).symm.trans (CFC.sqrt_unique rfl p.nonneg)
  · rintro rfl
    exact ⟨p, by rw [p.isHermitian.eq,e]⟩

private theorem recover {D : M} (h : Dᴴ = D) (t : D.trace = 0) (e : (1-P)*D = 0) :
    D = 0 := by
  have row (i j : Fin 3) (hi : i ≠ 1) : D i j = 0 := by
    rw [sub_mul,one_mul] at e
    have q := congrFun (congrFun e i) j
    fin_cases i <;> simp [P,Matrix.diagonal_mul] at q hi ⊢ <;> assumption
  ext i j
  by_cases a : i = 1
  · subst i
    by_cases b : j = 1
    · subst j
      simpa [Matrix.trace, Fin.sum_univ_three, row 0 0 (by decide), row 2 2 (by decide)] using t
    rw [← h, Matrix.conjTranspose_apply,row j 1 b,star_zero, Matrix.zero_apply]
  exact row i j a

private theorem compensate (U : M) (l : Uᴴ * U = 1) (r : U * Uᴴ = 1) (X : M) :
    (Xᴴ = X ∧ X.trace = 0 ∧ K * neutral U = neutral U * X) ↔ X = Uᴴ * K * U := by
  have kh : Kᴴ = K := by
    rw [K, Matrix.diagonal_conjTranspose, Matrix.diagonal_injective.eq_iff]
    funext i
    fin_cases i <;> simp
  have kt : K.trace = 0 := by norm_num [K,Matrix.trace_diagonal,Fin.sum_univ_three]
  have k : K*(1-P) = (1-P)*K := by
    rw [mul_sub,sub_mul,one_mul,mul_one,K,P,Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal]
    simp [mul_comm]
  constructor
  · rintro ⟨h,t,e⟩
    have eq : U*X*Uᴴ = K := by
      apply sub_eq_zero.mp
      apply recover
      · simp [h,kh, Matrix.conjTranspose_mul, mul_assoc]
      · rw [Matrix.trace_sub, Matrix.trace_mul_comm, ← mul_assoc, l, one_mul,t,kt,sub_zero]
      · rw [mul_sub, ← mul_assoc, ← mul_assoc, ← neutral, ← e, mul_assoc,neutral,mul_assoc, r,
          mul_one, k, sub_self]
    rw [← eq, ← mul_assoc, ← mul_assoc, l, one_mul,mul_assoc,l,mul_one]
  · rintro rfl
    refine ⟨by simp [kh,Matrix.conjTranspose_mul,mul_assoc],?_,?_⟩
    · rw [Matrix.trace_mul_comm,← mul_assoc,r,one_mul,kt]
    · rw [neutral, ← mul_assoc, k, mul_assoc, mul_assoc (1-P) U,
        ← mul_assoc U, ← mul_assoc U, r, one_mul]

/-- Reciprocal transport fixes the Gram matrix on the nonzero clock levels.
The squared levels separate the axes, even for a clock of mixed sign. -/
private theorem support (X D : M) (d : Fin 3 → ℂ) (e : D = Matrix.diagonal d)
    (sep : ∀ i j, i ≠ j → d i * d i ≠ d j * d j)
    (h : (X * Xᴴ) * D * (X * Xᴴ) = D) : D * (X * Xᴴ) = D := by
  let G := X * Xᴴ
  change G * D * G = D at h
  have q : G * (D * D) = D * D * G := by
    calc
      _ = G * (D * (G * D * G)) := by rw [h]
      _ = G * D * G * D * G := by simp only [mul_assoc]
      _ = _ := by rw [h]
  have c : G * D = D * G := by
    ext i j
    have t := congrFun (congrFun q i) j
    rw [e,Matrix.diagonal_mul_diagonal,Matrix.mul_diagonal,Matrix.diagonal_mul] at t
    rw [e,Matrix.mul_diagonal,Matrix.diagonal_mul]
    by_cases a : i = j
    · rw [a,mul_comm]
    have z : G i j = 0 := by
      by_contra n
      exact sep i j a (mul_left_cancel₀ n (by rw [t,mul_comm]))
    rw [z,mul_zero,zero_mul]
  have u : (1+G).PosDef := Matrix.PosDef.one.add_posSemidef
    (Matrix.posSemidef_self_mul_conjTranspose X)
  change D * G = D
  apply u.isUnit.mul_right_inj.mp
  rw [add_mul,add_mul,one_mul,one_mul,← mul_assoc G D G,h,c,add_comm]

private theorem reciprocal (X : M) :
    X * (Xᴴ * K * X) * Xᴴ = K ↔ Xᴴ * X = 1 ∧ X * Xᴴ = 1 := by
  constructor
  · intro h
    have q := support X K ![-5,1,4] rfl (by
      intro i j
      fin_cases i <;> fin_cases j <;> norm_num) (by simpa only [mul_assoc] using h)
    have u : IsUnit K := by
      rw [K,Matrix.isUnit_diagonal,Pi.isUnit_iff]
      intro i
      fin_cases i <;> norm_num [isUnit_iff_ne_zero]
    have v := u.mul_right_inj.mp (q.trans (mul_one K).symm)
    exact ⟨mul_eq_one_comm.mp v,v⟩
  · rintro ⟨_,r⟩
    rw [← mul_assoc, ← mul_assoc,r,one_mul,mul_assoc,r,mul_one]

/-- For S with P*S = 0, the return equation (S*Sᴴ)*(K-1)*(S*Sᴴ) = K-1 holds exactly when S*Sᴴ = 1-P.
If in addition S*T = 1-P for some T, then K*S = S*(Sᴴ*K*S + (1 - Sᴴ*S)), the intertwinement of the
completed clock, is also equivalent to S*Sᴴ = 1-P. -/
private theorem neutral_tests (S : M) :
    (P*S = 0 ∧ (S*Sᴴ)*(K-1)*(S*Sᴴ) = K-1 ↔ S*Sᴴ = 1-P) ∧
    (P*S = 0 ∧ (∃ T : M, S*T = 1-P) ∧
      K*S = S*(Sᴴ*K*S + (1 - Sᴴ*S)) ↔ S*Sᴴ = 1-P) := by
  have d : K-1 = Matrix.diagonal ![-6,0,3] := by
    rw [K,← Matrix.diagonal_one,Matrix.diagonal_sub,Matrix.diagonal_injective.eq_iff]
    funext i
    fin_cases i <;> norm_num
  have u : (K-1)*(1-P) = K-1 ∧ (1-P)*(K-1) = K-1 := by
    rw [d,P,← Matrix.diagonal_one,Matrix.diagonal_sub,
      Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
    constructor <;> rw [Matrix.diagonal_injective.eq_iff] <;>
      funext i <;> fin_cases i <;> norm_num
  have ps (e : S*Sᴴ = 1-P) : P*S = 0 := by
    rw [← Matrix.mul_self_mul_conjTranspose_eq_zero,e,mul_sub,mul_one,P,
      Matrix.diagonal_mul_diagonal,sub_eq_zero,Matrix.diagonal_injective.eq_iff]
    funext i
    fin_cases i <;> norm_num
  have sat (p : P*S = 0) (q : (K-1)*(S*Sᴴ) = K-1) : S*Sᴴ = 1-P := by
    have z : P*(S*Sᴴ) = 0 := by rw [← mul_assoc,p,zero_mul]
    ext i j
    have t := congrFun (congrFun q i) j
    have a := congrFun (congrFun z i) j
    rw [d,Matrix.diagonal_mul] at t
    rw [P,Matrix.diagonal_mul] at a
    fin_cases i <;> fin_cases j <;> norm_num [P,Matrix.diagonal_apply,Matrix.one_apply] at a t ⊢ <;>
      assumption
  have f : K*S = S*(Sᴴ*K*S + (1 - Sᴴ*S)) ↔ (K-1)*S = S*Sᴴ*(K-1)*S := by
    simp only [mul_add,sub_mul,mul_sub,mul_assoc,one_mul,mul_one]
    rw [sub_eq_iff_eq_add]
    abel_nf
  rw [f]
  refine ⟨⟨?_,fun e => ⟨ps e,by rw [e,u.2,u.1]⟩⟩,⟨?_,fun e => ⟨ps e,⟨Sᴴ,e⟩,by rw [e,u.2]⟩⟩⟩
  · rintro ⟨p,h⟩
    exact sat p (support S (K-1) ![-6,0,3] d (by
      intro i j
      fin_cases i <;> fin_cases j <;> norm_num) h)
  · rintro ⟨p,⟨T,g⟩,z⟩
    have q : K-1 = S*Sᴴ*(K-1) := by
      simpa only [mul_assoc,g,u.1] using congrArg (·*T) z
    have dh : (K-1)ᴴ = K-1 := by
      rw [d,Matrix.diagonal_conjTranspose,Matrix.diagonal_injective.eq_iff]
      funext i
      fin_cases i <;> simp
    apply sat p
    simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,dh] using
      congrArg Matrix.conjTranspose q.symm

/-- For S with P*S = 0, the completed clock Sᴴ*K*S + (1 - Sᴴ*S) is intertwined with K by S and has
trace zero exactly when S*Sᴴ = 1-P. -/
private theorem trace_iff (S : M) :
    P*S = 0 ∧ K*S = S*(Sᴴ*K*S + (1 - Sᴴ*S)) ∧
      (Sᴴ*K*S + (1 - Sᴴ*S)).trace = 0 ↔ S*Sᴴ = 1-P := by
  let G := S*Sᴴ
  let D := K-1
  have d : D = Matrix.diagonal ![-6,0,3] := by
    rw [show D = K-1 from rfl,K,← Matrix.diagonal_one,Matrix.diagonal_sub,
      Matrix.diagonal_injective.eq_iff]
    funext i
    fin_cases i <;> norm_num
  have tr : (Sᴴ*K*S + (1 - Sᴴ*S)).trace = 3 + (D*G).trace := by
    rw [show Sᴴ*K*S + (1 - Sᴴ*S) = 1+Sᴴ*(D*S) by
      simp only [D,sub_mul,one_mul,mul_sub,mul_assoc]; abel,
      Matrix.trace_add,Matrix.trace_one,Fintype.card_fin,Matrix.trace_mul_comm Sᴴ,mul_assoc]
    norm_num [G]
  have f : K*S = S*(Sᴴ*K*S + (1 - Sᴴ*S)) ↔ D*S = G*D*S := by
    simp only [D,G,mul_add,sub_mul,mul_sub,mul_assoc,one_mul,mul_one]
    rw [sub_eq_iff_eq_add]
    abel_nf
  rw [f,tr]
  change _ ↔ G = 1-P
  constructor
  · rintro ⟨p,h,t⟩
    have m : P*G = 0 := by rw [show G = S*Sᴴ from rfl,← mul_assoc,p,zero_mul]
    have q : D*G = G*D*G := by simpa only [G,mul_assoc] using congrArg (·*Sᴴ) h
    have dh : Dᴴ = D := by
      rw [d,Matrix.diagonal_conjTranspose,Matrix.diagonal_injective.eq_iff]
      funext i; fin_cases i <;> simp
    have gh : Gᴴ = G := by simp [G]
    have c : D*G = G*D := by
      have r := congrArg Matrix.conjTranspose q
      rw [q]
      simpa only [Matrix.conjTranspose_mul,dh,gh,mul_assoc] using r.symm
    have diag : G = Matrix.diagonal ![G 0 0,0,G 2 2] := by
      ext i j
      have e := congrFun (congrFun c i) j
      have z := congrFun (congrFun m i) j
      rw [d,Matrix.diagonal_mul,Matrix.mul_diagonal] at e
      rw [P,Matrix.diagonal_mul] at z
      by_cases h : i = j
      · subst j
        fin_cases i <;> simp at z ⊢
        exact z
      rw [Matrix.diagonal_apply_ne _ h]
      by_contra n
      have eq := mul_right_cancel₀ n (e.trans (mul_comm _ _))
      fin_cases i <;> fin_cases j <;> first | exact h rfl | norm_num at eq
    rw [d,diag,Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal,Matrix.diagonal_injective.eq_iff] at q
    rw [d,diag,Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal,Fin.sum_univ_three] at t
    have a := congrFun q 0
    have b := congrFun q 2
    norm_num at a b t
    have u : G 0 0 = 1 := by
      have v : G 2 2 = 2*G 0 0-1 := by linear_combination t/3
      rw [v] at b
      rcases a with a|a
      · exact a
      norm_num [a] at b
    have v : G 2 2 = 1 := by linear_combination t/3+2*u
    rw [diag,u,v]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [P,Matrix.diagonal_apply,Matrix.one_apply]
  · intro e
    rw [e,d]
    refine ⟨?_,?_,?_⟩
    · change S*Sᴴ = 1-P at e
      rw [← Matrix.mul_self_mul_conjTranspose_eq_zero,e,mul_sub,mul_one,P,
        Matrix.diagonal_mul_diagonal,sub_eq_zero,Matrix.diagonal_injective.eq_iff]
      funext i
      fin_cases i <;> norm_num
    · rw [sub_mul,one_mul,P,Matrix.diagonal_mul_diagonal,
        show Matrix.diagonal (fun i => ![0,1,0] i * ![-6,0,3] i : Fin 3 → ℂ) = 0 by
          rw [← Matrix.diagonal_zero,Matrix.diagonal_injective.eq_iff]; funext i; fin_cases i <;> norm_num,
        sub_zero]
    · norm_num [P,mul_sub,Matrix.diagonal_mul_diagonal,Matrix.trace_sub,
        Matrix.trace_diagonal,Fin.sum_univ_three]

private theorem neutral_ranks (S : M) (e : S*Sᴴ = 1-P) :
    P.rank = 1 ∧ S.rank = 2 ∧ (1-Sᴴ*S).IsHermitian ∧
    IsIdempotentElem (1-Sᴴ*S) ∧ (1-Sᴴ*S).rank = 1 := by
  have dim (A : M) (p : A*A=A) : A.trace = (A.rank : ℂ) := by
    have r : IsIdempotentElem A.toLin' := by
      unfold IsIdempotentElem
      rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, p]
    rw [← Matrix.trace_toLin'_eq, ((LinearMap.isProj_range_iff_isIdempotentElem _).mpr r).trace, Matrix.rank, ← Matrix.toLin'_apply']
  have pp : P*P=P := by
    rw [P,Matrix.diagonal_mul_diagonal,Matrix.diagonal_injective.eq_iff]
    funext i; fin_cases i <;> norm_num
  have ps : P*S=0 := by
    rw [← Matrix.mul_self_mul_conjTranspose_eq_zero,e,mul_sub,mul_one,pp,sub_self]
  have q : Sᴴ*S*(Sᴴ*S) = Sᴴ*S := by
    rw [mul_assoc,← mul_assoc S Sᴴ, e,sub_mul,one_mul,ps,sub_zero]
  have r : (1-Sᴴ*S)*(1-Sᴴ*S) = 1-Sᴴ*S := by
    rw [sub_mul,one_mul,mul_sub,mul_one,q,sub_self,sub_zero]
  have t : P.trace = 1 := by norm_num [P,Matrix.trace_diagonal,Fin.sum_univ_three]
  have u : (Sᴴ*S).trace = 2 := by
    rw [Matrix.trace_mul_comm,e,Matrix.trace_sub,Matrix.trace_one,Fintype.card_fin,t]
    norm_num
  refine ⟨?_,?_,?_,r,?_⟩
  · exact_mod_cast (dim P pp).symm.trans t
  · rw [← Matrix.rank_conjTranspose_mul_self S]
    exact_mod_cast (dim _ q).symm.trans u
  · simp [Matrix.IsHermitian]
  · have w : (1-Sᴴ*S).trace = 1 := by
      rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, u]
      norm_num
    exact_mod_cast (dim _ r).symm.trans w

/-- For any reciprocal identification of the two triples, the same spectral
line fixes hypercharge, the pairing strengths and the scalar normalization. -/
def Statement (s : ℝ) : Prop :=
  (1/18 : ℂ) • (K * (K + 5) * (4-K)) = P ∧
  Y = (1/6 : ℂ) • (1 : M) - P ∧
  (∀ X : M, X * (Xᴴ * K * X) * Xᴴ = K ↔ Xᴴ * X = 1 ∧ X * Xᴴ = 1) ∧
  (∀ S : M, P * S = 0 ∧ (S*Sᴴ) * (K-1) * (S*Sᴴ) = K-1 ↔ S*Sᴴ = 1-P) ∧
  (∀ S : M, P*S = 0 ∧ (∃ T : M, S*T = 1-P) ∧
    K*S = S*(Sᴴ*K*S + (1 - Sᴴ*S)) ↔ S*Sᴴ = 1-P) ∧
  (∀ S : M, P*S = 0 ∧ K*S = S*(Sᴴ*K*S + (1 - Sᴴ*S)) ∧
    (Sᴴ*K*S + (1 - Sᴴ*S)).trace = 0 ↔ S*Sᴴ = 1-P) ∧
  (∀ S : M, S*Sᴴ = 1-P → P.rank = 1 ∧ S.rank = 2 ∧ (1-Sᴴ*S).IsHermitian ∧
    IsIdempotentElem (1-Sᴴ*S) ∧ (1-Sᴴ*S).rank = 1) ∧
  (∀ S : M, (L S)ᴴ * L S = (S*Sᴴ).trace • (1 : M) - S*Sᴴ) ∧
  (∀ S : M, (L S)ᴴ * L S = 1+P ↔ S*Sᴴ = 1-P) ∧
  (∀ S : M, S*Sᴴ = 1-P → Spectrum S ∧
    let A := L S ⊗ₖ I₅
    let J := A * (normal 1 ⊗ₖ I₅)
    Jᴴ * J = 1 ∧
    ∀ X : F, (X.PosSemidef ∧ (A * X)ᴴ * (A * X) = (s : ℂ) • (1 : F)) ↔
      X = normal s ⊗ₖ I₅) ∧
  ∀ U : M, U * (Uᴴ * K * U) * Uᴴ = K →
    let S := neutral U
    1 - S*Sᴴ = P ∧ 1 - Sᴴ*S = Uᴴ * P * U ∧
    Sᴴ*K*S + (1 - Sᴴ*S) = Uᴴ*K*U ∧
    (∀ X : M, (Xᴴ = X ∧ X.trace = 0 ∧ K*S = S*X) ↔ X = Uᴴ*K*U)

theorem proved {s : ℝ} (hs : 0 < s) : Statement s := by
  refine ⟨?_,?_,reciprocal,fun S => (neutral_tests S).1,
    fun S => (neutral_tests S).2,trace_iff,neutral_ranks,gram_general,gram_iff,?_,?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [K,P,Matrix.mul_apply,Fin.sum_univ_three,Matrix.diagonal_apply,Matrix.ofNat_apply]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [P,Y,Matrix.one_apply,Matrix.diagonal_apply]
  · intro S e
    have g := (gram_iff S).mpr e
    refine ⟨spectrum g,?_,polar g hs⟩
    simpa using ((polar g zero_lt_one (normal 1 ⊗ₖ I₅)).mpr rfl).2
  intro U back
  obtain ⟨l,r⟩ := (reciprocal U).mp back
  have p : (1-P)ᴴ = 1-P := by
    rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,P, Matrix.diagonal_conjTranspose]
    congr 2
    funext i
    fin_cases i <;> simp
  have q : (1-P)*(1-P) = 1-P := by
    rw [mul_sub,mul_one,sub_mul,one_mul]
    have pp : P*P=P := by
      rw [P,Matrix.diagonal_mul_diagonal]
      congr 1; funext i; fin_cases i <;> norm_num
    rw [pp,sub_self,sub_zero]
  have e : neutral U * (neutral U)ᴴ = 1-P := by
    rw [neutral,Matrix.conjTranspose_mul,p,← mul_assoc,mul_assoc _ U,r,mul_one,q]
  have f : 1 - (neutral U)ᴴ * neutral U = Uᴴ * P * U := by
    rw [neutral,Matrix.conjTranspose_mul,p,mul_assoc,← mul_assoc (1-P),q,sub_mul,
      one_mul,mul_sub,l,sub_sub_cancel, mul_assoc]
  refine ⟨by rw [e,sub_sub_cancel],f,?_,compensate U l r⟩
  rw [f,neutral,Matrix.conjTranspose_mul,p,mul_assoc, mul_assoc,
    mul_assoc Uᴴ,← mul_add, ← mul_assoc K, ← mul_assoc (1-P), ← add_mul]
  have d : (1-P)*(K*(1-P)) + P = K := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [K,P,Matrix.mul_apply,Fin.sum_univ_three,Matrix.diagonal_apply,Matrix.one_apply]
  rw [d, mul_assoc]

end
end Physics.Pairing

/-! ## The clock and the hypercharge restricted to the colour and weak centralizer -/
namespace Physics.Pairing
noncomputable section
open TwoClocks

/-- Six covectors modulo common translation. Differences are doubled roots. -/
def six : Fin 6 → Weight :=
  ![![0,0,0,0,0,-2,-2,0], ![1,1,1,-1,-1,-1,-1,1], ![1,1,1,1,1,-1,-1,1],
    ![0,0,0,0,0,0,0,0], ![0,0,0,0,0,0,-2,2], ![0,0,0,0,0,-2,0,2]]

def y6 (x : Weight) := (∑ i, Gauge.hypercharge i * x (i.castAdd 3)) / 2

/-- Product of the three orthogonal reflections matching the triples in order. -/
def exchange (x : Weight) : Weight :=
  let r (j : Fin 3) := six (j.castAdd 3) - six (j.natAdd 3)
  let h (j : Fin 3) := (∑ i, x i * r j i) / 4
  fun i => x i - ∑ j, h j * r j i

/-- The two Cartan values on all thirty differences, with the traces fixed. -/
structure Restriction : Prop where
  exhaust : ∀ x ∈ shell, (x 0 = x 1 ∧ x 1 = x 2 ∧ x 3 = x 4) ↔
    ∃ i j, x = six i - six j
  differences : ∀ i j : Fin 6, i ≠ j →
    let x := six i - six j
    x ∈ shell ∧ TwoClocks.K x = ![-5,1,4,0,0,0] i - ![-5,1,4,0,0,0] j ∧
    y6 x = ![1,-5,1,1,1,1] i - ![1,-5,1,1,1,1] j
  rotation : ∀ x ∈ shell, let y := exchange x
    TwoClocks.Lattice y ∧ (∑ i, y i ^ 2) = 8 ∧ exchange y = x ∧
    TwoClocks.K y = spare x 0 2 ∧ (TwoClocks.K y + TwoClocks.joint x) % 3 = 0 ∧
    electric y % 3 = electric x % 3
  read : K = Matrix.diagonal (fun i : Fin 3 => (TwoClocks.K (six (i.castAdd 3)) : ℂ)) ∧
    Y = Matrix.diagonal (fun i : Fin 3 => ((y6 (six (i.castAdd 3)) : ℂ)+1)/6)

theorem restriction : Restriction := by
  constructor
  · decide +kernel
  · decide +kernel
  · unfold TwoClocks.Lattice; decide +kernel
  · have k : ∀ i : Fin 3, TwoClocks.K (six (i.castAdd 3)) = ![-5,1,4] i := by decide +kernel
    have y : ∀ i : Fin 3, y6 (six (i.castAdd 3)) = ![0,-6,0] i := by decide +kernel
    rw [K,Y]
    constructor <;> rw [Matrix.diagonal_injective.eq_iff] <;>
      funext i <;> simp only [k,y] <;> fin_cases i <;> norm_num
end
end Physics.Pairing

namespace Physics.Pairing
noncomputable section
open scoped Matrix
open Clock (phase)
open Real (pi)
set_option maxHeartbeats 1400000
local notation "M" => Matrix (Fin 3) (Fin 3) ℂ

def tau := 2*pi/9
def timed (t : ℝ) : M := Matrix.diagonal ![phase (-5*t),phase t,phase (4*t)]

private theorem plus (x y : ℝ) : phase (x+y) = phase x * phase y := by
  simp [phase,add_mul,Complex.exp_add]

/-- Two samples extract the neutral part of every matrix. -/
def Extraction : Prop := ∀ U : M,
    phase (4*tau) ≠ phase tau ∧
    (phase (4*tau)-phase tau)⁻¹ • (timed tau*U - phase tau • U) = neutral U

private theorem extraction : Extraction := by
  intro U
  have d : phase (4*tau) ≠ phase tau := by
    rw [show 4*tau = 2*pi/3 + tau by unfold tau; ring,plus]
    intro e
    have r := mul_right_cancel₀ (show phase tau ≠ 0 by exact Complex.exp_ne_zero _) (e.trans (one_mul _).symm)
    have j := congrArg Complex.im r
    rw [phase,Complex.exp_ofReal_mul_I_im,Complex.one_im] at j
    exact (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos]) : 0 < Real.sin (2*pi/3)).ne' j
  have q : phase (4*tau) = phase (-5*tau) := by
    rw [show 4*tau = 2*pi + (-5*tau) by unfold tau; ring,plus,
      show phase (2*pi) = 1 by simp [phase,Complex.exp_two_pi_mul_I],one_mul]
  have dm : timed tau = phase tau • (1 : M) + (phase (4*tau) - phase tau) • (1-P) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [timed,P,q]
  refine ⟨d,?_⟩
  rw [dm,add_mul,smul_mul_assoc,smul_mul_assoc,one_mul,add_sub_cancel_left,
    inv_smul_smul₀ (sub_ne_zero.mpr d),neutral]

abbrev Six := Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ
def E (S : M) : Six := Matrix.fromBlocks 0 S 0 0
def br (X Y : Six) := X*Y-Y*X

private theorem bracket (S : M) : br (br (E S) (E S)ᴴ) (E S) = (2:ℂ) • E S ↔ S*Sᴴ*S = S := by
  simp [br,E,Matrix.fromBlocks_multiply,Matrix.fromBlocks_conjTranspose,sub_eq_add_neg,
    Matrix.fromBlocks_neg,Matrix.fromBlocks_add,Matrix.mul_assoc,two_smul,Matrix.fromBlocks_inj]
  constructor
  · intro h
    apply_fun (fun X : M => (1/2 : ℂ) • X) at h
    simpa [← two_smul ℂ,smul_smul] using h
  · intro h
    rw [h]

/-- Neutrality and full image make the partial isometry criterion exact. -/
private theorem onto (S : M) (h : P*S=0) (r : ∃ T : M, S*T=1-P) :
    S*Sᴴ*S = S ↔ S*Sᴴ = 1-P := by
  obtain ⟨T,e⟩ := r
  have f : Sᴴ*P=0 := by
    have p : Pᴴ=P := by simp [P]; intro i; fin_cases i <;> simp
    simpa [p] using congrArg Matrix.conjTranspose h
  constructor
  · intro a
    have b := congrArg (· * T) a
    rwa [mul_assoc _ S T,e,mul_sub,mul_one,mul_assoc _ Sᴴ P,f,mul_zero,sub_zero] at b
  intro a
  rw [a,sub_mul,one_mul,h,sub_zero]

def move (d : Fin 3 → ℂ) (S : M) : Matrix (Fin 3 × Fin 3) (Fin 3) ℂ :=
  fun ji k => d ji.1 * L S ji k

/-- The compression is independent of the chosen neutral identification. -/
def Compression : Prop := ∀ S : M, S*Sᴴ=1-P → ∀ d : Fin 3 → ℂ,
    (L S)ᴴ * move d S = Matrix.diagonal ![d 1,d 0+d 2,d 1]

private theorem compression : Compression := by
  intro S h d
  have t : (Sᵀ)ᴴ * Sᵀ = (1-P)ᵀ := (Matrix.transpose_mul _ _).symm.trans (congrArg Matrix.transpose h)
  have g : (L S)ᴴ * move d S = ∑ i, d i • ((Sᵀ * alt i)ᴴ * (Sᵀ * alt i)) := by
    ext i j
    rw [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.sum_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    simp only [move,L,Matrix.conjTranspose_apply]
    ring
  rw [g]
  simp_rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ (Sᵀ)ᴴ, t]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Fin.sum_univ_three,Matrix.mul_apply,alt,Matrix.one_apply,P,Matrix.diagonal_apply]

private theorem rate (t : ℝ) : ‖(phase (-5*t)-phase (4*t))/2‖^2 = Real.sin (9*t/2)^2 := by
  have q : (phase (-5*t)-phase (4*t))/2 =
      phase (-t/2)*(-Complex.I * Real.sin (9*t/2)) := by
    rw [show -5*t = -t/2 + -(9*t/2) by ring,show 4*t = -t/2 + 9*t/2 by ring, plus,plus]
    simp only [phase,Complex.exp_ofReal_mul_I,Real.cos_neg,Real.sin_neg]
    rw [Complex.ofReal_neg]
    ring
  rw [q,norm_mul,norm_mul,norm_neg,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,
    show ‖phase (-t/2)‖ = 1 from Complex.norm_exp_ofReal_mul_I _,one_mul,one_mul,sq_abs]

section
set_option maxHeartbeats 430000
open scoped Kronecker
open Matrix
local notation "V" => Fin 3 × Fin 3 → ℂ

def leg (S : M) (r q : Fin 3) : V :=
  fun a => if a.1 = r then Sᴴ a.2 q else 0

def outputGram (S : M) := (L S)ᴴᵀ * (L S)ᵀ

def completedClock (S : M) := Sᴴ * K * S + (1 - Sᴴ * S)

/-- The two independent output legs of the frequency-one column. -/
def TwoChannels : Prop := ∀ S : M, S*Sᴴ=1-P →
  let u := leg S 2 0
  let v := leg S 0 2
  let G := outputGram S
  let D := K ⊗ₖ (1:M)
  let H := D + (1:M) ⊗ₖ completedClock S
  star u ⬝ᵥ u = 1 ∧ star v ⬝ᵥ v = 1 ∧ star u ⬝ᵥ v = 0 ∧
  G *ᵥ (u+v) = 0 ∧ G *ᵥ (u-v) = (2:ℂ) • (u-v) ∧
  D *ᵥ u = (4:ℂ) • u ∧ D *ᵥ v = (-5:ℂ) • v ∧
  H *ᵥ u = -u ∧ H *ᵥ v = -v ∧
  ∀ t : ℝ, let c := (phase (4*t) - phase (-5*t))/2
    (1/2:ℂ) • (G *ᵥ ((timed t ⊗ₖ (1:M)) *ᵥ (u+v))) = c • (u-v) ∧
    ‖c‖^2 = Real.sin (9*t/2)^2 ∧ G *ᵥ (phase (-t) • (u+v)) = 0

private theorem twoChannels : TwoChannels := by
  intro S h u v G D H
  have row (q : Fin 3) (e : q ≠ 1) (a : Fin 3) :
      (∑ i, S a i * Sᴴ i q) = if a=q then 1 else 0 := by
    rw [← Matrix.mul_apply,h]
    fin_cases q <;> norm_num at e <;> fin_cases a <;> norm_num [P]
  have unit (r q : Fin 3) (e : q ≠ 1) : star (leg S r q) ⬝ᵥ leg S r q = 1 := by
    simp [leg,dotProduct,Fintype.sum_prod_type,mul_ite]
    simpa using row q e q
  have read (r q : Fin 3) (e : q ≠ 1) (k : Fin 3) :
      ((L S)ᵀ *ᵥ leg S r q) k = alt r q k := by
    simp only [mulVec,dotProduct,transpose_apply,Fintype.sum_prod_type,leg]
    simp only [mul_ite,mul_zero,Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',
      Finset.mem_univ,ite_true,L,mul_apply,transpose_apply]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [mul_right_comm (S _ _) (alt _ _ _),← Finset.sum_mul,row q e]
    simp [ite_mul]
  have back : (L S)ᴴᵀ.col 1 = u-v := by
    ext ⟨r,i⟩
    fin_cases r <;> simp [u,v,leg,L,col,alt,mul_apply,Fin.sum_univ_three]
  have gu : G *ᵥ u = u-v := by
    have m : (L S)ᵀ *ᵥ u = Pi.single 1 1 := by
      funext k
      rw [read 2 0 (by decide)]
      fin_cases k <;> simp [alt]
    unfold G
    rw [outputGram,← mulVec_mulVec,m,mulVec_single_one,back]
  have gv : G *ᵥ v = -(u-v) := by
    have m : (L S)ᵀ *ᵥ v = -Pi.single 1 1 := by
      funext k
      rw [read 0 2 (by decide)]
      fin_cases k <;> simp [alt]
    unfold G
    rw [outputGram,← mulVec_mulVec,m,mulVec_neg,mulVec_single_one,back]
  have act (d : Fin 3 → ℂ) (r q) :
      (diagonal d ⊗ₖ (1:M)) *ᵥ leg S r q = d r • leg S r q := by
    funext ⟨a,b⟩
    simp [mulVec,dotProduct,Fintype.sum_prod_type,leg,Matrix.one_apply,diagonal_apply,ite_mul,
      mul_ite,smul_eq_mul]
    split <;> simp [*]
  have comp (r q : Fin 3) (e : q ≠ 1) :
      ((1:M) ⊗ₖ completedClock S) *ᵥ leg S r q = K q q • leg S r q := by
    have c (i) : (completedClock S * Sᴴ) i q = K q q * Sᴴ i q := by
      rw [completedClock,add_mul,sub_mul,one_mul,mul_assoc _ S Sᴴ,mul_assoc _ S Sᴴ,h]
      fin_cases q <;> norm_num at e <;> norm_num [mul_apply,K,P,Fin.sum_univ_three,mul_comm]
    funext ⟨a,b⟩
    simp [mulVec,dotProduct,Fintype.sum_prod_type,leg,Matrix.one_apply,ite_mul,mul_ite,
      smul_eq_mul]
    split
    · simpa [Matrix.mul_apply] using c b
    · rfl
  have du : D *ᵥ u = (4:ℂ) • u := act ![-5,1,4] 2 0
  have dv : D *ᵥ v = (-5:ℂ) • v := act ![-5,1,4] 0 2
  have dark : G *ᵥ (u+v) = 0 := by rw [mulVec_add,gu,gv,add_neg_cancel]
  refine ⟨unit 2 0 (by decide),unit 0 2 (by decide),?_,dark,?_,du,dv,?_,?_,?_⟩
  · simp [u,v,leg,dotProduct,Fintype.sum_prod_type,mul_ite]
  · rw [mulVec_sub,gu,gv,sub_neg_eq_add,two_smul]
  · unfold H
    rw [add_mulVec,du]
    change _ + _ *ᵥ leg S 2 0 = _
    rw [comp _ _ (by decide),show K 0 0 = -5 from rfl]
    unfold u
    module
  · unfold H
    rw [add_mulVec,dv]
    change _ + _ *ᵥ leg S 0 2 = _
    rw [comp _ _ (by decide),show K 2 2 = 4 from rfl]
    unfold v
    module
  intro t c
  refine ⟨?_,?_,by rw [mulVec_smul,dark,smul_zero]⟩
  · have a : (timed t ⊗ₖ (1:M)) *ᵥ u = phase (4*t) • u := act ![phase (-5*t),phase t,phase (4*t)] 2 0
    have b : (timed t ⊗ₖ (1:M)) *ᵥ v = phase (-5*t) • v := act ![phase (-5*t),phase t,phase (4*t)] 0 2
    rw [mulVec_add,a,b,mulVec_add,mulVec_smul,mulVec_smul,gu,gv]
    unfold c
    module
  · rw [show c = -((phase (-5*t)-phase (4*t))/2) by unfold c;ring,norm_neg,rate]
end

open TwoClocks
set_option maxHeartbeats 4800000

/-- The doubled root between clock family a and mode i of the three, written as a difference of two
covectors of `six`. -/
def root (a i : Fin 3) : Weight := six (a.castAdd 3) - six (i.natAdd 3)

def partner (a i : Fin 3) (x : Weight) : Weight := -(root a i + x)

def transported (i j : Fin 3) (x : Weight) : Weight :=
  let r := fun a : Fin 3 => root a (![i,-i-j,j] a)
  fun k => x k - ∑ a, ((∑ b, x b * r a b) / 4) * r a k

def simpleWeights (y : Weight) :=
  ((y 0-y 1)/2,(y 1-y 2)/2,(y 3-y 4)/2)

/-- Two colour weights, weak weight, then 6Y and 3Q in the fixed and
transported presentations. -/
def outcome (i j : Fin 3) (y : Weight) :=
  (simpleWeights y, y6 y, electric y, y6 (transported i j y), electric (transported i j y))

def pairs (i j : Fin 3) :=
  (shell.filter fun x => decide (TwoClocks.K x % 3 = 1 ∧
    (∑ m, partner 0 i x m ^ 2) = 8 ∧ (∑ m, partner 2 j x m ^ 2) = 8)).map fun x =>
      (x,partner 0 i x,partner 2 j x)

/-- There are six ordered pairs of distinct modes among the three. Evaluate the transported charge
using the exchange for each matching. -/
def Inventory : Prop := ∀ i j : Fin 3, i ≠ j →
    let p := pairs i j
    let time := fun x => TwoClocks.K x + TwoClocks.K (transported i j x)
    (p.map (fun t => time t.2.1)).Perm [-1,-1,-1,0,0] ∧
    (∀ t ∈ p, time t.2.1 = time t.2.2 ∧
      y6 (transported i j t.2.1) = -5*time t.2.1 - 3 ∧ y6 (transported i j t.2.2) = -5*time t.2.2 - 3 ∧
      TwoClocks.joint t.2.1 % 3 = 1 - time t.2.1 ∧ TwoClocks.joint t.2.2 % 3 = 1 - time t.2.2 ∧
      TwoClocks.K t.1 = 1 ∧ TwoClocks.K t.2.1 = 4 ∧
      TwoClocks.K t.2.2 = -5 ∧ Lattice t.2.1 ∧ Lattice t.2.2 ∧
      simpleWeights (transported i j t.2.1) = simpleWeights t.2.1 ∧
      outcome i j t.2.1 = outcome i j t.2.2) ∧
    let w := p.map (fun t => outcome i j t.2.1)
    w.length = 5 ∧ w.count ((-1,0,0),2,1,2,1) = 1 ∧
    w.count ((1,-1,0),2,1,2,1) = 1 ∧ w.count ((0,1,0),2,1,2,1) = 1 ∧
    w.count ((0,0,-1),3,0,-3,-3) = 1 ∧ w.count ((0,0,1),3,3,-3,0) = 1

set_option maxHeartbeats 15000000 in
private theorem inventory : Inventory := by
  unfold Inventory TwoClocks.Lattice
  decide +kernel

structure ExchangeFacts : Prop where
  extraction : Extraction
  bracket : ∀ S : M, br (br (E S) (E S)ᴴ) (E S) = (2:ℂ) • E S ↔ S*Sᴴ*S = S
  plane : ∀ S : M, P*S=0 → (∃ T : M, S*T=1-P) →
    (br (br (E S) (E S)ᴴ) (E S) = (2:ℂ) • E S ↔ S*Sᴴ = 1-P)
  compression : Compression
  channels : TwoChannels
  inventory : Inventory

theorem exchanges : ExchangeFacts :=
  ⟨extraction,bracket,fun S h r => (bracket S).trans (onto S h r),compression,twoChannels,inventory⟩

end
end Physics.Pairing
