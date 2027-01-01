module

public import Physics.Cascade.Pairing

@[expose] public section

namespace Physics.Transfer
noncomputable section
open Pairing
set_option maxHeartbeats 2000000
open scoped Matrix Kronecker
open Complex (I)
local notation "M" => Matrix (Fin 3) (Fin 3) ℂ

/-- The clock `K` acting for a time `t` on the first triple. -/
def turn (t : ℝ) : M := Matrix.diagonal fun j => Complex.exp (t * K j j * I)

/-- The 15 inputs, the 45 outputs and the 21 zero directions of `Pairing.skew`. -/
abbrev Coordinate := Pairing.Addr
local notation "N" => Matrix Coordinate Coordinate ℂ

/-- The clock on the 81 coordinates: input `k` and output `(j,i)` carry the phases of levels
`k` and `j`, and the 21 zero directions have arbitrary frequencies `r`. -/
def clock (r : Fin 21 → ℝ) (t : ℝ) : N :=
  Matrix.diagonal (Sum.elim (fun k => turn t k.1 k.1)
    (Sum.elim (fun j => turn t j.1.1 j.1.1) fun n => Complex.exp (t * r n * I)))

/-- The Gram matrix of the pairing. Its eigenvalues are 0, 1 and 2 when S is `neutral U` with U
unitary (`Pairing.Spectrum`). -/
def strength (S : M) : N := (skew S)ᴴ * skew S
/-- This polynomial in `strength S` is the projection on its eigenvalue 0 when 0, 1 and 2 are its
only eigenvalues. -/
def zero (S : M) : N := (1/2 : ℂ) • ((strength S - 1) * (strength S - 2))
/-- This polynomial in `strength S` is the projection on its eigenvalue 2 when 0, 1 and 2 are its
only eigenvalues. -/
def two (S : M) : N := (1/2 : ℂ) • (strength S * (strength S - 1))

/-- One weight for each level of the inputs and of the outputs, and any on the rest. -/
def lev (x y : Fin 3 → ℂ) (z : Fin 21 → ℂ) : N :=
  Matrix.fromBlocks (Matrix.diagonal fun k => x k.1) 0 0
    (Matrix.diagonal (Sum.elim (fun j => y j.1.1) z))
/-- The conjugate contraction as an operator from the inputs to the outputs. -/
def B (U : M) : N := Matrix.fromBlocks 0 0 ((extended (neutral U)).map star) 0

private theorem lev_mul (x y x' y' : Fin 3 → ℂ) (z z' : Fin 21 → ℂ) :
    lev x y z * lev x' y' z' = lev (x*x') (y*y') (z*z') := by
  simp only [lev,Matrix.fromBlocks_multiply,Matrix.diagonal_mul_diagonal,Matrix.mul_zero,
    Matrix.zero_mul,add_zero,zero_add]
  congr 2
  funext s; rcases s with s | s <;> rfl

private theorem lev_star (x y : Fin 3 → ℂ) (z : Fin 21 → ℂ) :
    (lev x y z)ᴴ = lev (star x) (star y) (star z) := by
  simp only [lev,Matrix.fromBlocks_conjTranspose,Matrix.diagonal_conjTranspose,
    Matrix.conjTranspose_zero]
  congr 2
  funext s; rcases s with s | s <;> rfl

/-- The contraction of a neutral exchange, written out. -/
private theorem table (U : M) (j i k : Fin 3) : L (neutral U) (j,i) k =
    (![![0,-U 2 i,0],![U 2 i,0,-U 0 i],![0,U 0 i,0]] : Fin 3 → Fin 3 → ℂ) j k := by
  fin_cases j <;> fin_cases k <;>
    simp [L,neutral,P,alt,Matrix.mul_apply,Fin.sum_univ_three,Matrix.sub_mul,Matrix.diagonal_apply]

/-- Gram matrix of the contraction with a weight on each output level. -/
private theorem weigh {U : M} (u : U * Uᴴ = 1) (x y : Fin 3 → ℂ) (z : Fin 21 → ℂ) :
    (B U)ᴴ * (lev x y z * B U) = lev ![y 1, y 0 + y 2, y 1] 0 0 := by
  have h (m m' : Fin 3) := congrFun (congrFun u m) m'
  simp only [Matrix.mul_apply,Fin.sum_univ_three,Matrix.conjTranspose_apply] at h
  have a := h 0 0; have b := h 0 2; have c := h 2 0; have d := h 2 2
  simp at a b c d
  simp only [B,lev,Matrix.fromBlocks_conjTranspose,Matrix.fromBlocks_multiply,Matrix.mul_zero,
    Matrix.zero_mul,add_zero,zero_add,Matrix.conjTranspose_zero]
  congr 1
  · ext ⟨k,v⟩ ⟨k',v'⟩
    rw [Matrix.mul_apply,Fintype.sum_sum_type,Fintype.sum_prod_type]
    by_cases e : v = v'
    · subst e
      simp only [Matrix.diagonal_mul,Matrix.conjTranspose_apply,Matrix.map_apply,extended,
        Matrix.kroneckerMap_apply,Fintype.sum_prod_type,Fin.sum_univ_three,table,
        Matrix.diagonal_apply,Prod.mk.injEq]
      fin_cases k <;> fin_cases k' <;> simp [Matrix.one_apply]
      · linear_combination y 1 * d
      · linear_combination (-y 1) * c
      · linear_combination y 0 * d + y 2 * a
      · linear_combination (-y 1) * b
      · linear_combination y 1 * a
    · rw [Matrix.diagonal_apply_ne _ (by simp [e])]
      simp [Matrix.diagonal_mul,extended,Matrix.kroneckerMap_apply,Matrix.one_apply,e]
  · ext (s | s) (s' | s') <;> simp [Matrix.diagonal_apply]

/-- The inputs of level 1, all inputs, and the sign separating the outputs of level -5 and 4. -/
def p : N := lev ![0,1,0] 0 0
def q : N := lev 1 0 0
def J : N := lev 0 ![1,0,-1] 0

/-- Input level 1 feeds the output levels -5 and 4, the other two inputs feed level 1. -/
private theorem split (U : M) (x y : Fin 3 → ℂ) (z : Fin 21 → ℂ) :
    lev x y z * B U = y 1 • (B U * (q - p)) + ((y 0 + y 2)/2) • (B U * p) +
      ((y 0 - y 2)/2) • (J * (B U * p)) := by
  ext (⟨⟨j,i⟩,v⟩ | s) (⟨k,v'⟩ | s') <;>
    simp only [B,q,p,J,lev,Matrix.mul_sub,Matrix.fromBlocks_multiply,Matrix.add_apply,
      Matrix.sub_apply,Matrix.smul_apply,Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂]
  · simp
  · simp
  · rcases s with ⟨⟨j,i⟩,v⟩ | s
    · simp only [Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.mul_zero,Matrix.zero_mul,
        Matrix.add_apply,Matrix.zero_apply,Matrix.map_apply,
        extended,Matrix.kroneckerMap_apply,table,Sum.elim_inl,smul_eq_mul]
      fin_cases j <;> fin_cases k <;> simp <;> ring
    · simp [extended]
  · simp

private theorem relations {U : M} (u : U * Uᴴ = 1) :
    p * p = p ∧ q * p = p ∧ p * q = p ∧ q * q = q ∧ pᴴ = p ∧ qᴴ = q ∧ Jᴴ = J ∧ q * J = 0 ∧
    B U * q = B U ∧ q * B U = 0 ∧ (B U)ᴴ * B U = q + p ∧
    (B U)ᴴ * (J * B U) = 0 ∧ (B U)ᴴ * (J * (J * B U)) = (2:ℂ) • p := by
  have w := weigh u
  have z : lev 0 0 0 = 0 := by ext (s | s | s) (s' | s' | s') <;> simp [lev,Matrix.diagonal_apply]
  have o : lev 1 1 1 = 1 := by
    ext (s | s | s) (s' | s' | s') <;> simp [lev,Matrix.diagonal_apply,Matrix.one_apply]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [p,lev_mul]; congr 1 <;> funext i <;> fin_cases i <;> simp
  · rw [p,q,lev_mul]; simp
  · rw [p,q,lev_mul]; simp
  · rw [q,lev_mul]; simp
  · rw [p,lev_star]; congr 1 <;> funext i <;> fin_cases i <;> simp
  · rw [q,lev_star]; simp
  · rw [J,lev_star]; congr 1 <;> funext i <;> fin_cases i <;> simp
  · rw [q,J,lev_mul]; simp [z]
  · simp [B,q,lev,Matrix.fromBlocks_multiply]
  · have h := split U 0 0 0
    simpa [z,q,lev,B,Matrix.fromBlocks_multiply] using h
  · have h := w 1 1 1
    rw [o,Matrix.one_mul] at h
    rw [h,q,p]
    ext (⟨k,v⟩ | s | s) (⟨k',v'⟩ | s' | s') <;>
      simp [lev,Matrix.diagonal_apply,Matrix.one_apply]
    fin_cases k <;> split_ifs <;> norm_num
  · rw [J,w]
    convert z using 2
    funext k; fin_cases k <;> simp
  · rw [← Matrix.mul_assoc J,J,lev_mul,w,p]
    ext (⟨k,v⟩ | s | s) (⟨k',v'⟩ | s' | s') <;> simp [lev,Matrix.diagonal_apply]
    fin_cases k <;> simp
    norm_num

/-- The moving states as images of the inputs of level 1, the projection on strength 0 and the
projection on the moving states. -/
def W (U : M) : N := J * (B U * p)
def Z (U : M) : N := 1 - q - B U * (q - (1/2:ℂ) • p) * (B U)ᴴ
def F (U : M) : N := (1/2:ℂ) • (W U * (W U)ᴴ)

private theorem algebra {U : M} (u : U * Uᴴ = 1) :
    let G := strength (neutral U)
    G * (G * G) = (3:ℂ) • (G * G) - (2:ℂ) • G ∧ G = q + p + B U * (B U)ᴴ ∧
    zero (neutral U) = Z U ∧
    two (neutral U) = p + (1/2:ℂ) • (B U * p * (B U)ᴴ) ∧
    (W U)ᴴ * W U = (2:ℂ) • p ∧ W U * p = W U ∧ Z U * W U = W U ∧ Z U * B U = 0 ∧ Z U * q = 0 ∧
    Z U * Z U = Z U ∧ (Z U)ᴴ = Z U := by
  obtain ⟨pp,qp,pq,qq,ph,qh,jh,qj,bq,qb,g,j1,j2⟩ := relations u
  have f {a b c : N} (h : a * b = c) (x : N) : a * (b * x) = c * x := by rw [← Matrix.mul_assoc,h]
  have qb' : (B U)ᴴ * q = 0 := by simpa [qh] using congrArg Matrix.conjTranspose qb
  have s : strength (neutral U) = q + p + B U * (B U)ᴴ := by
    have h := congrArg Matrix.transpose g
    rw [show (q + p)ᵀ = q + p by simp [q,p,lev,Matrix.fromBlocks_transpose]] at h
    rw [← h,strength,skew]
    simp only [B,Matrix.fromBlocks_transpose,Matrix.fromBlocks_conjTranspose,
      Matrix.fromBlocks_multiply,Matrix.fromBlocks_add]
    congr 1 <;> simp <;> congr 1 <;> ext <;> simp
  have two' : (2 : N) = (2:ℂ) • 1 := by rw [two_smul,one_add_one_eq_two]
  have pb : p * B U = 0 := by rw [← pq,Matrix.mul_assoc,qb,Matrix.mul_zero]
  have pb' : (B U)ᴴ * p = 0 := by simpa [ph] using congrArg Matrix.conjTranspose pb
  have bq' : q * (B U)ᴴ = (B U)ᴴ := by simpa [qh] using congrArg Matrix.conjTranspose bq
  have z0 : zero (neutral U) = Z U := by
    rw [zero,s,two',Z]
    simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,
      Matrix.one_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc,pp,qp,pq,qq,f pb,f qb,pb',qb',
      bq',f g,Matrix.mul_zero,Matrix.zero_mul]
    module
  have t0 : two (neutral U) = p + (1/2:ℂ) • (B U * p * (B U)ᴴ) := by
    rw [two,s]
    simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_sub,Matrix.mul_one,
      Matrix.mul_assoc,pp,qp,pq,qq,f pb,f qb,pb',qb',bq',f g,Matrix.mul_zero,Matrix.zero_mul]
    module
  have zq : Z U * q = 0 := by
    simp only [Z,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,qq,qb',Matrix.mul_zero]
    simp
  have zb : Z U * B U = 0 := by
    simp only [Z,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,qb,g,Matrix.mul_add,Matrix.mul_sub,
      Matrix.mul_smul,Matrix.smul_mul,pq,pp,bq]
    module
  refine ⟨?_,s,z0,t0,?_,?_,?_,zb,zq,?_,?_⟩
  · rw [s]
    simp only [Matrix.mul_add,Matrix.add_mul,
      Matrix.mul_assoc,pp,qp,pq,qq,f pp,f qp,f pb,f qb,pb',qb',bq',f g,Matrix.mul_zero,Matrix.zero_mul]
    module
  · simp only [W,Matrix.conjTranspose_mul,ph,jh,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc J (B U),← Matrix.mul_assoc J (J * B U),f j2,Matrix.smul_mul,pp,
      Matrix.mul_smul,pp]
  · simp only [W,Matrix.mul_assoc,pp]
  · rw [W,Z,Matrix.sub_mul,Matrix.sub_mul,Matrix.one_mul,f qj,Matrix.mul_assoc _ (B U)ᴴ,
      ← Matrix.mul_assoc J,f j1]
    simp
  · nth_rw 2 [Z]
    simp only [Matrix.mul_sub,Matrix.mul_one,zq,← Matrix.mul_assoc,zb,Matrix.zero_mul,sub_zero]
  · simp [Z,ph,qh,Matrix.mul_assoc]

theorem idem_rank {f : N} (h : IsIdempotentElem f) : (f.rank : ℂ) = f.trace := by
  have e : IsIdempotentElem f.mulVecLin := by
    rw [IsIdempotentElem,Module.End.mul_eq_comp,← Matrix.mulVecLin_mul,h]
  rw [Matrix.rank,← (LinearMap.IsIdempotentElem.isProj_range _ e).trace]
  exact Matrix.trace_toLin'_eq f

/-- The law for any phases `y` on the levels and any phases on the 21 zero directions. -/
private theorem law {U : M} (u : U * Uᴴ = 1) {y : Fin 3 → ℂ} {ρ : Fin 21 → ℂ}
    (c : (lev y y ρ)ᴴ * lev y y ρ = 1) :
    let C := lev y y ρ
    let β := (star (y 0) - star (y 2))/2
    Z U * Cᴴ * two (neutral U) * C * Z U = (β * star β) • F U ∧
    Z U * Cᴴ * Z U * C * Z U = Z U - (β * star β) • F U ∧
    strength (neutral U) * C * (Z U - F U) = 0 := by
  intro C β
  obtain ⟨pp,qp,pq,qq,ph,qh,jh,qj,bq,qb,g,j1,j2⟩ := relations u
  obtain ⟨-,s,-,t0,ww,wp,zw,zb,zq,zz,zh⟩ := algebra u
  have f {a b c : N} (h : a * b = c) (x : N) : a * (b * x) = c * x := by rw [← Matrix.mul_assoc,h]
  have d : Z U * (Cᴴ * B U) = β • W U := by
    rw [lev_star,split]
    simp only [Matrix.mul_add,Matrix.mul_smul,f zb,Matrix.zero_mul,smul_zero,zero_add]
    rw [show J * (B U * p) = W U from rfl,zw]
    rfl
  have d' : (B U)ᴴ * (C * Z U) = star β • (W U)ᴴ := by
    simpa [zh,Matrix.mul_assoc] using congrArg Matrix.conjTranspose d
  have k : Cᴴ * q = q * Cᴴ := by
    simp only [C,q,lev_star,lev_mul,mul_comm]
  have wq : W U * q = W U := by rw [← wp,Matrix.mul_assoc,pq]
  have e : Z U * (Cᴴ * q) = 0 := by rw [k,f zq,Matrix.zero_mul]
  have e' : Z U * (Cᴴ * p) = 0 := by rw [← qp,← Matrix.mul_assoc Cᴴ,f e,Matrix.zero_mul]
  refine ⟨?_,?_,?_⟩
  · rw [t0]
    simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc,d']
    rw [← Matrix.mul_assoc Cᴴ p,f e',← Matrix.mul_assoc Cᴴ (B U),f d]
    simp only [Matrix.zero_mul,Matrix.smul_mul,f wp,F]
    module
  · nth_rw 2 [Z]
    simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc,d',
      Matrix.one_mul]
    rw [f c,Matrix.one_mul,zz,← Matrix.mul_assoc Cᴴ q,f e,← Matrix.mul_assoc Cᴴ (B U),f d,
      ← Matrix.mul_assoc Cᴴ (B U),f d]
    simp only [Matrix.zero_mul,Matrix.smul_mul,f wp,f wq,F]
    module
  · have wb : (W U)ᴴ * B U = 0 := by simp [W,jh,Matrix.mul_assoc,j1]
    have wj : (W U)ᴴ * q = 0 := by
      have h : J * q = 0 := by simpa [jh,qh] using congrArg Matrix.conjTranspose qj
      simp [W,jh,Matrix.mul_assoc,h]
    have fw : F U * W U = W U := by
      simp only [F,Matrix.smul_mul,Matrix.mul_assoc,ww,Matrix.mul_smul,wp]; module
    have fb : F U * B U = 0 := by simp [F,Matrix.mul_assoc,wb]
    have fq : F U * q = 0 := by simp [F,Matrix.mul_assoc,wj]
    have l : (Z U - F U) * (Cᴴ * B U) = 0 := by
      rw [Matrix.sub_mul,d,lev_star,split]
      simp only [Matrix.mul_add,Matrix.mul_smul,f fb,Matrix.zero_mul,smul_zero,zero_add]
      rw [show J * (B U * p) = W U from rfl,fw]
      exact sub_self _
    have l' : (Z U - F U) * (Cᴴ * q) = 0 := by
      rw [k,← Matrix.mul_assoc,Matrix.sub_mul,zq,fq,sub_self,Matrix.zero_mul]
    have h : (Z U - F U) * (Cᴴ * strength (neutral U)) = 0 := by
      rw [s,← qp]
      simp only [Matrix.mul_add]
      rw [← Matrix.mul_assoc Cᴴ q p,← Matrix.mul_assoc Cᴴ (B U),f l',f l,l']
      simp
    simpa [zh,F,strength,Matrix.mul_assoc] using congrArg Matrix.conjTranspose h

def phase (t : ℝ) (j : Fin 3) : ℂ := Complex.exp (t * K j j * I)

private theorem phase_star (t : ℝ) (j : Fin 3) :
    star (phase t j) = Complex.exp (-(t * K j j * I)) := by
  fin_cases j <;> simp [phase,K,← Complex.exp_conj,Complex.conj_ofNat]

private theorem unit (t : ℝ) (j : Fin 3) : star (phase t j) * phase t j = 1 := by
  rw [phase_star,phase,← Complex.exp_add]; simp

private theorem clock_lev (r : Fin 21 → ℝ) (t : ℝ) :
    clock r t = lev (phase t) (phase t) fun n => Complex.exp (t * r n * I) := by
  rw [lev,Matrix.fromBlocks_diagonal,clock]
  simp [turn,phase]

private theorem clock_unit (r : Fin 21 → ℝ) (t : ℝ) : (clock r t)ᴴ * clock r t = 1 := by
  rw [clock_lev,lev_star,lev_mul,lev,Matrix.fromBlocks_diagonal,← Matrix.diagonal_one]
  congr 1
  funext x
  rcases x with x | x | x
  · exact unit t _
  · exact unit t _
  · simp [← Complex.exp_conj,← Complex.exp_add]

private theorem chance (t : ℝ) :
    ((star (phase t 0) - star (phase t 2))/2) * star ((star (phase t 0) - star (phase t 2))/2) =
      ((Real.sin (9*t/2)^2 : ℝ) : ℂ) := by
  have a := unit t 0
  have b := unit t 2
  have x : star (phase t 0) * phase t 2 = Complex.exp (9*t*I) := by
    rw [phase_star,phase,← Complex.exp_add]; simp [K]; ring_nf
  have y : star (phase t 2) * phase t 0 = Complex.exp (-(9*t)*I) := by
    rw [phase_star,phase,← Complex.exp_add]; simp [K]; ring_nf
  push_cast
  rw [Complex.sin_sq,Complex.cos_sq,show 2*(9*(t:ℂ)/2) = 9*t by ring,Complex.cos,
    star_div₀,star_sub,star_star,star_star,show star (2:ℂ) = 2 from Complex.conj_ofNat 2]
  linear_combination (a+b-x-y)/4

private theorem covariant (U : M) (r : Fin 21 → ℝ) (t : ℝ) :
    skew (neutral (turn t * U)) = (clock r t)ᴴ * skew (neutral U) * (clock r t)ᴴ := by
  have q (j i k : Fin 3) : L (neutral (turn t * U)) (j,i) k =
      star (phase t j) * L (neutral U) (j,i) k * star (phase t k) := by
    rw [table,table]
    simp only [phase_star,turn,Matrix.diagonal_mul]
    have a : Complex.exp (t*4*I) = Complex.exp (t*5*I) * Complex.exp (-(t*I)) := by
      rw [← Complex.exp_add]; ring_nf
    have b : Complex.exp (-(t*5*I)) = Complex.exp (-(t*I)) * Complex.exp (-(t*4*I)) := by
      rw [← Complex.exp_add]; ring_nf
    fin_cases j <;> fin_cases k <;> simp [K] <;> first | (rw [a]; ring) | (rw [b]; ring)
  rw [clock_lev,lev_star,lev,Matrix.fromBlocks_diagonal]
  ext x y
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
  rcases x with ⟨k,v⟩ | ⟨⟨j,i⟩,v⟩ | n <;> rcases y with ⟨k',v'⟩ | ⟨⟨j',i'⟩,v'⟩ | n' <;>
    simp [skew,extended,Matrix.kroneckerMap_apply,q] <;> ring

/-- `zero` and `two` project on squared strengths 0 and 2 once 0, 1, 2 are the only ones. -/
private theorem projections {S : M} (h : strength S * (strength S * strength S) =
      (3:ℂ) • (strength S * strength S) - (2:ℂ) • strength S) :
    (IsStarProjection (zero S) ∧ ∀ v, zero S *ᵥ v = v ↔ strength S *ᵥ v = 0) ∧
    (IsStarProjection (two S) ∧ ∀ v, two S *ᵥ v = v ↔ strength S *ᵥ v = (2:ℂ) • v) := by
  have s : (strength S)ᴴ = strength S := by simp [strength]
  have t : (2 : N) = (2:ℂ) • 1 := by rw [two_smul,one_add_one_eq_two]
  have gz : strength S * zero S = 0 := by
    simp only [zero,t,Matrix.mul_smul,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Matrix.one_mul,h]
    module
  have gw : strength S * two S = (2:ℂ) • two S := by
    simp only [two,Matrix.mul_smul,Matrix.mul_sub,Matrix.mul_one,h]
    module
  refine ⟨⟨⟨?_,?_⟩,fun v => ⟨fun e => ?_,fun e => ?_⟩⟩,⟨⟨?_,?_⟩,fun v => ⟨fun e => ?_,fun e => ?_⟩⟩⟩
  · rw [IsIdempotentElem]
    nth_rw 1 [zero]
    simp only [t,Matrix.smul_mul,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc,Matrix.one_mul,gz,
      Matrix.mul_smul,Matrix.mul_zero]
    module
  · simp [IsSelfAdjoint,Matrix.star_eq_conjTranspose,zero,t,s,Matrix.mul_sub,Matrix.sub_mul]
  · rw [← e,Matrix.mulVec_mulVec,gz,Matrix.zero_mulVec]
  · rw [zero,Matrix.smul_mulVec,← Matrix.mulVec_mulVec,t,Matrix.sub_mulVec,Matrix.sub_mulVec,
      Matrix.mulVec_sub,e]
    simp only [Matrix.smul_mulVec,Matrix.one_mulVec,Matrix.mulVec_smul,Matrix.mulVec_zero,e]
    module
  · rw [IsIdempotentElem]
    nth_rw 1 [two]
    simp only [Matrix.smul_mul,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc,Matrix.one_mul,gw,
      Matrix.mul_smul]
    module
  · simp [IsSelfAdjoint,Matrix.star_eq_conjTranspose,two,s,Matrix.mul_sub]
  · rw [← e,Matrix.mulVec_mulVec,gw,Matrix.smul_mulVec]
  · rw [two,Matrix.smul_mulVec,← Matrix.mulVec_mulVec,Matrix.sub_mulVec,Matrix.mulVec_sub,e]
    simp only [Matrix.one_mulVec,Matrix.mulVec_smul,e]
    module

private theorem carried (U : M) (r : Fin 21 → ℝ) (t : ℝ) :
    two (neutral (turn t * U)) = clock r t * two (neutral U) * (clock r t)ᴴ := by
  have a := clock_unit r t
  have b := mul_eq_one_comm.mp a
  have f {a b : N} (h : a * b = 1) (x : N) : a * (b * x) = x := by
    rw [← Matrix.mul_assoc,h,Matrix.one_mul]
  simp only [two,strength,covariant U r t]
  generalize clock r t = C at *
  simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,f a,f b]

private theorem inputTrace : p.trace = 5 := by
  simp [p,lev,Matrix.trace,Fintype.sum_prod_type,Fin.sum_univ_three]

private theorem moving {U : M} (u : U * Uᴴ = 1) : IsStarProjection (F U) ∧ (F U).rank = 5 := by
  obtain ⟨-,-,-,-,ww,wp,-⟩ := algebra u
  have i : IsIdempotentElem (F U) := by
    rw [IsIdempotentElem,F]
    simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (W U)ᴴ,ww,Matrix.smul_mul,Matrix.mul_smul,← Matrix.mul_assoc (W U) p,wp]
    module
  refine ⟨⟨i,by simp [IsSelfAdjoint,Matrix.star_eq_conjTranspose,F]⟩,?_⟩
  have e := idem_rank i
  nth_rw 2 [F] at e
  rw [Matrix.trace_smul,Matrix.trace_mul_comm,ww,Matrix.trace_smul,inputTrace] at e
  norm_num at e
  exact_mod_cast e

/-- The moving part of the kernel, read by turning the exchange through π/9. -/
def movingProjector (U : M) : N :=
  zero (neutral U) * two (neutral (turn (Real.pi/9) * U)) * zero (neutral U)

/-- The diagonal frequencies generating the clock on all 81 coordinates. -/
def generator (r : Fin 21 → ℝ) : N :=
  Matrix.diagonal (Sum.elim (fun k => K k.1 k.1)
    (Sum.elim (fun j => K j.1.1 j.1.1) fun n => (r n : ℂ)))

private theorem clock_generated (r : Fin 21 → ℝ) (t : ℝ) :
    clock r t = Matrix.diagonal (fun j => Complex.exp (t * generator r j j * I)) := by
  unfold clock
  congr 1
  funext j
  rcases j with k | k | n <;> simp [generator,turn]

private theorem instantaneous {U : M} (u : U * Uᴴ = 1) (r : Fin 21 → ℝ) :
    let D := generator r
    let A := zero (neutral U)
    F U = (4/81:ℂ) • (A * D * (1-A) * D * A) := by
  intro D A
  obtain ⟨-,-,pq,-⟩ := relations u
  obtain ⟨-,-,z0,-,-,wp,zw,zb,zq,-,zh⟩ := algebra u
  let k := fun i => K i i
  have e : D = lev k k (fun n => (r n : ℂ)) := by
    rw [lev,Matrix.fromBlocks_diagonal]; rfl
  have ds : Dᴴ = D := by
    rw [e,lev_star]
    have h : star k = k := by funext i; fin_cases i <;> simp [k,K]
    rw [h]
    congr 1
    funext i; simp
  have f {a b c : N} (h : a * b = c) (x : N) : a * (b * x) = c * x := by rw [← Matrix.mul_assoc,h]
  have d : Z U * (D * B U) = (-9/2:ℂ) • W U := by
    rw [e,split]
    simp only [Matrix.mul_add,Matrix.mul_smul,f zb,Matrix.zero_mul,smul_zero,zero_add]
    rw [show J * (B U * p) = W U from rfl,zw]
    norm_num [k,K]
  have d' : (B U)ᴴ * (D * Z U) = (-9/2:ℂ) • (W U)ᴴ := by
    simpa [zh,ds,Matrix.mul_assoc] using congrArg Matrix.conjTranspose d
  have dq : Z U * (D * q) = 0 := by
    rw [show D * q = q * D by simp only [e,q,lev_mul,mul_comm],← Matrix.mul_assoc,zq,Matrix.zero_mul]
  have wq : W U * q = W U := by rw [← wp,Matrix.mul_assoc,pq]
  change _ = _ • (zero _ * D * (1-zero _) * D * zero _)
  rw [z0,show 1-Z U = q + B U * (q - (1/2:ℂ) • p) * (B U)ᴴ by unfold Z; abel]
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc,d']
  rw [← Matrix.mul_assoc D q,f dq,← Matrix.mul_assoc D (B U),f d]
  simp only [Matrix.zero_mul,zero_add,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.sub_mul,Matrix.mul_sub,f wp,f wq,F]
  module

/-- The transfer law on all 81 coordinates, for arbitrary phases on the unused 21. -/
def Law : Prop := (∀ t, turn t = Pairing.timed t) ∧ ∀ U : M, Uᴴ * U = 1 →
    let S := neutral U
    let R := movingProjector U
    (∀ r t, skew (neutral (turn t * U)) = (clock r t)ᴴ * skew S * (clock r t)ᴴ) ∧
    (IsStarProjection (zero S) ∧ ∀ v, zero S *ᵥ v = v ↔ strength S *ᵥ v = 0) ∧
    (IsStarProjection (two S) ∧ ∀ v, two S *ᵥ v = v ↔ strength S *ᵥ v = (2:ℂ) • v) ∧
    IsStarProjection R ∧ R.rank = 5 ∧ zero S * R = R ∧
    (zero S).rank = 51 ∧ (two S).rank = 10 ∧
    IsStarProjection (zero S - R) ∧ (zero S - R).rank = 46 ∧
    (∀ r, let D := generator r
          R = (4/81:ℂ) • (zero S * D * (1-zero S) * D * zero S) ∧
          ∀ t : ℝ, clock r t = Matrix.diagonal (fun j => Complex.exp (t * D j j * I))) ∧
    IsLeast {t : ℝ | 0 < t ∧ zero S * two (neutral (turn t * U)) * zero S = R} (Real.pi/9) ∧
    ∀ (r : Fin 21 → ℝ) (t : ℝ),
      let C := clock r t
      let chance : ℂ := (Real.sin (9*t/2)^2 : ℝ)
      zero S * Cᴴ * two S * C * zero S = chance • R ∧
      zero S * Cᴴ * zero S * C * zero S = zero S - chance • R ∧
      strength S * C * (zero S - R) = 0 ∧
      zero S * two (neutral (turn t * U)) * zero S = chance • R

theorem proved : Law := by
  constructor
  · intro t
    ext i j
    fin_cases i <;> fin_cases j <;> simp [turn,K,timed,Clock.phase] <;> ring_nf
  intro U u S R
  have u' : U * Uᴴ = 1 := mul_eq_one_comm.mp u
  obtain ⟨h,-,z0,t0,-,-,zw,-⟩ := algebra u'
  obtain ⟨hz,ht⟩ := projections h
  obtain ⟨fs,rank⟩ := moving u'
  have zf : zero S * F U = F U := by rw [z0,F,Matrix.mul_smul,← Matrix.mul_assoc,zw]
  have key (r : Fin 21 → ℝ) (t : ℝ) := law u' (y := phase t)
    (ρ := fun n => Complex.exp (t * r n * I)) (by simpa only [clock_lev] using clock_unit r t)
  simp only [← clock_lev,chance,← z0] at key
  have read (t : ℝ) : zero S * two (neutral (turn t * U)) * zero S =
      (↑(Real.sin (9*t/2)^2) : ℂ) • F U := by
    let r := fun _ : Fin 21 => (0 : ℝ)
    have k := law u' (y := star (phase t)) (ρ := star fun n => Complex.exp (t * r n * I))
      (by rw [← lev_star,← clock_lev,Matrix.conjTranspose_conjTranspose]
          exact mul_eq_one_comm.mp (clock_unit r t))
    simp only [← lev_star,← clock_lev,Matrix.conjTranspose_conjTranspose,← z0] at k
    rw [carried U r t]
    simp only [Matrix.mul_assoc] at k ⊢
    rw [k.1,← chance,mul_comm]
    simp
  have eq : R = F U := by
    unfold R movingProjector
    rw [read,show 9*(Real.pi/9)/2 = Real.pi/2 by ring,Real.sin_pi_div_two,one_pow,
      Complex.ofReal_one,one_smul]
  rw [eq]
  have fixed := fs.sub_of_mul_eq_right hz.1 zf
  obtain ⟨pp,qp,pq,qq,-,-,-,-,-,-,g,-⟩ := relations u'
  have tq : q.trace = 15 := by
    simp [q,lev,Matrix.trace]
  have tz : (zero S).trace = 51 := by
    rw [z0,Z,Matrix.trace_sub,Matrix.trace_sub,Matrix.trace_one,
      Matrix.trace_mul_comm _ (B U)ᴴ,← Matrix.mul_assoc,g]
    simp only [Matrix.add_mul,Matrix.mul_sub,Matrix.mul_smul,qp,pp,pq,qq,Matrix.trace_add,
      Matrix.trace_sub,Matrix.trace_smul,inputTrace,tq,smul_eq_mul]
    norm_num [Coordinate,Addr,Input,Output]
  have tt : (two S).trace = 10 := by
    rw [t0,Matrix.trace_add,Matrix.trace_smul,Matrix.trace_mul_comm _ (B U)ᴴ,
      ← Matrix.mul_assoc,g,Matrix.add_mul,qp,pp,Matrix.trace_add,inputTrace]
    norm_num
  have td : (zero S - F U).trace = 46 := by
    rw [Matrix.trace_sub,tz,← idem_rank fs.1,rank]
    norm_num
  refine ⟨covariant U,hz,ht,fs,rank,zf,?_,?_,fixed,?_,fun r => ⟨instantaneous u' r,clock_generated r⟩,?_,fun r t =>
    ⟨(key r t).1,(key r t).2.1,(key r t).2.2,read t⟩⟩
  · exact_mod_cast (idem_rank hz.1.1).trans tz
  · exact_mod_cast (idem_rank ht.1.1).trans tt
  · exact_mod_cast (idem_rank fixed.1).trans td
  refine ⟨⟨by positivity,eq⟩,?_⟩
  rintro t ⟨ht,full⟩
  have ne : F U ≠ 0 := by intro h; rw [h,Matrix.rank_zero] at rank; omega
  rw [read] at full
  have one : Real.sin (9*t/2)^2 = 1 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_one]
    exact smul_left_injective ℂ ne (full.trans (one_smul ℂ _).symm)
  by_contra! early
  have hcos : 0 < Real.cos (9*t/2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],by linarith⟩
  nlinarith [Real.sin_sq_add_cos_sq (9*t/2),sq_pos_of_pos hcos]
end
end Physics.Transfer
