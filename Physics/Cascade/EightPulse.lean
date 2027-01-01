module

public import Physics.Cascade.EightLinear

@[expose] public section

/-! The current history loses nine matrix coefficients. A single pulse at the identity, followed
immediately by three current measurements at each of three points, recovers those coefficients. -/
namespace Physics.EightPulse
noncomputable section
open Matrix EightCurrent FieldTheory.Vacuum.Geometry FieldTheory.Vacuum.ConcreteWeyl
open Gauge (Pair Two unitPoint)
open Complex (I)
set_option maxHeartbeats 6000000

def origin : Pair := ![1,0]
def point (k : Fin 3) : Pair := (clifford k).col 0
def projector : Eight := (1/4 : ℂ) • ((T 1 origin)ᴴ * T 1 origin)
def pulse : Eight := 1 + (I-1) • projector
def turn (M : Eight) := pulse * M * pulseᴴ

/-- Density, flux along k and flux along the next cyclic axis. -/
def read (M : Eight) : Three := fun k =>
  let R := observe (turn M) 1 (point k)
  ![R.trace,I*(clifford k * R).trace,I*(clifford (k+1) * R).trace]

private theorem point_unit (k : Fin 3) : unitPoint (point k) := by
  fin_cases k <;> norm_num [unitPoint,point,clifford,spinA,spinB,spinC,col,Fin.sum_univ_two,
    Complex.star_def,Complex.I_sq]

private theorem projector_eq :
    projectorᴴ = projector ∧ projector * projector = projector ∧ pulseᴴ * pulse = 1 := by
  have h : projectorᴴ = projector := by simp [projector]
  have g : T 1 origin * (T 1 origin)ᴴ = (4 : ℂ) • (1 : Two) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [origin,T,clifford,spinA,spinB,spinC,mulVec,dotProduct,mul_apply,
        Fin.sum_univ_succ,Affine.mate,Complex.star_def,one_apply,Complex.I_sq]
  have b : projector * projector = projector := by
    unfold projector
    rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_assoc,← Matrix.mul_assoc (T 1 origin),g,
      Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul,smul_smul,smul_smul]
    norm_num
  refine ⟨h,b,?_⟩
  rw [pulse,conjTranspose_add,conjTranspose_one,conjTranspose_smul,h,add_mul,one_mul,
    Matrix.smul_mul,mul_add,mul_one,Matrix.mul_smul,b,smul_add,smul_smul]
  simp only [star_sub,star_one,Complex.star_def,Complex.conj_I]
  rw [add_assoc,← add_smul,← add_smul]
  rw [show I-1+(-I-1+(-I-1)*(I-1)) = 0 by linear_combination -Complex.I_sq]
  simp

def after (k : Fin 3) := T 1 (point k) + ((I-1)/4) • ((1 - clifford k) * T 1 origin)

private theorem lifted (k : Fin 3) (M : Eight) :
    observe (turn M) 1 (point k) = after k * M * (after k)ᴴ := by
  have g : T 1 (point k) * (T 1 origin)ᴴ = 1 - clifford k := by
    ext i j
    fin_cases k <;> fin_cases i <;> fin_cases j <;>
      norm_num [origin,point,T,col,clifford,spinA,spinB,spinC,mulVec,dotProduct,mul_apply,
        Fin.sum_univ_succ,Affine.mate,Complex.star_def,one_apply,Complex.I_sq] <;> ring
  have a : T 1 (point k) * pulse = after k := by
    rw [pulse,projector,Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul,Matrix.mul_smul,← Matrix.mul_assoc,
      g,smul_smul,after]
    congr 2
    ring
  rw [observe,turn,← a,conjTranspose_mul]
  simp only [Matrix.mul_assoc]

def diagPart (D : Three) (k : Fin 3) := D k k
def sym (D : Three) (k : Fin 3) :=
  (D (k+1) (k+2)+D (k+2) (k+1))/2
def skew (D : Three) (k : Fin 3) :=
  -I*(D (k+1) (k+2)-D (k+2) (k+1))/2

def predicted (D : Three) : Three := fun k =>
  ![2*diagPart D k-4*skew D k,2*(diagPart D (k+1)+diagPart D (k+2)),
    -2*(sym D (k+1)+skew D (k+1)+sym D (k+2)+skew D (k+2))]

private theorem exact_read (D : Three) : read (K D) = predicted D := by
  have c3 : I^3 = -I := by rw [pow_succ,Complex.I_sq,neg_one_mul]
  have c4 : I^4 = 1 := by rw [pow_succ,c3,neg_mul,Complex.I_mul_I,neg_neg]
  ext k j
  simp only [read,lifted]
  fin_cases k <;> fin_cases j <;>
    norm_num [predicted,diagPart,sym,skew,after,K,low,trace,origin,point,T,col,clifford,
      spinA,spinB,spinC,mulVec,vecMul,dotProduct,mul_apply,Fin.sum_univ_succ,Affine.mate,
      Complex.star_def,one_apply] <;> ring_nf <;> simp [Complex.I_sq,c3,c4] <;> ring

def half (Y : Three) (k j : Fin 3) := (Y (k+1) j+Y (k+2) j-Y k j)/4
def d (Y : Three) (k : Fin 3) := half Y k 1
def b (Y : Three) (k : Fin 3) := d Y k/2-Y k 0/4
def a (Y : Three) (k : Fin 3) := -half Y k 2-b Y k

/-- The inverse on the nine missing directions. -/
def decode (Y : Three) : Three :=
  !![d Y 0,a Y 2+I*b Y 2,a Y 1-I*b Y 1;
     a Y 2-I*b Y 2,d Y 1,a Y 0+I*b Y 0;
     a Y 1+I*b Y 1,a Y 0-I*b Y 0,d Y 2]

private theorem recover (D : Three) : decode (read (K D)) = D := by
  rw [exact_read]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [decode,d,b,a,half,predicted,diagPart,skew,sym] <;> ring_nf <;>
    simp [Complex.I_sq] <;> ring


def readLinear : Eight →ₗ[ℂ] Three where
  toFun := read
  map_add' M N := by
    ext i j
    fin_cases j <;> simp [read,observe,turn,Matrix.mul_add,Matrix.add_mul,Matrix.trace_add,mul_add]
  map_smul' a M := by
    ext i j
    fin_cases j <;> simp [read,observe,turn,Matrix.mul_smul,Matrix.smul_mul,Matrix.trace_smul,
      mul_left_comm I a]

structure Facts : Prop where
  points : unitPoint origin ∧ ∀ k, unitPoint (point k)
  quarter : projectorᴴ = projector ∧ projector * projector = projector ∧ pulseᴴ * pulse = 1
  inverse : ∀ D, decode (read (K D)) = D
  complete : Function.Bijective (fun D => read (K D))
  reconstruct : ∀ M N, Invisible (M-N) → M = N + K (decode (read M - read N))
  joint : ∀ M, let N := assemble (normalize M)
    M = N + K (decode (read M - read N))
  minimal : ∀ n : ℕ, n < 9 → ∀ L : Eight →ₗ[ℂ] (Fin n → ℂ),
    ∃ M, M ≠ 0 ∧ Invisible M ∧ M.trace = 0 ∧ L M = 0

theorem facts (h : Kernel) : Facts := by
  have blind (D) : Invisible (K D) := (h.kernel _).mpr
    ⟨D,rfl,fun E e => (h.spare_K E).symm.trans ((congrArg spare e.symm).trans (h.spare_K D))⟩
  have restore (M N) (c : Invisible (M-N)) : M = N + K (decode (read M - read N)) := by
    obtain ⟨D,e,_⟩ := (h.kernel _).mp c
    have q : read M - read N = read (K D) := by
      change readLinear M - readLinear N = readLinear (K D)
      rw [← map_sub,e]
    rw [q,recover,← e]
    abel
  refine ⟨⟨by simp [origin,unitPoint,Fin.sum_univ_two],point_unit⟩,
    projector_eq,recover,?_,restore,?_,?_⟩
  · have inj : Function.Injective (readLinear.comp invisibleMap) :=
      Function.LeftInverse.injective (show Function.LeftInverse decode
        (readLinear.comp invisibleMap) from recover)
    exact ⟨inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp inj⟩
  · intro M
    apply restore
    rw [h.assemble_blocks,sub_sub_cancel]
    exact blind _
  · intro n hn L
    have not_inj : ¬ Function.Injective (L.comp invisibleMap) := by
      intro inj
      have q := LinearMap.finrank_le_finrank_of_injective inj
      simp [Three,Module.finrank_matrix] at q
      omega
    obtain ⟨D,E,eq,ne⟩ := Function.not_injective_iff.mp not_inj
    refine ⟨K (D-E),?_,blind _,h.trace_K _,?_⟩
    · intro e
      exact ne (sub_eq_zero.mp ((h.spare_K _).symm.trans ((congrArg spare e).trans rfl)))
    · change (L.comp invisibleMap) (D-E) = 0
      rw [map_sub,eq,sub_self]

end
end Physics.EightPulse
