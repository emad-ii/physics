module

public import Derivations.CurvatureTransport

@[expose] public section

/-!
An explicit two-parameter inverse for every nonzero null covector. A spatial
reflection takes its spatial part to a coordinate axis. This choice is local
to the calculation. Both reflection charts are allowed, including at the poles.
-/
namespace Physics.Polarization
noncomputable section
open FieldTheory.Cartan FieldTheory.Cartan.Contractions CurvatureTransport
open scoped Matrix
abbrev Mat := Matrix Idx Idx ℝ

/-- Choose a pole different from the given direction. -/
def pole (w : Idx → ℝ) : ℝ := if w 3 = w 0 then -w 0 else w 0
def u (w : Idx → ℝ) : Idx → ℝ := ![0,w 1,w 2,w 3 - pole w]
def d (w : Idx → ℝ) := pole w * (pole w - w 3)
def reflect (w : Idx → ℝ) : Mat :=
  Matrix.of fun i j => (if i = j then 1 else 0) - u w i * u w j / d w

private theorem data {w : Idx → ℝ} (h : normSq w = 0) (nz : w ≠ 0) :
    w 0 ≠ 0 ∧ pole w ≠ 0 ∧ d w ≠ 0 ∧ (∑ i, u w i * u w i) = 2 * d w := by
  norm_num [normSq,sign,Fin.sum_univ_four] at h
  have t : w 0 ≠ 0 := by
    intro e
    apply nz
    funext i
    rw [e] at h
    have a : w 1 = 0 := by nlinarith [sq_nonneg (w 2),sq_nonneg (w 3)]
    have b : w 2 = 0 := by nlinarith [sq_nonneg (w 1),sq_nonneg (w 3)]
    have c : w 3 = 0 := by nlinarith [sq_nonneg (w 1),sq_nonneg (w 2)]
    fin_cases i <;> simp [e,a,b,c]
  have p : pole w ≠ 0 := by unfold pole; split <;> simp [t]
  have q : pole w - w 3 ≠ 0 := by
    unfold pole
    split
    · rename_i eq; rw [eq]; exact fun f => t (by linarith)
    · rename_i ne; exact sub_ne_zero.mpr (Ne.symm ne)
  refine ⟨t,p,mul_ne_zero p q,?_⟩
  have b : pole w ^ 2 = (w 0)^2 := by unfold pole; split <;> ring
  norm_num [u,Fin.sum_univ_four,d]
  nlinarith

private theorem symmetric (w : Idx → ℝ) : (reflect w)ᵀ = reflect w := by
  ext i j
  simp [reflect,eq_comm,mul_comm]

private theorem square {w : Idx → ℝ} (h : normSq w = 0) (nz : w ≠ 0) :
    reflect w * reflect w = 1 := by
  obtain ⟨_,_,hd,s⟩ := data h nz
  ext i j
  rw [Matrix.mul_apply]
  have aux (k : Idx) : reflect w i k * reflect w k j =
      (if i = k then reflect w k j else 0) -
      (if k = j then u w i * u w k / d w else 0) +
      (u w i * u w j / d w ^ 2) * (u w k * u w k) := by
    simp only [reflect,Matrix.of_apply]
    split_ifs <;> field_simp <;> ring
  simp only [aux,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,s]
  simp [Matrix.one_apply,reflect]
  field_simp
  ring

def turn (w : Idx → ℝ) (A : Mat) := reflect w * A * reflect w

private theorem involution {w : Idx → ℝ} (h : normSq w = 0) (nz : w ≠ 0) (A : Mat) :
    turn w (turn w A) = A := by
  unfold turn
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,square h nz,one_mul,Matrix.mul_assoc,
    square h nz,mul_one]

private theorem temporal (w : Idx → ℝ) (A : Mat) (j : Idx) :
    (reflect w * A) 0 j = A 0 j := by
  simp [Matrix.mul_apply,reflect,u]

private theorem normal {w : Idx → ℝ} (h : normSq w = 0) (nz : w ≠ 0) (A : Mat)
    (az : ∀ j, A 0 j = 0) (j : Idx) :
    pole w * (reflect w * A) 3 j = ∑ i, sign i * (w i * A i j) := by
  obtain ⟨_,_,hd,_⟩ := data h nz
  norm_num [Matrix.mul_apply,reflect,u,Fin.sum_univ_four,sign,az]
  field_simp
  unfold d
  ring

private theorem row {w : Idx → ℝ} (h : normSq w = 0) (nz : w ≠ 0) (A : Mat) (i : Idx) :
    (∀ j, (A * reflect w) i j = 0) ↔ ∀ j, A i j = 0 := by
  have z (B : Mat) (p : ∀ j, B i j = 0) : ∀ j, (B * reflect w) i j = 0 := by
    intro j
    simp [Matrix.mul_apply,p]
  exact ⟨fun p => by simpa only [Matrix.mul_assoc,square h nz,mul_one] using z _ p,z A⟩

def planar (A : Mat) : Prop :=
  Aᵀ = A ∧ (∀ j, A 0 j = 0) ∧ A.trace = 0 ∧ ∀ j, A 3 j = 0

private theorem tr (A : Mat) (z : ∀ j, A 0 j = 0) : TraceResponse.tr A = A.trace := by
  norm_num [TraceResponse.tr,sign,Fin.sum_univ_four,Matrix.trace,z]

private theorem moved {w : Idx → ℝ} (h : normSq w = 0) (nz : w ≠ 0) (A : Mat) :
    Screen w A ↔ planar (turn w A) := by
  have symm : (∀ i j, A i j = A j i) ↔ Aᵀ = A := by
    constructor
    · intro p; ext i j; exact p j i
    · intro p i j; exact congrArg (fun B : Mat => B j i) p
  have flip (B : Mat) : (turn w B)ᵀ = turn w Bᵀ := by
    simp only [turn,Matrix.transpose_mul,symmetric,Matrix.mul_assoc]
  have inject : Function.Injective (turn w) := Function.LeftInverse.injective
    (show Function.LeftInverse (turn w) (turn w) from involution h nz)
  have q : (turn w A).trace = A.trace := by
    unfold turn
    rw [Matrix.trace_mul_comm,← Matrix.mul_assoc,square h nz,one_mul]
  unfold Screen planar
  rw [symm,flip,inject.eq_iff,q]
  unfold turn
  rw [row h nz,row h nz]
  simp only [temporal]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro z
  rw [tr A z]
  simp only [← normal h nz A z,mul_eq_zero,(data h nz).2.1,false_or]

private theorem flat (A : Mat) : planar A ↔ A = amplitudes (A 1 1) (A 1 2) := by
  constructor
  · rintro ⟨sym,z,t,last⟩
    have s (i j : Idx) : A i j = A j i := congrArg (fun B : Mat => B j i) sym
    have first (i : Idx) : A i 0 = 0 := by rw [s,z]
    have right (i : Idx) : A i 3 = 0 := by rw [s,last]
    have diag : A 2 2 = -A 1 1 := by
      norm_num [Matrix.trace,Fin.sum_univ_four,z,last] at t
      linarith
    ext i j
    fin_cases i <;> fin_cases j <;> simp [amplitudes,first,right,last,z,diag,s 2 1]
  · intro e
    rw [e]
    refine ⟨?_,?_,?_,?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> rfl
    · intro j; fin_cases j <;> rfl
    · norm_num [Matrix.trace,Matrix.diag,Fin.sum_univ_four,amplitudes]
    · intro j; fin_cases j <;> rfl

private theorem scale {w : Idx → ℝ} {K : Curvature} (h : Mode w K) (c : ℝ) :
    Mode w (c • K) := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_⟩
  · intro a b i j
    simp only [Pi.smul_apply,smul_eq_mul,h.1.1 a b i j,mul_neg]
  · intro a b i j
    simp only [Pi.smul_apply,smul_eq_mul,h.1.2.1 a b i j,mul_neg]
  · intro a b i j
    simp only [Pi.smul_apply,smul_eq_mul,h.1.2.2.1 a b i j]
  · intro a i j k
    have t := h.1.2.2.2 a i j k
    simp only [bianchiRow,Pi.smul_apply,smul_eq_mul] at t ⊢
    linear_combination c * t
  · intro a b
    have t := h.2.1 a b
    unfold curvatureRicci at t ⊢
    simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm _ c,← Finset.mul_sum,t,mul_zero]
  · intro e i j a b
    simp only [Pi.smul_apply,smul_eq_mul]
    linear_combination c * h.2.2 e i j a b

/-- The coordinate pair is the two independent entries of the electric
part after alignment with the third spatial direction. -/
def read (w : Idx → ℝ) (K : Curvature) : ℝ × ℝ :=
  let B := turn w (fun i j => K 0 i 0 j)
  (B 1 1, B 1 2)

/-- Reconstruction in the original frame. The time component normalizes
the electric part, so the two numbers have no frequency scaling. -/
def encode (w : Idx → ℝ) (z : ℝ × ℝ) : Curvature :=
  ((w 0)^2)⁻¹ • polar w (turn w (amplitudes z.1 z.2))

/-- Existence for every pair and every nonzero null covector, with an
explicit left inverse. -/
theorem free {w : Idx → ℝ} (h : normSq w = 0) (nz : w ≠ 0) (z : ℝ × ℝ) :
    Mode w (encode w z) ∧ read w (encode w z) = z := by
  let A := turn w (amplitudes z.1 z.2)
  have s : Screen w A := by
    rw [moved h nz A]
    unfold A
    rw [involution h nz (amplitudes z.1 z.2),flat (amplitudes z.1 z.2)]
    rfl
  refine ⟨scale (realize h s) _,?_⟩
  have e : (fun i j => encode w z 0 i 0 j) = A := by
    funext i j
    change ((w 0)^2)⁻¹ * polar w A 0 i 0 j = A i j
    have p : A i 0 = 0 := by rw [s.1,s.2.1]
    simp only [polar,s.2.1,p]
    have t := (data h nz).1
    field_simp
    ring
  unfold read
  rw [e]
  unfold A
  dsimp only
  rw [involution h nz (amplitudes z.1 z.2)]
  rfl

/-- Exhaustion. Every vacuum mode is recovered, and reconstruction
produces a mode for arbitrary input. -/
theorem complete {w : Idx → ℝ} (h : normSq w = 0) (nz : w ≠ 0) (K : Curvature) :
    Mode w K ↔ encode w (read w K) = K := by
  constructor
  · intro m
    let A : Mat := fun i j => K 0 i 0 j
    have e := (flat _).mp ((moved h nz A).mp (screen m))
    change ((w 0)^2)⁻¹ • polar w (turn w (amplitudes ((turn w A) 1 1) ((turn w A) 1 2))) = K
    rw [← e,involution h nz]
    funext a b i j
    change ((w 0)^2)⁻¹ * polar w (fun i j => K 0 i 0 j) a b i j = K a b i j
    rw [← recover m,inv_mul_cancel_left₀ (pow_ne_zero _ (data h nz).1)]
  · intro e
    exact e ▸ (free h nz (read w K)).1

def block (z : ℝ × ℝ) : Mat := amplitudes z.1 z.2

/-- Linear reconstruction, so the number of free coordinates is a real
vector-space dimension. -/
def synthesis (w : Idx → ℝ) : (ℝ × ℝ) →ₗ[ℝ] Curvature where
  toFun := encode w
  map_add' z t := by
    have e : block (z+t) = block z + block t := by
      ext i j; rw [Matrix.add_apply]
      fin_cases i <;> fin_cases j <;> simp [block,amplitudes,add_comm]
    change ((w 0)^2)⁻¹ • polar w (turn w (block (z+t))) =
      ((w 0)^2)⁻¹ • polar w (turn w (block z)) + ((w 0)^2)⁻¹ • polar w (turn w (block t))
    unfold turn
    rw [e,Matrix.mul_add,Matrix.add_mul]
    funext a b i j
    simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul,polar,Matrix.add_apply]
    ring
  map_smul' c z := by
    have e : block (c • z) = c • block z := by
      ext i j; rw [Matrix.smul_apply]
      fin_cases i <;> fin_cases j <;> simp [block,amplitudes]
    change ((w 0)^2)⁻¹ • polar w (turn w (block (c • z))) =
      c • (((w 0)^2)⁻¹ • polar w (turn w (block z)))
    unfold turn
    rw [e,Matrix.mul_smul,Matrix.smul_mul]
    funext a b i j
    simp only [Pi.smul_apply,smul_eq_mul,polar,Matrix.smul_apply]
    ring

/-- Exactly two independent polarizations for every nonzero null covector. -/
theorem dimension {w : Idx → ℝ} (h : normSq w = 0) (nz : w ≠ 0) :
    (∀ K, Mode w K ↔ K ∈ LinearMap.range (synthesis w)) ∧
    Module.finrank ℝ (LinearMap.range (synthesis w)) = 2 := by
  have inv : Function.LeftInverse (read w) (synthesis w) := fun z => (free h nz z).2
  constructor
  · intro K
    constructor
    · intro m; exact ⟨_,(complete h nz K).mp m⟩
    · rintro ⟨z,rfl⟩; exact (free h nz z).1
  · rw [LinearMap.finrank_range_of_inj inv.injective,Module.finrank_prod]
    norm_num


/-- Characterize the nonzero characteristic covectors in both directions. -/
theorem characteristic {w : Idx → ℝ} (nz : w ≠ 0) :
    (∃ K, Mode w K ∧ K ≠ 0) ↔ normSq w = 0 := by
  constructor
  · rintro ⟨K,m,n⟩; exact cone m n
  · intro h
    have inv : Function.LeftInverse (read w) (synthesis w) := fun z => (free h nz z).2
    refine ⟨synthesis w (1,0),(free h nz (1,0)).1,?_⟩
    intro e
    have eq := inv.injective (e.trans (map_zero (synthesis w)).symm)
    exact one_ne_zero (congrArg Prod.fst eq)

end
end Physics.Polarization
