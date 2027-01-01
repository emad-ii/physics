module

public import Derivations.ElectroweakMass
public import Derivations.SlotOrbit

@[expose] public section

/-!
# Three family masses and relative bases

The normalized signed contraction has a fixed value at the pole. We test an
extra matrix Y on the three input families, leaving the five gauge slots alone.
The charge test is exactly `Yukawa.allowed`. The squared masses below are the
eigenvalues of the input Gram at the stationary neutral doublet. No identification
of the four cubic channel weights with the entries of Y is assumed.
-/

namespace Physics.FamilyMass
noncomputable section
open EightCurrent (Three)
open SignedMass (paired F V)
open Matrix
open scoped Kronecker
open Polynomial (X C)

local notation "I₅" => (1 : Matrix (Fin 5) (Fin 5) ℂ)
local notation "I₂" => (1 : Gauge.Two)
local notation "I₃" => (1 : Three)
abbrev Basis := Matrix.unitaryGroup (Fin 3) ℂ

def change (A : V) (Y : Three) : V := A * (Y ⊗ₖ I₅)
def static (A : V) (Y : Three) := DoubletMap.insert (change A Y) (Higgs.neutral (1/2))
def gram (Y : Three) := (1/2 : ℂ) • (Yᴴ * Y)
def lift (M : Three) : DoubletMap.Square := (M ⊗ₖ I₅) ⊗ₖ I₂

/-- Any family change commutes with every transformation acting on the five
gauge labels alone, including the determinant-one block subgroup. -/
theorem gauge (Y : Three) (G : Gauge.Five) : Commute (Y ⊗ₖ I₅) (I₃ ⊗ₖ G) := by
  show _ * _ = _ * _
  rw [← mul_kronecker_mul,← mul_kronecker_mul,mul_one,one_mul,mul_one,one_mul]

/-- Keeping the undeformed squared masses and Gram requires only unitarity.
Keeping the original map itself will impose a stronger condition. -/
theorem sameGram (Y : Three) : gram Y = gram 1 ↔ Y ∈ Basis := by
  rw [gram,gram,conjTranspose_one,one_mul,Matrix.mem_unitaryGroup_iff',
    Matrix.star_eq_conjTranspose]
  exact (smul_right_injective _ (by norm_num : (1/2:ℂ) ≠ 0)).eq_iff

/-- The insertion weight is unique for any nonzero matrix. -/
theorem channel (Y : Three) (x : Family.EvenFive) (k : Fin 2) :
    Yukawa.allowed Y x (DoubletFlow.weight k) ↔ Y = 0 ∨ k = DoubletFlow.column x := by
  rw [Yukawa.family_freedom]
  fin_cases k <;> cases e : x.val 4 <;>
    norm_num [DoubletFlow.weight,DoubletFlow.column,Gauge.hypercharge,e]

private theorem faithful {M N : Three} (h : M ⊗ₖ I₅ = N ⊗ₖ I₅) : M = N := by
  ext f g
  simpa using congrArg (fun D : F => D (f,0) (g,0)) h

/-- If the original pole is required, even a unitary change of Y must be trivial. -/
theorem fixedPole {A : V} (ha : Aᴴ * A = (2:ℂ) • (1:F)) (Y : Three) :
    DoubletMap.Extends A (DoubletMap.insert (change A Y)) ↔ Y = 1 := by
  rw [DoubletMap.unique]
  constructor
  · intro h
    have e := congrFun h EightPulse.origin
    rw [DoubletMap.insert,DoubletMap.insert,DoubletMap.origin] at e
    have eq : change A Y = A := by
      ext f g
      simpa using congrArg (fun D : DoubletMap.Map => D (f,0) (g,0)) e
    have t := congrArg (fun M : V => Aᴴ * M) eq
    dsimp only [change] at t
    rw [← Matrix.mul_assoc,ha,Matrix.smul_mul,Matrix.one_mul] at t
    apply faithful
    rw [Matrix.one_kronecker_one]
    exact (smul_right_injective _ (by norm_num : (2:ℂ) ≠ 0)) t
  · rintro rfl
    rw [change,Matrix.one_kronecker_one,Matrix.mul_one]

theorem staticGram {A : V} (ha : Aᴴ * A = (2:ℂ) • (1:F)) (Y : Three) :
    (static A Y)ᴴ * static A Y = lift (gram Y) := by
  have size : Higgs.size (Higgs.neutral (1/2)) = 1/4 := by
    norm_num [Higgs.neutral,Higgs.size,Complex.normSq_apply]
  unfold static DoubletMap.insert change lift gram
  rw [conjTranspose_kronecker,← mul_kronecker_mul,DoubletMap.gram,size,
    conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ Aᴴ,ha,Matrix.mul_smul,
    Matrix.mul_one,Matrix.smul_mul,conjTranspose_kronecker,← mul_kronecker_mul,
    conjTranspose_one,one_mul,smul_kronecker,kronecker_smul,smul_kronecker,
    smul_kronecker,smul_smul]
  norm_num

def masses (m : Fin 3 → ℝ) : Three := diagonal fun i => (m i : ℂ)^2
def rotated (m : Fin 3 → ℝ) (U : Basis) := U.val * masses m * U.valᴴ
def witness (m : Fin 3 → ℝ) (U : Basis) : Three :=
  (Real.sqrt 2 : ℂ) • (diagonal (fun i => (m i : ℂ)) * U.valᴴ)

theorem realize (m : Fin 3 → ℝ) (U : Basis) : gram (witness m U) = rotated m U := by
  have sq : (Real.sqrt 2 : ℂ)^2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (2:ℝ) ≥ 0)
  have real : star (fun i => (m i : ℂ)) = fun i => (m i : ℂ) := by ext; simp
  rw [gram,witness,conjTranspose_smul,conjTranspose_mul,conjTranspose_conjTranspose,
    diagonal_conjTranspose,real,Matrix.smul_mul,Matrix.mul_smul,smul_smul,smul_smul,
    Complex.star_def,Complex.conj_ofReal,mul_assoc (1/2 : ℂ),← pow_two,sq]
  norm_num
  rw [← Matrix.mul_assoc, Matrix.mul_assoc U.val,diagonal_mul_diagonal]
  simp [rotated,masses,pow_two]

theorem spectrum (m : Fin 3 → ℝ) (U : Basis) :
    (rotated m U).charpoly = ∏ i, (X - C ((m i : ℂ)^2)) := by
  have h : U.valᴴ * U.val = 1 := Matrix.mem_unitaryGroup_iff'.mp U.property
  rw [rotated,Matrix.charpoly_mul_comm,← Matrix.mul_assoc,h,one_mul,masses,
    Matrix.charpoly_diagonal]

variable {L G : Type*} {S : Foundation.Root.Consequence L G}
    {y : (ℝ → Trial) × AllScales}

/-- Fixed run, scale and matching. The original map has one squared mass.
Any extra family matrix satisfying the unchanged pole condition gives that same map. -/
theorem original (r : Entailment.run S y) (H : ℝ) {i j : Fin 3} (ne : i ≠ j) :
    let A := paired i j 2
    Higgs.balance BeforeProjection.energy (Higgs.neutral (1/2)) 0 ∧
    (static A 1)ᴴ * static A 1 = (1/2:ℂ) • (1:DoubletMap.Square) ∧
    ∀ Y, DoubletMap.Extends A (DoubletMap.insert (change A Y)) ↔ Y = 1 := by
  have h := DoubletMap.actual r H ne
  refine ⟨(ElectroweakMass.static_iff (by norm_num : (0:ℝ) < 1/2)).mpr rfl,?_,fixedPole h⟩
  rw [staticGram h,gram,lift,conjTranspose_one,one_mul,smul_kronecker,smul_kronecker,
    one_kronecker_one,one_kronecker_one]

/-- A matrix that passes the neutral insertion test on every pattern and
has the stated input mass operator for every matching. -/
structure Fits (Y : Three) (M : Three) : Prop where
  allowed : ∀ x, Yukawa.allowed Y x (DoubletFlow.weight (DoubletFlow.column x))
  family : gram Y = M
  full : ∀ i j, i ≠ j → (static (paired i j 2) Y)ᴴ * static (paired i j 2) Y = lift M

theorem freedom (r : Entailment.run S y) (H : ℝ) (m : Fin 3 → ℝ) (U : Basis) :
    Fits (witness m U) (rotated m U) := by
  refine ⟨fun x => (channel _ x _).mpr (.inr rfl),realize m U,?_⟩
  intro i j ne
  rw [staticGram (DoubletMap.actual r H ne),realize]

/-- Two sectors with the same family coordinates can have any relative unitary
basis. For degenerate masses the choice inside a degenerate space is redundant. -/
theorem relative (r : Entailment.run S y) (H : ℝ) (m n : Fin 3 → ℝ) (U : Basis) :
    ∃ Y Z : Three, Fits Y (masses m) ∧ Fits Z (rotated n U) ∧
      (gram Y).charpoly = ∏ i, (X - C ((m i : ℂ)^2)) ∧
      (gram Z).charpoly = ∏ i, (X - C ((n i : ℂ)^2)) := by
  have one : rotated m 1 = masses m := by
    change I₃ * masses m * I₃ᴴ = _
    rw [conjTranspose_one,one_mul,mul_one]
  refine ⟨_,_,one ▸ freedom r H m 1,freedom r H n U,?_,?_⟩
  · rw [realize,spectrum]
  · rw [realize,spectrum]

/-- A unitary acting by i on the symmetric line and fixing its orthogonal plane. -/
def complexTurn : Three := fun i j => (if i = j then 1 else 0) + (Complex.I-1)/3

set_option maxHeartbeats 1400000 in
theorem unitaryTurn : complexTurn ∈ Basis := by
  rw [Matrix.mem_unitaryGroup_iff,Matrix.star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply,Fin.sum_univ_three,complexTurn,Matrix.one_apply,
      Complex.star_def,div_eq_mul_inv] <;> ring_nf <;> rw [Complex.I_sq] <;> ring

def turn : Basis := ⟨complexTurn,unitaryTurn⟩
def invariant (A B : Three) := (A*B - B*A).det

set_option maxHeartbeats 3000000 in
theorem phase :
    invariant (masses ![1,2,3]) (rotated ![2,3,4] turn) = 22400*Complex.I/3 := by
  let B := rotated ![2,3,4] turn
  have eq : B = !![70/9, 19/9 + 5*Complex.I/3, -2/9 + 4*Complex.I;
    19/9 - 5*Complex.I/3, 85/9, -17/9 + 7*Complex.I/3;
    -2/9 - 4*Complex.I, -17/9 - 7*Complex.I/3, 106/9] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [B,rotated,turn,masses,Matrix.mul_apply,Fin.sum_univ_three,complexTurn,
        Matrix.diagonal,Complex.star_def,div_eq_mul_inv] <;> ring_nf <;> rw [Complex.I_sq] <;> ring
  change invariant _ B = _
  rw [eq,invariant,Matrix.det_fin_three]
  simp only [masses,Matrix.sub_apply,Matrix.diagonal_mul,Matrix.mul_diagonal]
  apply Complex.ext <;> norm_num [div_eq_mul_inv]

theorem invariant_basis (A B : Three) (U : Basis) :
    invariant (U.val * A * U.valᴴ) (U.val * B * U.valᴴ) = invariant A B := by
  have h : U.valᴴ * U.val = 1 := Matrix.mem_unitaryGroup_iff'.mp U.property
  have prod (M N : Three) :
      U.val * M * U.valᴴ * (U.val * N * U.valᴴ) = U.val * (M*N) * U.valᴴ := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U.valᴴ,h,one_mul]
  rw [invariant,invariant,prod,prod,← Matrix.sub_mul,← Matrix.mul_sub,
    Matrix.det_mul,Matrix.det_mul,mul_comm _ U.valᴴ.det,← mul_assoc,
    ← Matrix.det_mul,h,Matrix.det_one,one_mul]

/-- Identical mass spectra, different simultaneous-unitary invariants.
The input run and the first family matrix are common to the two tests. -/
theorem sameSpectra (r : Entailment.run S y) (H : ℝ) :
    ∃ Y Z W, Fits Y (masses ![1,2,3]) ∧ Fits Z (masses ![2,3,4]) ∧
      Fits W (rotated ![2,3,4] turn) ∧
      (gram Z).charpoly = (gram W).charpoly ∧
      invariant (gram Y) (gram Z) = 0 ∧
      invariant (gram Y) (gram W) = 22400*Complex.I/3 ∧
      invariant (gram Y) (gram W) ≠ 0 := by
  obtain ⟨Y,W,hY,hW,_,_⟩ := relative r H ![1,2,3] ![2,3,4] turn
  obtain ⟨Z,_,hZ,_,_,_⟩ := relative r H ![2,3,4] ![1,2,3] turn
  refine ⟨Y,Z,W,hY,hZ,hW,?_,?_,?_,?_⟩
  · rw [hZ.family,hW.family,spectrum,masses,charpoly_diagonal]
  · rw [hY.family,hZ.family,invariant,masses,masses,diagonal_mul_diagonal,
      diagonal_mul_diagonal]
    simp [mul_comm]
  · rw [hY.family,hW.family,phase]
  · rw [hY.family,hW.family,phase]
    exact div_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) (by norm_num)

private theorem lift_mul (A B : Three) : lift (A*B) = lift A * lift B := by
  rw [lift,lift,lift,← mul_kronecker_mul,← mul_kronecker_mul,one_mul,one_mul]

/-- The full 30-column Gram repeats each of the three squared masses ten times. -/
theorem fullSpectrum (r : Entailment.run S y) (H : ℝ) {i j : Fin 3} (ne : i ≠ j)
    (m : Fin 3 → ℝ) (U : Basis) :
    let D := static (paired i j 2) (witness m U)
    (Dᴴ * D).charpoly = ∏ f, (X - C ((m f : ℂ)^2))^10 := by
  have h : U.valᴴ * U.val = 1 := Matrix.mem_unitaryGroup_iff'.mp U.property
  dsimp only
  rw [(freedom r H m U).full i j ne,rotated,lift_mul,Matrix.charpoly_mul_comm,
    ← lift_mul,← Matrix.mul_assoc,h,one_mul,masses,lift,← Matrix.diagonal_one,
    ← Matrix.diagonal_one,Matrix.diagonal_kronecker_diagonal,
    Matrix.diagonal_kronecker_diagonal,Matrix.charpoly_diagonal,
    Fintype.prod_prod_type,Fintype.prod_prod_type]
  simp [← pow_mul]

open SlotOrbit EightBridge

private theorem orderEntry (M : Three) (i j : Fin 3) (ne : i ≠ j) (f g : Fin 3) :
    (M * order i j) (slot i j f) g = M (slot i j f) (slot i j g) ∧
    (order i j * M) (slot i j f) g = M f g := by
  have inj := (determination.{0,0}.mixed.spare i j ne).1
  simp [Matrix.mul_apply,order,inj.eq_iff]

/-- Preserving all six order maps alone fixes one common diagonal entry
and one common off-diagonal entry. -/
theorem orderShape (M : Three) : KeepsOrders M ↔
    ∀ f g, M f g = if f = g then M 0 0 else M 0 1 := by
  constructor
  · intro h f g
    have same (i j : Fin 3) (ne : i ≠ j) (k l : Fin 3) :
        M (slot i j k) (slot i j l) = M k l := by
      obtain ⟨a,b⟩ := orderEntry M i j ne k l
      rw [(h i j ne).eq,b] at a
      exact a.symm
    split
    · subst g
      obtain ⟨i,j,ne,e⟩ :=
        (show ∀ a : Fin 3, ∃ i j, i ≠ j ∧ slot i j 0 = a by decide) f
      rw [← e,same i j ne]
    · rename_i diff
      obtain ⟨i,j,ne,e,d⟩ := (show ∀ a b : Fin 3, a ≠ b →
        ∃ i j, i ≠ j ∧ slot i j 0 = a ∧ slot i j 1 = b by decide) f g diff
      rw [← e,← d,same i j ne]
  · intro h i j ne
    have bij := determination.{0,0}.mixed.spare i j ne
    show M * order i j = order i j * M
    ext k l
    obtain ⟨f,rfl⟩ := bij.2 k
    obtain ⟨a,b⟩ := orderEntry M i j ne f l
    rw [a,b,h _ _,h f l]
    simp only [bij.1.eq_iff]

/-- The order symmetry enforces at least a double eigenvalue. -/
theorem orderDegeneracy (M : Three) (h : KeepsOrders M) :
    M.charpoly = (X-C (M 0 0 - M 0 1))^2 * (X-C (M 0 0 + 2*M 0 1)) := by
  have shape := (orderShape M).mp h
  have e : M = !![M 0 0,M 0 1,M 0 1; M 0 1,M 0 0,M 0 1; M 0 1,M 0 1,M 0 0] := by
    ext i j
    rw [shape i j]
    fin_cases i <;> fin_cases j <;> rfl
  nth_rw 1 [e]
  rw [Matrix.charpoly,Matrix.det_fin_three]
  norm_num [Matrix.charmatrix_apply_eq,Matrix.charmatrix_apply_ne,map_ofNat]
  ring

/-- Adding the six transported Gram lines forces a scalar. Lines alone
admit every diagonal hierarchy but forbid a nonzero mixing invariant. -/
theorem symmetry (Y : Three) :
    (KeepsLines (gram Y) ↔ gram Y = Matrix.diagonal (gram Y).diag) ∧
    (KeepsLines (gram Y) ∧ KeepsOrders (gram Y) ↔ ∃! c : ℂ, gram Y = c • I₃) ∧
    (KeepsLines (gram Y) → ∀ Z, KeepsLines (gram Z) → invariant (gram Y) (gram Z) = 0) := by
  have b := determination.{0,0}.mixed
  refine ⟨SlotOrbit.diagonal b _,SlotOrbit.scalar b _,?_⟩
  intro p Z q
  rw [(SlotOrbit.diagonal b _).mp p,(SlotOrbit.diagonal b _).mp q,invariant,
    diagonal_mul_diagonal,diagonal_mul_diagonal]
  simp [mul_comm]

/-- Complex conjugation reverses the sign of the imaginary invariant.
Consequently the mixed example cannot be made simultaneously real. -/
theorem noRealBasis (U : Basis) :
    let A := U.val * masses ![1,2,3] * U.valᴴ
    let B := U.val * rotated ![2,3,4] turn * U.valᴴ
    ¬ (A.map (star : ℂ → ℂ) = A ∧ B.map (star : ℂ → ℂ) = B) := by
  let A := U.val * masses ![1,2,3] * U.valᴴ
  let B := U.val * rotated ![2,3,4] turn * U.valᴴ
  dsimp only
  rintro ⟨ha,hb⟩
  have ta : Aᴴ = Aᵀ := congrArg Matrix.transpose ha
  have tb : Bᴴ = Bᵀ := congrArg Matrix.transpose hb
  have eq : star (invariant A B) = invariant A B := by
    rw [invariant,← Matrix.det_conjTranspose,conjTranspose_sub,conjTranspose_mul A B,
      conjTranspose_mul B A,ta,tb,← Matrix.transpose_mul A B,← Matrix.transpose_mul B A,
      ← Matrix.transpose_sub,Matrix.det_transpose]
  unfold A B at eq
  rw [invariant_basis,phase] at eq
  have q := congrArg Complex.im eq
  norm_num [Complex.star_def,div_eq_mul_inv] at q

/-- Full symmetry is equivalent to equality of the three squared masses,
independently of the chosen basis. -/
theorem equal_iff (m : Fin 3 → ℝ) (U : Basis) :
    KeepsLines (rotated m U) ∧ KeepsOrders (rotated m U) ↔
      ∀ f g, (m f)^2 = (m g)^2 := by
  have left : U.valᴴ * U.val = 1 := Matrix.mem_unitaryGroup_iff'.mp U.property
  have right : U.val * U.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.property
  constructor
  · intro h
    obtain ⟨c,e,_⟩ := (SlotOrbit.scalar determination.{0,0}.mixed _).mp h
    have d := congrArg (fun M : Three => U.valᴴ * M * U.val) e
    dsimp only [rotated] at d
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,left,one_mul,Matrix.mul_assoc,left,mul_one,
      Matrix.mul_smul,mul_one,Matrix.smul_mul,left] at d
    have val (i : Fin 3) : (m i : ℂ)^2 = c := by
      simpa [masses] using congrArg (fun M : Three => M i i) d
    intro f g
    exact_mod_cast (val f).trans (val g).symm
  · intro h
    have e : masses m = ((m 0 : ℂ)^2) • I₃ := by
      ext f g
      by_cases ne : f = g
      · subst g
        simpa [masses] using (show (m f : ℂ)^2 = (m 0 : ℂ)^2 by exact_mod_cast h f 0)
      · simp [masses,ne]
    rw [rotated,e,Matrix.mul_smul,mul_one,Matrix.smul_mul,right]
    have c (N : Three) : Commute (((m 0 : ℂ)^2) • I₃) N := by
      show _ * _ = _ * _
      simp
    exact ⟨fun _ _ _ => c _, fun _ _ _ => c _⟩

/-- With MU the single run supports the whole set of charge-compatible
extensions, even with the four cubic channel strengths fixed to one.
The cubic and family tests are separate conditions. -/
theorem underMU (mu : S.MU) (H : ℝ) :
    ∃! y, Entailment.run S y ∧
      (∀ i, ∀ x ∈ Cubic.level i, Cubic.degree (fun _ => 1) i x = 10) ∧
      (∀ m U, Fits (witness m U) (rotated m U)) ∧
      ∀ i j : Fin 3, i ≠ j →
        ∀ Y, DoubletMap.Extends (paired i j 2)
          (DoubletMap.insert (change (paired i j 2) Y)) ↔ Y = 1 := by
  obtain ⟨z,r,unique⟩ := (determination.entailment S).determined.mp mu
  exact ⟨z,⟨r,(determination.{0,0}.cubic.equal _ _).mpr (by simp),
    freedom r H,fun i j ne => (original r H ne).2.2⟩,fun w q => unique w q.1⟩

end
end Physics.FamilyMass
