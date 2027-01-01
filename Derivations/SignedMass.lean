module

public import Derivations.BeforeProjection
public import Derivations.Dirac

@[expose] public section

/-! The mixed eight-mode contraction supplies the signed map `coupling`, a matrix with 66 rows and
15 columns. The statements here are about its Gram matrix, the maps obtained from it by the
normalization `normal`, and the scalar field correlations that match the resulting squared mass. -/
namespace Physics.SignedMass
noncomputable section
open Pairing EightBridge BeforeProjection Equilibrium.Round
open Single hiding Output axis L
open scoped Kronecker Matrix ComplexOrder
open FieldTheory.Vacuum.WeylBasis
open FieldTheory.Scalar.RoundBasis FieldTheory.Scalar.RoundClosed
open FieldTheory.Scalar.RoundEigenvalues
set_option maxHeartbeats 1200000

abbrev F := Matrix Input Input ℂ
abbrev V := Matrix Output Input ℂ
local notation "I₅" => (1 : Matrix (Fin 5) (Fin 5) ℂ)
local notation "I₃" => (1 : Matrix (Fin 3) (Fin 3) ℂ)

/-- Take the Gram matrix of `coupling i j` minus the identity on the family index at the first of
the five inner labels. By `line`, for i ≠ j this projects onto the middle packet, whose
complementary mode is `slot i j 1`. -/
def excess (i j : Fin 3) : EightCurrent.Three := fun f g =>
  ((coupling i j)ᴴ * coupling i j - (1:F)) (f,0) (g,0)

theorem line (b : EightBridge.Facts) (i j : Fin 3) (h : i ≠ j) :
    excess i j = Pairing.P ∧
    (∀ f g, excess i j f g = axis (slot i j 1) (slot i j f) (slot i j g)) ∧
    (coupling i j)ᴴ * coupling i j - (1:F) = excess i j ⊗ₖ I₅ := by
  have l : excess i j = P := by
    ext f g
    fin_cases f <;> fin_cases g <;> norm_num [excess,b.gram i j h,P,Matrix.diagonal_apply,
      Matrix.one_apply]
  rw [l]
  refine ⟨rfl,?_,?_⟩
  · intro f g
    fin_cases f <;> fin_cases g <;>
      simp [P,axis,(b.spare i j h).1.eq_iff]
  · rw [b.gram i j h]
    ext ⟨a,f⟩ ⟨c,g⟩
    fin_cases a <;> fin_cases c <;>
      norm_num [P,Matrix.diagonal_apply, Matrix.one_apply]
    split <;> norm_num

theorem calibration (b : EightBridge.Facts) (i j : Fin 3) (h : i ≠ j)
    {s : ℝ} (test : Statement s) (X : F) :
    X.PosSemidef ∧ (coupling i j * X)ᴴ * (coupling i j * X) = (s:ℂ) • (1:F) ↔
      X = normal s ⊗ₖ I₅ := by
  have S : (I₃-P)*(I₃-P)ᴴ = 1-P := by
    ext f g
    fin_cases f <;> fin_cases g <;>
      norm_num [P,Matrix.mul_apply,Fin.sum_univ_three,Matrix.one_apply,Matrix.diagonal_apply]
  obtain ⟨_,_,_,_,_,_,_,_,gram,pol,_⟩ := test
  have e : (coupling i j)ᴴ * coupling i j = (L (1-P) ⊗ₖ I₅)ᴴ * (L (1-P) ⊗ₖ I₅) := by
    obtain ⟨l,_,r⟩ := line b i j h
    rw [l] at r
    rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,
      Matrix.conjTranspose_one,one_mul,(gram _).mpr S,Matrix.add_kronecker,
      Matrix.one_kronecker_one,add_comm,← r,sub_add_cancel]
  have p := (pol _ S).2.2 X
  rw [Matrix.conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Xᴴ,e]
  rw [Matrix.conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Xᴴ] at p
  exact p

def paired (i j : Fin 3) (s : ℝ) : V := coupling i j * (normal s ⊗ₖ I₅)

def block (A : V) : Matrix Addr Addr ℂ := Matrix.fromBlocks 0 Aᴴ A 0

/-- The off-diagonal self-adjoint block squares to s on the paired
subspace and vanishes on the complementary output directions. -/
theorem polynomial {s : ℝ} {A : V} (g : Aᴴ * A = (s:ℂ) • (1:F)) :
    (block A)ᴴ = block A ∧ block A ^ 3 = (s:ℂ) • block A := by
  constructor
  · simp [block,Matrix.fromBlocks_conjTranspose]
  · have l : A*Aᴴ*A = (s:ℂ) • A := by
      rw [Matrix.mul_assoc,g,Matrix.mul_smul,Matrix.mul_one]
    simp [block,pow_succ,Matrix.fromBlocks_multiply,g,l,Matrix.smul_mul,
      Matrix.fromBlocks_smul]

open Polynomial (X C) in
private theorem block_square_charpoly {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] {A : Matrix J I ℂ} {t : ℂ}
    (g : Aᴴ * A = t • (1 : Matrix I I ℂ)) (le : Fintype.card I ≤ Fintype.card J) :
    let B := Matrix.fromBlocks (0 : Matrix I I ℂ) Aᴴ A (0 : Matrix J J ℂ)
    (B ^ 2).charpoly =
      X ^ (Fintype.card J - Fintype.card I) * (X - C t) ^ (Fintype.card I * 2) := by
  let B := Matrix.fromBlocks (0 : Matrix I I ℂ) Aᴴ A (0 : Matrix J J ℂ)
  have e : B ^ 2 = Matrix.fromBlocks (Aᴴ * A) 0 0 (A * Aᴴ) := by
    simp [B,pow_two,Matrix.fromBlocks_multiply]
  have h : (Aᴴ * A).charpoly = (X - C t) ^ Fintype.card I := by
    rw [g,← Matrix.diagonal_one,← Matrix.diagonal_smul,Matrix.charpoly_diagonal]
    simp only [Pi.smul_apply,smul_eq_mul,mul_one,Finset.prod_const,Finset.card_univ]
  dsimp only
  rw [e,Matrix.charpoly_fromBlocks_zero₁₂,Matrix.charpoly_mul_comm_of_le A Aᴴ le,h,pow_mul]
  ring

open Polynomial (X C) in
theorem spectrum {s : ℝ} {A : V} (g : Aᴴ * A = (s:ℂ) • (1:F)) :
    (block A ^ 2).charpoly = X^51 * (X - C (s:ℂ))^30 := by
  have h := block_square_charpoly g (by norm_num [Input,Pairing.Output])
  norm_num only [Input,Pairing.Output,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin] at h
  exact h

open Polynomial (X C) in
/-- Compute the two characteristic polynomials in their concrete dimensions. -/
theorem spectrum_direct {s : ℝ} {A : V} (g : Aᴴ * A = (s:ℂ) • (1:F)) :
    (block A ^ 2).charpoly = X^51 * (X - C (s:ℂ))^30 := by
  have e : block A ^ 2 = Matrix.fromBlocks (Aᴴ * A) 0 0 (A * Aᴴ) := by
    simp [block,pow_two,Matrix.fromBlocks_multiply]
  have h : (Aᴴ * A).charpoly = (X - C (s:ℂ))^15 := by
    rw [g,← Matrix.diagonal_one,← Matrix.diagonal_smul,Matrix.charpoly_diagonal]
    simp only [Pi.smul_apply,smul_eq_mul,mul_one,Finset.prod_const,
      Finset.card_univ,Fintype.card_prod,Fintype.card_fin]
  have q := Matrix.charpoly_mul_comm_of_le A Aᴴ (by norm_num [Input,Pairing.Output])
  norm_num only [Input,Pairing.Output,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin] at q
  rw [e,Matrix.charpoly_fromBlocks_zero₁₂]
  refine Eq.trans (congrArg₂ (· * ·) h (q.trans (congrArg (X^51 * ·) h))) ?_
  exact (show ∀ u v : Polynomial ℂ, u^15*(v^51*u^15) = v^51*u^30 by intros; ring) _ _

def vacuumPair : Cal × Cal := (⟨1,one_pos⟩,⟨2,by norm_num⟩)

def Match (C : Cov) (k : FieldTheory.Vacuum.WeylBasis.Mode) (m : ℝ) :=
  ∀ n : ℕ, |omega k| = (n:ℝ)+3/2 → ∀ a : FieldTheory.Scalar.RoundBasis.Mode 5,
    eigenvalue a = lambda 5 n →
      coeff (C (fullMode a)) a = ((Mass.level k m - 9/4)⁻¹ : ℝ)

theorem match_iff {z : AllScales} (hz : z ∈ models raw) (H : ℝ) {C : Cov}
    (hc : C ∈ (z.1 H).scalars) (p : Cal × Cal) (read : readsPair C p) (unit : p.1.val = 1)
    (k : FieldTheory.Vacuum.WeylBasis.Mode) (m : ℝ) :
    Match C k m ↔ m^2 = p.2.val := by
  let c := determination.{0,0}.direct.physics z hz
  have hv : C ∈ Observables.massiveCovariances 5 := by
    rw [(determination.{0,0}.direct.answer z).mp hz] at hc
    exact hc
  have test n w a e := c.mass.matching k n w a e C hv p read m
  simp only [unit,one_mul] at test
  obtain ⟨n,w,_,a,e⟩ := c.spectrum k
  exact ⟨fun all => (test n w a e).mp (all n w a e),
    fun v n w a e => (test n w a e).mpr v⟩

open Foundation.Root FieldTheory.Vacuum.ConcreteWeyl
universe u v
variable {L₀ : Type u} {G : Type v} {S : Consequence L₀ G}
  {y : (ℝ → Trial) × AllScales}

private theorem model (r : Entailment.run S y) : y.2 ∈ models raw := by
  rw [((determination.entailment S).complete y |>.mp r).2]
  exact (determination.{0,0}.direct.answer _).mpr rfl

/-- At each scale, the same local solution of Einstein’s vacuum equations can accompany every
positive squared mass s. Local geometries and scalar field correlations occupy separate entries of
the table. For each s there is exactly one scalar field correlation with measurements (1, s), the
common heat generator, a mass match exactly when m² = s, and the stated normalization of each signed
map. Distinct s require distinct correlations even with the same heat generator. -/
theorem fibre (r : Entailment.run S y) (H : ℝ) :
    ∃ v ∈ (y.2.1 H).patches, ∀ s : Cal, ∃! C : Cov,
      C ∈ (y.2.1 H).scalars ∧ readsPair C (⟨1,one_pos⟩,s) ∧
      generator C = closure coreGraph ∧
      (∀ k m, Match C k m ↔ m^2 = s.val) ∧
      ∀ X : F, ∀ i j : Fin 3, i ≠ j →
        (X.PosSemidef ∧ (coupling i j * X)ᴴ * (coupling i j * X) = (s.val:ℂ) • (1:F) ↔
          X = normal s.val ⊗ₖ I₅) := by
  let d := determination.{u,v}
  have hz := model r
  have c := d.direct.physics _ hz
  obtain ⟨p,hp,_⟩ := c.geometry.curved H
  refine ⟨p,hp,?_⟩
  intro s
  obtain ⟨C,⟨hc,read⟩,one⟩ := (d.vacuum.spectrum _ hz H).2.1 (⟨1,one_pos⟩,s)
  obtain ⟨q,⟨hq,stmt⟩,_⟩ := c.pairing H C hc
  have eq := ((c.heat H).extraction ⟨1,one_pos⟩ C hc).1.unique hq read
  subst q
  refine ⟨C, ⟨hc,read, ((c.heat H).extraction ⟨1,one_pos⟩ C hc).2.2,
    match_iff hz H hc _ read rfl,?_⟩,fun D z => one D ⟨z.1,z.2.1⟩⟩
  exact fun X i j hij => calibration d.mixed i j hij stmt X

/-- Three measurements give the same shift. They use the adjacent vacuum, the signed pairing and the
radial derivative of the missing current along the one direction among the three picked out by this
pairing. The full missing current has three such directions, as `Joint.total` shows. The unique
doubled evolution uses the square root of the shift. -/
theorem fromRun (r : Entailment.run S y) (H : ℝ) :
    ∃! C : Cov, C ∈ (y.2.1 H).scalars ∧ VacuumScalar.adjacent C ∧
      (∀ k m, Match C k m ↔ m^2 = 2) ∧
      (∀ x : Spinor × Spinor, ∃! u, u 0 = x ∧ Dirac.Solves (Real.sqrt 2) u) ∧
      ∀ i j : Fin 3, i ≠ j →
        let f := slot i j 1
        let A := paired i j 2
        excess i j = Pairing.P ∧
        (∀ a b, excess i j a b = axis f (slot i j a) (slot i j b)) ∧
        EightCurrent.silent (hidden f) ∧
        EightPulse.decode (EightPulse.read (hidden f)) = axis f ∧
        (∀ z, Gauge.unitPoint z → HasDerivAt
          (fun t : ℝ => response f (z + t • z)) ((2:ℝ) • z) 0) ∧
        (∀ X : F, X.PosSemidef ∧ (coupling i j * X)ᴴ * (coupling i j * X) = (2:ℂ) • (1:F)
          ↔ X = normal 2 ⊗ₖ I₅) ∧
        Aᴴ * A = (2:ℂ) • (1:F) ∧
        (block A ^ 2).charpoly = Polynomial.X^51 * (Polynomial.X - 2)^30 ∧
        (block A)ᴴ = block A ∧ block A ^ 3 = (2:ℂ) • block A := by
  let d := determination.{u,v}
  have hz := model r
  have c := d.direct.physics _ hz
  have vac := d.vacuum.spectrum _ hz H
  obtain ⟨C,⟨hc,adj⟩,one⟩ := vac.2.2.1
  have read : readsPair C vacuumPair := ((vac.2.2.2.1 C hc).mp adj vacuumPair).mpr rfl
  obtain ⟨q,⟨hq,stmt,_,evol⟩,_⟩ := Dirac.fromRun r H C hc
  have eq : q = vacuumPair := ((vac.2.2.2.1 C hc).mp adj q).mp hq
  subst q
  refine ⟨C, ⟨hc,adj,match_iff hz H hc _ read rfl,evol,?_⟩,fun D z => one D ⟨z.1,z.2.1⟩⟩
  intro i j h f A
  obtain ⟨gram,transport,_⟩ := line d.mixed i j h
  have p := (loss d.eightCurrent d.tomography).1 f
  have cal (X : F) := calibration d.mixed i j h (s := 2) stmt X
  norm_num only [Complex.ofReal_ofNat] at cal
  have g : Aᴴ * A = (2:ℂ) • (1:F) := ((cal _).mpr rfl).2
  refine ⟨gram,transport,p.2.1,p.2.2.2,fun _ hz => radial f hz,cal,g,?_,?_⟩
  · simpa [map_ofNat] using spectrum (s := 2) (A := A) (by simpa using g)
  have poly := polynomial (s := 2) (A := A) (by simpa using g)
  simpa using poly

end
end Physics.SignedMass
