module

public import Derivations.FamilyMass

@[expose] public section

/-!
# Shared doublet dependence of the input masses

For any fixed pole, real homogeneity and spin covariance force the full
input Gram to vary by a common scalar. On the normalized signed map and
its fixed family deformations we identify the positive square-root scale,
including the zero doublet. Squared masses here mean the eigenvalues of
this input Gram. We do not assume all physical masses arise in this way.
-/
namespace Physics.SharedDoublet
noncomputable section
open Gauge (Pair)
open EightCurrent (Three)
open SignedMass (paired F V)
open DoubletMap (Extends Square)
open FamilyMass (change gram lift rotated masses Basis)
open Matrix
open scoped Kronecker ComplexOrder
open Polynomial (X C)
set_option maxHeartbeats 1800000

/-- Reference radius one half, as in `FamilyMass.static`. -/
def scale (z : Pair) := 2 * Real.sqrt (Higgs.size z)

theorem scale_sq (z : Pair) : scale z ^ 2 = 4 * Higgs.size z := by
  have h : 0 ≤ Higgs.size z := add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  rw [scale,mul_pow,Real.sq_sqrt h]
  ring

theorem scale_zero (z : Pair) : scale z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have q := scale_sq z
    rw [h,Higgs.size] at q
    have a := Complex.normSq_nonneg (z 0)
    have b := Complex.normSq_nonneg (z 1)
    funext i
    fin_cases i <;> change _ = (0:ℂ) <;> apply Complex.normSq_eq_zero.mp <;> dsimp <;> linarith
  · rintro rfl
    simp [scale,Higgs.size]

theorem scale_pos {z : Pair} (h : z ≠ 0) : 0 < scale z :=
  lt_of_le_of_ne (by unfold scale; positivity) (Ne.symm (mt (scale_zero z).mp h))

theorem scale_neutral (v : ℝ) : scale (Higgs.neutral v) = 2 * |v| := by
  have e : Higgs.size (Higgs.neutral v) = v^2 := by
    simp [Higgs.neutral,Higgs.size,Complex.normSq_apply,pow_two]
  rw [scale,e,Real.sqrt_sq_eq_abs]

variable {A : V} {D : Pair → DoubletMap.Map}

/-- No orthogonality or normalization assumption on the pole is needed. -/
theorem pole (e : Extends A D) (z : Pair) :
    (D z)ᴴ * D z = (Higgs.size z : ℂ) • ((Aᴴ * A) ⊗ₖ (1:Gauge.Two)) := by
  rw [(DoubletMap.unique _ _).mp e,DoubletMap.insert,conjTranspose_kronecker,
    ← mul_kronecker_mul,DoubletMap.gram,kronecker_smul]

theorem common (e : Extends A D) (z : Pair) :
    (D z)ᴴ * D z = (scale z : ℂ)^2 •
      ((D (Higgs.neutral (1/2)))ᴴ * D (Higgs.neutral (1/2))) := by
  have ref : Higgs.size (Higgs.neutral (1/2)) = 1/4 := by
    norm_num [Higgs.neutral,Higgs.size,Complex.normSq_apply]
  rw [pole e,pole e,smul_smul,← Complex.ofReal_pow,scale_sq,ref]
  push_cast
  ring_nf

theorem normalized (h : Aᴴ * A = (2:ℂ) • (1:F)) (e : Extends A D) (z : Pair) :
    (D z)ᴴ * D z = (2 * (Higgs.size z:ℂ)) • (1:Square) := by
  rw [(DoubletMap.unique _ _).mp e,DoubletMap.diagonal h]

theorem family (h : Aᴴ * A = (2:ℂ) • (1:F)) {Y : Three} (e : Extends (change A Y) D)
    (z : Pair) : (D z)ᴴ * D z = (scale z : ℂ)^2 • lift (gram Y) := by
  rw [common e,(DoubletMap.unique _ _).mp e]
  exact congrArg ((scale z : ℂ)^2 • ·) (FamilyMass.staticGram h Y)

/-- Any constant family matrix admits nonnegative reference masses.
The basis and these masses are chosen before the doublet. -/
theorem reference (Y : Three) :
    ∃ (m : Fin 3 → ℝ) (U : Basis), (∀ i, 0 ≤ m i) ∧ gram Y = rotated m U := by
  have p : PosSemidef (gram Y) :=
    (posSemidef_conjTranspose_mul_self Y).smul (by positivity : (0:ℂ) ≤ 1/2)
  let m (i : Fin 3) := Real.sqrt (p.isHermitian.eigenvalues i)
  refine ⟨m,p.isHermitian.eigenvectorUnitary,fun _ => Real.sqrt_nonneg _,?_⟩
  have q : masses m = diagonal (RCLike.ofReal ∘ p.isHermitian.eigenvalues) := by
    unfold masses
    congr 1
    funext i
    rw [← Complex.ofReal_pow,show m i ^ 2 = _ from Real.sq_sqrt (p.eigenvalues_nonneg i)]
    rfl
  rw [rotated,q]
  exact p.isHermitian.spectral_theorem

private theorem lift_mul (B C : Three) : lift (B*C) = lift B * lift C := by
  rw [lift,lift,lift,← mul_kronecker_mul,← mul_kronecker_mul,one_mul,one_mul]

private theorem spectral (m : Fin 3 → ℝ) (U : Basis) :
    (lift (rotated m U)).charpoly = ∏ f, (X - C ((m f : ℂ)^2))^10 := by
  have h : U.valᴴ * U.val = 1 := Matrix.mem_unitaryGroup_iff'.mp U.property
  rw [rotated,lift_mul,Matrix.charpoly_mul_comm,← lift_mul,← Matrix.mul_assoc,h,one_mul,
    masses,lift,← Matrix.diagonal_one,← Matrix.diagonal_one,Matrix.diagonal_kronecker_diagonal,
    Matrix.diagonal_kronecker_diagonal,Matrix.charpoly_diagonal,
    Fintype.prod_prod_type,Fintype.prod_prod_type]
  simp [← pow_mul]

theorem rescale (m : Fin 3 → ℝ) (U : Basis) (r : ℝ) :
    (r:ℂ)^2 • lift (rotated m U) = lift (rotated (fun i => r * m i) U) := by
  have diag : masses (fun i => r * m i) = (r:ℂ)^2 • masses m := by
    rw [masses,masses,← diagonal_smul]
    congr 1
    funext i
    simp [mul_pow]
  rw [lift,lift,rotated,rotated,diag,Matrix.mul_smul,Matrix.smul_mul,
    smul_kronecker,smul_kronecker]

/-- A common unitary basis and a mass triple for all doublets, including zero.
Each reference mass is multiplied by the same nonnegative real number.
The tenfold multiplicity is on the full 30-column input space. -/
theorem spectrum (h : Aᴴ * A = (2:ℂ) • (1:F)) (Y : Three) :
    ∃ (m : Fin 3 → ℝ) (U : Basis), (∀ i, 0 ≤ m i) ∧ gram Y = rotated m U ∧
    ∀ D, Extends (change A Y) D → ∀ z,
      (D z)ᴴ * D z = lift (rotated (fun i => scale z * m i) U) ∧
      ((D z)ᴴ * D z).charpoly = ∏ f, (X - C (((scale z * m f:ℝ) : ℂ)^2))^10 := by
  obtain ⟨m,U,nonneg,q⟩ := reference Y
  refine ⟨m,U,nonneg,q,fun D e z => ?_⟩
  rw [family h e,q,rescale]
  exact ⟨rfl,spectral _ _⟩

private theorem lift_inj : Function.Injective lift := by
  intro M N h
  ext i j
  simpa [lift] using congrArg (fun D : Square => D ((i,0),0) ((j,0),0)) h

/-- We now allow the family matrix to vary independently at each doublet.
This is a test of full Gram scaling, stronger than scaling of eigenvalues.
The exception at zero is necessary since that insertion vanishes for every Y. -/
theorem varying_iff (h : Aᴴ * A = (2:ℂ) • (1:F)) (Y : Pair → Three) (B : Three) :
    (∀ z, let T := DoubletMap.insert (change A (Y z)) z
      Tᴴ * T = (scale z:ℂ)^2 • lift (gram B)) ↔
    (∀ z, z ≠ 0 → gram (Y z) = gram B) := by
  have eq (z : Pair) := family h ((DoubletMap.unique (change A (Y z)) _).mpr rfl) z
  constructor
  · intro p z nz
    have q := (eq z).symm.trans (p z)
    have ne : (scale z:ℂ)^2 ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (scale_pos nz).ne')
    exact lift_inj ((smul_right_injective _ ne) q)
  · intro p z
    dsimp only
    rw [eq]
    by_cases hz : z = 0
    · simp [(scale_zero z).mpr hz]
    · rw [p z hz]

/-- Any output unitary acting on the family matrix, even a different one
at each doublet, passes the full Gram test. -/
theorem output (Y : Three) (U : Basis) : gram (U.val * Y) = gram Y := by
  have h : U.valᴴ * U.val = 1 := Matrix.mem_unitaryGroup_iff'.mp U.property
  rw [FamilyMass.gram,FamilyMass.gram,conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc U.valᴴ,h,one_mul]

/-- In contrast, realigning the input basis can change the full Gram
without changing a single mass at any radius. -/
theorem different_grams (h : Aᴴ * A = (2:ℂ) • (1:F)) :
    ∃ Y Z : Three, gram Y ≠ gram Z ∧ ∀ z,
      let D := DoubletMap.insert (change A Y) z
      let E := DoubletMap.insert (change A Z) z
      (Dᴴ * D).charpoly = (Eᴴ * E).charpoly := by
  let m : Fin 3 → ℝ := ![1,2,3]
  refine ⟨FamilyMass.witness m 1,FamilyMass.witness m FamilyMass.turn,?_,?_⟩
  · rw [FamilyMass.realize,FamilyMass.realize]
    intro he
    have eq := congrArg (fun X : Three => (X 0 0).re) he
    norm_num [m,rotated,masses,FamilyMass.turn,FamilyMass.complexTurn,
      Matrix.mul_apply,Fin.sum_univ_three,Complex.star_def,div_eq_mul_inv] at eq
  · intro z
    dsimp only
    have q (U : Basis) := family h ((DoubletMap.unique
      (change A (FamilyMass.witness m U)) _).mpr rfl) z
    rw [q,q,FamilyMass.realize,FamilyMass.realize,rescale,rescale,spectral,spectral]

private theorem multiset_iff (a b : Fin 3 → ℂ) (n : ℕ) (pos : 0 < n) :
    (∏ i, (X - C (a i))^n) = (∏ i, (X - C (b i))^n) ↔
    Finset.univ.val.map a = Finset.univ.val.map b := by
  let f := fun x : ℂ => X - C x
  have p (v : Fin 3 → ℂ) : (∏ i, (X - C (v i))^n) =
      ((Finset.univ.val.map v).map f).prod ^ n := by
    rw [Finset.prod_pow,Finset.prod_eq_multiset_prod,Multiset.map_map]
    rfl
  rw [p,p]
  constructor
  · intro eq
    have e := congrArg Polynomial.roots eq
    rw [Polynomial.roots_pow,Polynomial.roots_pow] at e
    simp only [f,Polynomial.roots_multiset_prod_X_sub_C] at e
    apply Multiset.ext.mpr
    intro x
    have q := (Multiset.ext.mp e) x
    rw [Multiset.count_nsmul,Multiset.count_nsmul] at q
    exact Nat.eq_of_mul_eq_mul_left pos q
  · intro e
    rw [e]

/-- For a fixed nonzero scale the full characteristic polynomial remembers
the family spectrum, including multiplicity and massless modes. -/
theorem recover_spectrum (Y Z : Three) {r : ℝ} (hr : r ≠ 0) :
    ((r:ℂ)^2 • lift (gram Y)).charpoly = ((r:ℂ)^2 • lift (gram Z)).charpoly ↔
    (gram Y).charpoly = (gram Z).charpoly := by
  obtain ⟨m,U,_,h⟩ := reference Y
  obtain ⟨n,V,_,k⟩ := reference Z
  rw [h,k,rescale,rescale,spectral,spectral,FamilyMass.spectrum,FamilyMass.spectrum]
  have b := multiset_iff (fun i => (m i:ℂ)^2) (fun i => (n i:ℂ)^2) 1 (by decide)
  simp only [pow_one] at b
  rw [b,multiset_iff _ _ _ (by decide)]
  have inj : Function.Injective (fun x : ℂ => (r:ℂ)^2*x) :=
    mul_right_injective₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hr))
  conv_rhs => rw [← Multiset.map_eq_map inj,Multiset.map_map,Multiset.map_map]
  simp only [Function.comp_def,Complex.ofReal_mul,mul_pow]

/-- The weaker test for squared masses alone. Family eigenvectors can vary. -/
theorem varying_spectrum_iff (h : Aᴴ * A = (2:ℂ) • (1:F)) (Y : Pair → Three) (B : Three) :
    (∀ z, let T := DoubletMap.insert (change A (Y z)) z
      (Tᴴ * T).charpoly = ((scale z:ℂ)^2 • lift (gram B)).charpoly) ↔
    (∀ z, z ≠ 0 → (gram (Y z)).charpoly = (gram B).charpoly) := by
  have eq (z : Pair) := family h ((DoubletMap.unique (change A (Y z)) _).mpr rfl) z
  constructor
  · intro p z nz
    apply (recover_spectrum (Y z) B (scale_pos nz).ne').mp
    rw [← eq]
    exact p z
  · intro p z
    dsimp only
    rw [eq]
    by_cases hz : z = 0
    · simp [(scale_zero z).mpr hz]
    · exact (recover_spectrum (Y z) B (scale_pos hz).ne').mpr (p z hz)

variable {L G : Type*} {S : Foundation.Root.Consequence L G}

/-- Keep every matching and scale in the same run. The family matrices
are independent inputs. Only the conditional scale law is universal here. -/
theorem underMU (mu : S.MU) (H : ℝ) :
    ∃! y, Entailment.run S y ∧
      ∀ i j : Fin 3, i ≠ j →
        let A := paired i j 2
        (∀ D, Extends A D → ∀ z, (D z)ᴴ * D z =
          (2 * (Higgs.size z:ℂ)) • (1:Square)) ∧
        (∀ Y, ∃ (m : Fin 3 → ℝ) (U : Basis), (∀ i, 0 ≤ m i) ∧ gram Y = rotated m U ∧
          ∀ D, Extends (change A Y) D → ∀ z,
            (D z)ᴴ * D z = lift (rotated (fun i => scale z * m i) U) ∧
            ((D z)ᴴ * D z).charpoly = ∏ f, (X - C (((scale z * m f:ℝ) : ℂ)^2))^10) := by
  obtain ⟨z,r,unique⟩ := (determination.entailment S).determined.mp mu
  refine ⟨z,⟨r,fun i j ne => ?_⟩,fun w q => unique w q.1⟩
  have h := DoubletMap.actual r H ne
  exact ⟨fun _ => normalized h,spectrum h⟩

end
end Physics.SharedDoublet
