module

public import Limits.CurvedField
public import Cascade
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

@[expose] public section

/-! # Conservation of the polarized current and the field algebra of square-integrable data -/

namespace Physics.EverySpace
noncomputable section
open FieldTheory.Cartan FieldTheory.Cartan.Contractions FieldTheory.Cartan.FieldVacuum Matrix Physics.CurvedField
open FieldTheory.Projections (contorsion)
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-- The current of two fields along direction a. -/
def current (φ ψ : Point → Fin 2 → ℂ) (a : Idx) (p : Point) : ℂ := star (φ p) ⬝ᵥ (S a *ᵥ ψ p)

/-- The covariant divergence of a vector field given by its components in the frame. -/
def divergence (v : Single.Patch) (J : Idx → Point → ℂ) (x : Point) : ℂ :=
  ∑ a, (fderiv ℝ (J a) x (axis v.E a x) + ∑ b, ((sign a * v.Γ x a b a : ℝ) : ℂ) * J b x)

theorem herm (a : Idx) : (S a)ᴴ = S a := by
  ext i j; fin_cases a <;> fin_cases i <;> fin_cases j <;> simp [S]

abbrev pick (i : Fin 2) : (Fin 2 → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) i

/-- The two connection terms combine to give the trace. -/
theorem balance (B : Idx → Idx → Idx → ℝ) (sk : ∀ a b c, B a b c = -B b a c) (φ ψ : Fin 2 → ℂ) :
    star ((∑ a, S a * lift (contorsion B) a) *ᵥ φ) ⬝ᵥ ψ + star φ ⬝ᵥ ((∑ a, S a * lift (contorsion B) a) *ᵥ ψ) =
      ∑ a, ∑ b, ((sign a * contorsion B a b a : ℝ) : ℂ) * (star φ ⬝ᵥ (S b *ᵥ ψ)) := by
  have z (a c) : B a a c = 0 := by have := sk a a c; linarith
  have r1 (c) : B 1 0 c = -B 0 1 c := sk _ _ _
  have s2 (c) : B 2 0 c = -B 0 2 c := sk _ _ _
  have s3 (c) : B 3 0 c = -B 0 3 c := sk _ _ _
  have s4 (c) : B 2 1 c = -B 1 2 c := sk _ _ _
  have s5 (c) : B 3 1 c = -B 1 3 c := sk _ _ _
  have s6 (c) : B 3 2 c = -B 2 3 c := sk _ _ _
  unfold lift contorsion
  simp only [Fin.sum_univ_four, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, S, P, sign, Pi.star_apply]
  simp [z, r1, s2, s3, s4, s5, s6]
  ring_nf
  simp only [Complex.I_sq]
  ring1

/-- The current of two solutions has zero divergence for the Levi-Civita connection. -/
theorem conserved {v : Single.Patch} (metric : ∀ x ∈ v.U, v.Γ x = levi v.E x) {φ ψ : Point → Fin 2 → ℂ}
    (s : Solves v φ) (t : Solves v ψ) : ∀ x ∈ v.U, divergence v (current φ ψ) x = 0 := by
  intro x hx
  obtain ⟨dφ, e⟩ := s x hx
  obtain ⟨dψ, f⟩ := t x hx
  have m := metric x hx
  have sk : ∀ a b c, bracket v.E x a b c = -bracket v.E x b a c := by
    intro a b c; simp only [bracket, map_sub, Pi.sub_apply]; ring
  have b := balance (bracket v.E x) sk (φ x) (ψ x)
  rw [show contorsion (bracket v.E x) = v.Γ x from m.symm] at b
  have d (a : Idx) (w : Point) : fderiv ℝ (current φ ψ a) x w =
      star (S a *ᵥ fderiv ℝ φ x w) ⬝ᵥ ψ x + star (φ x) ⬝ᵥ (S a *ᵥ fderiv ℝ ψ x w) := by
    have c (i) : HasFDerivAt (fun p => φ p i) ((pick i).comp (fderiv ℝ φ x)) x := (pick i).hasFDerivAt.comp x dφ.hasFDerivAt
    have c' (i) : HasFDerivAt (fun p => ψ p i) ((pick i).comp (fderiv ℝ ψ x)) x := (pick i).hasFDerivAt.comp x dψ.hasFDerivAt
    have cs (i) : HasFDerivAt (fun p => star (φ p i)) (Complex.conjCLE.toContinuousLinearMap.comp ((pick i).comp (fderiv ℝ φ x))) x :=
      Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp x (c i)
    have step : HasFDerivAt (fun p => ∑ i, star (φ p i) * ∑ j, S a i j * ψ p j)
        (∑ i, (star (φ x i) • (∑ j, S a i j • (pick j).comp (fderiv ℝ ψ x)) +
          (∑ j, S a i j * ψ x j) • Complex.conjCLE.toContinuousLinearMap.comp ((pick i).comp (fderiv ℝ φ x)))) x :=
      HasFDerivAt.fun_sum fun i _ => (cs i).fun_mul (HasFDerivAt.fun_sum fun j _ => (c' j).const_mul (S a i j))
    rw [show current φ ψ a = fun p => ∑ i, star (φ p i) * ∑ j, S a i j * ψ p j from rfl, step.fderiv]
    conv_rhs => rw [star_mulVec, herm]
    simp only [dotProduct, Matrix.mulVec, Matrix.vecMul, Fin.sum_univ_two, _root_.add_apply, _root_.smul_apply,
      ContinuousLinearMap.comp_apply, smul_eq_mul, Pi.star_apply, pick, ContinuousLinearMap.proj_apply, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply]
    simp only [RCLike.star_def]
    ring
  have e' : ∑ a, S a *ᵥ fderiv ℝ φ x (axis v.E a x) = -((∑ a, S a * lift (v.Γ x) a) *ᵥ φ x) := by
    rw [eq_neg_iff_add_eq_zero, ← e, Matrix.sum_mulVec, ← Finset.sum_add_distrib]
    simp only [mulVec_add, mulVec_mulVec]
  have f' : ∑ a, S a *ᵥ fderiv ℝ ψ x (axis v.E a x) = -((∑ a, S a * lift (v.Γ x) a) *ᵥ ψ x) := by
    rw [eq_neg_iff_add_eq_zero, ← f, Matrix.sum_mulVec, ← Finset.sum_add_distrib]
    simp only [mulVec_add, mulVec_mulVec]
  unfold divergence
  rw [Finset.sum_add_distrib]
  simp only [d]
  rw [Finset.sum_add_distrib, ← sum_dotProduct, ← star_sum, ← dotProduct_sum, e', f', star_neg, neg_dotProduct, dotProduct_neg]
  simp only [current]
  rw [← b]; ring

section Quantum
open FieldTheory.Vacuum FieldTheory.Vacuum.ConcreteWeyl FieldTheory.Vacuum.WeylBasis FieldTheory.Vacuum.ModeReadings
open FieldTheory.Vacuum.GlobalOccupation FieldTheory.Vacuum.FieldEvolution FieldTheory.Vacuum.WeylOccupation
open MeasureTheory

/-- Every separable complex Hilbert space admits a representation of the anticommutation relations in the field algebra. -/
theorem carried (K : Type*) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [TopologicalSpace.SeparableSpace K] :
    ∃ Φ : K →ₗ[ℂ] FieldAlgebra, (∀ u v, Φ u * star (Φ v) + star (Φ v) * Φ u = inner ℂ v u • (1 : FieldAlgebra)) ∧
      ∀ u v, Φ u * Φ v + Φ v * Φ u = 0 := by
  obtain ⟨w, b, hb⟩ := exists_hilbertBasis ℂ K
  have sep : Pairwise fun i j : w => 1 ≤ dist (b i) (b j) := by
    intro i j ne
    have o := b.orthonormal
    have z : inner ℂ (b i) (b j) = 0 := o.2 ne
    rw [dist_eq_norm]
    have h := norm_sub_sq (𝕜 := ℂ) (b i) (b j)
    rw [z, o.1 i, o.1 j] at h
    simp at h
    nlinarith [norm_nonneg (b i - b j)]
  have cw : Countable w := by
    have inj : Function.Injective b := fun i j e => by
      by_contra ne
      have : 1 ≤ dist (b i) (b j) := sep ne
      rw [e, dist_self] at this; linarith
    have disc : Pairwise (fun i j : w => Disjoint (Metric.ball (b i) (1/2)) (Metric.ball (b j) (1/2))) := by
      intro i j ne
      have : 1 ≤ dist (b i) (b j) := sep ne
      exact Metric.ball_disjoint_ball (by linarith)
    exact Pairwise.countable_of_isOpen_disjoint disc (fun _ => Metric.isOpen_ball) fun i => ⟨b i, Metric.mem_ball_self (by norm_num)⟩
  have _inf : Infinite Mode := by
    choose k hk using Physics.Frequency.attained
    exact Infinite.of_injective k fun a c e => by
      have := (hk a).symm.trans ((congrArg omega e).trans (hk c))
      have : (a:ℝ) = c := by linarith
      exact_mod_cast this
  obtain ⟨f⟩ := nonempty_embedding_nat w
  let g : w → Mode := fun i => Infinite.natEmbedding Mode (f i)
  have gi : Function.Injective g := (Infinite.natEmbedding Mode).injective.comp f.injective
  have ort : Orthonormal ℂ (fun i => completedBasis (g i)) := completedBasis.orthonormal.comp g gi
  let J : K →ₗᵢ[ℂ] FullSpinor := ort.orthogonalFamily.linearIsometry.comp b.repr.toLinearIsometry
  let Φ : K →ₗ[ℂ] FieldAlgebra :=
    { toFun u := field (J u)
      map_add' u v := by apply Subtype.ext; change physicalField (J (u+v)) = physicalField (J u) + physicalField (J v); rw [map_add, map_add]
      map_smul' c u := by rw [map_smul]; exact field_smul c (J u) }
  refine ⟨Φ, fun u v => ?_, fun u v => Observables.SmearedCAR.ordinary _ _⟩
  rw [← J.inner_map_map v u]
  exact Observables.SmearedCAR.mixed _ _

/-- Integrate the time component of the current against the given measure. -/
def charge (μ : Measure Point) (φ ψ : Point → Fin 2 → ℂ) : ℂ := ∫ p, current φ ψ 0 p ∂μ

/-- The CAR determine exactly when a field operator vanishes. -/
theorem vanishes {x : FieldAlgebra} {z : ℂ}
    (h : x * star x + star x * x = z • (1 : FieldAlgebra)) :
    x = 0 ↔ z = 0 := by
  have u : (1 : FieldAlgebra) ≠ 0 := by
    intro e
    have t : (1 : Operators) = 0 := congrArg Subtype.val e
    have b := vacuumState_one
    rw [t,map_zero] at b
    exact zero_ne_one b
  constructor
  · rintro rfl
    rw [zero_mul,mul_zero,add_zero] at h
    exact (smul_eq_zero.mp h.symm).resolve_right u
  · rintro rfl
    rw [zero_smul] at h
    have a := (add_eq_zero_iff_of_nonneg (mul_star_self_nonneg _) (star_mul_self_nonneg _)).mp h
    have n := CStarRing.norm_star_mul_self (x := x)
    rw [a.2,norm_zero] at n
    exact norm_eq_zero.mp (mul_self_eq_zero.mp n.symm)

/-- The slice pairing is the L² inner product. -/
theorem pairing {μ : Measure Point} {φ ψ : Point → Fin 2 → ℂ}
    (a : MemLp (fun p => WithLp.toLp 2 (φ p)) 2 μ)
    (b : MemLp (fun p => WithLp.toLp 2 (ψ p)) 2 μ) :
    inner ℂ (a.toLp _) (b.toLp _) = charge μ φ ψ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [a.coeFn_toLp,b.coeFn_toLp] with p f g
  rw [f,g,EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm]
  change _ = star (φ p) ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ψ p)
  rw [one_mulVec]

/-- Every linear representation of the charge anticommutator identifies exactly
    the fields equal almost everywhere on the slice. -/
theorem identifies {μ : Measure Point} {V : Submodule ℂ (Point → Fin 2 → ℂ)}
    (finite : ∀ ψ ∈ V, MemLp (fun p => WithLp.toLp 2 (ψ p)) 2 μ)
    {Φ : V →ₗ[ℂ] FieldAlgebra}
    (car : ∀ φ ψ, Φ φ * star (Φ ψ) + star (Φ ψ) * Φ φ = charge μ ψ φ • (1 : FieldAlgebra))
    (φ ψ : V) : Φ φ = Φ ψ ↔ φ.1 =ᵐ[μ] ψ.1 := by
  have a := finite _ (φ-ψ).property
  rw [← sub_eq_zero,← map_sub,vanishes (car _ _),← pairing a a,inner_self_eq_zero]
  have t : MemLp (0 : Point → EuclideanSpace ℂ (Fin 2)) 2 μ := MemLp.zero
  rw [← MemLp.toLp_zero t, MemLp.toLp_eq_toLp_iff]
  refine Filter.eventually_congr (Filter.Eventually.of_forall fun p => ?_)
  change WithLp.toLp 2 (φ.1 p - ψ.1 p) = (0 : EuclideanSpace ℂ (Fin 2)) ↔ φ.1 p = ψ.1 p
  change WithLp.toLp 2 (φ.1 p - ψ.1 p) = WithLp.toLp 2 0 ↔ _
  exact (WithLp.toLp_injective 2).eq_iff.trans sub_eq_zero

/-- Square-integrable data for any σ-finite measure give field operators with the charge
    anticommutator. Disjoint support gives a zero mixed anticommutator. -/
theorem quantum (μ : Measure Point) [SigmaFinite μ] (V : Submodule ℂ (Point → Fin 2 → ℂ))
    (finite : ∀ ψ ∈ V, MemLp (fun p => WithLp.toLp 2 (ψ p)) 2 μ) :
    ∃ Φ : V →ₗ[ℂ] FieldAlgebra, (∀ φ ψ, Φ φ * star (Φ ψ) + star (Φ ψ) * Φ φ = charge μ ψ φ • (1 : FieldAlgebra)) ∧
      (∀ φ ψ, Φ φ * Φ ψ + Φ ψ * Φ φ = 0) ∧
      ∀ φ ψ : V, (∀ p, φ.1 p = 0 ∨ ψ.1 p = 0) → Φ φ * star (Φ ψ) + star (Φ ψ) * Φ φ = 0 := by
  have : Fact ((2:ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  obtain ⟨Φ, mix, ord⟩ := carried (Lp (EuclideanSpace ℂ (Fin 2)) 2 μ)
  let J : V →ₗ[ℂ] Lp (EuclideanSpace ℂ (Fin 2)) 2 μ :=
    { toFun ψ := (finite ψ.1 ψ.2).toLp _
      map_add' φ ψ := (MemLp.toLp_add (finite φ.1 φ.2) (finite ψ.1 ψ.2)).symm ▸ rfl
      map_smul' c ψ := (MemLp.toLp_const_smul c (finite ψ.1 ψ.2)).symm ▸ rfl }
  have rule (φ ψ : V) : inner ℂ (J ψ) (J φ) = charge μ ψ φ :=
    pairing (finite _ ψ.2) (finite _ φ.2)
  have first (φ ψ : V) : (Φ ∘ₗ J) φ * star ((Φ ∘ₗ J) ψ) + star ((Φ ∘ₗ J) ψ) * (Φ ∘ₗ J) φ = charge μ ψ φ • (1 : FieldAlgebra) := by
    rw [← rule]; exact mix _ _
  refine ⟨Φ ∘ₗ J, first, fun φ ψ => ord _ _, fun φ ψ h => ?_⟩
  rw [first, charge, integral_congr_ae (g := fun _ => 0) (Filter.Eventually.of_forall fun p => ?_), integral_zero, zero_smul]
  rcases h p with h | h <;> simp [current, h]

end Quantum
end
end Physics.EverySpace
