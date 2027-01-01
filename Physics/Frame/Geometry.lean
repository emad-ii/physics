module

public import Physics.Cartan.Vacuum
public import Physics.Quantum.Field
public import Physics.Spinor.Boost
public import Physics.Spinor.Evolution

@[expose] public section

section
namespace Single
noncomputable section
open FieldTheory.Cartan FieldTheory.Cartan.RawRestrictions FieldTheory.Cartan.FourDimensions
open scoped ContDiff

structure Patch where
  E : FieldVacuum.Frame
  Γ : FieldVacuum.Connection
  U : Set FieldVacuum.Point

def regular (v : Patch) : Prop :=
  IsOpen v.U ∧ v.U.Nonempty ∧ FieldVacuum.LorentzOn v.U v.Γ ∧
  (∀ x ∈ v.U, ∀ i, ContDiffAt ℝ 2 (FieldVacuum.axis v.E i) x) ∧
  (∀ x ∈ v.U, DifferentiableAt ℝ (fun y => (v.E y).symm.toContinuousLinearMap) x)

def vacuum (h : Cal) (v : Patch) : Prop :=
  regular v ∧ ∀ (B : RawBiv) (V : RawVec), Admissible h.val B V →
    ∀ x ∈ v.U, originalVolumes B V (FieldVacuum.torsion v.E v.Γ x)
      (FieldVacuum.curvature v.E v.Γ x) = 0

def tangentMetric (p : Mat × Mat) (i j : J) :=
  polarized p (axis i.castSucc) (axis j.castSucc)
theorem tangent_metric (i j : J) : tangentMetric ground i j = lorentzMetric i j := by
  rw [tangentMetric, signed_chart, q_axis, lorentzMetric]
  by_cases hij : i = j
  · subst j
    by_cases hi : i = 0
    · subst i
      rw [show (0:J).castSucc = (0:Ix) from rfl]
      simp [sg,axis,mark,FieldTheory.RealForm.sign]
      rfl
    · have h : i.castSucc ≠ (0 : Ix) := by
        intro e
        exact hi (Fin.ext (congrArg (@Fin.val 5) e))
      rw [ite_eq_left rfl]
      simp [axis,sg,mark,FieldTheory.RealForm.sign,h]
      change (1 : ℝ) = if i = 0 then -1 else 1
      rw [ite_eq_right hi]
  · simp [axis,hij,Ne.symm hij]

def einstein (p : Mat × Mat) (a : ℝ) (v : Patch) : Prop :=
  regular v ∧ Set.EqOn v.Γ (FieldVacuum.levi v.E) v.U ∧
  ∀ x ∈ v.U, ∀ i j, curvatureRicci (FieldVacuum.curvature v.E (FieldVacuum.levi v.E) x) i j =
    (-3 * a) * tangentMetric p i j

theorem curved (h : Cal) : ∃ v, einstein ground (-(h.val^2)) v ∧
    ∀ x ∈ v.U, FieldVacuum.curvature v.E (FieldVacuum.levi v.E) x ≠ Contractions.constantCurvature (h.val^2) := by
  let k := Real.sqrt 3 * h.val
  have hk : k^2 = 3 * h.val^2 := by
    unfold k
    rw [mul_pow, Real.sq_sqrt (by norm_num : (3:ℝ) ≥ 0)]
  obtain ⟨ho,h0,hg,hf,hd,⟨he,hr⟩,hc⟩ := ProductField.product_in_einstein_graph k h.val hk h.property.ne'
  refine ⟨⟨ProductField.frame k,ProductField.normalizedConnection k,ProductGeometry.positivePatch k⟩,
    ⟨⟨ho,⟨_,h0⟩,hg,hf,hd⟩,he,?_⟩,hc⟩
  intro x hx i j
  rw [tangent_metric, neg_mul_neg]
  exact hr x hx i j

structure Geometry where
  coefficient : ℝ
  planes : Planes
  patch : Patch

end
end Single
end

section
namespace FieldTheory.Vacuum.Rival
open GlobalOccupation FieldEvolution WeylOccupation WeylBasis
open scoped lp ComplexOrder
noncomputable section

open FrameBoost ConcreteWeyl in
theorem has_mode : Nonempty Mode := by
  by_contra empty
  have hr : Set.range coreMode = ∅ := by
    ext x
    constructor
    · rintro ⟨k, rfl⟩
      exact (empty ⟨k⟩).elim
    · intro hx; exact False.elim hx
  have hz : pair 1 0 ∈ Submodule.span ℂ (Set.range coreMode) := by rw [coreMode_span]; trivial
  rw [hr, Submodule.span_empty, Submodule.mem_bot] at hz
  have he : ev 1 = 0 := by
    have eq : unpack (pair 1 0) = 0 := by rw [hz, map_zero]
    rw [pair, unpack.apply_symm_apply] at eq
    exact congrArg Prod.fst eq
  have hp : valP 1 = valP 0 := by
    apply (ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ) μ)
    change toL 1 = toL 0
    rw [map_zero]
    exact congrArg Subtype.val he
  let x : S := ⟨EuclideanSpace.single (0 : Fin 4) (1 : ℝ), mem_sphere_zero_iff_norm.mpr (by simp)⟩
  rw [map_one, map_zero] at hp
  exact one_ne_zero (show (1 : ℂ) = 0 from congrArg (fun f => f x) hp)

end
end FieldTheory.Vacuum.Rival
end

section
namespace Single
noncomputable section
open FrameBoost FrameBoost.Transport
open FieldTheory.Vacuum FieldTheory.Vacuum.ConcreteWeyl FieldTheory.Vacuum.ModeReadings FieldTheory.Vacuum.FieldEvolution
open FieldTheory.Vacuum.WeylBasis FieldTheory.Vacuum.WeylOccupation FieldTheory.Vacuum.GlobalOccupation
open scoped lp ComplexOrder ComplexConjugate

abbrev Flow := ℝ → (FieldAlgebra ≃⋆ₐ[ℂ] FieldAlgebra)

theorem star_phase (ν t : ℝ) : star (Evolution.phase ν t) = Evolution.phase (-ν) t := by
  rw [Complex.star_def, Evolution.phase, Evolution.phase, ← Complex.exp_conj]
  simp [Complex.conj_I]

end
end Single
end

section
namespace Single
noncomputable section
open FrameBoost FrameBoost.Transport
open FieldTheory.Vacuum FieldTheory.Vacuum.ConcreteWeyl FieldTheory.Vacuum.ModeReadings FieldTheory.Vacuum.FieldEvolution
open FieldTheory.Vacuum.WeylBasis FieldTheory.Vacuum.WeylOccupation
open scoped lp ComplexOrder

theorem eigen_phase (x : Spinor) (ν : ℝ) (hx : dirac x = (ν : ℂ) • x) (s : ℝ) :
    physicalEvolution s (embedIsometry x) = Evolution.phase ν s • embedIsometry x := by
  apply completedBasis.repr.injective
  have hf : completedBasis.repr (physicalEvolution s (embedIsometry x)) =
      Evolution.act omega s (completedBasis.repr (embedIsometry x)) :=
    completedBasis.repr.apply_symm_apply _
  rw [hf,map_smul]
  apply lp.ext
  funext k
  rw [Evolution.act_apply]
  change _ = Evolution.phase ν s * completedBasis.repr (embedIsometry x) k
  by_cases he : omega k = ν
  · rw [he]
  have eq := dirac_symmetric (coreMode k) x
  rw [coreMode_frequency, hx, inner_smul_left (𝕜 := ℂ) (E := Spinor), inner_smul_right (𝕜 := ℂ) (E := Spinor), Complex.conj_ofReal] at eq
  have hz : inner ℂ (coreMode k) x = 0 := by
    by_contra h
    exact he (Complex.ofReal_injective (mul_right_cancel₀ h eq))
  have van : inner ℂ (fullMode k) (embedIsometry x) = 0 :=
    (embed_inner (coreMode k) x).trans hz
  rw [HilbertBasis.repr_apply_apply, completedBasis_apply, van, mul_zero, mul_zero]

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 650000 in
theorem flow_unique (α β : Flow) (hm : ∀ t k, α t (algebraMode k) = β t (algebraMode k)) :
    α = β := by
  funext t
  have wordEq (l : List (Bool × Mode)) : α t (word algebraMode l) = β t (word algebraMode l) := by
    induction l with
    | nil => simp [word]
    | cons p tail ih =>
      have e : α t (letter algebraMode p) = β t (letter algebraMode p) := by
        obtain ⟨b,k⟩ := p
        cases b
        · exact hm t k
        · exact ((α t).map_star' _).trans ((congrArg star (hm t k)).trans ((β t).map_star' _).symm)
      rw [word,map_mul,map_mul,ih,e]
  have spanEq (x : FieldAlgebra) (hx : x ∈ Submodule.span ℂ (Set.range (word algebraMode))) :
      α t x = β t x := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨l,rfl⟩ := hx
      exact wordEq l
    | zero => simp
    | add _ _ _ _ hi hj => simp [hi,hj]
    | smul _ _ _ hi => simp [hi]
  apply DFunLike.ext
  intro x
  exact (closure_minimal (s := (↑(Submodule.span ℂ (Set.range (word algebraMode))) : Set FieldAlgebra))
    (fun _ hx => spanEq _ hx)
    (isClosed_eq (StarAlgEquiv.isometry (α t)).continuous (StarAlgEquiv.isometry (β t)).continuous))
    (mode_words_dense x)

end
end Single
end

