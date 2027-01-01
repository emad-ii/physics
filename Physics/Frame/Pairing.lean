module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

section
namespace FieldTheory.Foundation
open Set Metric

section Radial
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem radial_connected {C : Set E} {r : ℝ} (hr : 0 < r) (hz : (0:E) ∉ C)
    (scale : ∀ a : ℝ, 0 < a → ∀ x ∈ C, a • x ∈ C) (hC : IsConnected C) :
    IsConnected (sphere (0:E) r ∩ C) := by
  let f : E → E := fun x => (r * ‖x‖⁻¹) • x
  have cont : ContinuousOn f C := by
    intro x hx
    apply (ContinuousAt.smul (continuousAt_const.mul
      (ContinuousAt.inv₀ continuousAt_id.norm ?_)) continuousAt_id).continuousWithinAt
    exact norm_ne_zero_iff.mpr (fun h => hz (h ▸ hx))
  have image_eq : f '' C = sphere (0:E) r ∩ C := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hyn : 0 < ‖y‖ := norm_pos_iff.mpr (fun h => hz (h ▸ hy))
      refine ⟨?_, scale _ (by positivity) y hy⟩
      simp [f, norm_smul, hr.le,
        mul_assoc, inv_mul_cancel₀ hyn.ne']
    · intro hx
      exact ⟨x, hx.2, by simp [f, mem_sphere_zero_iff_norm.mp hx.1, mul_inv_cancel₀ hr.ne']⟩
  rw [← image_eq]
  exact hC.image f cont

end Radial

def components {E : Type*} [TopologicalSpace E] (S : Set E) : Set (Set E) :=
  (fun x => connectedComponentIn S x) '' S

def twoComponents {E : Type*} [TopologicalSpace E] (S : Set E) : Prop :=
  ∃ a b : Set E, a ≠ b ∧ components S = {a,b}

private theorem two_open_pieces {E : Type*} [TopologicalSpace E] {S U W : Set E}
    (uo : IsOpen U) (wo : IsOpen W) (disj : Disjoint U W) (cover : S ⊆ U ∪ W)
    (uconn : IsConnected (S ∩ U)) (wconn : IsConnected (S ∩ W)) : twoComponents S := by
  have each (x : E) (hx : x ∈ S ∩ U) : connectedComponentIn S x = S ∩ U := by
    apply Subset.antisymm
    · have hc := connectedComponentIn_subset S x
      have hd := isPreconnected_connectedComponentIn (x := x) (F := S)
      have hsub := hd.subset_left_of_subset_union uo wo disj (hc.trans cover)
        ⟨x, mem_connectedComponentIn hx.1, hx.2⟩
      exact fun _ h => ⟨hc h, hsub h⟩
    · exact uconn.2.subset_connectedComponentIn hx inter_subset_left
  have each' (x : E) (hx : x ∈ S ∩ W) : connectedComponentIn S x = S ∩ W := by
    apply Subset.antisymm
    · have hc := connectedComponentIn_subset S x
      have hd := isPreconnected_connectedComponentIn (x := x) (F := S)
      have hsub := hd.subset_right_of_subset_union uo wo disj (hc.trans cover)
        ⟨x, mem_connectedComponentIn hx.1, hx.2⟩
      exact fun _ h => ⟨hc h, hsub h⟩
    · exact wconn.2.subset_connectedComponentIn hx inter_subset_left
  obtain ⟨u, hu⟩ := uconn.1
  obtain ⟨w, hw⟩ := wconn.1
  refine ⟨S ∩ U, S ∩ W, ?_, ?_⟩
  · intro h
    exact Set.disjoint_left.mp disj hu.2 ((h ▸ hu).2)
  · ext A
    constructor
    · rintro ⟨x, hx, rfl⟩
      rcases cover hx with hx' | hx'
      · simp [each x ⟨hx,hx'⟩]
      · simp [each' x ⟨hx,hx'⟩]
    · intro h
      rcases h with h | h
      · change A = S ∩ U at h
        exact ⟨u, hu.1, (each u hu).trans h.symm⟩
      · change A ∈ ({S ∩ W} : Set (Set E)) at h
        exact ⟨w, hw.1, (each' w hw).trans (mem_singleton_iff.mp h).symm⟩

section Hyperplane
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem positive_half_sphere (L : E →L[ℝ] ℝ) (nonzero : Function.Surjective L)
    {r : ℝ} (hr : 0 < r) : IsConnected (sphere (0:E) r ∩ {x | 0 < L x}) := by
  apply radial_connected hr
  · simp
  · intro a ha x hx
    change 0 < L (a • x)
    rw [map_smul]
    exact mul_pos ha hx
  · obtain ⟨x, hx⟩ := nonzero 1
    exact ⟨⟨x, by change 0 < L x; rw [hx]; exact zero_lt_one⟩,
      ((convex_Ioi (𝕜 := ℝ) (0:ℝ)).linear_preimage L.toLinearMap).isPreconnected⟩

theorem hyperplane_separates_sphere (L : E →L[ℝ] ℝ) (surj : Function.Surjective L)
    {r : ℝ} (hr : 0 < r) :
    twoComponents (sphere (0:E) r ∩ (LinearMap.ker L.toLinearMap : Set E)ᶜ) := by
  let U : Set E := {x | 0 < L x}
  let W : Set E := {x | L x < 0}
  have cover : (LinearMap.ker L.toLinearMap : Set E)ᶜ = U ∪ W := by
    ext x
    change (¬ L x = 0) ↔ (0 < L x ∨ L x < 0)
    exact ⟨fun h => (lt_or_gt_of_ne h).symm, fun h => h.elim (fun hp => hp.ne') (fun hn => hn.ne)⟩
  apply two_open_pieces (U := U) (W := W) (isOpen_lt continuous_const L.continuous)
    (isOpen_lt L.continuous continuous_const)
  · exact Set.disjoint_left.mpr (fun _ hp hn => (lt_asymm (show 0 < L _ from hp) (show L _ < 0 from hn)).elim)
  · rw [cover]; exact inter_subset_right
  · rw [cover, inter_assoc]
    convert positive_half_sphere L surj hr using 1
    exact congrArg (sphere (0:E) r ∩ ·) (inter_eq_right.mpr subset_union_left)
  · rw [cover, inter_assoc, inter_eq_right.mpr subset_union_right]
    have negsurj : Function.Surjective (-L) := by
      intro a
      obtain ⟨x, hx⟩ := surj (-a)
      exact ⟨x, by simp [hx]⟩
    simpa [W] using positive_half_sphere (-L) negsurj hr

def fixed (T : E →ₗ[ℝ] E) := LinearMap.ker (T - LinearMap.id)

theorem mem_fixed (T : E →ₗ[ℝ] E) (x : E) :
    x ∈ fixed T ↔ T x = x := sub_eq_zero

end Hyperplane
end FieldTheory.Foundation
end

section
namespace FieldTheory.Foundation
open Set
open scoped BigOperators Matrix

def MU {S : Type*} (valid : S → Prop) (entails : S → S → Prop) : Prop :=
  ∃ p q, valid p ∧ entails p q

section Reflection
variable {m : ℕ}
local notation "I" => Fin (m+3)
local notation "V" => (I → ℝ)

noncomputable def mean (x : V) : ℝ := (∑ j, x j) / (m+3 : ℕ)
noncomputable def theta (x : V) : V := fun i => x i - 2 * mean x

theorem uniform_action (M : Matrix I I ℝ) {a b : ℝ}
    (h : ∀ i j, M i j = if i = j then a else b) (x : V) (i : I) :
    (M *ᵥ x) i = (a-b) * x i + b * (∑ j, x j) := by
  simp only [Matrix.mulVec, dotProduct, h]
  calc
    _ = ∑ j, ((if i = j then (a-b) * x j else 0) + b * x j) := by
      apply Finset.sum_congr rfl
      intro j _
      split_ifs <;> ring
    _ = _ := by simp [Finset.sum_add_distrib, Finset.mul_sum]

theorem mean_theta (x : V) : mean (theta x) = -mean x := by
  have hn : (0:ℝ) < (m+3 : ℕ) := by positivity
  simp [mean, theta, Finset.sum_sub_distrib, Finset.sum_const]
  field_simp
  ring

theorem theta_involutive : Function.Involutive (theta (m := m)) := by
  intro x
  funext i
  rw [theta, mean_theta, theta]
  ring

noncomputable def euclidean (x y : V) : ℝ := ∑ i, x i * y i
noncomputable def lorentz (x y : V) : ℝ := euclidean (theta x) y

theorem lorentz_recovers_euclidean (x y : V) : lorentz (theta x) y = euclidean x y := by
  rw [lorentz, theta_involutive x]

theorem lorentz_symmetric (x y : V) : lorentz x y = lorentz y x := by
  simp only [lorentz, euclidean, theta, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [show (∑ i, x i * y i) = ∑ i, y i * x i by simp only [mul_comm]]
  unfold mean
  ring

theorem theta_isometry (x y : V) : euclidean (theta x) (theta y) = euclidean x y := by
  change lorentz x (theta y) = _
  rw [lorentz_symmetric, lorentz_recovers_euclidean]
  simp [euclidean, mul_comm]

open Matrix in
noncomputable def euclideanAction (M : Matrix I I ℝ) :
    EuclideanSpace ℝ I →ₗ[ℝ] EuclideanSpace ℝ I :=
  (EuclideanSpace.equiv (𝕜 := ℝ) (ι := I)).symm.toLinearEquiv.toLinearMap.comp
    (M.mulVecLin.comp (EuclideanSpace.equiv (𝕜 := ℝ) (ι := I)).toLinearEquiv.toLinearMap)

noncomputable def thetaMatrix : Matrix I I ℝ :=
  Matrix.of fun i j => if i = j then 1 - 2 / (m+3 : ℕ) else -(2 / (m+3 : ℕ))

theorem thetaMatrix_action (x : V) : thetaMatrix *ᵥ x = theta x := by
  ext i
  rw [uniform_action thetaMatrix (fun _ _ => rfl), theta, mean]
  ring

theorem thetaMatrix_realizes {r : ℝ} (hr : 0 < r) :
    Function.Involutive (euclideanAction (thetaMatrix (m := m))) ∧
    twoComponents (Metric.sphere (0 : EuclideanSpace ℝ I) r ∩
      (fixed (euclideanAction (thetaMatrix (m := m))) : Set (EuclideanSpace ℝ I))ᶜ) := by
  let e : EuclideanSpace ℝ I ≃L[ℝ] V := EuclideanSpace.equiv I ℝ
  let T := euclideanAction (thetaMatrix (m := m))
  have Tcoord (x : V) : T (e.symm x) = e.symm (theta x) := by
    change e.symm (thetaMatrix *ᵥ e (e.symm x)) = e.symm (theta x)
    rw [e.apply_symm_apply, thetaMatrix_action]
  have invol : Function.Involutive T := by
    intro x
    obtain ⟨y, rfl⟩ := e.symm.surjective x
    rw [Tcoord, Tcoord, theta_involutive y]
  let F : EuclideanSpace ℝ I →ₗ[ℝ] ℝ :=
    (∑ j : I, LinearMap.proj j).comp e.toLinearEquiv.toLinearMap
  let L : EuclideanSpace ℝ I →L[ℝ] ℝ := ⟨F, F.continuous_of_finiteDimensional⟩
  have Lapply (x : V) : L (e.symm x) = ∑ i, x i := by simp [L,F]
  have hn : (0:ℝ) < (m+3 : ℕ) := by positivity
  have surj : Function.Surjective L := by
    intro a
    refine ⟨e.symm (fun _ => a / (m+3 : ℕ)), ?_⟩
    rw [Lapply]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have ke : fixed T = LinearMap.ker L.toLinearMap := by
    ext x
    obtain ⟨y, rfl⟩ := e.symm.surjective x
    rw [mem_fixed, Tcoord, e.symm.injective.eq_iff]
    change theta y = y ↔ L (e.symm y) = 0
    rw [Lapply]
    constructor
    · intro h
      have hh := congrFun h (0:I)
      change y 0 - 2 * mean y = y 0 at hh
      have hh' : mean y = 0 := by linarith
      exact (div_eq_zero_iff.mp hh').resolve_right hn.ne'
    · intro h
      funext i
      simp [theta, mean, h]
  exact ⟨invol, by rw [ke]; exact hyperplane_separates_sphere L surj hr⟩

end Reflection
end FieldTheory.Foundation
end

section

namespace FieldTheory.RealForm

variable {Z T : Type*}

open Complex

def sign (b : Bool) : ℝ := if b then -1 else 1

def wickEntry (bi bj : Bool) (a : ℝ) : ℂ :=
  if bi = bj then a else if bi then (a : ℂ) * Complex.I else -(a : ℂ) * Complex.I

def unwound (bi bj : Bool) (z : ℂ) : ℝ :=
  if bi = bj then z.re else if bi then z.im else -z.im

def survivesTwist (bi bj : Bool) (z : ℂ) : Prop :=
  if bi = bj then z.im = 0 else z.re = 0

theorem twist_iff_real_imaginary (bi bj : Bool) (z : ℂ) :
    (if bi = bj then star z else -star z) = z ↔ survivesTwist bi bj z := by
  cases bi <;> cases bj <;>
    simp only [survivesTwist, Bool.false_eq_true, Bool.true_eq_false, ite_false, ite_true]
  all_goals
    constructor
    · intro h
      first
      | have h := congrArg Complex.re h
        simp at h
        linarith
      | have h := congrArg Complex.im h
        simp at h
        linarith
    · intro h
      apply Complex.ext <;> simp [h]

theorem unwound_wick (bi bj : Bool) (a : ℝ) :
    unwound bi bj (wickEntry bi bj a) = a := by
  cases bi <;> cases bj <;> simp [unwound, wickEntry, Complex.mul_im]

theorem wick_unwound (bi bj : Bool) (z : ℂ) (h : survivesTwist bi bj z) :
    wickEntry bi bj (unwound bi bj z) = z := by
  cases bi <;> cases bj <;> apply Complex.ext <;>
    simp_all [survivesTwist, unwound, wickEntry, Complex.mul_re, Complex.mul_im]

theorem wick_skew_iff (bi bj : Bool) (a b : ℝ) :
    wickEntry bi bj a + wickEntry bj bi b = 0 ↔ sign bi * a + sign bj * b = 0 := by
  cases bi <;> cases bj <;> rw [Complex.ext_iff] <;>
    simp [wickEntry, sign, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im] <;>
    constructor <;> intro h <;> linarith

theorem fixed_skew_iff_signed {ι : Type*} (negative : ι → Bool) (Z : ι → ι → ℂ) :
    (∀ i j, Z i j + Z j i = 0 ∧
      (if negative i = negative j then star (Z i j) else -star (Z i j)) = Z i j) ↔
      ∃! A : ι → ι → ℝ,
        (∀ i j, Z i j = wickEntry (negative i) (negative j) (A i j)) ∧
        ∀ i j, sign (negative i) * A i j + sign (negative j) * A j i = 0 := by
  constructor
  · intro h
    let A := fun i j => unwound (negative i) (negative j) (Z i j)
    have hZ i j : Z i j = wickEntry (negative i) (negative j) (A i j) :=
      (wick_unwound _ _ _ ((twist_iff_real_imaginary _ _ _).mp (h i j).2)).symm
    refine ⟨A, ⟨hZ, ?_⟩, ?_⟩
    · intro i j
      apply (wick_skew_iff _ _ _ _).mp
      rw [← hZ i j, ← hZ j i]
      exact (h i j).1
    · intro A' h'
      funext i j
      change A' i j = unwound (negative i) (negative j) (Z i j)
      rw [h'.1 i j, unwound_wick]
  · rintro ⟨A, ⟨hZ, hA⟩, _⟩ i j
    constructor
    · rw [hZ i j, hZ j i]
      exact (wick_skew_iff _ _ _ _).mpr (hA i j)
    · apply (twist_iff_real_imaginary _ _ _).mpr
      rw [hZ i j]
      cases negative i <;> cases negative j <;>
        simp [survivesTwist, wickEntry, Complex.mul_re]

theorem wick_mul_entry (a b c : Bool) (x y : ℝ) :
    wickEntry a b x * wickEntry b c y = wickEntry a c (x * y) := by
  cases a <;> cases b <;> cases c <;> simp [wickEntry] <;>
     simp [mul_assoc, mul_left_comm, Complex.I_mul_I] <;> ring

theorem wick_add_entry (a b : Bool) (x y : ℝ) :
    wickEntry a b (x+y) = wickEntry a b x + wickEntry a b y := by
  cases a <;> cases b <;> simp [wickEntry, add_mul]
  exact add_comm _ _

theorem wick_neg_entry (a b : Bool) (x : ℝ) :
    wickEntry a b (-x) = -wickEntry a b x := by
  cases a <;> cases b <;> simp [wickEntry]

def wickMatrix {ι : Type*} (negative : ι → Bool) (M : Matrix ι ι ℝ) : Matrix ι ι ℂ :=
  fun i j => wickEntry (negative i) (negative j) (M i j)

theorem wick_matrix_mul {ι : Type*} [Fintype ι] (negative : ι → Bool)
    (A B : Matrix ι ι ℝ) :
    wickMatrix negative (A*B) = wickMatrix negative A * wickMatrix negative B := by
  classical
  ext i j
  simp only [wickMatrix, Matrix.mul_apply, wick_mul_entry]
  generalize (Finset.univ : Finset ι) = u
  induction u using Finset.induction_on with
  | empty => cases negative i <;> cases negative j <;> simp [wickEntry]
  | @insert k u hk ih =>
    simp only [Finset.sum_insert hk, wick_add_entry, ih]

theorem wick_matrix_bracket {ι : Type*} [Fintype ι] (negative : ι → Bool)
    (A B : Matrix ι ι ℝ) :
    wickMatrix negative (A*B-B*A) =
      wickMatrix negative A * wickMatrix negative B -
        wickMatrix negative B * wickMatrix negative A := by
  rw [← wick_matrix_mul, ← wick_matrix_mul]
  ext i j
  simp [wickMatrix, sub_eq_add_neg, wick_add_entry, wick_neg_entry]

end FieldTheory.RealForm
end
