module

public import Derivations.Corollaries
public import Derivations.PublicContrast

@[expose] public section

/-! The score between any two distinct labels fixes the scale left by the boosts.
The resulting equations agree on every proposal, including the ones they reject. -/
noncomputable section
namespace Physics.ScoreDistance
open Single
open Palomar.Planar (skew boost sign)
open FieldTheory.Foundation (euclidean)
open scoped Matrix

private theorem polarizedEntry (p : Mat × Mat) (m : p.2 = ground.2) (i j : Ix) :
    polarized p (axis i) (axis j) = sg i * U (p.1 *ᵥ U (axis j)) i := by
  rw [← q_axis, q_sym, ← signed_chart]
  unfold polarized
  rw [m,Uinv,show ground.1 = (1:Mat) from rfl,Matrix.one_mulVec]

private theorem sg_ne (i : Ix) : sg i ≠ 0 := by
  by_cases h : i = 0 <;> simp [sg,mark,FieldTheory.RealForm.sign,h]

private theorem signShape (p : Mat × Mat) (h : ∀ k, skew (boost p k)) :
    ∃ c : ℝ, ∀ i j, polarized p (axis i) (axis j) = sg i * (c * axis j i) := by
  change ∀ k, skew (boostMatrix p k) at h
  refine ⟨-polarized p (axis 0) (axis 0),?_⟩
  intro i j
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => simp [sg,mark,FieldTheory.RealForm.sign,axis]
    | succ k =>
      have a := h k k.succ k.succ
      simp [sign,boostMatrix,fromSeed,space,axis] at a
      simp [axis,a,Ne.symm (Fin.succ_ne_zero k)]
  | succ k =>
    have n := Ne.symm (Fin.succ_ne_zero k)
    induction j using Fin.cases with
    | zero =>
      have a := h k 0 0
      simp [sign,boostMatrix,fromSeed,space,axis,n] at a
      simp [axis,a]
    | succ l =>
      have a := h k 0 l.succ
      by_cases e : l = k
      · subst l
        simp [sign,boostMatrix,fromSeed,space,axis,n] at a
        simp [sg,mark,FieldTheory.RealForm.sign,axis]
        linarith
      · simp [sign,boostMatrix,fromSeed,space,axis,e,n] at a
        simp [axis,Ne.symm e,a]

private theorem scalarU (c : ℝ) (x : Vec) : U (c • x) = c • U x := by
  funext i
  simp [U,Single.d,Single.e,Single.S,← Finset.mul_sum]
  split_ifs <;> ring

private theorem row (M : Mat) (i j : Ix) : (M *ᵥ U (axis j)) i = U (M i) j := by
  change euclidean (m:=2) (M i) (U (axis j)) = _
  rw [← adj]
  simp [euclidean,axis,mul_ite]

/-- The mirror and skewness of the four boosts fix the first matrix up to scale. -/
theorem firstMatrix (p : Mat × Mat) (m : p.2 = ground.2)
    (h : ∀ k, skew (boost p k)) : ∃ c : ℝ, p.1 = c • (1:Mat) := by
  obtain ⟨c,hc⟩ := signShape p h
  have each (j : Ix) : p.1 *ᵥ U (axis j) = (c • (1:Mat)) *ᵥ U (axis j) := by
    rw [Matrix.smul_mulVec,Matrix.one_mulVec,← scalarU]
    apply Uinv.injective
    rw [Uinv]
    funext i
    have e := hc i j
    rw [polarizedEntry p m] at e
    exact mul_left_cancel₀ (sg_ne i) e
  refine ⟨c,?_⟩
  ext i j
  have e : U (p.1 i) = U ((c • (1:Mat)) i) := by
    funext k
    rw [← row,← row,each]
  exact congrFun (Uinv.injective e) j

universe u v
variable {Lang : Type u} {Ctx : Type v}

def distance (S : Palomar.Consequence Lang Ctx) (i j : Ix) : ℝ :=
  Palomar.score (d:=2) (Palomar.patterns S 5) (Palomar.label (d:=2) j) i

def gap (i j : Ix) : Vec := Palomar.label (d:=2) j - Palomar.label (d:=2) i

theorem full {S : Palomar.Consequence Lang Ctx} (h : S.MU) (i j : Ix) :
    distance S i j = gap i j ⬝ᵥ gap i j := by
  have e : Palomar.patterns S 5 = Finset.univ :=
    Finset.eq_univ_of_forall ((patternsComplete S).mp h 5)
  unfold distance
  rw [e]
  exact BinaryComparison.score_eq (d:=2) (Palomar.label (d:=2) j) i

theorem zero {S : Palomar.Consequence Lang Ctx} (h : ¬ S.MU) (i j : Ix) :
    distance S i j = 0 := by
  classical
  unfold distance Palomar.score
  dsimp only
  rw [Finset.sum_eq_zero,zero_div]
  intro f hf
  obtain ⟨_,g,q,T,ok,bits⟩ := Finset.mem_filter.mp hf
  have neg (k) : f k = false := by
    cases e : f k with
    | false => rfl
    | true => exact (h ⟨(g,q),ok k g q ((bits k).mp e)⟩).elim
  simp [neg,Palomar.label]

theorem value {S : Palomar.Consequence Lang Ctx} (h : S.MU) {i j : Ix} (ne : i ≠ j) :
    distance S i j = 2 := by
  rw [full h]
  simp [gap,dotProduct,Palomar.label,mul_sub,Finset.sum_sub_distrib,
    mul_ite,ne,ne.symm]
  norm_num

/-- Every distinct pair of labels gives the same criterion for
a consistent inference. The distance comes from the attainable patterns. -/
theorem nonzero_iff (S : Palomar.Consequence Lang Ctx) {i j : Ix} (ne : i ≠ j) :
    distance S i j ≠ 0 ↔ S.MU := by
  constructor
  · intro d
    by_contra h
    exact d (zero h i j)
  · intro m
    rw [value m ne]
    norm_num

/-- One pair with a nonzero score, measured with the proposed quadratic form. -/
def recorded (S : Palomar.Consequence Lang Ctx) (p : Mat × Mat) : Prop :=
  ∃ i j, distance S i j ≠ 0 ∧ gap i j ⬝ᵥ (p.1 *ᵥ gap i j) = distance S i j

theorem fixes (S : Palomar.Consequence Lang Ctx) (p : Mat × Mat)
    (m : p.2 = ground.2) (h : ∀ k, skew (boost p k)) :
    recorded S p ↔ S.MU ∧ p = ground := by
  constructor
  · rintro ⟨i,j,nz,a⟩
    have mu : S.MU := by
      by_contra e
      exact nz (zero e i j)
    obtain ⟨c,e⟩ := firstMatrix p m h
    rw [e,Matrix.smul_mulVec,Matrix.one_mulVec,dotProduct_smul,smul_eq_mul,← full mu i j] at a
    have one : c = 1 := mul_right_cancel₀ nz (a.trans (one_mul _).symm)
    exact ⟨mu,Prod.ext (by rw [e,one,one_smul]; rfl) m⟩
  · rintro ⟨mu,rfl⟩
    refine ⟨0,1,?_,?_⟩
    · rw [value mu (by decide : (0 : Ix) ≠ 1)]
      norm_num
    · rw [full mu,show ground.1 = (1:Mat) from rfl, Matrix.one_mulVec]

def relations (S : Palomar.Consequence Lang Ctx) (h : Palomar.Cal) (n : ℕ)
    (p : Mat × Mat) (C : Palomar.Cov) (g : Palomar.Geometry) : Prop :=
  (n = g.patch.1 + 2 ∧ Palomar.Cartan.byContrast h.val 0 g.patch ∧ recorded S p) ∧
    (Palomar.Planar.mirror p ∧ Palomar.Scalar.accepts C) ∧
    Palomar.Planar.measured h.val C g.coefficient ∧ Palomar.Planar.planes p C g.planes

theorem relations_iff (S : Palomar.Consequence Lang Ctx) (h : Palomar.Cal) (n : ℕ)
    (p : Mat × Mat) (C : Palomar.Cov) (g : Palomar.Geometry) :
    relations S h n p C g ↔ Palomar.relations S h.val n p C g := by
  unfold relations Palomar.relations
  rw [Palomar.Cartan.substitute _ _ (by simpa using (pow_ne_zero 2 h.property.ne').symm)]
  refine and_congr_left fun rest => ?_
  have m : p.2 = ground.2 := (Corollaries.reflection p).mp
    ⟨C,rest.1.1,(Palomar.Scalar.accepts_stock C).mp rest.1.2⟩
  rw [fixes S p m fun k => (rest.2.2.1 k).1]
  constructor
  · rintro ⟨en,v,mu,e⟩
    have dim := Palomar.Cartan.onlyThree h.val _ v.1
    refine ⟨2,by omega,dim,v,p,(Palomar.matchesScores_stock S 2 p).mpr ?_,HEq.rfl⟩
    exact (scored S.stock 2 p).mpr ⟨mu,e⟩
  · rintro ⟨d,en,a,v,q,r,eq⟩
    have dim := Palomar.Cartan.onlyThree h.val _ v.1
    have two : d = 2 := by omega
    subst d
    obtain ⟨mu,e⟩ := (scored S.stock 2 q).mp ((Palomar.matchesScores_stock S 2 q).mp r)
    exact ⟨by omega,v,mu,(eq_of_heq eq).symm.trans e⟩

end Physics.ScoreDistance

namespace Palomar.ByDistance
universe u v
variable {L : Type u} {G : Type v}

def geometry (A : Algebra) (F : FullSpinor → ↥A) (S : Consequence L G)
    (h : Cal) (n : ℕ) (p : Mat × Mat) (C : Cov) (g : Geometry)
    (r : ReportFor A) (a : ProfileFor A) : Prop :=
  Physics.ScoreDistance.relations S h n p C g ∧
    fits (normal h.val) r.1 ∧ ExtendsFor A F r.1 r.2.1 a ∧
    ∀ u, r.2.2 u = r.2.1 (F u * star (F u))

theorem geometry_eq (A : Algebra) (F : FullSpinor → ↥A) (S : Consequence L G) (h : Cal) :
    geometry A F S h = geometricFor A F S h.val := by
  funext n p C g r a
  unfold geometry geometricFor
  rw [Physics.ScoreDistance.relations_iff S h n p C g]

def models (A : Algebra) (F : FullSpinor → ↥A) (S : Consequence L G) : Set (CandidateFor A) :=
  {z | (∀ h : Cal, ∃ n p C g r a, geometry A F S h n p C g r a) ∧
    ∀ (h : Cal) n p C g r a, geometry A F S h n p C g r a ↔
      (z.1 h).covers n p C g r ∧ a = z.2 h}

theorem exact_models (A : Algebra) (F : FullSpinor → ↥A) (S : Consequence L G) :
    models A F S = physicalModelsFor A F S := by
  unfold models physicalModelsFor
  simp_rw [geometry_eq]

end Palomar.ByDistance
end
