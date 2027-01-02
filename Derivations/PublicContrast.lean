module

public import Derivations.FlatContrast
public import Solution

@[expose] public section

/- The two-patch comparison in the public formulation.
The candidate type, the response class and the subsequent relations are fixed.
No dimension index or preferred yes/no answer occurs in the replacement. -/
noncomputable section

namespace Palomar.Cartan
variable {n : ℕ}

def testPatch (n : ℕ) (k : ℝ) : Patch n :=
  ((fields (n:=n) 0).symm (Physics.Uniform.probe n k)).val

def reading (H k : ℝ) (n : ℕ) (bit : Prop) :=
  ∃ B V, Response H B V ∧
    (bit ↔ vacuum B V (testPatch n H) ≠ vacuum B V (testPatch n k))

theorem correspondence (H k : ℝ) (n : ℕ) (bit : Prop) :
    reading H k n bit ↔ Physics.Uniform.answer H k n bit := by
  constructor
  · rintro ⟨B,V,h,r⟩
    exact ⟨responses (B,V),(response_stock H (B,V)).mp h,r⟩
  · rintro ⟨r,h,e⟩
    obtain ⟨⟨B,V⟩,rfl⟩ := responses.surjective r
    exact ⟨B,V,(response_stock H (B,V)).mpr h,e⟩

theorem contrast_iff (H k : ℝ) (hk : k^2 ≠ H^2) (n : ℕ) :
    (∃! bit, reading H k n bit) ↔ ∃! A, realized H n A := by
  simp_rw [correspondence]
  exact (Physics.Uniform.full_iff H k hk n).trans (unique_stock H n).symm

theorem dimension (H k : ℝ) (hk : k^2 ≠ H^2) (n : ℕ) :
    (∃! bit, reading H k n bit) ↔ n+1 = 4 := by
  simp_rw [correspondence]
  exact Physics.Uniform.one_answer H k hk n

theorem orientation (H k : ℝ) (hk : k^2 ≠ H^2) (n : ℕ)
    (one : ∃! bit, reading H k n bit) (B : Biv n) (V : VecRow n) (r : Response H B V) :
    vacuum B V (testPatch n H) ∧ ¬ vacuum B V (testPatch n k) := by
  simp_rw [correspondence] at one
  exact Physics.Uniform.actual_answer H k hk n one (responses (B,V)) ((response_stock H (B,V)).mp r)

/-- Every response must distinguish the two patches. The existence of a
response is already witnessed by the patch's own vacuum equation. -/
def byContrast (H k : ℝ) (v : Spacetime) : Prop :=
  regular v.2 ∧ (∃ B V, Response H B V ∧ vacuum B V v.2) ∧
    ∀ B V, Response H B V → ¬ (vacuum B V (testPatch v.1 H) ↔ vacuum B V (testPatch v.1 k))

theorem substitute (H k : ℝ) (hk : k^2 ≠ H^2) :
    byContrast H k = accepts H := by
  funext v
  apply propext
  constructor
  · rintro ⟨reg,⟨B,V,r,w⟩,different⟩
    have d : Physics.Uniform.Distinguish H v.1 H k := by
      refine ⟨⟨responses (B,V),(response_stock H (B,V)).mp r⟩,?_⟩
      intro s hs
      obtain ⟨⟨B',V'⟩,rfl⟩ := responses.surjective s
      exact fun e => different B' V' ((response_stock H (B',V')).mpr hs) (iff_of_eq e)
    have dim := (Physics.Uniform.separates_iff H k hk v.1).mp d
    exact ⟨(Physics.vacuumDimension H v.1).mpr dim,reg,B,V,r,w⟩
  · rintro ⟨one,reg,e⟩
    refine ⟨reg,e,fun B V r h => ?_⟩
    have p := orientation H k hk v.1 ((contrast_iff H k hk _).mpr one) B V r
    exact p.2 (h.mp p.1)

end Palomar.Cartan

namespace Palomar.ByContrast
universe u v
variable {L : Type u} {G : Type v}

def start (S : Consequence L G) (h : Cal) (n : ℕ) (p : Mat × Mat) (v : Spacetime) :=
  ∃ d, n = d+3 ∧ v.1 = d+1 ∧ Cartan.byContrast h.val 0 v ∧
    ∃ q : M d × M d, matchesScores (patterns S (d+3)) q ∧ HEq q p

theorem start_eq (S : Consequence L G) (h : Cal) :
    start S h = starts S h.val := by
  unfold start starts
  rw [Cartan.substitute _ _ (by simpa using (pow_ne_zero 2 h.property.ne').symm)]

def geometry (A : Algebra) (F : FullSpinor → ↥A) (S : Consequence L G)
    (h : Cal) (n : ℕ) (p : Mat × Mat) (C : Cov) (g : Geometry)
    (r : ReportFor A) (a : ProfileFor A) : Prop :=
  (start S h n p g.patch ∧ (Planar.mirror p ∧ Scalar.accepts C) ∧
    Planar.measured h.val C g.coefficient ∧ Planar.planes p C g.planes) ∧
    fits (normal h.val) r.1 ∧ ExtendsFor A F r.1 r.2.1 a ∧
    ∀ u, r.2.2 u = r.2.1 (F u * star (F u))

theorem geometry_eq (A : Algebra) (F : FullSpinor → ↥A) (S : Consequence L G) (h : Cal) :
    geometry A F S h = geometricFor A F S h.val := by
  unfold geometry geometricFor relations
  rw [start_eq]

def models (A : Algebra) (F : FullSpinor → ↥A) (S : Consequence L G) : Set (CandidateFor A) :=
  {z | (∀ h : Cal, ∃ n p C g r a, geometry A F S h n p C g r a) ∧
    ∀ (h : Cal) n p C g r a, geometry A F S h n p C g r a ↔
      (z.1 h).covers n p C g r ∧ a = z.2 h}

theorem exact_models (A : Algebra) (F : FullSpinor → ↥A) (S : Consequence L G) :
    models A F S = physicalModelsFor A F S := by
  unfold models physicalModelsFor
  simp_rw [geometry_eq]

theorem oneLaw : ∃! law : Candidate, ∀ (L : Type u) (G : Type v)
    (S : Consequence L G) (z : Candidate),
    z ∈ models fieldAlgebra field S ↔
      (∃ context sentence, S.consistent context ∧ S.valid context sentence) ∧ z = law := by
  simp_rw [exact_models]
  exact Physics.oneLaw.{u,v}

end Palomar.ByContrast
end
