module

public import Derivations.OccupationComparison
public import Derivations.ScalarRecovery
public import Physics.Cascade.Equations

@[expose] public section

namespace Physics.PlaneComparison
noncomputable section
open Single FieldTheory.Cartan FieldTheory.RealForm FieldTheory.Scalar.ReflectedLieAction
open Comparison RadialComparison ScalarRecovery OccupationPlanes
attribute [local instance] LieRing.ofAssociativeRing

def bracket (k a : ℝ) : Prop :=
  (k • rotation 0 3) * (k • rotation 1 3) - (k • rotation 1 3) * (k • rotation 0 3) =
    a • rotation 0 1

theorem bracket_iff (k a : ℝ) : bracket k a ↔ a = -(k^2) := by
  rw [bracket,OccupationPlanes.displacement]
  constructor
  · intro h
    have e := congrFun (congrFun h 1) 2
    norm_num [rotation,planes,standard,Single.L,sg,mark,FieldTheory.RealForm.sign,space,axis] at e
    exact e.symm
  · rintro rfl
    rfl

theorem measurement (k : ℝ) (C : Cov) (a : ℝ) :
    ((∃ m, Exact good read m ∧ inverseOnModes C m) → bracket k a) ↔ measuredBracket k C a := by
  rw [massive,bracket_iff]
  constructor
  · intro h b t hb ht law
    exact (coefficient_iff t ht k a).mpr (h ⟨b,t,hb,ht,law⟩)
  · exact fun h hc => (Physics.bracket_iff k C hc a).mp h

def sample (v : Patch) (x : FieldVacuum.Point) (C : Cov) (k : ℝ) (q : ℝ × Planes) : Prop :=
  curvatureRicci (FieldVacuum.curvature v.E v.Γ x) 0 0 = -3*k^2 ∧
  ((∃ m, Exact good read m ∧ inverseOnModes C m) → bracket k q.1) ∧
  ∀ i j, ∃ X Y : Alg 5, realizes C (bisector i) X ∧ realizes C (bisector j) Y ∧
    realizes C (q.2 i j) ⁅X,Y⁆

theorem sample_iff (v : Patch) (x : FieldVacuum.Point) (C : Cov) (k : ℝ) (q : ℝ × Planes) :
    sample v x C k q ↔ Meeting.sample v x C k q := by
  simp only [sample,Meeting.sample,measurement,boost,Meeting.lift_iff]

def samples (E : Set Patch) (A : Set Cov) (q : ℝ × Planes) : Prop :=
  (∃ v ∈ E, v.U.Nonempty) ∧ A.Nonempty ∧
  ∀ v ∈ E, ∀ x ∈ v.U, ∀ C ∈ A, ∃ k : ℝ, sample v x C k q

theorem samples_iff (E : Set Patch) (A : Set Cov) (q : ℝ × Planes) :
    samples E A q ↔ Meeting.samples E A q := by
  simp only [samples,Meeting.samples,sample_iff]

end
end Physics.PlaneComparison
