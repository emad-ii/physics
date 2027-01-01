module

public import Physics.Frame.Planes
public import Physics.Scalar.Selection

@[expose] public section

section
namespace Single
noncomputable section
open FieldTheory.RealForm FieldTheory.Scalar.RoundClosed FieldTheory.Scalar.ReflectedLieAction
open FieldTheory.Scalar.ReflectedFixedPoints
attribute [local instance] LieRing.ofAssociativeRing

def readPlanes (p : Mat × Mat) (C : Cov) (R : Planes) : Prop :=
  ∀ i j, ∃ X Y : Alg 5,
    realizes C (boostMatrix p i) X ∧ realizes C (boostMatrix p j) Y ∧
    realizes C (R i j) ⁅X,Y⁆

theorem readPlanes_iff (C : Cov) (hC : C ∈ Observables.massiveCovariances 5) (R : Planes) :
    readPlanes ground C R ↔ R = standard := by
  constructor
  · intro test
    funext i j
    obtain ⟨X,Y,hx,hy,hxy⟩ := test i j
    apply unwind
    rw [← hxy.1, ← boostBracket, rotations, wick_matrix_bracket]
    change X.val * Y.val - Y.val * X.val = _
    rw [hx.1,hy.1]
  · rintro rfl i j
    let X (r : J) := Z 1 (space r) (axis 0)
    have hx (r : J) : realizes C (boostMatrix ground r) (X r) := by
      rw [boostMatrix, from_ground]
      exact measuredZ C hC _ _ _
    refine ⟨X i,X j,hx i,hx j,?_⟩
    have eq : ⁅X i,X j⁆ = Z 1 (space i) (space j) := by
      apply Subtype.ext
      change (X i).val * (X j).val - (X j).val * (X i).val = wickMatrix mark (standard i j)
      rw [(hx i).1, (hx j).1, ← wick_matrix_bracket, ← boostBracket]
      rfl
    rw [eq]
    exact measuredZ C hC _ _ _

def readCoefficient (h : Cal) (C : Cov) (a : ℝ) : Prop :=
  ∀ (b t : ℝ) (_ : 0 < b) (ht : 0 < t),
    (∀ f, C f = ((b⁻¹ : ℝ) : ℂ) • massiveResolvent t ht f) →
    let ρ := representation (0 : Ix) t ht
    ⁅ρ (Z h.val (axis 1) (axis 4)), ρ (Z h.val (axis 2) (axis 4))⁆ =
      ρ (Z a (axis 1) (axis 2))

theorem readCoefficient_iff (h : Cal) (C : Cov) (hC : C ∈ Observables.massiveCovariances 5) (a : ℝ) :
    readCoefficient h C a ↔ a = -(h.val^2) := by
  obtain ⟨b,t,hb,ht,law⟩ := hC
  exact ⟨fun k => (coefficient_iff t ht h.val a).mp (k b t hb ht law),
    fun eq _ s' _ hs' _ => (coefficient_iff s' hs' h.val a).mpr eq⟩

end
end Single
end
