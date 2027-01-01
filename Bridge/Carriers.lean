module

public import Formulation
public import Physics.Quantum.Field
public import Physics.Frame.Geometry

@[expose] public section

/-! The field map, its algebra and the unrestricted local fields and geometries in Formulation.lean
agree with the definitions in the Physics directory. -/

open FieldTheory.Vacuum
open scoped lp ComplexOrder
noncomputable section
namespace Palomar
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000
namespace Spin
open FieldTheory.Vacuum.PolynomialDensity
open FieldTheory.Vacuum.PolynomialSymmetry
theorem rotate_eq (k : Fin 3) (p : Pol) :
    rotate k p = linearField (ambientCoeffs (axis k)) p := by
  simp only [rotate,linearField,LinearMap.sum_apply,LinearMap.smul_apply,
    coordDeriv,LinearMap.coe_mk,AddHom.coe_mk]
  fin_cases k <;> rfl

def derivativeGraph (k : Fin 3) (D : Scalar →ₗ[ℂ] Scalar) : Prop :=
  ∀ p, D (ev.rangeRestrict p) = ev.rangeRestrict (rotate k p)
theorem derivative_graph (k : Fin 3) : derivativeGraph k (ConcreteWeyl.axisD k) := by
  intro p
  rw [rotate_eq]
  exact roundGenerator_eval ConcreteWeyl.μ (axis k) (fun x _ => axis_orth k x) p
theorem derivative_unique (k : Fin 3) : ∃! D, derivativeGraph k D := by
  refine ⟨_,derivative_graph k,?_⟩
  intro D hD
  apply LinearMap.ext
  intro x
  obtain ⟨p,hp⟩ := x.property
  have hx : x = ev.rangeRestrict p := Subtype.ext hp.symm
  rw [hx,hD,derivative_graph k]
theorem axisD_eq (k : Fin 3) : axisD k = ConcreteWeyl.axisD k :=
  (derivative_unique k).unique (Classical.epsilon_spec (derivative_unique k).exists)
    (derivative_graph k)
theorem deriv_eq (k : Fin 3) (x : Spinor) : deriv k x = ConcreteWeyl.deriv k x := by
  unfold deriv
  rw [axisD_eq]
  rfl
theorem pauli_eq (M : W) (x : Spinor) : pauli M x = ConcreteWeyl.pauli M x := rfl
theorem firstOrder_eq (x : Spinor) :
    firstOrder x = ConcreteWeyl.principal 0 x + ConcreteWeyl.principal 1 x +
      ConcreteWeyl.principal 2 x := by
  simp only [firstOrder,deriv_eq]
  rfl
theorem dirac_eq (x : Spinor) : dirac x = ConcreteWeyl.dirac x := by
  rw [dirac, firstOrder_eq]
  rfl
theorem embed_eq (x : Spinor) : embed x = ConcreteWeyl.embedIsometry x := rfl
theorem cauchy_eq (ρ v : ℂ) (ψ Ψ : Spinor) :
    cauchy ρ v ψ Ψ = WeylBridge.geometricCauchy ρ v ψ Ψ := by
  rw [cauchy,firstOrder_eq,pauli_eq]
  rfl
end Spin
abbrev stockAlgebra := WeylOccupation.fieldAlgebra
abbrev stockField := ModeReadings.field

theorem ladder_iff (i : ℕ) (b : Bool) (T : Operators) :
    ladder i b T ↔ T = GlobalOccupation.ladder i b := by
  constructor
  · intro h
    apply ContinuousLinearMap.ext
    intro x
    apply lp.ext
    exact funext (h x)
  · rintro rfl x s
    rfl
theorem layer_eq (n : ℕ) : Spin.layer n = WeylBasis.layer ConcreteWeyl.piece n := rfl
theorem mode_eq : Spin.Mode = WeylBasis.Mode := rfl
theorem slot_eq (k : Spin.Mode) : Spin.slot k = WeylOccupation.label k := rfl

def slotSign (k : Spin.Mode) : Bool := !decide (0 < WeylBasis.omega k)
theorem mode_eq_ladder (k : Spin.Mode) :
    WeylOccupation.modeOperator k = GlobalOccupation.ladder (Spin.slot k) (slotSign k) := by
  exact (WeylOccupation.physicalField_basis k).trans
    (congrArg (fun b : Bool => GlobalOccupation.ladder (WeylOccupation.label k) (!b))
      (WeylOccupation.modePositive_label k))
theorem letter_eq_ladder (k : Spin.Mode) (s : Bool) :
    letter WeylOccupation.modeOperator (s,k) =
      GlobalOccupation.ladder (Spin.slot k) (if s then !(slotSign k) else slotSign k) := by
  cases s
  · exact mode_eq_ladder k
  · change star (WeylOccupation.modeOperator k) = _
    rw [mode_eq_ladder,GlobalOccupation.ladder_adjoint]
    rfl
theorem fieldAlgebra_eq : fieldAlgebra = stockAlgebra := by
  have h : {T | ∃ k b, ladder (Spin.slot k) b T} =
      Set.range (letter WeylOccupation.modeOperator) := by
    ext T
    constructor
    · rintro ⟨k,b,h⟩
      refine ⟨(decide (b ≠ slotSign k),k),?_⟩
      rw [letter_eq_ladder, (ladder_iff _ _ _).mp h]
      cases he : slotSign k <;> cases b <;> rfl
    · rintro ⟨⟨s,k⟩,rfl⟩
      exact ⟨k,_,(ladder_iff _ _ _).mpr (letter_eq_ladder k s)⟩
  rw [fieldAlgebra,h]
  rfl
theorem readsLayer_iff {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (X : Submodule ℂ E) [FiniteDimensional ℂ X] (D : E → E)
    (encode : Fin (Module.finrank ℂ X) → ℕ) (read : E → Operators)
    (R : X →ₗ[ℂ] X) (sym : R.IsSymmetric) (hR : ∀ x, (R x).val = D x.val) :
    readsLayer X D encode read ↔
    ∀ i : Fin (Module.finrank ℂ X),
      ladder (encode i) (!decide (0 < sym.eigenvalues rfl i))
        (read (sym.eigenvectorBasis rfl i).val) := by
  constructor
  · rintro ⟨fd,S,s,hS,v⟩
    have h : S = R := LinearMap.ext fun x => Subtype.ext ((hS x).trans (hR x).symm)
    subst S
    exact v
  · exact fun v => ⟨inferInstance,R,sym,hR,v⟩

open ConcreteWeyl WeylBasis in
theorem fieldGraph_iff_modes (Φ : FullSpinor →L[ℂ] Operators) :
    fieldGraph Φ ↔ ∀ k : Spin.Mode,
      ladder (Spin.slot k) (slotSign k) (Φ (WeylBasis.fullMode k)) := by
  have hl (n : ℕ) :
      readsLayer (Spin.layer n) Spin.dirac (fun i => Spin.slot ⟨n,i⟩)
        (fun x => Φ (Spin.embed x)) ↔
      ∀ i : Fin (Module.finrank ℂ (Spin.layer n)),
        ladder (Spin.slot ⟨n,i⟩) (slotSign ⟨n,i⟩) (Φ (WeylBasis.fullMode ⟨n,i⟩)) := by
    exact readsLayer_iff (WeylBasis.layer piece n) Spin.dirac
      (fun i => Spin.slot ⟨n,i⟩) (fun x => Φ (Spin.embed x))
      (restricted piece dirac dirac_symmetric (fun j _ h => dirac_preserves j h) n)
      (restricted_symmetric piece dirac dirac_symmetric (fun j _ h => dirac_preserves j h) n)
      (fun x => (Spin.dirac_eq x.val).symm)
  exact ⟨fun h k => (hl k.1).mp (h k.1) k.2, fun h n => (hl n).mpr fun i => h ⟨n,i⟩⟩

theorem fieldGraph_iff (Φ : FullSpinor →L[ℂ] Operators) :
    fieldGraph Φ ↔ Φ = WeylOccupation.physicalField := by
  rw [fieldGraph_iff_modes]
  have h (k : Spin.Mode) : WeylOccupation.physicalField (WeylBasis.fullMode k) =
      GlobalOccupation.ladder (Spin.slot k) (slotSign k) := by
    exact (congrArg (fun u => WeylOccupation.physicalField u)
      (WeylBasis.completedBasis_apply k).symm).trans (mode_eq_ladder k)
  constructor
  · intro t
    apply ContinuousLinearMap.ext_on WeylBasis.fullMode_dense
    rintro _ ⟨k,rfl⟩
    exact ((ladder_iff _ _ _).mp (t k)).trans (h k).symm
  · rintro rfl k
    exact (ladder_iff _ _ _).mpr (h k)
theorem fieldGraph_unique : ∃! Φ, fieldGraph Φ :=
  ⟨_,(fieldGraph_iff _).mpr rfl, fun Φ h => (fieldGraph_iff Φ).mp h⟩
theorem field_val (u : FullSpinor) : (field u).val = (stockField u).val := by
  have mem : (stockField u).val ∈ fieldAlgebra := by
    rw [fieldAlgebra_eq]
    exact (stockField u).property
  have ex : ∃ T : ↥fieldAlgebra, ∃ Φ, fieldGraph Φ ∧ T.val = Φ u :=
    ⟨⟨_,mem⟩,_,(fieldGraph_iff _).mpr rfl,rfl⟩
  obtain ⟨Φ,hΦ,h⟩ := Classical.epsilon_spec ex
  exact h.trans (congrArg (fun f : FullSpinor →L[ℂ] Operators => f u) ((fieldGraph_iff Φ).mp hΦ))

theorem field_pair_eq :
    (⟨fieldAlgebra,field⟩ : Σ A : Algebra, FullSpinor → ↥A) = ⟨stockAlgebra,stockField⟩ := by
  suffices ∀ (A B : Algebra) (f : FullSpinor → ↥A) (g : FullSpinor → ↥B), A = B →
      (∀ u, (f u).val = (g u).val) →
      (⟨A,f⟩ : Σ A : Algebra, FullSpinor → ↥A) = ⟨B,g⟩ from
    this _ _ _ _ fieldAlgebra_eq field_val
  rintro A _ f g rfl h
  exact congrArg (fun k => Sigma.mk A k) (funext fun u => Subtype.ext (h u))

end Palomar
end

noncomputable section
namespace Palomar
def Patch.stock (p : Patch) : Single.Patch := ⟨p.E, p.Γ, p.U⟩
def patchEquiv : Patch ≃ Single.Patch where
  toFun := Patch.stock
  invFun p := ⟨p.E, p.Γ, p.U⟩
  left_inv _ := rfl
  right_inv _ := rfl
def Geometry.stock (g : Geometry) : Single.Geometry :=
  ⟨g.coefficient, g.planes, g.patch.stock⟩
def geometryEquiv : Geometry ≃ Single.Geometry where
  toFun := Geometry.stock
  invFun g := ⟨g.coefficient, g.planes, patchEquiv.symm g.patch⟩
  left_inv _ := rfl
  right_inv _ := rfl
end Palomar
end
