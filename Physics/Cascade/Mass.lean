module

public import Physics.Scalar.HeatFlow
public import Physics.Frame.Configuration

@[expose] public section

namespace Physics.Mass
noncomputable section
open FieldTheory.Vacuum.ConcreteWeyl FieldTheory.Vacuum.WeylBasis
open FieldTheory.Scalar.RoundClosed FieldTheory.Scalar.RoundEigenvalues
open Single

/-- Real off-diagonal coupling of opposite Weyl generators. -/
def block (m : ℝ) : Module.End ℂ (Spinor × Spinor) :=
  let a := LinearMap.fst ℂ Spinor Spinor
  let b := LinearMap.snd ℂ Spinor Spinor
  (dirac.comp a + (m:ℂ) • b).prod ((m:ℂ) • a - dirac.comp b)

def level (k : Mode) (m : ℝ) : ℝ := omega k ^ 2 + m^2

structure Facts : Prop where
  square : ∀ (m : ℝ) (x y : Spinor), block m (block m (x,y)) =
    (dirac (dirac x) + (m:ℂ)^2 • x, dirac (dirac y) + (m:ℂ)^2 • y)
  modes : ∀ k m (a b : ℂ), block m (block m (a • coreMode k,b • coreMode k)) =
    (level k m : ℂ) • (a • coreMode k,b • coreMode k)
  matching : ∀ (k : Mode) (n : ℕ), |omega k| = (n:ℝ)+3/2 →
    ∀ i : FieldTheory.Scalar.RoundBasis.Mode 5, FieldTheory.Scalar.RoundBasis.eigenvalue i = lambda 5 n →
    ∀ C ∈ Observables.massiveCovariances 5, ∀ p : Cal × Cal, Equilibrium.Round.readsPair C p → ∀ m : ℝ,
      coeff (C (FieldTheory.Scalar.RoundBasis.fullMode i)) i =
        ((p.1.val * (level k m - 9/4))⁻¹:ℝ) ↔ m^2 = p.2.val

set_option maxHeartbeats 1000000 in
theorem facts : Facts := by
  have sq (m : ℝ) (x y : Spinor) : block m (block m (x,y)) =
      (dirac (dirac x) + (m:ℂ)^2 • x, dirac (dirac y) + (m:ℂ)^2 • y) := by
    change (dirac (dirac x + (m:ℂ) • y) + (m:ℂ) • ((m:ℂ) • x - dirac y),
      (m:ℂ) • (dirac x + (m:ℂ) • y) - dirac ((m:ℂ) • x - dirac y)) = _
    rw [map_add, map_sub, map_smul, map_smul]
    exact Prod.ext (by dsimp; module) (by dsimp; module)
  refine ⟨sq,?_,?_⟩
  · intro k m a b
    rw [sq]
    simp only [map_smul, coreMode_frequency, level, Complex.ofReal_add, Complex.ofReal_pow]
    exact Prod.ext (by dsimp; module) (by dsimp; module)
  · intro k n w i e C hc p hp m
    rw [Equilibrium.Round.readout (((Equilibrium.Round.parameters hc).2.1 p).mp hp), Equilibrium.Round.line, e,
      level, ← sq_abs, w, lambda, Complex.ofReal_inj, inv_inj, mul_right_inj' p.1.property.ne']
    push_cast
    constructor <;> intro h <;> linarith

end
end Physics.Mass
