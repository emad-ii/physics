module

public import Derivations.HiddenResponse
public import Derivations.SecondTrace
public import Derivations.FrameTrace

@[expose] public section

/-! Follow the same coefficient through the field automorphisms,
the equilibrium family, the spinor derivatives and the timelike
displacement. Only the final comparison takes a curvature as input. -/

namespace Physics.FibreDynamics
noncomputable section
open EightCurrent HiddenAlgebra HiddenResponse MatterDuality TraceResponse Foundation.Root
open Equilibrium.Heat (Temp)
open FieldTheory.Cartan FieldTheory.Cartan.Contractions
open scoped Matrix
set_option maxHeartbeats 1500000
universe u v
variable {L : Type u} {G : Type v} {S : Consequence L G} {y : (ℝ → Trial) × AllScales}

private theorem base (r : Entailment.run S y) : Consequences y.2 := by
  rw [((determination.entailment S).complete y |>.mp r).2]
  exact determination.{0,0}.direct.physics _ ((determination.{0,0}.direct.answer _).mpr rfl)

/-- The spatial block retains exactly the trace that cancels in the Lorentz contraction. Its real
part is also a thermal measurement. -/
theorem jet (r : Entailment.run S y) (h t : ℝ) (b : Temp) (M : Eight) (m : silent M)
    (s : ℝ) (x : FrameBoost.S) :
    let G := SecondTrace.spatial M s x
    K (SecondTrace.inverse G) = M ∧ SecondTrace.scalar M s x = 0 ∧
      G.trace.re = -4 * ThermalTrace.reading y.2 h t b M := by
  have d := determination.{u,v}.eightCurrent
  obtain ⟨D,rfl,_⟩ := (d.reduction.kernel _).mp ((d.physical _).mp m)
  dsimp only
  rw [SecondTrace.recover (base r).affine d,SecondTrace.spatial_trace (base r).affine d,
    ThermalTrace.read r,Moments.lost_energy]
  refine ⟨rfl,SecondTrace.vanishes d m s x,?_⟩
  simp [Complex.mul_re]
  ring

/-- The response comparison ranges over every algebraic curvature and
includes the existence of an algebraic representative. -/
def Comparison (z : AllScales) (h t k : ℝ) (b : Temp) (C : Single.Cov) (M : Eight) :=
  ∃! a : ℝ, measuredBracket k C a ∧
    ∃! T : Tensor, Physics.Stress.Reads M T ∧
      (∀ s x, tr (predicted z h t b M T) = (SecondTrace.spatial M s x).trace.re) ∧
      (∃ R, Algebraic R ∧ response k R = predicted z h t b M T) ∧
      ∀ R, Algebraic R → (response k R = predicted z h t b M T ↔
        recover R = M ∧ curvatureRicci R 0 0 = 3*a)

theorem projected (r : Entailment.run S y) (h t k : ℝ) (b : Temp)
    (C : Single.Cov) (hc : C ∈ (y.2.1 k).scalars) (M : Eight) (e : Mᴴ = M) (m : silent M) :
    Comparison y.2 h t k b C M := by
  have c : C ∈ Observables.massiveCovariances 5 := by
    rw [((determination.entailment S).complete y |>.mp r).2] at hc
    exact hc
  have a := Physics.bracket_iff k C c
  obtain ⟨T,w,u⟩ := Physics.Stress.real_slice determination.{u,v}.eightCurrent M e m
  obtain ⟨v,f⟩ := classify r h t k b w
  obtain ⟨g,j,l,_⟩ := section_of k w
  refine ⟨-(k^2),⟨(a _).mpr rfl,T,⟨w,fun s x => v.trans (jet r h t b M m s x).2.2.symm,
    ⟨_,g,(f _ g).mpr ⟨j,l⟩⟩,?_⟩,fun X t' => u X t'.1⟩,fun _ z => (a _).mp z.1⟩
  intro R q
  rw [f R q,mul_neg,neg_mul]

structure Determined (z : AllScales) : Prop where
  ordered : ∀ h s t b M, probe z h b (product z h s t M) = RelativeFlow.transport M s t
  fixed : ∀ h t D, (z.2 h).flow t (quadratic (K D)) = quadratic (K D)
  localData : ∀ h t b M, silent M → ∀ s x,
    let G := SecondTrace.spatial M s x
    K (SecondTrace.inverse G) = M ∧ SecondTrace.scalar M s x = 0 ∧
      G.trace.re = -4 * ThermalTrace.reading z h t b M
  project : ∀ h t k b C, C ∈ (z.1 k).scalars → ∀ M, Mᴴ = M → silent M →
    Comparison z h t k b C M
  retained : ∀ H p, p ∈ (z.1 H).patches → ∀ x ∈ p.U, ∀ C ∈ (z.1 H).scalars,
    ∃! a : ℝ, measuredBracket H C a ∧
      scalarCurvature p x = -12*a ∧ tr (response H (FieldVacuum.curvature p.E p.Γ x)) = 0

theorem fromRun (r : Entailment.run S y) : Determined y.2 :=
  ⟨observed r,stationary r,jet r,projected r,
    fun H _ hp _ hx _ hc => TraceReading.fromRun r H hp hx hc⟩

end
end Physics.FibreDynamics
