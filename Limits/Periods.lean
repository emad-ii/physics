module

public import Limits.HorizonFlow

@[expose] public section

namespace Physics.HorizonFlow
noncomputable section
open FieldTheory.Vacuum FieldTheory.Vacuum.WeylBasis FieldTheory.Vacuum.WeylOccupation
open FieldTheory.Vacuum.FieldEvolution Equilibrium.Heat Equilibrium.ThermalTable
open Foundation.Root Single
open scoped Real
universe u v
variable {L : Type u} {G : Type v} {S : Consequence L G}
  {y : (ℝ → Trial) × AllScales}

theorem table_period (run : Entailment.run S y) (H : ℝ) (b : Temp) (P : ℝ) :
    (∃! σ, FromTables ((y.2.2 H).family b) σ ∧ FirstReturn σ P) ↔ P = 4*π / b.val := by
  have c : Consequences y.2 := by
    rw [((determination.entailment S).complete y |>.mp run).2]
    exact determination.{0,0}.direct.physics _ ((determination.{0,0}.direct.answer _).mpr rfl)
  have first : FirstReturn (y.2.2 H).flow (4*π) :=
    ⟨by positivity,by simpa using c.period H 0,c.least H⟩
  have ret := scaled_return b.property first
  constructor
  · rintro ⟨σ,⟨tables,first⟩,_⟩
    rw [(unique_extension run _ _).mp tables] at first
    exact first_unique first ret
  · rintro rfl
    exact ⟨_,⟨(unique_extension run _ _).mpr rfl,ret⟩,fun _ h =>
      (unique_extension run _ _).mp h.1⟩

/-- The first return of the reconstructed flow agrees with twice the
curvature scale exactly at the free-fall temperature. -/
theorem temperature_iff_period (run : Entailment.run S y) (H : ℝ) (b : Temp) :
    FreeFall.Temperature H b.val⁻¹ ↔
      ∃! σ, FromTables ((y.2.2 H).family b) σ ∧ FirstReturn σ (2*H) := by
  rw [table_period run, (FreeFall.facts Zonal.facts).temperature]
  have hb : 0 < b.val := b.property
  constructor
  · rintro ⟨_,e⟩
    field_simp at e ⊢
    linarith
  · intro e
    have pos : 0 < 2*H := e.symm ▸ (by positivity : 0 < 4*π / b.val)
    refine ⟨by linarith,?_⟩
    field_simp at e ⊢
    linarith

theorem temperature_iff_return (run : Entailment.run S y) (r : ℝ) (b : Temp) :
    FreeFall.Temperature r⁻¹ b.val⁻¹ ↔
      ∃! σ, FromTables ((y.2.2 r⁻¹).family b) σ ∧ FirstReturn σ (2/r) := by
  simpa only [div_eq_mul_inv] using temperature_iff_period run r⁻¹ b

end
end Physics.HorizonFlow
