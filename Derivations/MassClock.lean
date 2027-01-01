module

public import Derivations.Dirac
public import Derivations.MassExpansion

@[expose] public section

/-! Relate the conformal clock already used in Dirac.Solves to a proper clock
whose conformal rate is 1/a. The factor in the chiral coupling matters. -/
namespace Physics.MassWork
noncomputable section
open FieldTheory.Vacuum FieldTheory.Vacuum.WeylBasis FieldTheory.Vacuum.ConcreteWeyl
open FieldTheory.Vacuum.Evolution
set_option maxHeartbeats 1200000

def project (k : Mode) (f : ℝ → Spinor × Spinor) : Pair :=
  ⟨fun t => (inner ℂ (coreMode k) (f t).1).re,
   fun t => (inner ℂ (coreMode k) (f t).1).im,
   fun t => (inner ℂ (coreMode k) (f t).2).re,
   fun t => (inner ℂ (coreMode k) (f t).2).im⟩

/-- Projection works for any strong solution, with no single-mode hypothesis.
Multiplying the conformal block by r scales *both* entries. -/
theorem projected (k : Mode) {f : ℝ → Spinor × Spinor} {r μ t : ℝ}
    (d : HasDerivAt f (r • ((-Complex.I) • Mass.block μ (f t))) t) :
    Evolves (project k f) (r * omega k) (r * μ) t := by
  have l := (hasDerivAt_const t (coreMode k)).inner ℂ
    ((ContinuousLinearMap.fst ℝ Spinor Spinor).hasFDerivAt.comp_hasDerivAt t d)
  have b := (hasDerivAt_const t (coreMode k)).inner ℂ
    ((ContinuousLinearMap.snd ℝ Spinor Spinor).hasFDerivAt.comp_hasDerivAt t d)
  have x : HasDerivAt (fun s => inner ℂ (coreMode k) (f s).1)
      ((r:ℂ) * (-Complex.I * ((omega k:ℂ) * inner ℂ (coreMode k) (f t).1 +
        (μ:ℂ) * inner ℂ (coreMode k) (f t).2))) t := by
    refine l.congr_deriv ?_
    change inner ℂ (coreMode k) (r • ((-Complex.I) •
      (dirac (f t).1 + (μ:ℂ) • (f t).2))) + inner ℂ (0:Spinor) (f t).1 = _
    rw [← IsScalarTower.algebraMap_smul ℂ r,
      inner_smul_right (𝕜 := ℂ) (E := Spinor),
      inner_smul_right (𝕜 := ℂ) (E := Spinor),
      inner_add_right (𝕜 := ℂ) (E := Spinor),
      inner_smul_right (𝕜 := ℂ) (E := Spinor),
      ← dirac_symmetric (coreMode k), coreMode_frequency,inner_smul_left (𝕜 := ℂ) (E := Spinor),Complex.conj_ofReal,
      inner_zero_left (𝕜 := ℂ) (E := Spinor),add_zero]
    rfl
  have y : HasDerivAt (fun s => inner ℂ (coreMode k) (f s).2)
      ((r:ℂ) * (-Complex.I * ((μ:ℂ) * inner ℂ (coreMode k) (f t).1 -
        (omega k:ℂ) * inner ℂ (coreMode k) (f t).2))) t := by
    refine b.congr_deriv ?_
    change inner ℂ (coreMode k) (r • ((-Complex.I) •
      ((μ:ℂ) • (f t).1 - dirac (f t).2))) + inner ℂ (0:Spinor) (f t).2 = _
    rw [← IsScalarTower.algebraMap_smul ℂ r,
      inner_smul_right (𝕜 := ℂ) (E := Spinor),
      inner_smul_right (𝕜 := ℂ) (E := Spinor),
      inner_sub_right (𝕜 := ℂ) (E := Spinor),
      inner_smul_right (𝕜 := ℂ) (E := Spinor),
      ← dirac_symmetric (coreMode k), coreMode_frequency,inner_smul_left (𝕜 := ℂ) (E := Spinor),Complex.conj_ofReal,
      inner_zero_left (𝕜 := ℂ) (E := Spinor),add_zero]
    rfl
  refine ⟨(Complex.reCLM.hasFDerivAt.comp_hasDerivAt t x).congr_deriv ?_,
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t x).congr_deriv ?_,
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t y).congr_deriv ?_,
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t y).congr_deriv ?_⟩ <;> simp [project] <;> ring

/-- Every mode of the existing constant-mass conformal Dirac equation has
radiation dilution with the proper-time energy and volume used here. -/
theorem dirac_radiation (k : Mode) {μ : ℝ} {f : ℝ → Spinor × Spinor} (sol : Dirac.Solves μ f)
    {a u η : ℝ → ℝ} (ha : ∀ t, 0 < a t) (da : ∀ t, HasDerivAt a (u t) t)
    (clock : ∀ t, HasDerivAt η (1/a t) t) (s t : ℝ) :
    let w := project k (f ∘ η)
    let ρ := density w (omega k) a (fun i => μ / a i)
    a s^4 * ρ s = a t^4 * ρ t := by
  apply radiation ha da (fun i => momentum_rate μ (ha i).ne' (da i)) _ _ s t
  · intro i
    have := (ha i).ne'
    field_simp
    ring
  · intro i
    simpa only [one_div,inv_mul_eq_div] using projected k ((sol (η i)).scomp i (clock i))

end
end Physics.MassWork
