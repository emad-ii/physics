module

public import Derivations.MassClock

@[expose] public section

/-! A chiral trajectory on one signed Weyl frequency lifts to a strong
spinor solution for a time-dependent mass. The mass need not be stationary. -/
namespace Physics.SpinorLift
noncomputable section
open FieldTheory.Vacuum FieldTheory.Vacuum.WeylBasis FieldTheory.Vacuum.ConcreteWeyl
open MassWork
set_option maxHeartbeats 1000000

def embed (k : Mode) (w : Pair) (t : ℝ) : Spinor × Spinor :=
  Dirac.data k (w.A t + (w.B t:ℂ)*Complex.I) (w.C t + (w.D t:ℂ)*Complex.I)

theorem roundtrip (k : Mode) (w : Pair) : project k (embed k w) = w := by
  have unit : inner ℂ (coreMode k) (coreMode k) = 1 := by
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (E := Spinor),orthonormal_coreMode.1 k]
    simp
  simp only [project,embed,Dirac.data,inner_smul_right (𝕜 := ℂ) (E := Spinor),unit,mul_one]
  simp

variable {k : Mode} {w : Pair} {p q t : ℝ} {m : ℝ → ℝ}

theorem derivative (hk : omega k = p) (e : Evolves w p q t) :
    HasDerivAt (embed k w) ((-Complex.I) • Mass.block q (embed k w t)) t := by
  have a := e.leftRe.ofReal_comp.add (e.leftIm.ofReal_comp.mul_const Complex.I)
  have b := e.rightRe.ofReal_comp.add (e.rightIm.ofReal_comp.mul_const Complex.I)
  refine ((a.smul_const (coreMode k)).prodMk (b.smul_const (coreMode k))).congr_deriv ?_
  let u := (w.A t:ℂ) + (w.B t:ℂ)*Complex.I
  let v := (w.C t:ℂ) + (w.D t:ℂ)*Complex.I
  let z := coreMode k
  change _ = (-Complex.I) • (dirac (u • z) + (q:ℂ) • (v • z),
    (q:ℂ) • (u • z) - dirac (v • z))
  simp only [u,v,z,Prod.smul_mk,map_smul,coreMode_frequency,hk,
    smul_smul]
  apply Prod.ext <;> dsimp <;> push_cast
  · trans (-Complex.I * (u*(p:ℂ) + (q:ℂ)*v)) • coreMode k
    · congr 1
      apply Complex.ext <;> simp [u,v] <;> ring
    · unfold u v
      module
  · trans (-Complex.I * ((q:ℂ)*u - v*(p:ℂ))) • coreMode k
    · congr 1
      apply Complex.ext <;> simp [u,v] <;> ring
    · unfold u v
      module

/-- The actual signed mode stays fixed while the chiral amplitudes evolve. -/
theorem lift (hk : omega k = p) (e : ∀ t, Evolves w p (m t) t) :
    ∃ f : ℝ → Spinor × Spinor, project k f = w ∧
      ∀ t, HasDerivAt f ((-Complex.I) • Mass.block (m t) (f t)) t :=
  ⟨embed k w,roundtrip k w,fun t => derivative hk (e t)⟩

/-- Projecting any such strong solution recovers the prescribed block
equation. Other modes of the solution need not vanish. -/
theorem lift_iff (hk : omega k = p) :
    (∀ t, Evolves w p (m t) t) ↔
      ∃ f : ℝ → Spinor × Spinor, project k f = w ∧
        ∀ t, HasDerivAt f ((-Complex.I) • Mass.block (m t) (f t)) t := by
  refine ⟨lift hk,?_⟩
  rintro ⟨f,rfl,df⟩ t
  have d : HasDerivAt f ((1:ℝ) • ((-Complex.I) • Mass.block (m t) (f t))) t := by
    rw [one_smul]
    exact df t
  simpa only [one_mul,hk] using MassWork.projected k d

end
end Physics.SpinorLift
