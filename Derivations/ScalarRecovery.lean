module

public import Derivations.RadialComparison
public import Physics.Scalar.Selection

@[expose] public section

namespace Physics.ScalarRecovery
noncomputable section
open RadialComparison Physics.Comparison
open Single hiding L
open FieldTheory.Scalar.RoundBasis FieldTheory.Scalar.RoundClosed
open FieldTheory.Scalar.RoundSpectrum FieldTheory.Scalar.RoundEigenvalues
open scoped InnerProductSpace

def inverseOnModes (C : Cov) (m : Seq) :=
  ∀ (f : Single.Field) (k : Mode 5),
    coeff (C f) k = (((spectrum m k.1)⁻¹ : ℝ) : ℂ) * coeff f k

theorem resolve {m : Seq} {b s : ℝ} (hs : 0 < s)
    (fit : ∀ n, spectrum m n = b*(L n+s)) (C : Cov) :
    inverseOnModes C m ↔
    ∀ f, C f = ((b⁻¹ : ℝ) : ℂ) • massiveResolvent s hs f := by
  have e (f : Single.Field) (k : Mode 5) :
      coeff (((b⁻¹ : ℝ) : ℂ) • massiveResolvent s hs f) k =
        (((spectrum m k.1)⁻¹ : ℝ) : ℂ) * coeff f k := by
    have cs (x : Single.Field) (a : ℂ) : coeff (a • x) k = a * coeff x k :=
      inner_smul_right ..
    rw [cs,massiveResolvent_coeff,fit,L,← eigenvalue_exact k,mul_inv,
      Complex.ofReal_mul,mul_assoc]
  refine ⟨fun h f => ?_,fun h f k => by rw [h,e]⟩
  apply (completedBasis 5).repr.injective
  apply lp.ext
  funext k
  simp only [HilbertBasis.repr_apply_apply,completedBasis_apply]
  exact (h f k).trans (e f k).symm

theorem fromTwoModes (x y : ℝ) :
    (∃! C : Cov, ∃ m, Exact good read m ∧ inverseOnModes C m ∧
      spectrum m 0 = x ∧ spectrum m 1 = y) ↔ 0 < x ∧ x < y := by
  have formula (m : Seq) (h : Exact good read m) (a : spectrum m 0 = x) (c : spectrum m 1 = y) :
      0 < x ∧ x < y ∧ ∀ n, spectrum m n = x + (y-x)/4 * L n := by
    have r := twoModes (spectrum m)
    rw [show moments (spectrum m) = m from inject (inverse _),a,c] at r
    exact r.mp h
  constructor
  · rintro ⟨_,⟨m,h,_,a,c⟩,_⟩
    exact ⟨(formula m h a c).1,(formula m h a c).2.1⟩
  · rintro ⟨hx,hy⟩
    let b := (y-x)/4
    have hb : 0 < b := div_pos (sub_pos.mpr hy) (by norm_num)
    have hs : 0 < x/b := div_pos hx hb
    let C : Cov := ((b⁻¹ : ℝ) : ℂ) • massiveResolvent (x/b) hs
    have fit (n) : spectrum (affine x b) n = b*(L n+x/b) := by
      rw [affine_spectrum,mul_add,mul_div_cancel₀ _ hb.ne',add_comm]
    refine ⟨C,⟨affine x b,(selection _).mpr ⟨b,x/b,hb,hs,fit⟩,
      (resolve hs fit C).mpr fun _ => rfl,?_,?_⟩,?_⟩
    · simp [affine_spectrum,level]
    · rw [affine_spectrum,level]
      unfold b
      push_cast
      ring
    · rintro D ⟨m,h,u,a,c⟩
      have eq : m = affine x b := inject <| funext fun n =>
        ((formula m h a c).2.2 n).trans (affine_spectrum x b n).symm
      subst m
      exact ContinuousLinearMap.ext ((resolve hs fit D).mp u)

theorem massive (C : Cov) :
    (∃ m, Exact good read m ∧ inverseOnModes C m) ↔ C ∈ Observables.massiveCovariances 5 := by
  constructor
  · rintro ⟨m,h,e⟩
    obtain ⟨b,s,hb,hs,fit⟩ := (selection m).mp h
    exact ⟨b,s,hb,hs,(resolve hs fit C).mp e⟩
  · rintro ⟨b,s,hb,hs,f⟩
    let m := affine (b*s) b
    have fit (n) : spectrum m n = b*(L n+s) := by rw [affine_spectrum];ring
    exact ⟨m,(selection m).mpr ⟨b,s,hb,hs,fit⟩,(resolve hs fit C).mpr f⟩

open FieldTheory.Scalar.RoundParity
open scoped Matrix

def accepts (p : Single.Mat × Single.Mat) (C : Cov) : Prop :=
  (∀ x : Single.Vec, U (p.2 *ᵥ x) = rawFlip 0 (U x)) ∧
    ∃ m, Exact good read m ∧ inverseOnModes C m

theorem accepts_iff (p : Single.Mat × Single.Mat) (C : Cov) :
    accepts p C ↔ ScalarTest p C := by
  rw [accepts,ScalarTest,massive,Observables.scalarCovarianceFibre (0 : Ix) (by decide)]

theorem ground_iff (C : Cov) :
    (∃ m, Exact good read m ∧ inverseOnModes C m) ↔ ScalarTest ground C := by
  let h : Cal := ⟨1,one_pos⟩
  rw [massive,scalar_iff h,family_iff h]

end
end Physics.ScalarRecovery
