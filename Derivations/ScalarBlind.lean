module

public import Physics.Scalar.Selection
public import Physics.Spinor.Evolution

@[expose] public section

namespace Physics.ScalarBlind
noncomputable section
open MeasureTheory FieldTheory.Vacuum.PolynomialSymmetry
open FieldTheory.Scalar.RoundClosed FieldTheory.Scalar.RoundBasis
open FieldTheory.Scalar.RoundParity FieldTheory.Scalar.RoundPositivity
open FieldTheory.Scalar.RoundCollar FieldTheory.Scalar.RoundEigenvalues
open FieldTheory.Scalar.SmoothSelection FieldTheory.Scalar.ReflectedCasimir
open FieldTheory.Scalar.RoundSpectrum Single
open scoped InnerProductSpace

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

local notation "ν" => roundMeasure (E := Single.Space)

theorem disjoint (a : Ix) (f g : Single.Field)
    (hf : supported a f) (hg : supported a g) : inner ℂ (pull a f) g = 0 := by
  rw [L2.inner_def]
  have mp := (sphereAction_measurePreserving (mirror a)).quasiMeasurePreserving
  have h : (fun x => inner ℂ (pull a f x) (g x)) =ᵐ[ν] (fun _ => 0) := by
    filter_upwards [pull_ae a f,mp.ae hf,hg] with x hx ht hy
    by_cases hm : FieldTheory.Scalar.FoldEnergy.mark a x.val ≤ 0
    · simp [hy hm]
    · rw [hx,Function.comp_apply,ht (by rw [coord_mirror]; linarith)]
      simp
  rw [integral_congr_ae h,integral_zero]

def shifted (C : Cov) (ε : ℝ) : Cov := C + (ε : ℂ) • (1 : Cov)

theorem unchanged (C : Cov) (ε : ℝ) (a : Ix) (f g : Single.Field)
    (hf : supported a f) (hg : supported a g) :
    inner ℂ (pull a f) (shifted C ε g) = inner ℂ (pull a f) (C g) := by
  change inner ℂ (pull a f) (C g + (ε:ℂ) • g) = _
  rw [inner_add_right,inner_smul_right,disjoint a f g hf hg,mul_zero,add_zero]

theorem measurements (C : Cov) (ε : ℝ) (f g : NorthTest) :
    measured (shifted C ε) f g = measured C f g :=
  unchanged C ε _ _ _ (embed_supported f) (embed_supported g)

theorem acceptance (C : Cov) (ε : ℝ) (a : Ix) :
    accepts a (shifted C ε) ↔ accepts a C := by
  have same (u) (h : supported a u) :
      pairing (pull a u) (shifted C ε u) = pairing (pull a u) (C u) :=
    congrArg Complex.re (unchanged C ε a u u h h)
  constructor
  · rintro ⟨p,u,h,e⟩
    exact ⟨fun v hv => by rw [← same v hv]; exact p v hv,
      u,h,by rw [← same u h]; exact e⟩
  · rintro ⟨p,u,h,e⟩
    exact ⟨fun v hv => by rw [same v hv]; exact p v hv,
      u,h,by rw [same u h]; exact e⟩

private theorem normed (k : Mode 5) : coeff (fullMode k) k = 1 := by
  unfold coeff
  rw [inner_self_eq_norm_sq_to_K,orthonormal_fullMode.norm_eq_one]
  norm_num

private theorem readout {C : Cov} {b s : ℝ} (hs : 0 < s)
    (hp : ∀ f, C f = ((b⁻¹ : ℝ) : ℂ) • massiveResolvent s hs f) (k : Mode 5) :
    coeff (C (fullMode k)) k = ((b⁻¹ * (eigenvalue k+s)⁻¹ : ℝ) : ℂ) := by
  have cs (x : Single.Field) (a : ℂ) : coeff (a • x) k = a * coeff x k := inner_smul_right ..
  rw [hp,cs,massiveResolvent_coeff,normed,mul_one,Complex.ofReal_mul]

private theorem readShift (C : Cov) (ε : ℝ) (k : Mode 5) :
    coeff (shifted C ε (fullMode k)) k = coeff (C (fullMode k)) k + ε := by
  change coeff (C (fullMode k) + (ε:ℂ) • fullMode k) k = _
  rw [coeff,inner_add_right,inner_smul_right]
  rw [show inner ℂ (fullMode k) (fullMode k) = 1 from normed k,mul_one]

theorem mass_iff {C : Cov} (hC : C ∈ Observables.massiveCovariances 5) (ε : ℝ) :
    shifted C ε ∈ Observables.massiveCovariances 5 ↔ ε = 0 := by
  refine ⟨fun h => ?_,fun e => ?_⟩
  swap
  · have zero : shifted C 0 = C := by
      apply ContinuousLinearMap.ext
      intro f
      change C f + ((0:ℝ):ℂ) • f = C f
      simp
    rwa [e,zero]
  obtain ⟨a,s,_,hs,f⟩ := hC
  obtain ⟨b,t,_,ht,g⟩ := h
  have relation (n : ℕ) :
      b⁻¹ * (lambda 5 n+s) = a⁻¹ * (lambda 5 n+t) + ε * (lambda 5 n+s) * (lambda 5 n+t) := by
    obtain ⟨k,hk⟩ := FieldTheory.Scalar.RoundSpectrum.realized (d:=5) (by decide) n
    have e := readShift C ε k
    rw [readout ht g,readout hs f,← Complex.ofReal_add] at e
    have e' := Complex.ofReal_injective e
    rw [← hk]
    have p := add_pos_of_nonneg_of_pos (eigenvalue_nonneg k) hs
    have q := add_pos_of_nonneg_of_pos (eigenvalue_nonneg k) ht
    field_simp at e' ⊢
    linarith
  have x := relation 0
  have y := relation 1
  have z := relation 2
  norm_num [lambda] at x y z
  linear_combination (-3*x + 5*y - 2*z)/120

theorem samePlanes (p : Mat × Mat) (C : Cov) (ε : ℝ) (R : Planes) :
    readPlanes p (shifted C ε) R ↔ readPlanes p C R := by
  simp only [readPlanes,realizes,measurements]

theorem arbitrary {C : Cov} (h : Cal) (hc : C ∉ Observables.massiveCovariances 5) (a : ℝ) :
    readCoefficient h C a :=
  fun b t hb ht law => (hc ⟨b,t,hb,ht,law⟩).elim

theorem selective (h : Cal) (C : Cov) :
    (∃! a, readCoefficient h C a) ↔ ScalarTest ground C := by
  rw [scalar_iff h,family_iff h]
  constructor
  · intro one
    by_contra out
    exact zero_ne_one (one.unique (arbitrary h out 0) (arbitrary h out 1))
  · intro hc
    exact ⟨_,(readCoefficient_iff h C hc _).mpr rfl,fun _ t => (readCoefficient_iff h C hc _).mp t⟩

theorem counterexample (h : Cal) (C : Cov) (hc : ScalarTest ground C)
    (ε : ℝ) (ne : ε ≠ 0) :
    shifted C ε ≠ C ∧ accepts 0 (shifted C ε) ∧
    measured (shifted C ε) = measured C ∧
    (∀ R, readPlanes ground (shifted C ε) R ↔ R = standard) ∧
    (∀ a, readCoefficient h (shifted C ε) a) ∧ ¬ScalarTest ground (shifted C ε) := by
  have m := (family_iff h C).mp ((scalar_iff h C).mp hc)
  have out : shifted C ε ∉ Observables.massiveCovariances 5 := mt (mass_iff m ε).mp ne
  refine ⟨fun e => out (e.symm ▸ m), (acceptance C ε 0).mpr hc.2.1,
    funext fun f => funext fun g => measurements C ε f g,fun R => ?_,
    arbitrary h out,?_⟩
  · rw [samePlanes,readPlanes_iff C m]
  · rwa [scalar_iff h,family_iff h]

end
end Physics.ScalarBlind
