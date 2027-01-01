module

public import Derivations.RotatedPair

@[expose] public section

/-! The doubled Weyl block with the spin-projected potential.
A real chiral profile is constant over the spin orbit. Equality with the
observed flux fixes its indefinite norm, while its ordinary norm and
the interference of the two components retain frequency and mass. -/
namespace Physics.Chiral
noncomputable section
open Gauge FieldTheory.Vacuum FieldTheory.Vacuum.Geometry ConcreteWeyl
open SpinOrbit SpinProjection RotatedPair Evolution
open Physics.Affine (atPoint mate)
open Complex (I)
open scoped Matrix
set_option maxHeartbeats 1800000

abbrev Doubled := Spinor × Spinor

def ψ (f : Spinor) (a b ω t : ℝ) : Doubled :=
  ((a:ℂ) • wave f ω t,(b:ℂ) • wave f ω t)

def op (v : Pair) (x : FrameBoost.S) := I • Affine.triplet (potential (point v x))

def DiracAt (m : ℝ) (q : ℂ) (A : Two) (x : FrameBoost.S) (t : ℝ)
    (f : ℝ → Doubled) : Prop :=
  let B := Mass.block m (f t)
  HasDerivAt (fun u => atPoint x (f u).1)
    ((-I) • (atPoint x B.1 - q • (A *ᵥ atPoint x (f t).1))) t ∧
  HasDerivAt (fun u => atPoint x (f u).2)
    ((-I) • (atPoint x B.2 + q • (A *ᵥ atPoint x (f t).2))) t

private theorem derivative {f : Spinor} {x : FrameBoost.S} (nz : atPoint x f ≠ 0)
    (a e ω t : ℝ) :
    HasDerivAt (fun u => atPoint x ((a:ℂ) • wave f ω u))
      ((-I) • ((e:ℂ) • atPoint x (wave f ω t))) t ↔ ω*a = e := by
  have d : HasDerivAt (phase ω) ((-(ω:ℂ) * I) * phase ω t) t := by
    simpa only [mul_one] using mode_derivative ω t 1
  have j := ((d.const_mul (a:ℂ)).smul_const (atPoint x f))
  simp only [map_smul,wave,smul_smul]
  have unit : phase ω t ≠ 0 := Complex.exp_ne_zero _
  constructor
  · intro g
    have h := (smul_left_inj nz).mp (j.unique g)
    have r : ((ω:ℂ)*a) * (I * phase ω t) = (e:ℂ) * (I * phase ω t) := by
      linear_combination -h
    exact_mod_cast mul_right_cancel₀ (mul_ne_zero Complex.I_ne_zero unit) r
  rintro rfl
  push_cast
  convert j using 1
  module

theorem equations {f : Spinor} {x : FrameBoost.S} {q : ℂ} {A : Two}
    (kin : dirac f = (3/2:ℂ) • f) (nz : atPoint x f ≠ 0)
    (pot : q • (A *ᵥ atPoint x f) = (1/2:ℂ) • atPoint x f)
    (a b ω t m : ℝ) :
    DiracAt m q A x t (ψ f a b ω) ↔ ω*a = a+m*b ∧ ω*b = m*a-b := by
  have u : atPoint x (Mass.block m (ψ f a b ω t)).1 -
      q • (A *ᵥ atPoint x (ψ f a b ω t).1) =
      ((a + m*b:ℝ):ℂ) • atPoint x (wave f ω t) := by
    change atPoint x (dirac ((a:ℂ) • wave f ω t) + (m:ℂ) • (b:ℂ) • wave f ω t) -
      q • (A *ᵥ atPoint x ((a:ℂ) • wave f ω t)) = _
    simp only [wave,map_add,map_smul,kin,Matrix.mulVec_smul,smul_comm q (a:ℂ),
      smul_comm q (phase ω t),pot,Complex.ofReal_add,Complex.ofReal_mul]
    module
  have l : atPoint x (Mass.block m (ψ f a b ω t)).2 +
      q • (A *ᵥ atPoint x (ψ f a b ω t).2) =
      ((m*a-b:ℝ):ℂ) • atPoint x (wave f ω t) := by
    change atPoint x ((m:ℂ) • (a:ℂ) • wave f ω t - dirac ((b:ℂ) • wave f ω t)) +
      q • (A *ᵥ atPoint x ((b:ℂ) • wave f ω t)) = _
    simp only [wave,map_sub,map_smul,kin,Matrix.mulVec_smul,smul_comm q (b:ℂ),
      smul_comm q (phase ω t),pot,Complex.ofReal_sub,Complex.ofReal_mul]
    module
  unfold DiracAt
  dsimp only
  rw [u,l]
  exact and_congr (derivative nz _ _ _ _) (derivative nz _ _ _ _)

def spatial (x : FrameBoost.S) (f : Doubled) := line (atPoint x f.1) - line (atPoint x f.2)
def density (x : FrameBoost.S) (f : Doubled) := (line (atPoint x f.1) + line (atPoint x f.2)).trace
def scalar (x : FrameBoost.S) (f : Doubled) : ℂ :=
  ∑ i, (atPoint x f.1 i * star (atPoint x f.2 i) + atPoint x f.2 i * star (atPoint x f.1 i))

private theorem phase_unit (ω t : ℝ) : phase ω t * star (phase ω t) = 1 := by
  rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_phase]
  norm_num

private theorem cross {x : FrameBoost.S} {f : Spinor} (a b ω t : ℝ) (i j : Fin 2) :
    atPoint x ((a:ℂ) • wave f ω t) i * star (atPoint x ((b:ℂ) • wave f ω t) j) =
      (a:ℂ)*b*line (atPoint x f) i j := by
  simp only [wave,line,map_smul,Pi.smul_apply,smul_eq_mul,star_mul',
    show star (b:ℂ) = (b:ℂ) by simp]
  linear_combination ((a:ℂ)*b*atPoint x f i*star (atPoint x f j)) * phase_unit ω t

theorem observables {x : FrameBoost.S} {f : Spinor} (h : unitPoint (atPoint x f))
    (a b ω t : ℝ) :
    spatial x (ψ f a b ω t) = ((a^2-b^2:ℝ):ℂ) • line (atPoint x f) ∧
    density x (ψ f a b ω t) = ((a^2+b^2:ℝ):ℂ) ∧
    scalar x (ψ f a b ω t) = ((2*a*b:ℝ):ℂ) := by
  have scale (c : ℝ) : line (atPoint x ((c:ℂ) • wave f ω t)) =
      ((c:ℂ)^2) • line (atPoint x f) := by
    ext i j
    rw [Matrix.smul_apply,smul_eq_mul,pow_two]
    exact cross _ _ _ _ _ _
  have s : (line (atPoint x f)).trace = 1 := h
  refine ⟨?_,?_,?_⟩
  · simp only [spatial,ψ,scale,Complex.ofReal_sub,Complex.ofReal_pow,sub_smul]
  · simp only [density,ψ,scale,Matrix.trace_add,Matrix.trace_smul,s,smul_eq_mul,mul_one,
      Complex.ofReal_add,Complex.ofReal_pow]
  · simp only [scalar,ψ,cross,Finset.sum_add_distrib,← Finset.mul_sum]
    change _ * (line (atPoint x f)).trace + _ * (line (atPoint x f)).trace = _
    rw [s]
    push_cast
    ring

theorem amplitudes (a b ω m : ℝ) :
    a^2-b^2 = 1 ∧ ω*a = a+m*b ∧ ω*b = m*a-b ↔
    a^2-b^2 = 1 ∧ 2*a*b = m ∧ a^2+b^2 = ω := by
  constructor
  · rintro ⟨n,u,v⟩
    refine ⟨n,?_,?_⟩
    · linear_combination m*n - b*u + a*v
    · linear_combination ω*n - a*u + b*v
  · rintro ⟨n,rfl,rfl⟩
    exact ⟨n,by linear_combination a*n,by linear_combination -b*n⟩

theorem available (m : ℝ) :
    ∃ a b : ℝ, a^2-b^2 = 1 ∧ 2*a*b = m ∧ a^2+b^2 = Real.sqrt (1+m^2) := by
  let w := Real.sqrt (1+m^2)
  let a := Real.sqrt ((w+1)/2)
  have e : w^2 = 1+m^2 := Real.sq_sqrt (by positivity)
  have k : a^2 = (w+1)/2 := Real.sq_sqrt (by unfold w; positivity)
  have pos : 0 < a := by unfold a w; positivity
  have g : (m/(2*a))^2 = (w-1)/2 := by
    rw [div_pow,mul_pow,k]
    have h : 0 < w := by unfold w; positivity
    field_simp
    nlinarith
  exact ⟨a,m/(2*a),by rw [g,k]; ring,by field_simp,by rw [g,k]; change _ = w; ring⟩

end
end Physics.Chiral
