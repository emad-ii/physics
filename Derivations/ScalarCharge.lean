module

public import Derivations.ScalarPulse
public import Derivations.RadialFall

@[expose] public section

/-! A common scalar argument versus a common multiplicative profile.

With MassWork's pressure, the source conjugate to the scalar is a
logarithmic derivative times the trace excess. The same derivative
enters the one-dimensional release test after composition with a spatial
scalar field. These are conditional constitutive and particle models. -/
namespace Physics.ScalarCharge
noncomputable section
open MassWork FreeFallTest
set_option maxHeartbeats 1300000

def charge (M : ℝ → ℝ) (x : ℝ) := deriv M x / M x
def source (M : ℝ → ℝ) (x a X : ℝ) := deriv M x * X / a^3

variable {M B a φ : ℝ → ℝ} {w : Pair} {x t u k v : ℝ}

theorem trace (hm : 0 < M (φ t)) (ha : 0 < a t) (w : Pair) (k : ℝ) :
    source M (φ t) (a t) (X w t) =
      charge M (φ t) * (density w k a (M ∘ φ) t - 3*pressure w k a t) := by
  simp only [source,charge,density,energy,Function.comp_apply,pressure]
  field_simp
  ring

/-- The rate of matter energy fixes this source whenever the scalar is moving. -/
theorem transfer (ha : 0 < a t) (da : HasDerivAt a u t)
    (dφ : HasDerivAt φ v t) (dm : DifferentiableAt ℝ M (φ t))
    (e : Evolves w (k/a t) (M (φ t)) t) :
    HasDerivAt (density w k a (M ∘ φ))
      (-3*(u/a t)*(density w k a (M ∘ φ) t + pressure w k a t) +
        v * source M (φ t) (a t) (X w t)) t := by
  have d := dm.hasDerivAt.comp t dφ
  refine ((energy_rate ha.ne' da d e).div (da.pow 3) (pow_ne_zero 3 ha.ne')).congr_deriv ?_
  simp only [density,energy,pressure,Pi.pow_apply,source]
  field_simp
  ring

theorem local_release {c G : ℝ} (dφ : DifferentiableAt ℝ φ x)
    (d : DifferentiableAt ℝ M (φ x)) :
    reading c G (M ∘ φ) x = -G - c^2 * deriv φ x * charge M (φ x) := by
  rw [reading,(d.hasDerivAt.comp x dφ.hasDerivAt).deriv,Function.comp_apply,charge]
  ring

/-- Proportionality of positive mass functions is an exact test on the
whole connected scalar domain. -/
theorem charge_iff (hm : ∀ z, 0 < M z) (hb : ∀ z, 0 < B z)
    (dm : Differentiable ℝ M) (db : Differentiable ℝ B) :
    charge M = charge B ↔ ∃ k : ℝ, 0 < k ∧ M = fun z => k * B z := by
  rw [← universal_iff one_pos hm hb dm db (fun _ => 0)]
  simp [funext_iff,reading,charge]

/-- All species, with an arbitrary (nonempty) index type, including
infinite families. A common factor has the same regularity as a single
reference mass. -/
theorem family {ι : Type*} (base : ι) (m : ι → ℝ → ℝ)
    (pos : ∀ i z, 0 < m i z) (d : ∀ i, Differentiable ℝ (m i)) :
    (∀ i j, charge (m i) = charge (m j)) ↔
    ∃ (f : ℝ → ℝ) (g : ι → ℝ), Differentiable ℝ f ∧ (∀ x, 0 < f x) ∧
      (∀ i, 0 < g i) ∧ ∀ i x, m i x = g i * f x := by
  constructor
  · intro eq
    choose g h e using fun i => (charge_iff (pos i) (pos base) (d i) (d base)).mp (eq i base)
    exact ⟨m base,g,d base,pos base,h,fun i x => congrFun (e i) x⟩
  · rintro ⟨f,g,_,_,p,q⟩ i j
    refine (charge_iff (pos i) (pos j) (d i) (d j)).mpr ⟨g i/g j,div_pos (p i) (p j),?_⟩
    funext z
    rw [q,q,← mul_assoc,div_mul_cancel₀ _ (p j).ne']

theorem fall {c : ℝ} (hc : 0 < c) (hm : ∀ z, 0 < M z) (hb : ∀ z, 0 < B z)
    (dm : Differentiable ℝ M) (db : Differentiable ℝ B)
    (same : charge M = charge B) (φ N x : ℝ → ℝ) :
    (∃ p, Flows c N (M ∘ φ) x p) ↔ ∃ p, Flows c N (B ∘ φ) x p := by
  obtain ⟨k,hk,rfl⟩ := (charge_iff hm hb dm db).mp same
  exact (histories hc (M := B ∘ φ) (fun z => hb (φ z)) hk).symm

/-- In the coupled example the two trace coefficients differ even at
positive mass and nonzero chiral overlaps. -/
theorem unequal (x t : ℝ) :
    charge ScalarPulse.M x = -Real.sqrt 5 ∧ charge (fun _ => 2) x = 0 ∧
    0 < X ScalarPulse.wave t ∧ 0 < X ScalarPulse.steady t := by
  have m : 0 < ScalarPulse.M x := Real.exp_pos _
  obtain ⟨⟨_,e,_⟩,⟨_,h,_⟩⟩ := ScalarPulse.readings t
  have := ScalarPulse.positive t
  rw [charge,charge,((ScalarPulse.gradient x).1).deriv,(hasDerivAt_const x (2:ℝ)).deriv,
    mul_div_cancel_right₀ _ m.ne',zero_div,e,h]
  exact ⟨rfl,rfl,by positivity,by norm_num⟩

end
end Physics.ScalarCharge
