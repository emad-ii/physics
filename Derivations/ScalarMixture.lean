module

public import Derivations.ComparisonCascade

@[expose] public section

namespace Physics.ScalarMixture
noncomputable section
open MeasureTheory RadialComparison Comparison
open FieldTheory.Scalar.RoundBasis FieldTheory.Scalar.RoundClosed
open FieldTheory.Scalar.RoundSpectrum FieldTheory.Scalar.RoundEigenvalues
open scoped InnerProductSpace
universe u v w
variable {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) (m : Ω → ℝ)
set_option maxHeartbeats 1000000

/-- The response at spectral level t for a positive measure of scalar shifts m. -/
def response (t : ℝ) := ∫ ω, (m ω + t)⁻¹ ∂μ

def residual (a x : ℝ) :=
  3*a^2 * (x+0)⁻¹ - 5*(a+4)^2 * (x+4)⁻¹ + 2*(a+10)^2 * (x+10)⁻¹

theorem square_identity (a : ℝ) {x : ℝ} (hx : 0 < x) :
    residual a x = 120 * (x-a)^2 / (x*(x+4)*(x+10)) := by
  unfold residual
  field_simp
  ring

/-- At levels 0, 4 and 10 the residual integrates to zero for a single
resolvent. Its square identity forces any matching positive mixture to have
that same shift almost everywhere. -/
theorem three_levels (pos : ∀ᵐ ω ∂μ, 0 < m ω) {a A : ℝ}
    (ha : 0 < a) (hA : 0 < A)
    (h0 : response μ m 0 = A/(a+0))
    (h4 : response μ m 4 = A/(a+4))
    (h10 : response μ m 10 = A/(a+10)) :
    ∀ᵐ ω ∂μ, m ω = a := by
  have integrable (t : ℝ) (ht : 0 ≤ t) (e : response μ m t = A/(a+t)) :
      Integrable (fun ω => (m ω + t)⁻¹) μ :=
    Integrable.of_integral_ne_zero (e.trans_ne (by positivity))
  have u := (integrable 0 le_rfl h0).const_mul (3*a^2)
  have v := (integrable 4 (by norm_num) h4).const_mul (5*(a+4)^2)
  have w := (integrable 10 (by norm_num) h10).const_mul (2*(a+10)^2)
  have nn : 0 ≤ᵐ[μ] (fun ω => residual a (m ω)) := by
    filter_upwards [pos] with ω hw
    change 0 ≤ residual a (m ω)
    rw [square_identity a hw]
    positivity
  have eq : (∫ ω, residual a (m ω) ∂μ) = 0 := by
    simp only [residual]
    have split := integral_add (u.sub v) w
    simp only [Pi.sub_apply] at split
    rw [split,integral_sub u v,
      integral_const_mul,integral_const_mul,integral_const_mul]
    unfold response at h0 h4 h10
    rw [h0,h4,h10]
    field_simp
    ring
  have z := (integral_eq_zero_iff_of_nonneg_ae nn ((u.sub v).add w)).mp eq
  filter_upwards [pos,z] with ω hw hz
  change residual a (m ω) = 0 at hz
  rw [square_identity a hw] at hz
  have h : m ω * (m ω + 4) * (m ω + 10) ≠ 0 := by positivity
  have zero := (div_eq_zero_iff.mp hz).resolve_right h
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp zero).resolve_left (by norm_num)))

private theorem response_of_constant {a : ℝ} (ha : 0 < a) (h : ∀ᵐ ω ∂μ, m ω = a) (t : ℝ) :
    response μ m t = (a/(a+t)) * response μ m 0 := by
  unfold response
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [h] with ω hw
  rw [hw,add_zero,div_eq_mul_inv,mul_right_comm,mul_inv_cancel₀ ha.ne',one_mul]

/-- The inverse spectrum on the round modes. -/
def levels (n : ℕ) : ℝ := (response μ m (L n))⁻¹

/-- The radial comparison accepts a positive mixture exactly when its shift
is constant almost everywhere. -/
theorem exact_iff_one_shift (pos : ∀ᵐ ω ∂μ, 0 < m ω) (nonzero : 0 < response μ m 0) :
    Exact good read (moments (levels μ m)) ↔ ∃ a : ℝ, 0 < a ∧ ∀ᵐ ω ∂μ, m ω = a := by
  rw [exact_spectrum]
  constructor
  · rintro ⟨b,a,hb,ha,fit⟩
    have val (n : ℕ) : response μ m (L n) = b⁻¹/(a+L n) := by
      have e := fit n
      unfold levels at e
      rw [← inv_inv (response μ m (L n)),e,mul_inv,div_eq_mul_inv,add_comm a]
    refine ⟨a,ha,three_levels μ m pos ha (inv_pos.mpr hb) ?_ ?_ ?_⟩
    · simpa [level] using val 0
    · convert val 1 using 2 <;> norm_num [level]
    · convert val 2 using 2 <;> norm_num [level]
  · rintro ⟨a,ha,h⟩
    refine ⟨(a * response μ m 0)⁻¹,a,by positivity,ha,?_⟩
    intro n
    have lp : 0 ≤ L n := by rw [level]; positivity
    rw [levels,response_of_constant μ m ha h]
    field_simp
    exact add_comm ..

/-- One diagonal reading on each of the first three eigenspaces. -/
def Matches (C : Single.Cov) :=
  ∀ n : ℕ, n ≤ 2 → ∃ k : Mode 5, eigenvalue k = L n ∧
    coeff (C (fullMode k)) k = (response μ m (L n) : ℂ)

private theorem amplitude {C : Single.Cov} {A a : ℝ} (ha : 0 < a)
    (h : ∀ f, C f = (A : ℂ) • massiveResolvent a ha f) (k : Mode 5) :
    coeff (C (fullMode k)) k = ((A/(a+eigenvalue k) : ℝ) : ℂ) := by
  have norm : coeff (fullMode k) k = 1 := by
    unfold coeff
    rw [inner_self_eq_norm_sq_to_K,orthonormal_fullMode.norm_eq_one]
    norm_num
  have cs (x : Single.Field) (z : ℂ) : coeff (z • x) k = z * coeff x k := inner_smul_right ..
  rw [h,cs,massiveResolvent_coeff,norm,mul_one,div_eq_mul_inv,add_comm a,Complex.ofReal_mul]

/-- Any match already identifies the mixture and the full operator. -/
theorem identify (pos : ∀ᵐ ω ∂μ, 0 < m ω) (C : Single.Cov)
    (hc : C ∈ Observables.massiveCovariances 5) (fit : Matches μ m C) :
    ∃ a : ℝ, ∃ ha : 0 < a, (∀ᵐ ω ∂μ, m ω = a) ∧
      ∀ f, C f = ((a * response μ m 0 : ℝ) : ℂ) • massiveResolvent a ha f := by
  obtain ⟨b,a,hb,ha,h⟩ := hc
  have readout (n : ℕ) (h₂ : n ≤ 2) : response μ m (L n) = b⁻¹ / (a+L n) := by
    obtain ⟨k,hk,he⟩ := fit n h₂
    rw [amplitude ha h,hk] at he
    exact Complex.ofReal_injective he.symm
  have z : response μ m 0 = b⁻¹/(a+0) := by simpa [level] using readout 0 (by decide)
  have q : response μ m 4 = b⁻¹/(a+4) := by
    convert readout 1 (by decide) using 2 <;> norm_num [level]
  have t : response μ m 10 = b⁻¹/(a+10) := by
    convert readout 2 (by decide) using 2 <;> norm_num [level]
  refine ⟨a,ha,three_levels μ m pos ha (inv_pos.mpr hb) z q t,?_⟩
  rw [z,add_zero,mul_div_cancel₀ _ ha.ne']
  exact h

variable {A : Type v} {G : Type w} {S : Foundation.Root.Consequence A G}
  {y : (ℝ → Trial) × AllScales}

/-- Every solution contains exactly one covariance matching the three
measurements iff the shift is constant almost everywhere. -/
theorem unique_in_solution (sol : Comparison.run S y) (H : ℝ)
    (pos : ∀ᵐ ω ∂μ, 0 < m ω) (nonzero : 0 < response μ m 0) :
    (∃! C : Single.Cov, C ∈ (y.2.1 H).scalars ∧ Matches μ m C) ↔
      ∃ a : ℝ, 0 < a ∧ ∀ᵐ ω ∂μ, m ω = a := by
  obtain ⟨_,rfl⟩ := (Comparison.complete S y).mp sol
  change (∃! C : Single.Cov, C ∈ Observables.massiveCovariances 5 ∧ Matches μ m C) ↔ _
  constructor
  · rintro ⟨C,⟨hc,fit⟩,_⟩
    obtain ⟨a,ha,e,_⟩ := identify μ m pos C hc fit
    exact ⟨a,ha,e⟩
  · rintro ⟨a,ha,h⟩
    let B := a * response μ m 0
    have hb : 0 < B := mul_pos ha nonzero
    let T : Single.Cov := (B : ℂ) • massiveResolvent a ha
    have rep : ∀ f, T f = (B : ℂ) • massiveResolvent a ha f := fun _ => rfl
    refine ⟨T,⟨⟨B⁻¹,a,inv_pos.mpr hb,ha,by rw [inv_inv]; exact rep⟩,?_⟩,?_⟩
    · intro n _
      obtain ⟨k,hk⟩ := FieldTheory.Scalar.RoundSpectrum.realized (d:=5) (by decide) n
      have ev : eigenvalue k = L n := hk
      refine ⟨k,ev,?_⟩
      rw [amplitude ha rep,ev]
      apply congrArg Complex.ofReal
      rw [response_of_constant μ m ha h,div_mul_eq_mul_div]
    · rintro C ⟨hc,fit⟩
      obtain ⟨s,hs,e,f⟩ := identify μ m pos C hc fit
      have ne : μ ≠ 0 := by
        intro hz
        simp [response,hz] at nonzero
      let _ : NeZero μ := ⟨ne⟩
      obtain ⟨ω,ha',hs'⟩ := (h.and e).exists
      obtain rfl : s = a := hs'.symm.trans ha'
      exact ContinuousLinearMap.ext fun x => (f x).trans (rep x).symm

/-- Existence of a match within a solution is equivalent to the radial
comparison on the entire inverse spectrum. -/
theorem exists_iff_exact (sol : Comparison.run S y) (H : ℝ)
    (pos : ∀ᵐ ω ∂μ, 0 < m ω) (nonzero : 0 < response μ m 0) :
    (∃ C ∈ (y.2.1 H).scalars, Matches μ m C) ↔ Exact good read (moments (levels μ m)) := by
  rw [exact_iff_one_shift μ m pos nonzero]
  constructor
  · rintro ⟨C,hc,fit⟩
    rw [((Comparison.complete S y).mp sol).2] at hc
    obtain ⟨a,ha,e,_⟩ := identify μ m pos C hc fit
    exact ⟨a,ha,e⟩
  · exact fun h => ((unique_in_solution μ m sol H pos nonzero).mpr h).exists

set_option maxHeartbeats 1500000 in
/-- A positive two-shift mixture has a positive single-shift fit at any
two nonnegative levels. For distinct shifts it disagrees with that fit
at every other nonnegative level. -/
theorem any_two {a b p q x y : ℝ} (ha : 0 < a) (hb : 0 < b) (ab : a ≠ b)
    (hp : 0 < p) (hq : 0 < q) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∃ A c : ℝ, 0 < A ∧ 0 < c ∧ ∀ z : ℝ, 0 ≤ z →
      (p/(a+z) + q/(b+z) = A/(c+z) ↔ z = x ∨ z = y) := by
  let U := p*(b+x)*(b+y)
  let V := q*(a+x)*(a+y)
  let B := (p*(b+x)+q*(a+x))*(p*(b+y)+q*(a+y))
  have u : 0 < U := by unfold U; positivity
  have v : 0 < V := by unfold V; positivity
  have d : 0 < B := by unfold B; positivity
  refine ⟨B/(U+V),(a*U+b*V)/(U+V),by positivity,by positivity,?_⟩
  intro z hz
  have h : B/(U+V) / ((a*U+b*V)/(U+V) + z) =
      B / ((a+z)*U+(b+z)*V) := by
    field_simp
    ring
  have eq : p/(a+z) + q/(b+z) - B / ((a+z)*U+(b+z)*V) =
      p*q*(a-b)^2*(z-x)*(z-y)/((a+z)*(b+z)*((a+z)*U+(b+z)*V)) := by
    field_simp
    unfold B U V
    ring
  have den : (a+z)*(b+z)*((a+z)*U+(b+z)*V) ≠ 0 := by positivity
  have coef : p*q*(a-b)^2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero hp.ne' hq.ne') (pow_ne_zero 2 (sub_ne_zero.mpr ab))
  rw [h,← sub_eq_zero,eq,div_eq_zero_iff,or_iff_left den,mul_eq_zero,
    mul_eq_zero,or_iff_right coef,sub_eq_zero,sub_eq_zero]

end
end Physics.ScalarMixture
