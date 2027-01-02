module

public import Derivations.ComparisonCascade

@[expose] public section

namespace Physics.RadialComparison
noncomputable section
open FieldTheory.Scalar.RoundEigenvalues Physics.Comparison

/-- Every moment from index k onwards vanishes. -/
def EndsBy (m : Seq) (k : ℕ) := ∀ j, m (k+j) = 0

private theorem zero_read {m : Seq} {k : ℕ} (h : EndsBy m k) :
    read m k = 0 := by
  funext t j
  simp [read,h j]

/-- Exactness selects sequences whose moments end as early as any competitor's.
If every sequence has an infinite tail, every member is exact. -/
theorem shortest (P : Seq → Prop) (m : Seq) :
    Exact P read m ↔ P m ∧
      ∀ s, P s → ∀ k, EndsBy s k → EndsBy m k := by
  rw [exact_iff]
  constructor
  · rintro ⟨h,f⟩
    refine ⟨h,fun s hs k hk => ?_⟩
    have hn : EndsBy s (k+1) := fun j => by simpa [Nat.add_assoc] using hk (1+j)
    exact shiftZero (f s hs k (k+1) ((zero_read hk).trans (zero_read hn).symm)) (by omega)
  · rintro ⟨h,f⟩
    refine ⟨h,fun s hs i j e => ?_⟩
    by_cases same : i = j
    · rw [same]
    · exact (zero_read (f s hs i (shiftZero e same))).trans
        (zero_read (f s hs j (shiftZero e.symm (Ne.symm same)))).symm

/-- Every nonempty family has an exact representative for this reading.
If any sequence terminates, use the first attainable termination index. -/
theorem exists_shortest {P : Seq → Prop} (live : ∃ m, P m) :
    ∃ m, Exact P read m := by
  classical
  by_cases finite : ∃ k, ∃ m, P m ∧ EndsBy m k
  · obtain ⟨m,h,t⟩ := Nat.find_spec finite
    refine ⟨m,(shortest P m).mpr ⟨h,fun s hs k hk j => ?_⟩⟩
    have le := Nat.find_min' finite (m := k) ⟨s,hs,hk⟩
    rw [← Nat.add_sub_of_le (le.trans (Nat.le_add_right k j))]
    exact t _
  · obtain ⟨m,h⟩ := live
    exact ⟨m,(shortest P m).mpr ⟨h,fun s hs k hk => (finite ⟨k,s,hs,hk⟩).elim⟩⟩

/-- For any subfamily of positive nonconstant spectra containing an affine
spectrum, the exact spectra are precisely its affine members. -/
theorem retained_affine {P : Seq → Prop} (sub : ∀ m, P m → good m)
    (live : ∃ a b, P (affine a b)) (m : Seq) :
    Exact P read m ↔ P m ∧ ∃ a b, m = affine a b := by
  obtain ⟨a,b,h⟩ := live
  constructor
  · intro e
    refine ⟨e.1,(short_iff m).mp fun n => ?_⟩
    rw [Nat.add_comm]
    exact ((shortest P m).mp e).2 _ h 2 (fun j => by rw [Nat.add_comm]; rfl) n
  · rintro ⟨h,f⟩
    have base := (exact_short m).mpr ⟨sub m h,(short_iff m).mpr f⟩
    exact exact_iff.mpr ⟨h,fun s hs => (exact_iff.mp base).2 s (sub s hs)⟩

end
end Physics.RadialComparison


namespace Physics.ScalarMixture
noncomputable section
open MeasureTheory RadialComparison Comparison
open FieldTheory.Scalar.RoundBasis FieldTheory.Scalar.RoundClosed
open FieldTheory.Scalar.RoundSpectrum FieldTheory.Scalar.RoundEigenvalues
open scoped InnerProductSpace
universe u v w
variable {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) (m : Ω → ℝ)
set_option maxHeartbeats 1200000

/-- The response at spectral level t for a positive measure of scalar shifts m. -/
def response (t : ℝ) := ∫ ω, (m ω + t)⁻¹ ∂μ

private theorem strictly_positive [NeZero μ] {f : Ω → ℝ}
    (h : Integrable f μ) (p : ∀ᵐ ω ∂μ, 0 < f ω) : 0 < ∫ ω, f ω ∂μ := by
  have nn : 0 ≤ᵐ[μ] f := p.mono fun _ x => x.le
  refine (integral_nonneg_of_ae nn).lt_of_ne fun he => ?_
  obtain ⟨ω,lt,e⟩ := (p.and ((integral_eq_zero_iff_of_nonneg_ae nn h).mp he.symm)).exists
  exact lt.ne' e

private theorem later (pos : ∀ᵐ ω ∂μ, 0 < m ω) {a b : ℝ} (ha : 0 ≤ a) (ab : a < b)
    (pa : 0 < response μ m a) :
    0 < response μ m b ∧ response μ m b < response μ m a := by
  have nz : μ ≠ 0 := by intro h; simp [response,h] at pa
  let _ : NeZero μ := ⟨nz⟩
  have i : Integrable (fun ω => (m ω + a)⁻¹) μ := Integrable.of_integral_ne_zero pa.ne'
  have measurable : AEStronglyMeasurable m μ := by
    apply (i.aestronglyMeasurable.inv₀.add_const (-a)).congr
    filter_upwards with ω
    change ((m ω + a)⁻¹)⁻¹ + -a = m ω
    simp
  have p : ∀ᵐ ω ∂μ, 0 < (m ω + b)⁻¹ :=
    pos.mono fun ω h => inv_pos.mpr (add_pos h (ha.trans_lt ab))
  have lt : ∀ᵐ ω ∂μ, (m ω + b)⁻¹ < (m ω + a)⁻¹ := by
    filter_upwards [pos] with ω h
    exact (inv_lt_inv₀ (add_pos h (ha.trans_lt ab)) (add_pos_of_pos_of_nonneg h ha)).mpr
      (by linarith)
  have j : Integrable (fun ω => (m ω + b)⁻¹) μ :=
    i.mono_nonneg (measurable.add_const b).inv₀ (p.mono fun _ e => e.le) (lt.mono fun _ e => e.le)
  have diff := strictly_positive μ (i.sub j) (lt.mono fun _ e => sub_pos.mpr e)
  simp only [Pi.sub_apply,integral_sub i j] at diff
  exact ⟨strictly_positive μ j p,sub_pos.mp diff⟩

def residual (u v w d e x : ℝ) :=
  (w-v)*(e+d*u)^2 * (x+u)⁻¹ - (w-u)*(e+d*v)^2 * (x+v)⁻¹ + (v-u)*(e+d*w)^2 * (x+w)⁻¹

theorem square_identity {u v w x : ℝ} (hu : 0 ≤ u) (uv : u < v) (vw : v < w)
    (hx : 0 < x) (d e : ℝ) :
    residual u v w d e x =
      (v-u)*(w-v)*(w-u)*(d*x-e)^2 / ((x+u)*(x+v)*(x+w)) := by
  have hv := hu.trans_lt uv
  have hw := hv.trans vw
  unfold residual
  field_simp
  ring

theorem defect (pos : ∀ᵐ ω ∂μ, 0 < m ω) {u v w : ℝ}
    (hu : 0 ≤ u) (uv : u < v) (vw : v < w) (p : 0 < response μ m u)
    (d e : ℝ) :
    let D := (w-v)*(e+d*u)^2 * response μ m u - (w-u)*(e+d*v)^2 * response μ m v +
      (v-u)*(e+d*w)^2 * response μ m w
    0 ≤ D ∧ (D = 0 ↔ ∀ᵐ ω ∂μ, d*m ω = e) := by
  have hv := hu.trans_lt uv
  have hw := hv.trans vw
  have q := (later μ m pos hu uv p).1
  have r := (later μ m pos hu (uv.trans vw) p).1
  have i := (Integrable.of_integral_ne_zero p.ne').const_mul ((w-v)*(e+d*u)^2)
  have j := (Integrable.of_integral_ne_zero q.ne').const_mul ((w-u)*(e+d*v)^2)
  have k := (Integrable.of_integral_ne_zero r.ne').const_mul ((v-u)*(e+d*w)^2)
  have nn : 0 ≤ᵐ[μ] (fun ω => residual u v w d e (m ω)) := by
    filter_upwards [pos] with ω hx
    change 0 ≤ residual u v w d e (m ω)
    rw [square_identity hu uv vw hx]
    have := sub_pos.mpr uv
    have := sub_pos.mpr vw
    have := sub_pos.mpr (uv.trans vw)
    positivity
  intro D
  have eq : D = ∫ ω, residual u v w d e (m ω) ∂μ := by
    have s := integral_add (i.sub j) k
    simp only [Pi.sub_apply] at s
    unfold residual
    rw [s,integral_sub i j,integral_const_mul,integral_const_mul,integral_const_mul]
    rfl
  rw [eq]
  refine ⟨integral_nonneg_of_ae nn, ?_⟩
  rw [integral_eq_zero_iff_of_nonneg_ae nn ((i.sub j).add k)]
  refine Filter.eventually_congr ?_
  filter_upwards [pos] with ω hx
  change residual u v w d e (m ω) = 0 ↔ _
  rw [square_identity hu uv vw hx,div_eq_zero_iff,or_iff_left (by positivity),
    mul_eq_zero,or_iff_right (by
      exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr uv.ne') (sub_ne_zero.mpr vw.ne'))
        (sub_ne_zero.mpr (uv.trans vw).ne')),sq_eq_zero_iff,sub_eq_zero]

/-- The inverse response lies above each chord. Contact at one interior
point characterizes a single shift, with no fitted parameters in the equation. -/
theorem inverse_chord (pos : ∀ᵐ ω ∂μ, 0 < m ω) {u v w : ℝ}
    (hu : 0 ≤ u) (uv : u < v) (vw : v < w) (p : 0 < response μ m u) :
    let P := response μ m u
    let Q := response μ m v
    let R := response μ m w
    (w-v)/P + (v-u)/R ≤ (w-u)/Q ∧
      ((w-v)/P + (v-u)/R = (w-u)/Q ↔ ∃ a : ℝ, 0 < a ∧ ∀ᵐ ω ∂μ, m ω = a) := by
  intro P Q R
  obtain ⟨q,pq⟩ : 0 < Q ∧ Q < P := later μ m pos hu uv p
  have r : 0 < R := (later μ m pos hu (uv.trans vw) p).1
  change 0 < P at p
  let J := (w-u)*P - (w-v)*Q
  have j : 0 < J := by
    unfold J
    nlinarith [mul_pos (sub_pos.mpr uv) p,mul_pos (sub_pos.mpr vw) (sub_pos.mpr pq)]
  have k : 0 < (v-u)*J*P*Q*R := by have := sub_pos.mpr uv; positivity
  let d := P-Q
  let e := v*Q-u*P
  have cert := defect μ m pos hu uv vw p d e
  have iden :
      (w-v)*(e+d*u)^2*P - (w-u)*(e+d*v)^2*Q + (v-u)*(e+d*w)^2*R =
      (v-u)*J*P*Q*R * ((w-u)/Q - ((w-v)/P + (v-u)/R)) := by
    unfold J d e
    field_simp
    ring
  change 0 ≤ (w-v)*(e+d*u)^2*P - (w-u)*(e+d*v)^2*Q + (v-u)*(e+d*w)^2*R ∧
    ((w-v)*(e+d*u)^2*P - (w-u)*(e+d*v)^2*Q + (v-u)*(e+d*w)^2*R = 0 ↔ _) at cert
  rw [iden,mul_nonneg_iff_of_pos_left k,sub_nonneg,mul_eq_zero,or_iff_right k.ne',
    sub_eq_zero] at cert
  refine ⟨cert.1,eq_comm.trans (cert.2.trans ?_)⟩
  constructor
  · intro he
    have nz : μ ≠ 0 := by intro h; simp [P,response,h] at p
    let _ : NeZero μ := ⟨nz⟩
    have ae : ∀ᵐ ω ∂μ, m ω = e/d :=
      he.mono fun ω h => (eq_div_iff (sub_pos.mpr pq).ne').mpr ((mul_comm _ _).trans h)
    obtain ⟨ω,h,h'⟩ := (pos.and ae).exists
    exact ⟨e/d,h.trans_eq h',ae⟩
  · rintro ⟨a,_,h⟩
    have eq : (a+u)*P = (a+v)*Q := by
      unfold P Q response
      rw [← integral_const_mul,← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [pos,h] with ω hp he
      have hv := hu.trans_lt uv
      rw [← he,mul_inv_cancel₀ (by positivity),mul_inv_cancel₀ (by positivity)]
    filter_upwards [h] with ω hw
    rw [hw]
    unfold d e
    linarith

theorem any_three (pos : ∀ᵐ ω ∂μ, 0 < m ω) {a A u v w : ℝ}
    (hu : 0 ≤ u) (uv : u < v) (vw : v < w) (ha : 0 < a) (hA : 0 < A)
    (p : response μ m u = A/(a+u))
    (q : response μ m v = A/(a+v))
    (r : response μ m w = A/(a+w)) : ∀ᵐ ω ∂μ, m ω = a := by
  have hv := hu.trans_lt uv
  have hw := hv.trans vw
  have eq := (defect μ m pos hu uv vw (p.symm ▸ (by positivity : 0 < A/(a+u))) 1 a).2
  rw [p,q,r] at eq
  simpa only [one_mul] using eq.mp (by field_simp; ring)

theorem three_levels (pos : ∀ᵐ ω ∂μ, 0 < m ω) {a A : ℝ}
    (ha : 0 < a) (hA : 0 < A)
    (h0 : response μ m 0 = A/(a+0))
    (h4 : response μ m 4 = A/(a+4))
    (h10 : response μ m 10 = A/(a+10)) : ∀ᵐ ω ∂μ, m ω = a :=
  any_three μ m pos le_rfl (by norm_num) (by norm_num) ha hA h0 h4 h10

theorem response_of_constant {a : ℝ} (ha : 0 < a) (h : ∀ᵐ ω ∂μ, m ω = a) (t : ℝ) :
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

theorem amplitude {C : Single.Cov} {A a : ℝ} (ha : 0 < a)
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


/-- Within the scalar family, three diagonal measurements already give
the action on every coefficient of every input. -/
theorem all_modes (pos : ∀ᵐ ω ∂μ, 0 < m ω) {C : Single.Cov}
    (hc : C ∈ Observables.massiveCovariances 5) :
    Matches μ m C ↔ ScalarRecovery.inverseOnModes C (moments (levels μ m)) := by
  unfold ScalarRecovery.inverseOnModes
  rw [inverse]
  simp only [levels,inv_inv]
  constructor
  · intro fit
    obtain ⟨a,ha,e,h⟩ := identify μ m pos C hc fit
    intro f k
    have cs (x : Single.Field) (z : ℂ) : coeff (z • x) k = z * coeff x k :=
      inner_smul_right ..
    rw [h,cs,massiveResolvent_coeff,response_of_constant μ m ha e (L k.1),L,← eigenvalue_exact k,
      div_mul_eq_mul_div,div_eq_mul_inv,add_comm a]
    simp only [Complex.ofReal_mul,Complex.ofReal_inv,mul_assoc]
  · intro h n _
    obtain ⟨k,hk⟩ := FieldTheory.Scalar.RoundSpectrum.realized (d:=5) (by decide) n
    refine ⟨k,hk,?_⟩
    have norm : coeff (fullMode k) k = 1 := by
      unfold coeff
      rw [inner_self_eq_norm_sq_to_K,orthonormal_fullMode.norm_eq_one]
      norm_num
    rw [h,norm,mul_one,L,← eigenvalue_exact k,hk]
    rfl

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


namespace Physics.ScalarMixture
noncomputable section
open MeasureTheory RadialComparison Comparison
open FieldTheory.Scalar.RoundBasis FieldTheory.Scalar.RoundClosed
open FieldTheory.Scalar.RoundSpectrum FieldTheory.Scalar.RoundEigenvalues
open scoped InnerProductSpace
universe u v w
variable {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) (m : Ω → ℝ)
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


/-- Three response values decide existence and uniqueness of the full
covariance in a solution, even when the lowest sampled level is positive. -/
theorem chord_iff_operator (sol : Comparison.run S y) (H : ℝ)
    (pos : ∀ᵐ ω ∂μ, 0 < m ω) {u v w : ℝ}
    (hu : 0 ≤ u) (uv : u < v) (vw : v < w) (p : 0 < response μ m u) :
    (w-v)/response μ m u + (v-u)/response μ m w = (w-u)/response μ m v ↔
      ∃! C, C ∈ (y.2.1 H).scalars ∧ ScalarRecovery.inverseOnModes C (moments (levels μ m)) := by
  rw [(inverse_chord μ m pos hu uv vw p).2]
  have src : (y.2.1 H).scalars = Observables.massiveCovariances 5 := by
    rw [((Comparison.complete S y).mp sol).2]
    rfl
  have same (C : Single.Cov) :
      (C ∈ (y.2.1 H).scalars ∧ Matches μ m C) ↔
        C ∈ (y.2.1 H).scalars ∧ ScalarRecovery.inverseOnModes C (moments (levels μ m)) := by
    rw [src]
    exact and_congr_right fun hc => all_modes μ m pos hc
  rw [← existsUnique_congr same]
  constructor
  · rintro ⟨a,ha,e⟩
    rw [response_of_constant μ m ha e] at p
    have nz : 0 < response μ m 0 := pos_of_mul_pos_right p (by positivity)
    exact (unique_in_solution μ m sol H pos nz).mpr ⟨a,ha,e⟩
  · rintro ⟨C,⟨hc,fit⟩,_⟩
    rw [src] at hc
    obtain ⟨a,ha,e,_⟩ := identify μ m pos C hc fit
    exact ⟨a,ha,e⟩

end
end Physics.ScalarMixture
