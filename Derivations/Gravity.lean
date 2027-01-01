module

public import Limits
import Batteries.Tactic.OpenPrivate
import all Physics.Cartan.Restrictions
import all Physics.Cartan.Equivariance

@[expose] public section

/-! # Vacuum reductions and sourced equations

All contractions use the Lorentz trace. Each symmetry reduction
starts with a local formula for the sectional curvatures in
an orthonormal frame. Its coefficients are arbitrary before
imposing the field equations. The linearized calculation
concerns the principal symbol at the flat metric. -/


namespace Physics.Gravity
noncomputable section
open FieldTheory.Cartan FieldTheory.Cartan.Contractions
open FieldTheory.Cartan.FieldVacuum (curvature Point)
open Single (Patch)
open scoped Real

def Vacuum (H : ℝ) (R : Curvature) : Prop :=
  ∀ i j, curvatureRicci R i j = 3*H^2 * lorentzMetric i j

/-- With nonzero coupling, a local solution of Einstein’s vacuum equations satisfies the sourced
equation at a point exactly when the source vanishes there. No such solution satisfies it at a
point where the source is nonzero. -/
theorem source_iff {z : AllScales} (geo : GeometryFacts z) {H κ : ℝ}
    {v : Patch} (hv : v ∈ (z.1 H).patches) {x : Point} (hx : x ∈ v.U)
    (hk : κ ≠ 0) (T : Idx → Idx → ℝ) :
    (∀ i j, curvatureRicci (curvature v.E v.Γ x) i j -
        scalarCurvature v x / 2 * lorentzMetric i j + 3*H^2 * lorentzMetric i j =
        κ * T i j) ↔ T = 0 := by
  have zero (i j : Idx) : curvatureRicci (curvature v.E v.Γ x) i j -
        scalarCurvature v x / 2 * lorentzMetric i j + 3*H^2 * lorentzMetric i j = 0 := by
    rw [geo.ricci H v hv x hx, geo.scalar H v hv x hx]
    ring
  constructor
  · intro e
    funext i j
    exact (mul_eq_zero.mp ((e i j).symm.trans (zero i j))).resolve_left hk
  · rintro rfl i j
    rw [zero]
    exact (mul_zero κ).symm

/-- Sectional curvatures of the 01, 0A, 1A and 23 planes, A = 2,3. -/
def radial (a b c d : ℝ) : Curvature := fun i j k l =>
  let K := if i = 0 ∨ j = 0 then (if i = 1 ∨ j = 1 then a else b)
           else if i = 1 ∨ j = 1 then c else d
  K * (lorentzMetric i k * lorentzMetric j l - lorentzMetric i l * lorentzMetric j k)

theorem trace_radial (a b c d : ℝ) (i j : Idx) :
    curvatureRicci (radial a b c d) i j =
      (if i = 0 then a + 2*b else if i = 1 then a + 2*c else b+c+d) *
        lorentzMetric i j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [curvatureRicci, radial, Fin.sum_univ_four, lorentzMetric, FieldTheory.Cartan.lorentzSign] <;> ring

/-- One free tidal component survives at fixed scale. -/
theorem radial_iff (H a b c d : ℝ) :
    Vacuum H (radial a b c d) ↔ a = d ∧ b = c ∧ 2*c+d = 3*H^2 := by
  constructor
  · intro h
    have x := h 0 0
    have y := h 1 1
    have z := h 2 2
    norm_num [trace_radial, lorentzMetric, FieldTheory.Cartan.lorentzSign] at x y z
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl,rfl,e⟩ i j
    rw [trace_radial]
    congr 1
    split_ifs <;> linarith

/-- The isotropic specialization with a positive scale factor. The arguments
a, u, w denote value, first derivative and second derivative in proper time. -/
def flrw (a u w k : ℝ) : Curvature :=
  radial (w/a) (w/a) ((u^2+k)/a^2) ((u^2+k)/a^2)

theorem friedmann_iff {a : ℝ} (ha : 0 < a) (u w k H : ℝ) :
    Vacuum H (flrw a u w k) ↔ w = H^2*a ∧ u^2+k = H^2*a^2 := by
  rw [flrw, radial_iff, ← div_eq_iff ha.ne', ← div_eq_iff (pow_ne_zero 2 ha.ne')]
  constructor
  · rintro ⟨e,_,f⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨e,f⟩
    rw [e,f]
    exact ⟨rfl,rfl,by ring⟩

theorem friedmann {z : AllScales} (geo : GeometryFacts z) {H : ℝ}
    {v : Patch} (hv : v ∈ (z.1 H).patches) {x : Point} (hx : x ∈ v.U)
    {a u w k : ℝ} (ha : 0 < a) (shape : curvature v.E v.Γ x = flrw a u w k) :
    w = H^2*a ∧ u^2+k = H^2*a^2 := by
  apply (friedmann_iff ha u w k H).mp
  rw [← shape]
  exact geo.ricci H v hv x hx

/-- In areal radius, write the static metric as
−exp(2δ) f dt² + dr²/f + r² dΩ². The 01 curvature A is left free.
The argument u is f' and b is δ'. -/
def staticShape (A r f u b : ℝ) : Curvature :=
  radial A (-u/(2*r) - f*b/r) (-u/(2*r)) ((1-f)/r^2)

theorem static_iff {r f : ℝ} (hr : 0 < r) (hf : 0 < f) (A u b H : ℝ) :
    Vacuum H (staticShape A r f u b) ↔
      A = (1-f)/r^2 ∧ b = 0 ∧ 1-f-r*u = 3*H^2*r^2 := by
  rw [staticShape, radial_iff]
  apply and_congr_right
  intro _
  apply and_congr
  · rw [sub_eq_self, div_eq_zero_iff, mul_eq_zero]
    simp [hr.ne',hf.ne']
  · have id : 2*(-u/(2*r)) + (1-f)/r^2 = (1-f-r*u)/r^2 := by
      field_simp
      ring
    rw [id, div_eq_iff (pow_ne_zero 2 hr.ne')]

private theorem integrate_static {H q : ℝ} {I : Set ℝ}
    (op : IsOpen I) (conn : IsPreconnected I)
    {f δ : ℝ → ℝ} (pos : ∀ r ∈ I, 0 < r)
    (df : DifferentiableOn ℝ f I) (dδ : DifferentiableOn ℝ δ I)
    (data : ∀ r ∈ I, deriv δ r = 0 ∧ 1-f r-r*deriv f r = 3*H^2*r^2 + q^2/r^2) :
    ∃ M c : ℝ, ∀ r ∈ I, f r = Limits.Spherical.f H M r + q^2/r^2 ∧ δ r = c := by
  let m (r : ℝ) := (r*(1-f r-H^2*r^2) + q^2/r)/2
  have d (r : ℝ) (hr : r ∈ I) : HasDerivAt m 0 r := by
    have h := (df.differentiableAt (op.mem_nhds hr)).hasDerivAt
    have g := (((hasDerivAt_id' r).mul (((hasDerivAt_const r (1:ℝ)).sub h).sub
      (((hasDerivAt_id' r).pow 2).const_mul (H^2)))).add
      ((hasDerivAt_const r (q^2)).div (hasDerivAt_id' r) (pos r hr).ne')).div_const 2
    convert g using 1
    dsimp
    rw [zero_mul, zero_sub (q^2*1), mul_one (q^2), neg_div]
    linarith [(data r hr).2]
  obtain ⟨M,e⟩ := op.exists_is_const_of_deriv_eq_zero conn
    (show DifferentiableOn ℝ m I from fun r hr => (d r hr).differentiableAt.differentiableWithinAt)
    (fun r hr => (d r hr).deriv)
  obtain ⟨c,b⟩ := op.exists_is_const_of_deriv_eq_zero conn dδ (fun r hr => (data r hr).1)
  refine ⟨M,c,fun r hr => ⟨?_,b r hr⟩⟩
  rw [← e r hr]
  unfold m Limits.Spherical.f
  have hrpos := pos r hr
  field_simp
  ring

/-- A connected static interval has one mass and a constant lapse offset.
The function obtained by integration is the ansatz used by Limits.Spherical. -/
theorem kottler {z : AllScales} (geo : GeometryFacts z) {H : ℝ}
    {v : Patch} (hv : v ∈ (z.1 H).patches)
    {I : Set ℝ} (op : IsOpen I) (conn : IsPreconnected I)
    (p : ℝ → Point) (A f δ : ℝ → ℝ)
    (chart : ∀ r ∈ I, p r ∈ v.U ∧ 0 < r ∧ 0 < f r)
    (df : DifferentiableOn ℝ f I) (dδ : DifferentiableOn ℝ δ I)
    (shape : ∀ r ∈ I, curvature v.E v.Γ (p r) =
      staticShape (A r) r (f r) (deriv f r) (deriv δ r)) :
    ∃ M c : ℝ, ∀ r ∈ I, f r = Limits.Spherical.f H M r ∧ δ r = c := by
  have data (r : ℝ) (hr : r ∈ I) : deriv δ r = 0 ∧ 1-f r-r*deriv f r = 3*H^2*r^2 := by
    obtain ⟨hp,pos,good⟩ := chart r hr
    have h : Vacuum H (staticShape (A r) r (f r) (deriv f r) (deriv δ r)) := by
      rw [← shape r hr]
      exact geo.ricci H v hv (p r) hp
    exact ((static_iff pos good _ _ _ H).mp h).2
  simpa using integrate_static (H := H) (q := 0) op conn (fun r hr => (chart r hr).2.1)
    df dδ (by simpa using data)

/-! ## Flat linearization

J i j a b denotes ∂ᵢ∂ⱼhₐᵦ in inertial coordinates. The flat background has
zero connection, so the first variation contains just the derivative terms
of curvature. Work at the level of the full second jet, without a plane-wave
restriction. -/

def connectionJet (J : Curvature) (i a b c : Idx) : ℝ :=
  (J i a b c + J i b a c - J i c a b) / 2

def linearCurvature (J : Curvature) : Curvature := fun a b i j =>
  connectionJet J i j b a - connectionJet J j i b a

def gaugeJet (J : Curvature) (i j : Idx) : ℝ :=
  ∑ k, sign k * (J i k j k - J i j k k / 2)

def box (J : Curvature) (a b : Idx) : ℝ :=
  ∑ k, sign k * J k k a b

theorem linearized_ricci (J : Curvature)
    (mixed : ∀ i j a b, J i j a b = J j i a b)
    (sym : ∀ i j a b, J i j a b = J i j b a) (a b : Idx) :
    2 * curvatureRicci (linearCurvature J) a b =
      gaugeJet J a b + gaugeJet J b a - box J a b := by
  unfold curvatureRicci gaugeJet box
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  change 2 * (sign k * (connectionJet J k b a k - connectionJet J b k a k)) = _
  unfold connectionJet
  rw [mixed k b a k, mixed k a b k, sym k k b a, sym b k k a, mixed b a k k]
  ring

/-- The derivative of harmonic gauge eliminates the two longitudinal terms. -/
theorem linearized_wave_iff (J : Curvature)
    (mixed : ∀ i j a b, J i j a b = J j i a b)
    (sym : ∀ i j a b, J i j a b = J i j b a)
    (gauge : ∀ i j, gaugeJet J i j = 0) :
    Vacuum 0 (linearCurvature J) ↔ ∀ a b, box J a b = 0 := by
  have eq (a b : Idx) := linearized_ricci J mixed sym a b
  simp only [gauge] at eq
  unfold Vacuum
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul]
  exact ⟨fun h a b => by linarith [eq a b,h a b], fun h a b => by linarith [eq a b,h a b]⟩

/-! ## Horizon mechanics

Hold H fixed and vary the geometric mass along a simple horizon. The first law
and the conversion from geometric mass to energy relate the horizon variations. -/

def horizonMass (H r : ℝ) : ℝ := r*(1-H^2*r^2)/2
def area (r : ℝ) : ℝ := 4*π*r^2
def signedTemperature (H r : ℝ) : ℝ := (1-3*H^2*r^2)/(4*π*r)

theorem horizon_iff {r : ℝ} (hr : 0 < r) (H M : ℝ) :
    Limits.Spherical.f H M r = 0 ↔ M = horizonMass H r := by
  unfold Limits.Spherical.f horizonMass
  field_simp
  constructor <;> intro h <;> linarith

/-- f' is taken at fixed mass before evaluating it on the horizon. -/
theorem surface_gravity {r : ℝ} (hr : 0 < r) (H : ℝ) :
    HasDerivAt (Limits.Spherical.f H (horizonMass H r))
      (4*π*signedTemperature H r) r := by
  have h := ((hasDerivAt_const r (1:ℝ)).sub
    ((hasDerivAt_const r (2*horizonMass H r)).div (hasDerivAt_id' r) hr.ne')).sub
    (((hasDerivAt_id' r).pow 2).const_mul (H^2))
  convert h using 1 <;> try rfl
  dsimp [horizonMass,signedTemperature]
  field_simp
  ring

/-- The cosmological horizon has the opposite sign to the black-hole horizon.
Its magnitude at M = 0 agrees with the determined free-fall temperature. -/
theorem deSitter_normalization {H : ℝ} (h : 0 < H) :
    horizonMass H H⁻¹ = 0 ∧ FreeFall.Temperature H (-signedTemperature H H⁻¹) := by
  constructor
  · unfold horizonMass
    field_simp
    ring
  · apply (determination.{0,0}.freeFall.temperature _ _).mpr
    refine ⟨h,?_⟩
    unfold signedTemperature
    field_simp
    ring

theorem first_law_iff {r G : ℝ} (hr : 0 < r) (hg : 0 < G) (H : ℝ)
    (simple : 1-3*H^2*r^2 ≠ 0) (s : ℝ) :
    deriv (fun u => horizonMass H u / G) r = signedTemperature H r * s ↔
      s = deriv (fun u => area u / (4*G)) r := by
  have m : HasDerivAt (fun u => horizonMass H u / G) ((1-3*H^2*r^2)/(2*G)) r := by
    have d := (((hasDerivAt_id' r).mul ((hasDerivAt_const r (1:ℝ)).sub
      (((hasDerivAt_id' r).pow 2).const_mul (H^2)))).div_const 2).div_const G
    convert d using 1 <;> try rfl
    dsimp
    ring
  have a : HasDerivAt (fun u => area u / (4*G)) (2*π*r/G) r := by
    convert ((((hasDerivAt_id' r).pow 2).const_mul (4*π)).div_const (4*G)) using 1 <;> try rfl
    dsimp
    ring
  rw [m.deriv, a.deriv]
  have tn : signedTemperature H r ≠ 0 := div_ne_zero simple (by positivity)
  have e : (1-3*H^2*r^2)/(2*G) = signedTemperature H r * (2*π*r/G) := by
    unfold signedTemperature
    field_simp
    norm_num
  rw [e, mul_right_inj' tn, eq_comm]

/-- The area law up to the entropy zero, on each interval of simple horizons. -/
theorem area_law {G : ℝ} (hg : 0 < G) (H : ℝ) {I : Set ℝ}
    (op : IsOpen I) (conn : IsPreconnected I)
    (simple : ∀ r ∈ I, 0 < r ∧ 1-3*H^2*r^2 ≠ 0)
    {S : ℝ → ℝ} (ds : DifferentiableOn ℝ S I)
    (law : ∀ r ∈ I, deriv (fun u => horizonMass H u / G) r =
      signedTemperature H r * deriv S r) :
    ∃ C, ∀ r ∈ I, S r = area r / (4*G) + C := by
  have da : DifferentiableOn ℝ (fun r => area r / (4*G)) I := by
    unfold area
    fun_prop
  apply op.exists_eq_add_of_deriv_eq conn ds da
  intro r hr
  exact (first_law_iff (simple r hr).1 hg H (simple r hr).2 _).mp (law r hr)


/-! ## Nonzero response before restriction to the vacuum

The normalization comes from the same response used in the six steps.
The equivalence holds off shell. -/

open FieldTheory.Cartan.RawRestrictions FieldTheory.Cartan.FourDimensions
open FieldTheory.Cartan.ProperEquivariance
open private FieldTheory.Cartan.RawRestrictions.separatedVolumes FieldTheory.Cartan.RawVacuum.torsion_skew FieldTheory.Cartan.RawVacuum.shifted_skew_left FieldTheory.Cartan.RawVacuum.shifted_skew_right FieldTheory.Cartan.RawVacuum.bianchi_zero FieldTheory.Cartan.RawVacuum.bivector_zero from Physics.Cartan.Restrictions
open private FieldTheory.Cartan.ProperVacuum.parity_biv FieldTheory.Cartan.ProperVacuum.parity_vec from Physics.Cartan.Equivariance

def gain (V : RawVec) := VectorContraction.tensor (restrictVec V) 0 1 2 3

/-- Mixed components of G + ΛI. -/
def einsteinTensor (v : Patch) (H : ℝ) (x : Point) (s a : Idx) :=
  mixedRicci (curvature v.E v.Γ x) s a +
    if s = a then 3*H^2 - scalarCurvature v x / 2 else 0

private theorem shifted_q (v : Patch) (H : ℝ) (x : Point)
    (l : SkewLeft (FieldVacuum.shifted v.E v.Γ x H))
    (r : SkewRight (FieldVacuum.shifted v.E v.Γ x H)) (s a : Idx) :
    qVolume (FieldVacuum.shifted v.E v.Γ x H) s a =
      2 * einsteinTensor v H x s a := by
  have eq (i j : Idx) : mixedRicci (FieldVacuum.shifted v.E v.Γ x H) i j =
      mixedRicci (curvature v.E v.Γ x) i j - (if i = j then 3*H^2 else 0) := by
    have diff : curvatureRicci (FieldVacuum.shifted v.E v.Γ x H) i j =
        curvatureRicci (curvature v.E v.Γ x) i j - 3*H^2*lorentzMetric i j := by
      rw [← FieldTheory.Cartan.Contractions.constantRicci]
      simp only [curvatureRicci, FieldVacuum.shifted, mul_sub, Finset.sum_sub_distrib]
    rw [mixedRicci, mixedRicci, diff]
    change sign i * (_ - 3*H^2*(if i = j then sign i else 0)) = _
    by_cases h : i = j
    · simp only [h, ite_true]
      unfold sign
      split <;> ring
    · simp [h]
  rw [q_is_trace_reversal _ l r, traceReverse, einsteinTensor]
  simp only [eq, ite_true, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Fintype.card_fin, scalarCurvature]
  norm_num [Idx]
  split <;> ring

set_option maxHeartbeats 1200000 in
/-- Every admissible coframe response gives *the same* sourced equation after
division by its own nonzero volume coefficient. The source has one raised
index and includes any coupling constant. -/
theorem sourced_iff {H : ℝ} {B : RawBiv} {V : RawVec} (ad : Admissible H B V)
    {v : Patch} (reg : Single.regular v) (T : Point → Idx → Idx → ℝ) :
    gain V ≠ 0 ∧
    ((∀ x ∈ v.U, originalVolumes B V (FieldVacuum.torsion v.E v.Γ x)
      (curvature v.E v.Γ x) = (0,fun s a => gain V * T x s a)) ↔
      Set.EqOn v.Γ (FieldVacuum.levi v.E) v.U ∧
        ∀ x ∈ v.U, ∀ s a, einsteinTensor v H x s a = T x s a) := by
  obtain ⟨op,_,lg,frame,dual⟩ := reg
  obtain ⟨bt,st⟩ := tests_of_proper_equivariance V ad.vector_natural ad.vector_proper
  have n := natural_restrictVec V ad.vector_natural
  have nz : gain V ≠ 0 := RawVacuum.volume_coefficient_ne_zero _ n bt st ad.nonzero
  have coeff := RealCoefficients.invariant_real_tensor _
    (VectorContraction.tensor_skew _ n) bt st
  have sep (x : Point) := FieldTheory.Cartan.RawRestrictions.separatedVolumes B V ad.bivector_natural
    ad.vector_natural (FieldTheory.Cartan.ProperVacuum.parity_biv B ad.bivector_natural ad.bivector_proper)
    (FieldTheory.Cartan.ProperVacuum.parity_vec V ad.vector_natural ad.vector_proper)
    _ (FieldTheory.Cartan.RawVacuum.torsion_skew v.E v.Γ x)
    _ (FieldVacuum.curvature_right v.E v.Γ x) H ad.calibrated
  have value (levi : Set.EqOn v.Γ (FieldVacuum.levi v.E) v.U)
      (x : Point) (hx : x ∈ v.U) (s a : Idx) :
      VectorContraction.rawVolume (restrictVec V) (FieldVacuum.shifted v.E v.Γ x H) s a =
      gain V * einsteinTensor v H x s a := by
    have l := FieldTheory.Cartan.RawVacuum.shifted_skew_left v.E v.Γ op lg hx H
    have r := FieldTheory.Cartan.RawVacuum.shifted_skew_right v.E v.Γ x H
    have e := (VectorContraction.rawVolume_eq _ n _ l r s a).trans
      (VectorContraction.volume_normal_form _ _ l _ _ coeff s a)
    have cyc : FieldVacuum.bVolume (FieldVacuum.shifted v.E v.Γ x H) s a = 0 := FieldTheory.Cartan.RawVacuum.bianchi_zero _
      (FieldVacuum.shifted_bianchi v.E v.Γ op levi hx (frame x hx) (dual x hx) (H^2)) s a
    rw [cyc, mul_zero, zero_add, shifted_q v H x l r] at e
    unfold gain
    linear_combination e / 2
  refine ⟨nz,?_⟩
  simp_rw [sep, Prod.mk.injEq]
  constructor
  · intro h
    have lev : Set.EqOn v.Γ (FieldVacuum.levi v.E) v.U := by
      intro x hx
      apply (FieldVacuum.torsion_zero_iff v.E v.Γ x (lg x hx)).mp
      apply ad.detects _ (FieldTheory.Cartan.RawVacuum.torsion_skew v.E v.Γ x)
      exact fun s a b => congrFun (congrFun (congrFun (h x hx).1 s) a) b
    refine ⟨lev,fun x hx s a => ?_⟩
    apply (mul_right_inj' nz).mp
    rw [← value lev x hx]
    exact congrFun (congrFun (h x hx).2 s) a
  · rintro ⟨lev,e⟩ x hx
    constructor
    · rw [(FieldVacuum.torsion_zero_iff v.E v.Γ x (lg x hx)).mpr (lev hx)]
      funext s a b
      exact FieldTheory.Cartan.RawVacuum.bivector_zero _ s a b
    · funext s a
      exact (value lev x hx s a).trans (congrArg (gain V * ·) (e x hx s a))


/-! ## Radial electric flux

In geometrized units the mixed Maxwell stress of a radial electric flux q has
00 and 11 entries −q²/r⁴. Its other two diagonal entries have the opposite sign.
The two orbit entries suffice to integrate the radial equations. -/

theorem radial_source {v : Patch} {x : Point} {A b f r u H q : ℝ}
    (hr : 0 < r) (hf : 0 < f)
    (shape : curvature v.E v.Γ x = staticShape A r f u b)
    (time : einsteinTensor v H x 0 0 = -(q^2/r^4))
    (space : einsteinTensor v H x 1 1 = -(q^2/r^4)) :
    b = 0 ∧ 1-f-r*u = 3*H^2*r^2 + q^2/r^2 := by
  have pair (a b c d : ℝ) (i : Idx) :
      mixedRicci (radial a b c d) i i =
        if i = 0 then a + 2*b else if i = 1 then a + 2*c else b+c+d := by
    rw [mixedRicci,trace_radial]
    have e : lorentzMetric i i = sign i := by
      rw [lorentzMetric,ite_eq_left rfl]
      rfl
    rw [e]
    unfold sign
    split_ifs <;> ring
  simp only [einsteinTensor, scalarCurvature, shape, staticShape, Fin.sum_univ_four,
    pair] at time space
  norm_num at time space
  have h : f*b/r = 0 := by linarith
  have l : 2*(-u/(2*r)) + (1-f)/r^2 = 3*H^2 + q^2/r^4 := by linarith
  constructor
  · exact (mul_eq_zero.mp ((div_eq_zero_iff.mp h).resolve_right hr.ne')).resolve_left hf.ne'
  · field_simp at l ⊢
    linarith

/-- A prescribed Coulomb source on a connected open interval with r > 0 and
f > 0 leaves the mass and lapse offset as integration constants. For each
admissible response, `sourced_iff` gives the two equations used here. -/
theorem reissner_nordstrom {v : Patch} {H q : ℝ}
    {I : Set ℝ} (op : IsOpen I) (conn : IsPreconnected I)
    (p : ℝ → Point) (A f δ : ℝ → ℝ)
    (chart : ∀ r ∈ I, p r ∈ v.U ∧ 0 < r ∧ 0 < f r)
    (df : DifferentiableOn ℝ f I) (dδ : DifferentiableOn ℝ δ I)
    (shape : ∀ r ∈ I, curvature v.E v.Γ (p r) =
      staticShape (A r) r (f r) (deriv f r) (deriv δ r))
    (orbit : ∀ r ∈ I, einsteinTensor v H (p r) 0 0 = -(q^2/r^4) ∧
      einsteinTensor v H (p r) 1 1 = -(q^2/r^4)) :
    ∃ M c : ℝ, ∀ r ∈ I, f r = Limits.Spherical.f H M r + q^2/r^2 ∧ δ r = c := by
  have data (r : ℝ) (hr : r ∈ I) :=
    radial_source (chart r hr).2.1 (chart r hr).2.2 (shape r hr)
      (orbit r hr).1 (orbit r hr).2
  exact integrate_static op conn (fun r hr => (chart r hr).2.1) df dδ data

/-- With radial Gauss law and Maxwell stress imposed on the normalized
coframe response, neither the charge nor the mass is specified in advance.
The vacuum specialization is obtained by setting the field to zero. -/
theorem electrovac {H : ℝ} {B : RawBiv} {V : RawVec} (ad : Admissible H B V)
    {v : Patch} (reg : Single.regular v) (T : Point → Idx → Idx → ℝ)
    (response : ∀ x ∈ v.U, originalVolumes B V (FieldVacuum.torsion v.E v.Γ x)
      (curvature v.E v.Γ x) = (0,fun s a => gain V * T x s a))
    {I : Set ℝ} (op : IsOpen I) (conn : IsPreconnected I)
    (p : ℝ → Point) (A f δ E : ℝ → ℝ)
    (chart : ∀ r ∈ I, p r ∈ v.U ∧ 0 < r ∧ 0 < f r)
    (df : DifferentiableOn ℝ f I) (dδ : DifferentiableOn ℝ δ I)
    (shape : ∀ r ∈ I, curvature v.E v.Γ (p r) =
      staticShape (A r) r (f r) (deriv f r) (deriv δ r))
    (dE : DifferentiableOn ℝ E I)
    (gauss : ∀ r ∈ I, r*deriv E r + 2*E r = 0)
    (stress : ∀ r ∈ I, T (p r) 0 0 = -(E r)^2 ∧ T (p r) 1 1 = -(E r)^2) :
    ∃ q M c : ℝ, ∀ r ∈ I, E r = q/r^2 ∧
      f r = Limits.Spherical.f H M r + q^2/r^2 ∧ δ r = c := by
  have d (r : ℝ) (hr : r ∈ I) : HasDerivAt (fun x => x^2 * E x) 0 r := by
    have k := (dE.differentiableAt (op.mem_nhds hr)).hasDerivAt
    convert ((hasDerivAt_id' r).pow 2).mul k using 1
    dsimp
    linear_combination -r * gauss r hr
  obtain ⟨q,e⟩ := op.exists_is_const_of_deriv_eq_zero conn
    (show DifferentiableOn ℝ (fun x => x^2 * E x) I from
      fun r hr => (d r hr).differentiableAt.differentiableWithinAt)
    (fun r hr => (d r hr).deriv)
  have field (r : ℝ) (hr : r ∈ I) : E r = q/r^2 := by
    rw [eq_div_iff (pow_ne_zero 2 (chart r hr).2.1.ne'), mul_comm]
    exact e r hr
  have read := ((sourced_iff ad reg T).2.mp response).2
  have form (r : ℝ) (hr : r ∈ I) := read _ (chart r hr).1
  obtain ⟨M,c,k⟩ := reissner_nordstrom (H := H) (q := q) op conn p A f δ chart df dδ shape
    (by
      intro r hr
      rw [form r hr, form r hr, (stress r hr).1, (stress r hr).2, field r hr, div_pow,
        ← pow_mul]
      norm_num)
  exact ⟨q,M,c,fun r hr => ⟨field r hr,k r hr⟩⟩

end
end Physics.Gravity
