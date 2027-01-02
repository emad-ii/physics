module

public import Limits.FixedLambda
public import Limits.NullEinstein
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Batteries.Tactic.OpenPrivate
import all Limits.PatchConnection

@[expose] public section

/-! Heat across every local horizon, in every spacetime: entropy from the law's black holes, focusing from
curvature, and Einstein's equation with conserved matter and a constant Λ. -/

open private Physics.PatchConnection.ofPatch from Limits.PatchConnection

namespace Physics.EveryHorizon
noncomputable section
open Foundation.Root Single
open FieldTheory.Cartan FieldTheory.Cartan.Contractions FieldTheory.Cartan.FieldVacuum
open scoped Topology
open scoped Matrix
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/-- The covariant derivative of the vector field k in the frame: direction a, component c. -/
def slope (v : Patch) (k : Idx → Point → ℝ) (a c : Idx) (x : Point) : ℝ :=
  along v.E a (k c) x + ∑ b, sign c * v.Γ x a b c * k b x

/-- The expansion of k. -/
def spread (v : Patch) (k : Idx → Point → ℝ) (x : Point) : ℝ := ∑ a, slope v k a a x

/-- The acceleration of k. -/
def turn (v : Patch) (k : Idx → Point → ℝ) (c : Idx) (x : Point) : ℝ := ∑ a, k a x * slope v k a c x

/-- The expansion lost along k, after the divergence of its acceleration and the trace of its squared slope. -/
def focus (v : Patch) (k : Idx → Point → ℝ) (x : Point) : ℝ :=
  spread v (turn v k) x - ∑ a, ∑ b, slope v k a b x * slope v k b a x - ∑ b, k b x * along v.E b (spread v k) x

/-- Two frame derivatives commute up to the bracket. -/
theorem commute {E : Frame} {f : Point → ℝ} {x : Point} (df : ContDiffAt ℝ 2 f x) (e : ∀ i, DifferentiableAt ℝ (axis E i) x) (i j : Idx) :
    along E i (along E j f) x - along E j (along E i f) x = ∑ c, sign c * bracket E x i j c * along E c f x := by
  have d1 : DifferentiableAt ℝ (fderiv ℝ f) x := (df.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have h (i j : Idx) : along E i (along E j f) x = fderiv ℝ (fderiv ℝ f) x (axis E i x) (axis E j x) + fderiv ℝ f x (fderiv ℝ (axis E j) x (axis E i x)) := by
    have := (d1.hasFDerivAt.clm_apply (e j).hasFDerivAt).fderiv
    unfold along
    rw [this]
    simp [add_comm]
  have sym := (df.isSymmSndFDerivAt (by simp)).eq (axis E i x) (axis E j x)
  rw [h, h, sym, add_sub_add_left_eq_sub, ← map_sub]
  let w := fderiv ℝ (axis E j) x (axis E i x) - fderiv ℝ (axis E i) x (axis E j x)
  have q : w = ∑ c, ((E x).symm w c) • axis E c x := by
    conv_lhs => rw [← (E x).apply_symm_apply w, ← Finset.univ_sum_single ((E x).symm w), map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [show (Pi.single c ((E x).symm w c) : Point) = ((E x).symm w c) • Pi.single c 1 by rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul]; rfl
  change fderiv ℝ f x w = _
  rw [q, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have sg : sign c * sign c = 1 := by unfold sign; split_ifs <;> norm_num
  rw [map_smul, smul_eq_mul]
  change _ = sign c * (sign c * (E x).symm w c) * _
  rw [← mul_assoc, sg, one_mul]; rfl

/-- The same identity for the numbers at one event. -/
theorem numbers (K : Idx → ℝ) (P : Idx → Idx → ℝ) (Q : Idx → Idx → Idx → ℝ) (G B : Idx → Idx → Idx → ℝ) (D : Idx → Idx → Idx → Idx → ℝ)
    (hQ : ∀ i j c, Q i j c - Q j i c = ∑ e, sign e * B i j e * P e c) (hB : ∀ i j a, B i j a = G i j a - G j i a) :
    let W := fun a c => P a c + ∑ b, sign c * G a b c * K b
    let dW := fun i a c => Q i a c + ∑ b, sign c * (D i a b c * K b + G a b c * P i b)
    (∑ c, ((∑ a, (P c a * W a c + K a * dW c a c)) + ∑ e, sign c * G c e c * ∑ a, K a * W a e)) - ∑ a, ∑ b, W a b * W b a -
      ∑ b, K b * ∑ a, dW b a a =
    ∑ a, ∑ b, K a * K b * ∑ i, sign i * (D i b a i - D b i a i + ∑ k, sign k * (G b a k * G i k i - G i a k * G b k i - B i b k * G k a i)) := by
  intro W dW
  have sg (a : Idx) : sign a * sign a = 1 := by unfold sign; split_ifs <;> norm_num
  have q (c a : Idx) : Q c a c = Q a c c + ∑ e, sign e * (G c a e - G a c e) * P e c := by
    have := hQ c a c; simp only [hB] at this; linarith
  simp only [W, dW, q, hB]
  simp only [Fin.sum_univ_four, show sign 0 = -1 from rfl, show sign 1 = 1 from rfl, show sign 2 = 1 from rfl, show sign 3 = 1 from rfl]
  ring

/-- The expansion lost along any vector field k in any spacetime is the Ricci curvature along k. -/
theorem focusing {v : Patch} (s : FixedLambda.Smooth v) {x : Point} (hx : x ∈ v.U) {k : Idx → Point → ℝ} (dk : ∀ c, ContDiffAt ℝ 2 (k c) x) :
    focus v k x = ∑ a, ∑ b, k a x * k b x * curvatureRicci (curvature v.E v.Γ x) a b := by
  have tw := ConnectionIdentity.ofLimit s.reg s.levi hx (s.limit x hx)
  have dG (a b c : Idx) : DifferentiableAt ℝ (fun y => v.Γ y a b c) x := (tw.1 a b c).self_of_nhds
  have e1 (i : Idx) : DifferentiableAt ℝ (axis v.E i) x := (s.reg.2.2.2.1 x hx i).differentiableAt two_ne_zero
  have dk1 (c : Idx) : DifferentiableAt ℝ (k c) x := (dk c).differentiableAt two_ne_zero
  have dk2 (a c : Idx) : DifferentiableAt ℝ (along v.E a (k c)) x :=
    (((dk c).fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).clm_apply (e1 a)
  have hW (a c : Idx) : HasFDerivAt (slope v k a c) (fderiv ℝ (along v.E a (k c)) x + ∑ b, sign c • (v.Γ x a b c • fderiv ℝ (k b) x + k b x • fderiv ℝ (fun y => v.Γ y a b c) x)) x := by
    have h := (dk2 a c).hasFDerivAt.fun_add (HasFDerivAt.fun_sum (u := Finset.univ) fun b _ => ((dG a b c).hasFDerivAt.fun_mul (dk1 b).hasFDerivAt).const_mul (sign c))
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
    change along v.E a (k c) y + _ = _
    congr 1
    exact Finset.sum_congr rfl fun b _ => mul_assoc _ _ _
  have aW (i a c : Idx) : along v.E i (slope v k a c) x = along v.E i (along v.E a (k c)) x +
      ∑ b, sign c * (along v.E i (fun y => v.Γ y a b c) x * k b x + v.Γ x a b c * along v.E i (k b) x) := by
    change fderiv ℝ (slope v k a c) x (axis v.E i x) = _
    rw [(hW a c).fderiv, _root_.add_apply, _root_.sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [_root_.smul_apply, _root_.add_apply, smul_eq_mul, along]; ring
  have aT (c : Idx) : along v.E c (turn v k c) x = ∑ a, (along v.E c (k a) x * slope v k a c x + k a x * along v.E c (slope v k a c) x) := by
    have h := HasFDerivAt.fun_sum (u := Finset.univ) fun a (_ : a ∈ Finset.univ) => (dk1 a).hasFDerivAt.fun_mul (hW a c).differentiableAt.hasFDerivAt
    change fderiv ℝ (fun y => ∑ a, k a y * slope v k a c y) x (axis v.E c x) = _
    rw [h.fderiv, _root_.sum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [_root_.smul_apply, _root_.add_apply, smul_eq_mul, along]; ring
  have aS (b : Idx) : along v.E b (spread v k) x = ∑ a, along v.E b (slope v k a a) x := by
    have h := HasFDerivAt.fun_sum (u := Finset.univ) fun a (_ : a ∈ Finset.univ) => (hW a a).differentiableAt.hasFDerivAt
    change fderiv ℝ (fun y => ∑ a, slope v k a a y) x (axis v.E b x) = _
    rw [h.fderiv, _root_.sum_apply]; rfl
  have br (i j a : Idx) : bracket v.E x i j a = v.Γ x i j a - v.Γ x j i a := by
    rw [s.levi hx]
    exact (congrFun (congrFun (congrFun (FieldTheory.Projections.solder_contorsion (bracket v.E x)
      fun a b c => by simp only [bracket, map_sub, Pi.sub_apply]; ring) i) j) a).symm
  have n := numbers (fun a => k a x) (fun a c => along v.E a (k c) x) (fun i a c => along v.E i (along v.E a (k c)) x) (v.Γ x) (bracket v.E x)
    (fun i a b c => along v.E i (fun y => v.Γ y a b c) x) (fun i j c => commute (dk c) e1 i j) br
  refine Eq.trans ?_ (n.trans rfl)
  unfold focus
  simp only [aS, aW]
  congr 2
  refine Finset.sum_congr rfl fun c _ => ?_
  change along v.E c (turn v k c) x + _ = _
  rw [aT]
  simp only [aW]; rfl

/-- The first law for the law's black holes at every scale H, with the mass M read as the energy M/G. -/
def FirstLaw (G : ℝ) (S : ℝ → ℝ) : Prop := ∀ H r : ℝ, 0 < H → 0 < r → 3*H^2*r^2 < 1 →
  deriv (fun u => Gravity.horizonMass H u / G) r = Gravity.signedTemperature H r * deriv S r

/-- Their entropy grows by 1/(4G) per area. -/
theorem price {G : ℝ} (hG : 0 < G) {S : ℝ → ℝ} (law : FirstLaw G S) {r : ℝ} (hr : 0 < r) :
    deriv S r = 1/(4*G) * deriv Gravity.area r := by
  have small : 3*(1/(2*r))^2*r^2 < 1 := by
    have : 3*(1/(2*r))^2*r^2 = 3/4 := by field_simp; norm_num
    rw [this]; norm_num
  have h := (Gravity.first_law_iff hr hG (1/(2*r)) (by linarith) _).mp (law _ r (by positivity) hr small)
  rw [h, deriv_div_const]; ring

theorem widening {r : ℝ} (hr : 0 < r) : 0 < deriv Gravity.area r := by
  have d : HasDerivAt Gravity.area (4*Real.pi*(2*r)) r := by
    refine (((hasDerivAt_id' r).fun_pow 2).const_mul (4*Real.pi)).congr_deriv ?_
    norm_num
  rw [d.deriv]; positivity

/-- Heat balance at one event: for every light direction n, acceleration a and bundle k along n, the energy of T that
crosses the horizon is the law's temperature at a times the entropy of the area lost to focusing. -/
def Balanced (v : Patch) (T : Point → Idx → Idx → ℝ) (S : ℝ → ℝ) (x : Point) : Prop :=
  ∀ n : Fin 3 → ℝ, n ⬝ᵥ n = 1 → ∀ a τ r : ℝ, FreeFall.Temperature a τ → 0 < r →
    ∀ k : Idx → Point → ℝ, (∀ c, ContDiffAt ℝ 2 (k c) x) → (∀ c, k c x = NullData.ray n c) →
      a * NullData.flux (T x) n * deriv Gravity.area r = τ * (deriv S r * focus v k x)

theorem balanced_iff {v : Patch} (s : FixedLambda.Smooth v) {G : ℝ} (hG : 0 < G) {S : ℝ → ℝ} (law : FirstLaw G S)
    (T : Point → Idx → Idx → ℝ) {x : Point} (hx : x ∈ v.U) :
    Balanced v T S x ↔ ∀ n, n ⬝ᵥ n = 1 → NullData.flux (curvatureRicci (curvature v.E v.Γ x)) n = 8*Real.pi*G * NullData.flux (T x) n := by
  have pi := Real.pi_pos
  refine forall₂_congr fun n _ => ⟨fun h => ?_, fun h a τ r t hr k dk kx => ?_⟩
  · have t : FreeFall.Temperature 1 (1/(2*Real.pi)) := (determination.{0,0}.freeFall.temperature _ _).mpr ⟨one_pos, rfl⟩
    have e := h 1 _ 1 t one_pos (fun c _ => NullData.ray n c) (fun _ => contDiffAt_const) fun _ => rfl
    rw [focusing s hx fun _ => contDiffAt_const, price hG law one_pos] at e
    have w := widening one_pos
    have f : 1 * NullData.flux (T x) n * deriv Gravity.area 1 = deriv Gravity.area 1 * (1/(2*Real.pi) * (1/(4*G) * NullData.flux (curvatureRicci (curvature v.E v.Γ x)) n)) := by
      rw [e]; unfold NullData.flux; ring
    rw [one_mul, mul_comm, mul_right_inj' w.ne'] at f
    rw [f]; field_simp; ring
  · obtain ⟨_, rfl⟩ := (determination.{0,0}.freeFall.temperature _ _).mp t
    rw [focusing s hx dk, price hG law hr]
    have e : ∑ a, ∑ b, k a x * k b x * curvatureRicci (curvature v.E v.Γ x) a b = 8*Real.pi*G * NullData.flux (T x) n := by
      rw [← h]; simp only [kx]; rfl
    rw [e]; field_simp; ring

/-- In every connected spacetime with conserved matter T, heat balance at every event is equivalent to Einstein's
equation with source T, coupling 8πG and one constant Λ. -/
theorem einstein {v : Patch} (s : FixedLambda.Smooth v) {G : ℝ} (hG : 0 < G) {S : ℝ → ℝ} (law : FirstLaw G S)
    {T : Point → Idx → Idx → ℝ} (sym : ∀ x ∈ v.U, ∀ i j, T x i j = T x j i) (dT : ∀ x ∈ v.U, ∀ i j, DifferentiableAt ℝ (fun y => T y i j) x)
    (kept : ∀ x ∈ v.U, ∀ j, ExpandingCylinder.divergence v (fun y i j => sign i * T y i j) x j = 0) :
    (∀ x ∈ v.U, Balanced v T S x) ↔
      ∃ Λ : ℝ, ∀ x ∈ v.U, ∀ i j, Gravity.einsteinTensor v 0 x i j + (if i = j then Λ else 0) = 8*Real.pi*G * (sign i * T x i j) := by
  have sg (a : Idx) : sign a * sign a = 1 := by unfold sign; split_ifs <;> norm_num
  have met (i j : Idx) : sign i * lorentzMetric i j = if i = j then 1 else 0 := by
    by_cases h : i = j
    · subst h; simp only [lorentzMetric, lorentzSign, ite_true]; fin_cases i <;> simp [sign]
    · simp [lorentzMetric, h]
  have mix (x : Point) (i j : Idx) : sign i * curvatureRicci (curvature v.E v.Γ x) i j = Gravity.einsteinTensor v 0 x i j + (if i = j then scalarCurvature v x/2 else 0) := by
    unfold Gravity.einsteinTensor mixedRicci; split_ifs <;> ring
  constructor
  · intro bal
    let κ := 8*Real.pi*G
    let R := fun x => curvatureRicci (curvature v.E v.Γ x)
    let l := fun x => scalarCurvature v x/2 - (TraceResponse.tr (R x) - TraceResponse.tr fun i j => κ * T x i j)/4
    have src : FixedLambda.Sourced v l (fun x i j => κ * (sign i * T x i j)) := by
      intro x hx i j
      have al := Physics.PatchConnection.ofPatch s.reg s.levi hx
      have rs (i j) : R x i j = R x j i := Finset.sum_congr rfl fun m _ => by
        change sign m * curvature v.E v.Γ x m i m j = sign m * curvature v.E v.Γ x m j m i
        rw [al.2.2.1]
      have h := (NullData.residual determination.{0,0}.eightCurrent (T := R x) (U := fun i j => κ * T x i j) rs
        (fun i j => by rw [sym x hx])).mp (fun a => by
          rw [(balanced_iff s hG law T hx).mp (bal x hx) _ (NullData.unit a)]
          simp only [NullData.flux, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring) i j
      have m := mix x i j
      have g := met i j
      change Gravity.einsteinTensor v 0 x i j + (if i = j then scalarCurvature v x/2 - _ else 0) = _
      have h' := congrArg (sign i * ·) h
      simp only [mul_sub, mul_left_comm (sign i), g] at h'
      change (sign i * curvatureRicci (curvature v.E v.Γ x) i j) - _ = _ at h'
      rw [m] at h'
      split_ifs at h' ⊢ <;> linear_combination h'
    have dS : ∀ x ∈ v.U, ∀ i j, DifferentiableAt ℝ (fun y => κ * (sign i * T y i j)) x := fun x hx i j => ((dT x hx i j).const_mul _).const_mul _
    obtain ⟨Λ, hΛ⟩ := (FixedLambda.matter s src dS).mpr fun x hx j => by
      have := kept x hx j
      rw [← mul_zero κ, ← this]
      simp only [ExpandingCylinder.divergence, Finset.mul_sum, mul_add]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      · simp only [along]
        rw [fderiv_const_mul ((dT x hx i j).const_mul _)]; rfl
      · exact Finset.sum_congr rfl fun k _ => by ring
    exact ⟨Λ, fun x hx i j => by have h := src x hx i j; rw [hΛ x hx] at h; exact h⟩
  · rintro ⟨Λ, e⟩ x hx
    rw [balanced_iff s hG law T hx]
    intro n hn
    have r (i j : Idx) : curvatureRicci (curvature v.E v.Γ x) i j = 8*Real.pi*G * T x i j - (Λ - scalarCurvature v x/2) * lorentzMetric i j := by
      have a := e x hx i j
      have b := mix x i j
      have g := met i j
      have c : sign i * (curvatureRicci (curvature v.E v.Γ x) i j - (8*Real.pi*G * T x i j - (Λ - scalarCurvature v x/2) * lorentzMetric i j)) = 0 := by
        split_ifs at a b g <;> linear_combination b + a + (Λ - scalarCurvature v x/2)*g
      have nz : sign i ≠ 0 := by unfold sign; split_ifs <;> norm_num
      exact sub_eq_zero.mp ((mul_eq_zero.mp c).resolve_left nz)
    have bl := NullData.blind (fun i j => 8*Real.pi*G * T x i j) (Λ - scalarCurvature v x/2) hn
    rw [show curvatureRicci (curvature v.E v.Γ x) = fun i j => 8*Real.pi*G * T x i j - (Λ - scalarCurvature v x/2) * lorentzMetric i j from funext fun i => funext fun j => r i j, bl]
    simp only [NullData.flux, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

end
end Physics.EveryHorizon
