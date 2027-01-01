module

public import Derivations.Gravity

@[expose] public section

/-! # Which horizon data survive contraction?

Use the radial curvature space, the continued free-fall kernel and the finite
occupation tables of one and the same solution. Mass is in the trace-free tidal
part. The quarter-area differential is an identity in geometric mass units.
A separate bound shows that this primitive cannot be the occupation entropy of
one fixed finite set of the measured modes at all radii at once, whatever
state is chosen at each radius. -/

namespace Physics.Horizons
noncomputable section
open FieldTheory.Cartan FieldTheory.Cartan.Contractions Gravity
open Equilibrium.Heat Equilibrium.ThermalTable FieldTheory.Vacuum.WeylBasis
open Foundation.Root Single
open scoped Real
set_option maxHeartbeats 900000

/-- The sectional curvatures of the static spherical family are H² + 2M/r³ on the 01 and 23 planes
and H² − M/r³ on the 0A and 1A planes, A = 2,3. The radius r and the mass label M are independent of
the cosmological scale H. -/
def tidal (H r M : ℝ) : Curvature :=
  radial (H^2+2*M/r^3) (H^2-M/r^3) (H^2-M/r^3) (H^2+2*M/r^3)

def readMass (r : ℝ) (R : Curvature) := (R 2 3 2 3 - R 1 2 1 2)*r^3/3

theorem recover {r : ℝ} (hr : 0 < r) (H M : ℝ) :
    readMass r (tidal H r M) = M ∧
      tidal H r M 2 3 2 3 = Limits.Spherical.angular H M r := by
  norm_num [readMass,tidal,radial,lorentzMetric,FieldTheory.Cartan.lorentzSign,
    Limits.Spherical.angular,Limits.Spherical.f]
  constructor <;> field_simp <;> ring

/-- Pointwise classification of the entire radial Ricci fibre, including zero mass. -/
theorem fibre {r : ℝ} (hr : 0 < r) (H a b c d : ℝ) :
    Vacuum H (radial a b c d) ↔ ∃! M, radial a b c d = tidal H r M := by
  rw [radial_iff]
  constructor
  · rintro ⟨rfl,rfl,e⟩
    let M := (H^2-b)*r^3
    have u : a = H^2 + 2*M/r^3 := by unfold M; field_simp; nlinarith [congrArg (· * r^3) e]
    have v : b = H^2 - M/r^3 := by unfold M; field_simp; ring
    have eq : radial a b b a = tidal H r M := by
      unfold tidal
      exact congrArg₂ (fun x y => radial x y y x) u v
    refine ⟨M,eq,fun m hm => ?_⟩
    rw [← (recover hr H m).1, ← (recover hr H M).1, ← hm, ← eq]
  · rintro ⟨M,h,_⟩
    rw [← radial_iff,h,tidal,radial_iff]
    exact ⟨rfl,rfl,by ring⟩

theorem contraction {r : ℝ} (hr : 0 < r) (H M N : ℝ) :
    curvatureRicci (tidal H r M) = curvatureRicci (tidal H r N) ∧
    (tidal H r M = tidal H r N ↔ M = N) := by
  have v (m : ℝ) : Vacuum H (tidal H r m) := by
    rw [tidal,radial_iff]
    exact ⟨rfl,rfl,by ring⟩
  refine ⟨funext fun i => funext fun j => (v M i j).trans (v N i j).symm,?_,?_⟩
  · intro h
    rw [← (recover hr H M).1, ← (recover hr H N).1,h]
  · rintro rfl
    rfl

/-- At a horizon even the area and geometric mass can be read directly
from the curvature, with no radius supplied to either decoder. -/
theorem horizon_reading {r : ℝ} (hr : 0 < r) (H : ℝ) :
    let R := tidal H r (horizonMass H r)
    4*π / R 2 3 2 3 = area r ∧
    readMass (Real.sqrt (R 2 3 2 3))⁻¹ R = horizonMass H r := by
  have h : tidal H r (horizonMass H r) 2 3 2 3 = (r^2)⁻¹ := by
    rw [(recover hr _ _).2,Limits.Spherical.angular,
      (horizon_iff hr H _).mpr rfl,sub_zero,one_div]
  dsimp only
  rw [h, Real.sqrt_inv,Real.sqrt_sq hr.le,inv_inv]
  exact ⟨by simp [area],(recover hr H _).1⟩

/-- Calibration at the positive de Sitter scale. The same constant works
at every scale. This only characterizes *linear* slope normalizations. -/
theorem calibration {H : ℝ} (h : 0 < H) (c : ℝ) :
    FreeFall.Temperature H (-c * deriv (Limits.Spherical.f H 0) H⁻¹) ↔ c = 1/(4*π) := by
  have hr : 0 < H⁻¹ := by positivity
  have d := (surface_gravity hr H).deriv
  rw [(deSitter_normalization h).1] at d
  rw [d, determination.{0,0}.freeFall.temperature, and_iff_right h,signedTemperature]
  field_simp
  constructor <;> intro e <;> linarith

/-- Geometric mass is exactly a two-variable state function. The coefficient
of dΛ is the work term and survives at a degenerate horizon. -/
theorem differential {r H : ℝ → ℝ} {t u v : ℝ} (hr : HasDerivAt r u t)
    (hH : HasDerivAt H v t) (pos : 0 < r t) :
    HasDerivAt (fun s => horizonMass (H s) (r s))
      (signedTemperature (H t) (r t) * deriv (fun s => area (r s)/4) t -
        (r t)^3/6 * deriv (fun s => FieldTheory.Projections.vacuumLambda (H s)) t) t := by
  have da : HasDerivAt (fun s => area (r s)/4) (2*π*r t*u) t := by
    convert (((hr.pow 2).const_mul (4*π)).div_const 4) using 1 <;> try rfl
    dsimp
    ring
  have dl : HasDerivAt (fun s => FieldTheory.Projections.vacuumLambda (H s)) (6*H t*v) t := by
    convert ((hH.pow 2).const_mul 3) using 1 <;> try rfl
    dsimp
    ring
  rw [da.deriv,dl.deriv]
  convert ((hr.mul ((hasDerivAt_const t (1:ℝ)).sub ((hH.pow 2).mul (hr.pow 2)))).div_const 2)
    using 1 <;> try rfl
  dsimp [signedTemperature]
  field_simp
  ring

/-- The geometric Smarr identity determines the primitive itself, without
an arbitrary integration constant, away from the double root. -/
theorem smarr {r : ℝ} (hr : 0 < r) (H s : ℝ) :
    horizonMass H r = 2*signedTemperature H r*s +
      FieldTheory.Projections.vacuumLambda H * r^3/3 ↔
    1-3*H^2*r^2 = 0 ∨ s = area r/4 := by
  have e : horizonMass H r = 2*signedTemperature H r*(area r/4) +
      FieldTheory.Projections.vacuumLambda H * r^3/3 := by
    unfold horizonMass area signedTemperature FieldTheory.Projections.vacuumLambda
    field_simp
    ring
  rw [e,add_left_inj,mul_eq_mul_left_iff,or_comm]
  simp [signedTemperature,div_eq_zero_iff,Real.pi_ne_zero,hr.ne',eq_comm (a := s)]

/-- Compare arbitrary scales of the *same* profile. The β-weighted sum of
the two directed divergences is exactly the drop in entropy times Δβ. -/
theorem entropy_gap {z : AllScales} (c : Consequences z) (h k : ℝ)
    {ι : Type} [Fintype ι] [DecidableEq ι] (e : ι ↪ Mode) (b d : Temp) :
    let p := table ((z.2 h).family b) e
    let q := table ((z.2 k).family d) e
    (d.val-b.val)*(entropy p-entropy q) =
      b.val*KL p q + d.val*KL q p := by
  intro p q
  have x := c.finiteTables h b e
  have y := c.finiteTables k d e
  rw [← y.excess p x.positive.prob, ← x.excess q y.positive.prob]
  change (d.val-b.val)*(entropy p-entropy q) = b.val*(cost _ _ p - cost _ _ q) +
    d.val*(cost _ _ q - cost _ _ p)
  unfold cost
  ring

theorem entropy_strict {z : AllScales} (c : Consequences z) (h k : ℝ)
    {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (e : ι ↪ Mode)
    {b d : Temp} (bd : b.val < d.val) :
    entropy (table ((z.2 k).family d) e) < entropy (table ((z.2 h).family b) e) := by
  let p := table ((z.2 h).family b) e
  let q := table ((z.2 k).family d) e
  have x := c.finiteTables h b e
  have y := c.finiteTables k d e
  have ne : p ≠ q := by
    intro eq
    have test := ((x.inverse d.val (levels e)).mp (y.gibbsLaw.symm.trans eq.symm))
      (fun _ => true)
    have pos : 0 < ∑ i, gap (e i) :=
      Finset.sum_pos (fun _ _ => gap_pos _) Finset.univ_nonempty
    simp [levels] at test
    exact test.elim bd.ne' pos.ne'
  have pos := add_pos (mul_pos b.property (KL_pos x.positive.prob y.positive ne))
    (mul_pos d.property (KL_pos y.positive.prob x.positive ne.symm))
  rw [← entropy_gap c h k e b d] at pos
  exact sub_pos.mp (pos_of_mul_pos_right pos (sub_pos.mpr bd).le)

/-- At a massless de Sitter horizon the inverse temperature is fixed by
the continued kernel. This is the same radius as in the spherical formula.
It is measured in the proper time of the fall. -/
def beta (r : ℝ) (hr : 0 < r) : Temp := ⟨2*π*r, by change 0 < 2*π*r; positivity⟩

theorem clock {r : ℝ} (hr : 0 < r) (b : Temp) :
    FreeFall.Temperature r⁻¹ b.val⁻¹ ↔ b = beta r hr := by
  rw [determination.{0,0}.freeFall.temperature,and_iff_right (inv_pos.mpr hr),Subtype.ext_iff]
  change b.val⁻¹ = r⁻¹ / (2*π) ↔ b.val = 2*π*r
  rw [show r⁻¹ / (2*π) = (2*π*r)⁻¹ by field_simp,inv_inj]

/-- The thermal family of the solution uses the angle of the flow as its time. At the time-symmetric
slice one unit of angle lasts r, so the inverse temperature 2πr of the fall converts at this instant
to the same 2π at every radius. -/
def turn : Temp := ⟨2*π, by change 0 < 2*π; positivity⟩

theorem onFlow {r : ℝ} (hr : 0 < r) : ∃ m : (0:ℝ) ∈ FrameBoost.Transport.strip,
    (beta r hr).val / conformal r⁻¹ ⟨0,m⟩ = turn.val := by
  refine ⟨⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩,?_⟩
  change 2*π*r / (1/(r⁻¹*Real.cos 0)) = 2*π
  rw [Real.cos_zero]
  field_simp

/-- A finite table has bounded entropy, whatever the state. -/
theorem entropy_le {κ : Type} [Fintype κ] [Nonempty κ] {p : κ → ℝ} (h : Prob p) :
    entropy p ≤ Real.log (Fintype.card κ) := by
  have n : (0:ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
  have full : Full (fun _ : κ => (Fintype.card κ:ℝ)⁻¹) :=
    ⟨fun _ => inv_pos.mpr n,by simp [n.ne']⟩
  have k := KL_nonneg h full
  have e : KL p (fun _ : κ => (Fintype.card κ:ℝ)⁻¹) =
      ∑ i, (p i*Real.log (p i) + p i*Real.log (Fintype.card κ)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases (h.1 i).eq_or_lt with z | z
    · simp [← z]
    · rw [div_inv_eq_mul,Real.log_mul z.ne' n.ne',mul_add]
  rw [e,Finset.sum_add_distrib,← Finset.sum_mul,h.2,one_mul] at k
  unfold entropy
  linarith

private theorem unbounded {κ : Type} [Fintype κ] [Nonempty κ] (p : ℝ → κ → ℝ)
    (h : ∀ r, 0 < r → Prob (p r)) {k : ℝ} (hk : 0 < k) (c : ℝ) :
    ¬ ∀ r, 0 < r → entropy (p r) = k*area r + c := by
  intro all
  let B := Real.log (Fintype.card κ)
  let r := 1 + |B-c|/k
  have one : 1 ≤ r := le_add_of_nonneg_right (by positivity)
  have hr : 0 < r := by linarith
  have a := all r hr ▸ entropy_le (h r hr)
  have big : r < area r := by
    unfold area
    nlinarith [Real.two_le_pi,mul_le_mul one one zero_le_one hr.le]
  have b : k*r = k + |B-c| := by simp only [r]; field_simp
  have l := mul_lt_mul_of_pos_left big hk
  linarith [le_abs_self (B-c)]

/-- Quarter-area grows without bound, and a fixed finite set of modes does not.
Any normalized state may be chosen at each radius, including the Weyl vacuum.
No positive multiple of the area plus a constant is the entropy of its joint
occupation table at every radius. `HorizonModes` lets the set of modes grow. -/
theorem no_area {ι : Type} [Fintype ι] [DecidableEq ι] (e : ι ↪ Mode)
    (φ : ℝ → FieldTheory.Vacuum.State FieldTheory.Vacuum.WeylOccupation.FieldAlgebra)
    (n : ∀ r, φ r 1 = 1)
    {k : ℝ} (hk : 0 < k) (c : ℝ) :
    ¬ ∀ r, 0 < r → entropy (table (φ r) e) = k*area r + c :=
  unbounded _ (fun r _ => prob_any e (φ r) (n r)) hk c

theorem family_no_area {z : AllScales} (q : Consequences z)
    {ι : Type} [Fintype ι] [DecidableEq ι] (e : ι ↪ Mode) (b : ℝ → Temp)
    {k : ℝ} (hk : 0 < k) (c : ℝ) :
    ¬ ∀ r, 0 < r → entropy (table ((z.2 r⁻¹).family (b r)) e) = k*area r + c :=
  unbounded _ (fun r _ => (q.finiteTables r⁻¹ (b r) e).positive.prob) hk c

universe u v
/-- The tangent metric loses the scale. The coefficient and the free-fall
temperature from the scalar vacuum kernel recover it. Converting the temperature
to flow time at the symmetric slice gives the same value at every radius.
The corresponding thermal tables have equal entropy while the area grows. -/
theorem comparison {L : Type u} {G : Type v} {S : Consequence L G}
    {y : (ℝ → Trial) × AllScales} (run : Entailment.run S y)
    {r R : ℝ} (hr : 0 < r) (lt : r < R)
    {ι : Type} [Fintype ι] [DecidableEq ι] (e : ι ↪ Mode) :
    tangentMetric (y.2.1 r⁻¹).pair = tangentMetric (y.2.1 R⁻¹).pair ∧
    (y.2.1 r⁻¹).coefficient ≠ (y.2.1 R⁻¹).coefficient ∧
    FreeFall.Temperature r⁻¹ (beta r hr).val⁻¹ ∧
    FreeFall.Temperature R⁻¹ (beta R (hr.trans lt)).val⁻¹ ∧
    area r < area R ∧
    entropy (table ((y.2.2 R⁻¹).family turn) e) =
      entropy (table ((y.2.2 r⁻¹).family turn) e) := by
  have c : Consequences y.2 := by
    rw [((determination.entailment S).complete y |>.mp run).2]
    exact determination.{0,0}.direct.physics _ ((determination.{0,0}.direct.answer _).mpr rfl)
  have hR := hr.trans lt
  refine ⟨?_,?_, (clock hr _).mpr rfl, (clock hR _).mpr rfl, ?_,
    by rw [((determination.entailment S).complete y |>.mp run).2]; rfl⟩
  · funext i j
    rw [c.geometry.metric,c.geometry.metric]
  · intro eq
    have h := c.geometry.bracket r⁻¹
    rw [eq,c.geometry.bracket,abs_of_pos (inv_pos.mpr hR),abs_of_pos (inv_pos.mpr hr),
      inv_inj] at h
    exact lt.ne h.symm
  · exact mul_lt_mul_of_pos_left (sq_lt_sq' (by linarith) lt) (by positivity : 0 < 4*π)

end
end Physics.Horizons
