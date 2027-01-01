module

public import Derivations.MassClock
public import Derivations.MassivePair
public import Derivations.Backreaction
import Batteries.Tactic.OpenPrivate
import all Derivations.Backreaction

@[expose] public section

/-! Isotropic matter at one event. The extension assumes that the energy
and mean pressure of the block enter the Einstein response as a perfect
fluid with a common coefficient κ. Its trace-free part is precisely on the
line of the old hidden matrix. The scalar part distinguishes fixed proper
mass from fixed conformal mass. -/
open private Physics.Backreaction.same from Derivations.Backreaction
namespace Physics.MassTrace
noncomputable section
open FieldTheory.Cartan FieldTheory.Cartan.Contractions
open FieldTheory.Cartan.FieldVacuum (curvature Point)
open TraceResponse NullData MatterDuality EightCurrent Foundation.Root
open scoped Matrix
set_option maxHeartbeats 1500000

def fluid (κ ρ P : ℝ) : Tensor := fun i j =>
  if i = j then (if i = 0 then κ*ρ else κ*P) else 0

theorem trace (κ ρ P : ℝ) : tr (fluid κ ρ P) = κ * (3*P - ρ) := by
  norm_num [tr,fluid,Fin.sum_univ_four,sign]
  ring

theorem split (κ ρ P : ℝ) :
    remove (fluid κ ρ P) = fun i j => κ*(ρ+P)/2 * Backreaction.pressure i j := by
  funext i j
  rw [remove,trace]
  simp only [fluid,Backreaction.pressure,lorentzMetric,FieldTheory.Cartan.lorentzSign]
  split_ifs <;> ring

/-- Two independent readings suffice. The first is blind to the trace. -/
theorem test (H κ ρ P : ℝ) {R : Curvature} (hr : Algebraic R) :
    response H R = fluid κ ρ P ↔
      recover R = ((κ*(ρ+P)/2:ℝ):ℂ) • Backreaction.slow ∧
      tr (curvatureRicci R) = 12*H^2 + κ*(ρ-3*P) := by
  rw [Backreaction.tenth,split,trace,Backreaction.same _ hr Backreaction.reads_slow]
  ring_nf

/-- There really is an algebraic curvature with these two readings, for every
choice of the parameters. No integration to a spacetime is asserted. -/
theorem realizable (H κ ρ P : ℝ) :
    ∃ R : Curvature, Algebraic R ∧ response H R = fluid κ ρ P := by
  let d := determination.{0,0}.eightCurrent
  have hidden : silent (((κ*(ρ+P)/2:ℝ):ℂ) • Backreaction.slow) := by
    obtain ⟨D,e,_⟩ := (d.reduction.kernel _).mp ((d.physical _).mp Backreaction.reads_slow.1)
    rw [e,← show invisibleMap D = K D from rfl,← map_smul]
    exact Physics.Stress.hidden d _
  have herm : (((κ*(ρ+P)/2:ℝ):ℂ) • Backreaction.slow)ᴴ =
      ((κ*(ρ+P)/2:ℝ):ℂ) • Backreaction.slow := by
    rw [Matrix.conjTranspose_smul,Backreaction.self.1,Complex.star_def,Complex.conj_ofReal]
  obtain ⟨R,hr,m,s⟩ := Backreaction.onto herm hidden (12*H^2 + κ*(ρ-3*P))
  exact ⟨R,hr,(test H κ ρ P hr).mpr ⟨m,s⟩⟩

open MassWork in
/-- The missing scalar for fixed proper mass. This uses the pressure law,
so it also covers an instant with a' = 0. -/
theorem tenth {w : MassWork.Pair} {a u : ℝ → ℝ} {k m t : ℝ}
    (ha : 0 < a t) (da : HasDerivAt a (u t) t) (h : Evolves w (k/a t) m t)
    (H κ : ℝ) {R : Curvature} (hr : Algebraic R) :
    let ρ := density w k a (fun _ => m) t
    let P := pressure w k a t
    response H R = fluid κ ρ P ↔
      recover R = ((κ*(ρ+P)/2:ℝ):ℂ) • Backreaction.slow ∧
      tr (curvatureRicci R) = 12*H^2 + κ*(m*X w t/a t^3) := by
  dsimp only
  rw [test H κ _ _ hr,(pressure_law ha da h).2]

/-- Both Friedmann equations, including pressure, at a point with the FLRW shape. -/
theorem friedmann (a u w K H κ ρ P : ℝ) :
    response H (Gravity.flrw a u w K) = fluid κ ρ P ↔
      (u^2+K)/a^2 = H^2 + κ*ρ/3 ∧ w/a = H^2 - κ*(ρ+3*P)/6 := by
  have t : tr (curvatureRicci (Gravity.flrw a u w K)) =
      6 * (w/a + (u^2+K)/a^2) := by
    norm_num [tr,Fin.sum_univ_four,sign,Gravity.flrw,Gravity.trace_radial,lorentzMetric,
      FieldTheory.Cartan.lorentzSign]
    ring
  have e (i j : Idx) : response H (Gravity.flrw a u w K) i j =
      fluid 1 (3*((u^2+K)/a^2-H^2)) (3*H^2-2*(w/a)-(u^2+K)/a^2) i j := by
    rw [response,reverseTrace,t,Gravity.flrw,Gravity.trace_radial]
    simp only [fluid,lorentzMetric,FieldTheory.Cartan.lorentzSign]
    split_ifs <;> ring
  constructor
  · intro s
    have x := congrFun (congrFun s 0) 0
    have y := congrFun (congrFun s 1) 1
    rw [e] at x y
    norm_num [fluid] at x y
    constructor <;> linarith
  · rintro ⟨b,c⟩
    funext i j
    rw [e,b,c]
    unfold fluid
    split_ifs <;> ring

/-- For one stationary chiral profile take the unit-momentum energy Z + m X
and its isotropic pressure Z/3. A common multiplicity can be absorbed in κ. -/
def stationary (κ m A B : ℝ) :=
  fluid κ ((A^2-B^2) + m*(2*A*B)) ((A^2-B^2)/3)

universe u v
variable {L : Type u} {G : Type v} {S : Consequence L G} {y : (ℝ → Trial) × AllScales}
  {z : Gauge.Pair} {x : FrameBoost.S} {u : ℂ} {A B ω t m : ℝ}

/-- The projected Maxwell–Dirac pair determines this stress without a
choice of square-root sign for m. -/
theorem pair (r : Entailment.run S y) (hz : Gauge.unitPoint z) (hu : u * star u = 1)
    (sol : Chiral.Solves z x u A B ω t m) (κ : ℝ) :
    stationary κ m A B = fluid κ (1+m^2) (1/3) ∧ tr (stationary κ m A B) = -κ*m^2 := by
  obtain ⟨p,s,_⟩ := (Chiral.exact_iff r hz x hu A B ω t m).mp sol
  rw [stationary,p,s,← pow_two,trace]
  exact ⟨rfl,by ring⟩

/-- The ratio of the curvature trace excess to three spatial pressures
recovers m² even if the common normalization κ is unknown. -/
theorem read_mass (r : Entailment.run S y) (hz : Gauge.unitPoint z) (hu : u * star u = 1)
    (sol : Chiral.Solves z x u A B ω t m) {κ : ℝ} (hk : κ ≠ 0) (H : ℝ)
    {R : Curvature} (eq : response H R = stationary κ m A B) :
    (tr (curvatureRicci R) - 12*H^2) / (3 * response H R 1 1) = m^2 := by
  have e := (pair r hz hu sol κ)
  have s := TraceReading.response_trace H R
  rw [eq,e.2] at s
  rw [eq,e.1]
  norm_num [fluid]
  field_simp
  linarith

/-- The unit cylinder selects one coefficient and one cosmological term
for this source, which is imposed independently of the geometry. -/
theorem cylinder (r : Entailment.run S y) (hz : Gauge.unitPoint z) (hu : u * star u = 1)
    (sol : Chiral.Solves z x u A B ω t m) (H κ : ℝ) (p : Point) :
    response H (curvature StaticCylinder.patch.E StaticCylinder.patch.Γ p) =
        stationary κ m A B ↔
      κ = 6/(4+3*m^2) ∧ H^2 = (2+m^2)/(4+3*m^2) := by
  rw [StaticCylinder.shape,(pair r hz hu sol κ).1,friedmann]
  have pos : 0 < 4+3*m^2 := by positivity
  rw [eq_div_iff pos.ne',eq_div_iff pos.ne']
  norm_num
  constructor
  · rintro ⟨f,g⟩
    have a : κ*(4+3*m^2) = 6 := by linarith
    exact ⟨a,by linear_combination (2+m^2)/6 * a - (4+3*m^2) * g⟩
  · rintro ⟨f,g⟩
    constructor <;> apply mul_right_cancel₀ pos.ne'
    · linear_combination -g - (1+m^2)/3 * f
    · linear_combination (2+m^2)/6 * f - g

def Calibrated (m : ℝ) : Prop :=
  ∃ A B : ℝ, ∀ z, Gauge.unitPoint z → ∀ x u, u * star u = (1:ℂ) →
    ∀ t, Chiral.Solves z x u A B (Real.sqrt 3) t m ∧
      ∀ (H κ : ℝ) (p : Point),
        response H (curvature StaticCylinder.patch.E StaticCylinder.patch.Γ p) =
          stationary κ m A B ↔ κ = 3/5 ∧ H^2 = 2/5

/-- Combine the adjacent-beat match and the unit static source test. Matching
is an explicit condition. κ uses the single-profile normalization above. -/
theorem fromRun (r : Entailment.run S y) (h : ℝ) :
    ∃! C : Single.Cov, C ∈ (y.2.1 h).scalars ∧ BeatMass.Records y.2 h C ∧
      ∀ k m, SignedMass.Match C k m ↔ m^2 = 2 ∧ Calibrated m := by
  obtain ⟨C,⟨hc,obs,b⟩,one⟩ := BeatMass.fromRun r h
  have promote (m : ℝ) (hm : m^2 = 2) : Calibrated m := by
    have orbit : Chiral.Orbit m (Real.sqrt 3) := by
      rw [Chiral.dispersion r,hm]
      norm_num
    obtain ⟨A,B,j⟩ := orbit
    refine ⟨A,B,fun z hz x u hu t => ⟨j z hz x u hu t,fun H κ p => ?_⟩⟩
    rw [cylinder r hz hu (j z hz x u hu t),hm]
    norm_num
  exact ⟨C,⟨hc,obs,fun k m => (b k m).trans ⟨fun e => ⟨e,promote m e⟩,And.left⟩⟩,
    fun _ e => one _ ⟨e.1,e.2.1,fun k m => (e.2.2 k m).trans
      ⟨And.left,fun a => ⟨a,promote m a⟩⟩⟩⟩

end
end Physics.MassTrace
