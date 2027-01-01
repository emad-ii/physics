module

public import Derivations.YangMills
public import Derivations.Gravity
import Batteries.Tactic.OpenPrivate
import all Physics.Cascade.Affine

@[expose] public section

/-! The traceless part of the five-mode energy, the Maxwell inverse and the spin lift give three
descriptions of the same doublet. The identities use integer hypercharge and the frame of the unit
round cylinder. -/
open private Physics.Affine.partner_action from Physics.Cascade.Affine

namespace Physics.SpinProjection
noncomputable section
open Gauge FieldTheory.Vacuum FieldTheory.Vacuum.Geometry ConcreteWeyl
open Complex (I)
open scoped Matrix
set_option maxHeartbeats 2000000

def Y : Five := (5:ℂ) • ((energy.trace / 5) • (1 : Five) - energy)

/-- The three quadratic coordinates of the spinor, in the
radiation basis. -/
def hopf : Radiation.Vector :=
  ![![0,1,0,0,0,0,0,0], ![0,0,1,0,0,0,0,0], ![0,0,0,1,0,0,0,0]]

def n (z : Pair) := fun i => Radiation.read z (hopf i)
def A : Radiation.Vector := (1/2:ℂ) • hopf
def signed (z : Pair) := line z - line (Affine.mate z)

theorem source (g : Gauge.Facts) :
    Y = Matrix.diagonal (fun i => (hypercharge i : ℂ)) ∧
    Radiation.source Y = (0,(2:ℂ) • hopf) := by
  refine ⟨g.scale.2,?_⟩
  rw [show Y = _ from g.scale.2]
  apply Prod.ext
  · funext i
    fin_cases i <;> norm_num [Gauge.hypercharge,Radiation.source,Matrix.trace,Matrix.diag,
      Matrix.diagonal,Fin.sum_univ_succ]
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Gauge.hypercharge,Radiation.source,Matrix.diagonal,hopf]

theorem helicity :
    Radiation.curl A = hopf ∧ Radiation.curl hopf = (2:ℂ) • hopf ∧
    Radiation.div hopf = 0 ∧ Radiation.dot hopf = 0 := by
  refine ⟨?_,?_,?_,?_⟩
  · funext i j
    fin_cases i <;> fin_cases j <;> norm_num [A,hopf,Radiation.curl,Radiation.dx,
      show (1:Fin 3)+2=0 from rfl,show (2:Fin 3)+1=0 from rfl,show (2:Fin 3)+2=1 from rfl]
  · funext i j
    fin_cases i <;> fin_cases j <;> norm_num [hopf,Radiation.curl,Radiation.dx,
      show (1:Fin 3)+2=0 from rfl,show (2:Fin 3)+1=0 from rfl,show (2:Fin 3)+2=1 from rfl]
  · funext i
    fin_cases i <;> norm_num [hopf,Radiation.div,Radiation.dx]
  funext i j
  fin_cases i <;> fin_cases j <;> norm_num [hopf,Radiation.dot,Radiation.dt]

theorem field (g : Gauge.Facts) (r : Radiation.Facts) (F : Radiation.Vector × Radiation.Vector) :
    Radiation.solves (Radiation.source Y) F ↔ F = (0,hopf) := by
  have m : Radiation.solves (Radiation.source Y) (0,hopf) := by
    rw [(source g).2]
    obtain ⟨_,c,d,t⟩ := helicity
    have zeroC : Radiation.curl 0 = 0 := by
      funext i j
      fin_cases i <;> fin_cases j <;> norm_num [Radiation.curl,Radiation.dx,
        show (1:Fin 3)+2=0 from rfl,show (2:Fin 3)+1=0 from rfl,show (2:Fin 3)+2=1 from rfl]
    simp [Radiation.solves,c,d,t,zeroC,show Radiation.dot 0 = 0 by
      funext i j; fin_cases j <;> simp [Radiation.dot,Radiation.dt],
      show Radiation.div 0 = 0 by funext i; fin_cases i <;> simp [Radiation.div,Radiation.dx]]
  obtain ⟨a,b⟩ := (r.current _ _).mp m
  rw [r.current,and_iff_right a,← b]

theorem compressed (g : Gauge.Facts) {z : Pair} (hz : unitPoint z) :
    MaxCurrent.lifted Y z = signed z := by
  have pair : line z + line (Affine.mate z) = 1 := by
    simp only [unitPoint,Fin.sum_univ_two,Complex.star_def] at hz
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [line,Affine.mate] <;>
      first | linear_combination hz | ring
  have r := Physics.Gauge.right z
  have s : constRows * (T z)ᴴ = 1 := by
    simpa using congrArg Matrix.conjTranspose r
  have f : T z * W * (T z)ᴴ = 1 := by rw [W,← Matrix.mul_assoc,r,Matrix.one_mul,s]
  have y : Y = (5:ℂ) • W - (2:ℂ) • (1:Five) := by
    have tr : energy.trace = 21/2 := by norm_num [energy,Matrix.trace,Matrix.diag,Fin.sum_univ_succ]
    rw [Y,tr,g.scale.1]
    module
  rw [MaxCurrent.lifted,y,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_one,f,(g.spectrum hz).evaluation,
    signed,show line (Affine.mate z) = 1-line z from eq_sub_of_add_eq' pair]
  module

def project (z : Pair) (L : RoundGauge.Triple) (i : Fin 3) :=
  I * (L i * line z).trace

def potential (z : Pair) (i : Fin 3) := Radiation.read z (A i)

theorem projection (z : Pair) :
    potential z = project z RoundGauge.spin ∧
    n z = (-2:ℂ) • project z (RoundGauge.magnetic RoundGauge.spin) ∧
    n z = (2:ℂ) • potential z := by
  have mag : RoundGauge.magnetic RoundGauge.spin = RoundGauge.frame (-1/2) := by
    rw [RoundGauge.actual, RoundGauge.curvature]; norm_num
  rw [mag,RoundGauge.actual]
  refine ⟨?_,?_,?_⟩
  case refine_3 =>
    funext i
    fin_cases i <;> norm_num [potential,n,A,hopf,Radiation.read] <;> ring
  all_goals
    funext i
    fin_cases i <;>
    simp only [Pi.smul_apply,project,RoundGauge.frame,Matrix.trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two] <;>
    norm_num [potential,n,A,hopf,Radiation.read,clifford,spinA,spinB,spinC,line] <;>
    ring_nf <;> (try simp [Complex.I_sq]) <;> ring

theorem spin_matrix (z : Pair) :
    I • Affine.triplet (potential z) = (1/2:ℂ) • signed z := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Affine.triplet,potential,A,hopf,Radiation.read,signed,line,Affine.mate,
      clifford,spinA,spinB,spinC] <;>
    ring_nf <;> (try simp [Complex.I_sq]) <;> ring

theorem eigenspaces {z : Pair} (hz : unitPoint z) :
    signed z *ᵥ z = z ∧ signed z *ᵥ Affine.mate z = -Affine.mate z := by
  simp only [unitPoint,Fin.sum_univ_two,Complex.star_def] at hz
  constructor <;> funext i <;> fin_cases i <;>
    simp [signed,line,Affine.mate,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  · linear_combination z 0 * hz
  · linear_combination z 1 * hz
  · linear_combination (starRingEnd ℂ) (z 1) * hz
  · linear_combination -(starRingEnd ℂ) (z 0) * hz

theorem unit_field {z : Pair} (hz : unitPoint z) :
    n z ⬝ᵥ n z = 1 ∧ ∀ i, star (n z i) = n z i := by
  constructor
  · simp only [unitPoint,Fin.sum_univ_two,Complex.star_def] at hz
    simp [n,hopf,Radiation.read,dotProduct,Fin.sum_univ_three]
    ring_nf
    simp only [Complex.I_sq]
    linear_combination (z 0 * (starRingEnd ℂ) (z 0) + z 1 * (starRingEnd ℂ) (z 1) + 1)*hz
  intro i
  fin_cases i <;> simp [n,hopf,Radiation.read] <;> ring

open Physics.Affine Evolution

def up : Spinor := Affine.spin 0 1
def down : Spinor := partner 1
def wave (f : Spinor) (ω t : ℝ) := phase ω t • f
def response (x : FrameBoost.S) := I • triplet (potential (chart x.val))

/-- Minimal coupling in temporal gauge as an equation to test on
polynomial spinors, using the projected potential at every point. -/
def weyl (q : ℂ) (ψ : ℝ → Spinor) (t : ℝ) (x : FrameBoost.S) : Prop :=
  HasDerivAt (fun s => atPoint x (ψ s))
    ((-I) • (atPoint x (dirac (ψ t)) - q • (response x *ᵥ atPoint x (ψ t)))) t

theorem branches (a : Affine.Facts) (x : FrameBoost.S) :
    dirac up = (3/2:ℂ) • up ∧ dirac down = (3/2:ℂ) • down ∧
    atPoint x up = chart x.val ∧ atPoint x down = mate (chart x.val) := by
  refine ⟨a.singlet,?_,?_,?_⟩
  · rw [down,Physics.Affine.partner_action]
    norm_num [Matrix.trace_fin_two]
    module
  · simp [up,a.evaluate]
  · simp [down,a.companion]

private theorem never_zero {z : Pair} (hz : unitPoint z) : z ≠ 0 := by
  rintro rfl
  simp [unitPoint] at hz

private theorem frequency {x : FrameBoost.S} {f : Spinor} (q : ℂ)
    (mode : dirac f = (3/2:ℂ) • f) (nz : atPoint x f ≠ 0)
    (coupling : q • (response x *ᵥ atPoint x f) = (1/2:ℂ) • atPoint x f)
    (ω t : ℝ) :
    weyl q (wave f ω) t x ↔ ω = 1 := by
  have d : HasDerivAt (phase ω) ((-(ω:ℂ) * I) * phase ω t) t := by
    simpa only [mul_one] using mode_derivative ω t 1
  have unit : phase ω t ≠ 0 := Complex.exp_ne_zero _
  have e : atPoint x (dirac (wave f ω t)) - q • (response x *ᵥ atPoint x (wave f ω t))
      = phase ω t • atPoint x f := by
    simp only [wave,map_smul,mode,Matrix.mulVec_smul,smul_comm q (phase ω t),coupling]
    module
  rw [weyl,e]
  simp only [wave,map_smul]
  have h := d.smul_const (atPoint x f)
  constructor
  · intro m
    have r := h.unique m
    rw [smul_smul,smul_left_inj nz,mul_left_inj' unit,neg_mul,neg_inj] at r
    exact_mod_cast (mul_right_cancel₀ Complex.I_ne_zero (r.trans (one_mul I).symm))
  rintro rfl
  simpa [smul_smul] using! h

theorem frequencies (a : Affine.Facts) (x : FrameBoost.S) (ω t : ℝ) :
    (weyl 1 (wave up ω) t x ↔ ω = 1) ∧ (weyl (-1) (wave down ω) t x ↔ ω = 1) := by
  obtain ⟨u,d,p,m⟩ := branches a x
  have hz : unitPoint (chart x.val) := a.unit x
  have nz : mate (chart x.val) ≠ 0 := by
    intro h
    apply never_zero hz
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [mate] at h0 h1
    funext i
    fin_cases i <;> assumption
  obtain ⟨plus,minus⟩ := eigenspaces hz
  constructor
  · apply frequency _ u (p ▸ never_zero hz)
    rw [p,response,spin_matrix,Matrix.smul_mulVec,plus,one_smul]
  · apply frequency _ d (m ▸ nz)
    rw [m,response,spin_matrix,Matrix.smul_mulVec,minus]
    module

def current (x : FrameBoost.S) (ω t : ℝ) :=
  line (atPoint x (wave up ω t)) - line (atPoint x (wave down ω t))

theorem same_current (a : Affine.Facts) (g : Gauge.Facts) (x : FrameBoost.S) (ω t : ℝ) :
    current x ω t = MaxCurrent.lifted Y (chart x.val) := by
  have phase_cancel (v : Pair) : line (phase ω t • v) = line v := by
    have u : phase ω t * star (phase ω t) = 1 := by
      rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_phase]
      norm_num
    ext i j
    simp only [line,Pi.smul_apply,smul_eq_mul,star_mul']
    linear_combination (v i * star (v j))*u
  obtain ⟨_,_,p,m⟩ := branches a x
  rw [current,compressed g (a.unit x),wave,wave,map_smul,map_smul,
    phase_cancel,phase_cancel,p,m,signed]

/-- Compare the projected current before taking the trace or the stress.
This fixes the coefficient in front of the opposite columns. -/
theorem coefficient (a : Affine.Facts) (g : Gauge.Facts) (x : FrameBoost.S) (q : ℂ) (ω t : ℝ) :
    q • current x ω t = MaxCurrent.lifted Y (chart x.val) ↔ q = 1 := by
  rw [same_current a g, compressed g (a.unit x)]
  constructor
  · intro h
    have m := congrArg (fun M : Two => M *ᵥ chart x.val) h
    simp only [Matrix.smul_mulVec,(eigenspaces (z := chart x.val) (a.unit x)).1] at m
    exact (smul_left_inj (never_zero (z := chart x.val) (a.unit x))).mp
      (m.trans (one_smul ℂ (chart x.val)).symm)
  · rintro rfl; exact one_smul _ _

def magnetic (z : Pair) := fun i => (n z i).re

theorem energy_fixed {z : Pair} (hz : unitPoint z) :
    Maxwell.energy 0 (magnetic z) = 1/2 := by
  obtain ⟨m,v⟩ := unit_field hz
  have r (i) : ((magnetic z i):ℂ) = n z i := by
    rw [magnetic,Complex.re_eq_add_conj,← Complex.star_def,v]
    ring
  have one : magnetic z ⬝ᵥ magnetic z = 1 := by
    apply Complex.ofReal_injective
    simp only [dotProduct,Complex.ofReal_sum,Complex.ofReal_mul,r,Complex.ofReal_one]
    exact m
  rw [Maxwell.energy,one,zero_dotProduct,zero_add]

/-- The two antipodal magnetic measurements have the same energy. -/
theorem energy_forgets {z : Pair} (hz : unitPoint z) :
    n (mate z) = -n z ∧ n (mate z) ≠ n z ∧
    Maxwell.energy 0 (magnetic (mate z)) = Maxwell.energy 0 (magnetic z) := by
  have eq : n (mate z) = -n z := by
    funext i
    fin_cases i <;> simp [n,mate,hopf,Radiation.read] <;> ring
  have h : unitPoint (mate z) := by
    simp only [unitPoint,Fin.sum_univ_two] at *
    simp [mate]
    simp only [Complex.star_def] at hz
    linear_combination hz
  refine ⟨eq,?_,by rw [energy_fixed h,energy_fixed hz]⟩
  intro e
  rw [eq] at e
  have vanish : n z = 0 := by
    funext i
    have h' := congrFun e i
    simp only [Pi.neg_apply] at h'
    change n z i = 0
    linear_combination -h'/2
  have use := (unit_field hz).1
  simp [vanish] at use

open FieldTheory.Cartan FieldTheory.Cartan.Contractions
open FieldTheory.Cartan.FieldVacuum (curvature Point)
open Foundation.Root Single

/-- The Einstein response vanishes at each vacuum point. At the
same point the field has positive energy density, so a nonzero
coupling to that density is incompatible with the vacuum geometry. -/
theorem obstruction {Z : AllScales} (geo : GeometryFacts Z) {H : ℝ}
    {p : Patch} (hp : p ∈ (Z.1 H).patches) {x : FieldTheory.Cartan.FieldVacuum.Point}
    (hx : x ∈ p.U) {z : Pair} (hz : unitPoint z) (κ : ℝ) :
    curvatureRicci (curvature p.E p.Γ x) 0 0 -
      scalarCurvature p x / 2 * lorentzMetric 0 0 + 3*H^2 * lorentzMetric 0 0 =
      κ * Maxwell.energy 0 (magnetic z) ↔ κ = 0 := by
  rw [geo.ricci H p hp x hx,geo.scalar H p hp x hx,energy_fixed hz]
  constructor <;> intro h <;> linarith

/-- Conditions at the event x and time t on a charge q, a frequency ω and a field pair F. The
current of the profiles `up` and `down` times q equals the projected hypercharge matrix `Y`, F
solves the radiation problem with source `Y`, and the two profiles at frequency ω satisfy `weyl`
with charges q and −q. For every solution `fromRun` shows that they hold exactly when q = 1, ω is
the energy gap of the five modes and F = (0, `hopf`). -/
def Solution (x : FrameBoost.S) (t : ℝ) (q : ℂ) (ω : ℝ)
    (F : Radiation.Vector × Radiation.Vector) : Prop :=
  q • current x ω t = MaxCurrent.lifted Y (chart x.val) ∧
  Radiation.solves (Radiation.source Y) F ∧
  weyl q (wave up ω) t x ∧ weyl (-q) (wave down ω) t x

universe u v

theorem fromRun {L : Type u} {G : Type v} {S : Consequence L G}
    {y : (ℝ → Trial) × AllScales} (r : Entailment.run S y)
    (x : FrameBoost.S) (t : ℝ) :
    let z := chart x.val
    Y = Matrix.diagonal (fun i => (hypercharge i : ℂ)) ∧
    Radiation.source Y = (0,(2:ℂ) • hopf) ∧
    potential z = project z RoundGauge.spin ∧
    Radiation.curl A = hopf ∧
    n z = (-2:ℂ) • project z (RoundGauge.magnetic RoundGauge.spin) ∧
    Maxwell.energy 0 (magnetic z) = 1/2 ∧
    ∀ q ω F, Solution x t q ω F ↔
      q = 1 ∧ (ω:ℂ) = energy 0 0 - energy 3 3 ∧ F = (0,hopf) := by
  have c : Consequences y.2 := by
    rw [((Physics.determination.entailment S).complete y |>.mp r).2]
    exact Physics.determination.{0,0}.direct.physics _
      ((Physics.determination.{0,0}.direct.answer _).mpr rfl)
  intro z
  have h := source c.gauge
  have p := projection z
  refine ⟨h.1,h.2,p.1,helicity.1,p.2.1,energy_fixed (c.affine.unit x),?_⟩
  intro q ω F
  rw [Solution, coefficient c.affine c.gauge,field c.gauge Physics.determination.{0,0}.radiation]
  apply and_congr_right
  rintro rfl
  have gap : energy 0 0 - energy 3 3 = 1 := by norm_num [energy, Matrix.diagonal]
  rw [(frequencies c.affine x ω t).1,(frequencies c.affine x ω t).2,gap]
  simp [and_comm]

end
end Physics.SpinProjection
