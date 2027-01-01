module

public import Derivations.EventMoments
public import Derivations.NullInverse
import Batteries.Tactic.OpenPrivate
import all Derivations.EventMoments
import all Physics.Cascade.EightCurrent
import all Physics.Cascade.EightGeometry

@[expose] public section

/-! Evolve the two factors of a coefficient hidden from the currents independently. The probes are
the same nine fixed linear functionals as in NullInverse. After evolution the currents may detect
the coefficient. -/
open private Physics.EventMoments.phase_commute Physics.EventMoments.phase_unit from Derivations.EventMoments

open private Physics.EightCurrent.chart_onto from Physics.Cascade.EightCurrent
open private Physics.EightEvent.chart_graph from Physics.Cascade.EightGeometry

namespace Physics.RelativeFlow
noncomputable section
open EightCurrent EightEvent EventMoments FieldTheory.Vacuum.Evolution
open Complex (I)
open scoped Matrix
set_option maxHeartbeats 3500000

def transport (M : Eight) (s t : ℝ) : Eight := phases s * M * (phases t)ᴴ

private theorem factor (u : ℝ) (p : FrameBoost.S) : waves u p = waves 0 p * phases u := by
  ext i j
  rw [phases,Matrix.mul_diagonal]
  simp [waves,phase_zero,mul_comm]

/-- The coefficient transport comes directly from the physical waves at two events. -/
theorem events (M : Eight) (s t : ℝ) (x y : FrameBoost.S) :
    waves s x * M * (waves t y)ᴴ =
    waves 0 x * transport M s t * (waves 0 y)ᴴ := by
  rw [factor s x,factor t y,Matrix.conjTranspose_mul,transport]
  simp only [Matrix.mul_assoc]

private theorem entry (M : Eight) (s t : ℝ) (i j : Fin 8) :
    transport M s t i j = phase (frequency i) s * (phase (-frequency j) t * M i j) := by
  have h : (phases t)ᴴ = Matrix.diagonal (fun j => phase (-frequency j) t) := by
    ext a b
    by_cases e : a = b
    · subst b
      simp [phases,Single.star_phase]
    simp [phases,Matrix.diagonal,e,Ne.symm e]
  rw [transport,h,Matrix.mul_diagonal,phases,Matrix.diagonal_mul]
  ring

private theorem solve (ω : ℝ) (f : ℝ → ℂ)
    (d : ∀ t, HasDerivAt f ((-(ω : ℂ) * I) * f t) t) (s : ℝ) :
    f s = phase ω s * f 0 := by
  have z (u : ℝ) : phase ω u ≠ 0 := Complex.exp_ne_zero _
  have h (u : ℝ) : HasDerivAt (fun v => f v / phase ω v) 0 u := by
    have e : HasDerivAt (phase ω) ((-(ω : ℂ) * I) * phase ω u) u := by
      simpa using mode_derivative ω u 1
    convert (d u).div e (z u) using 1
    ring_nf
  have e := is_const_of_deriv_eq_zero (fun u => (h u).differentiableAt)
    (fun u => (h u).deriv) s 0
  rw [phase_zero,div_one,div_eq_iff (z s),mul_comm] at e
  exact e

/-- One initial matrix suffices for both factors. Even if a competing solution can leave the space
hidden from the currents, it must agree with the original wave transport. The right action has the
opposite signed frequency. -/
theorem transport_iff (M : Eight) (F : ℝ → ℝ → Eight) :
    F = transport M ↔ F 0 0 = M ∧ ∀ s t i j,
      HasDerivAt (fun u => F u t i j) ((-(frequency i : ℂ) * I) * F s t i j) s ∧
      HasDerivAt (fun u => F s u i j) (((frequency j : ℂ) * I) * F s t i j) t := by
  constructor
  · rintro rfl
    refine ⟨?_,?_⟩
    · ext i j
      simp [entry,phase_zero]
    intro s t i j
    simp only [entry]
    refine ⟨mode_derivative _ _ _,?_⟩
    convert (mode_derivative (-frequency j) t (M i j)).const_mul (phase (frequency i) s) using 1
    push_cast
    ring
  rintro ⟨init,d⟩
  funext s t
  ext i j
  have a := solve (frequency i) (fun u => F u t i j) (fun u => (d u t i j).1) s
  have b := solve (-frequency j) (fun u => F 0 u i j)
    (fun u => by simpa using (d 0 u i j).2) t
  rw [entry,a,b,init]

theorem relative (D : Three) (s t : ℝ) :
    transport (K D) s t = phases (s-t) * K D := by
  have h : phases s = phases (s-t) * phases t := by
    unfold phases
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    rw [← phase_add,sub_add_cancel]
  rw [transport,h,Matrix.mul_assoc _ _ (K D),Physics.EventMoments.phase_commute,
    Matrix.mul_assoc,Matrix.mul_assoc,Physics.EventMoments.phase_unit,mul_one]

def upper (u : ℝ) := phase (-5/2) u
def lower (u : ℝ) := phase (-3/2) u

def pairBlock (D : Three) : Eight := fun i j =>
  if i = 3 ∨ i = 4 then K D i j else 0

theorem split (D : Three) (s t : ℝ) :
    transport (K D) s t = upper (s-t) • (K D - pairBlock D) + lower (s-t) • pairBlock D := by
  rw [relative]
  ext i j
  rw [phases,Matrix.diagonal_mul]
  fin_cases i <;> simp [frequency,pairBlock,upper,lower]

/-- How the middle pair alone is decoded by the nine probes. -/
def pairPart (D : Three) : Three :=
  (1/4 : ℂ) • (D.trace • (1 : Three) + (D - Dᵀ))

private theorem pair_read (D : Three) :
    NullData.read (pairBlock D) = NullData.read (K (pairPart D)) := by
  funext a
  let n := NullData.direction a
  have h : (n 0:ℂ)^2 + (n 1:ℂ)^2 + (n 2:ℂ)^2 = 1 := by
    simpa [dotProduct,Fin.sum_univ_three,sq,n] using congrArg Complex.ofReal (NullData.unit a)
  change NullData.sample (pairBlock D) n = NullData.sample (K (pairPart D)) n
  rw [NullData.polynomial]
  simp only [NullData.p,NullData.s,Moments.lost_energy,Moments.lost_momentum,
    Moments.lost_stress]
  norm_num [NullData.sample,graph,NullData.turn,pairBlock,K,low,pairPart,
    Matrix.trace,Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_succ,
    show (1:Fin 3)+2=0 from rfl,show (2:Fin 3)+1=0 from rfl,show (2:Fin 3)+2=1 from rfl]
  linear_combination ((D 0 0 + D 1 1 + D 2 2)/2) * h

def signal (D : Three) (u : ℝ) : Three :=
  NullData.decode (NullData.read (transport (K D) u 0))

theorem decoded (D : Three) (s t : ℝ) :
    NullData.decode (NullData.read (transport (K D) s t)) =
    upper (s-t) • (D - pairPart D) + lower (s-t) • pairPart D := by
  rw [split,map_add,map_smul,map_sub,map_smul,pair_read]
  let A := NullData.read.comp invisibleMap
  change NullData.decode (upper (s-t) • (A D - A (pairPart D)) +
    lower (s-t) • A (pairPart D)) = _
  rw [← map_sub,← map_smul,← map_smul,← map_add]
  exact NullData.inverse _

theorem formula (D : Three) (u : ℝ) :
    signal D u = upper u • (D - pairPart D) + lower u • pairPart D := by
  rw [signal,decoded,sub_zero]

def velocity (D : Three) (u : ℝ) : Three := fun i j =>
  deriv (fun t => signal D t i j) u

private theorem highD (u : ℝ) (a : ℂ) :
    HasDerivAt (fun t => upper t * a) (5/2 * I * (upper u * a)) u := by
  simpa [upper,neg_div] using mode_derivative (-5/2) u a

private theorem lowD (u : ℝ) (a : ℂ) :
    HasDerivAt (fun t => lower t * a) (3/2 * I * (lower u * a)) u := by
  simpa [lower,neg_div] using mode_derivative (-3/2) u a

theorem velocity_eq (D : Three) (u : ℝ) (i j : Fin 3) :
    velocity D u i j =
      5/2 * I * (upper u * (D - pairPart D) i j) +
      3/2 * I * (lower u * pairPart D i j) := by
  simp only [velocity,formula,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  exact ((highD u _).add (lowD u _)).deriv

/-- The two Weyl levels fix the velocity of the signal and give the second-order
equation with acceleration 4i times the velocity plus 15/4 times the signal. -/
theorem dynamics (D : Three) (u : ℝ) (i j : Fin 3) :
    HasDerivAt (fun t => signal D t i j) (velocity D u i j) u ∧
    HasDerivAt (fun t => velocity D t i j)
      (4 * I * velocity D u i j + 15/4 * signal D u i j) u := by
  simp only [velocity_eq,formula,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  have a := highD u ((D - pairPart D) i j)
  have b := lowD u (pairPart D i j)
  refine ⟨a.add b,?_⟩
  convert (a.const_mul (5/2 * I)).add (b.const_mul (3/2 * I)) using 1
  ring_nf
  simp [Complex.I_sq]
  ring

theorem initial (D : Three) :
    signal D 0 = D ∧ velocity D 0 = I • ((5/2 : ℂ) • D - pairPart D) := by
  constructor
  · simp [formula,upper,lower,phase_zero]
  ext i j
  simp [velocity_eq,upper,lower,phase_zero]
  ring

/-- Invert the two distinct exponentials at any lag, including a zero of
the skew gain. The data are the value and derivative of the same readout. -/
def recover (u : ℝ) (Y V : Three) : Three :=
  upper (-u) • ((-I) • V - (3/2 : ℂ) • Y) +
  lower (-u) • (I • V + (5/2 : ℂ) • Y)

private theorem undo (ω u : ℝ) : phase ω (-u) * phase ω u = 1 := by
  rw [← phase_add,neg_add_cancel,phase_zero]

theorem recovery (D : Three) (u : ℝ) :
    recover u (signal D u) (velocity D u) = D := by
  have a : -I • velocity D u - (3/2 : ℂ) • signal D u = upper u • (D - pairPart D) := by
    ext i j
    simp [velocity_eq,formula]
    ring_nf
    simp [Complex.I_sq]
    ring
  have b : I • velocity D u + (5/2 : ℂ) • signal D u = lower u • pairPart D := by
    ext i j
    simp [velocity_eq,formula]
    ring_nf
    simp [Complex.I_sq]
    ring
  rw [recover,a,b,smul_smul,smul_smul,upper,upper,lower,lower,undo,undo,one_smul,
    one_smul,sub_add_cancel]

/-- The three tensor gains for the trace, skew and symmetric trace-free
parts of the three-by-three coefficient. -/
theorem gains (D : Three) (u : ℝ) :
    (signal D u).trace = (upper u + 3 * lower u)/4 * D.trace ∧
    signal D u - (signal D u)ᵀ = ((upper u + lower u)/2) • (D - Dᵀ) ∧
    signal D u + (signal D u)ᵀ - ((2/3 : ℂ) * (signal D u).trace) • (1 : Three) =
      upper u • (D + Dᵀ - ((2/3 : ℂ) * D.trace) • (1 : Three)) := by
  have h : (signal D u).trace = (upper u + 3 * lower u)/4 * D.trace := by
    simp [formula,pairPart,Matrix.trace,Fin.sum_univ_three]
    ring
  refine ⟨h,?_,?_⟩
  · ext i j
    simp [formula,pairPart,Matrix.one_apply,eq_comm (a := i)]
    ring
  rw [h]
  ext i j
  by_cases e : j = i <;> simp [formula,pairPart,e,eq_comm (a := i)] <;> ring

theorem trace_gain_ne (u : ℝ) : (upper u + 3 * lower u)/4 ≠ 0 := by
  apply div_ne_zero _ (by norm_num)
  intro h
  have e := congrArg norm (eq_neg_of_add_eq_zero_left h)
  rw [norm_neg,norm_mul,upper,lower,norm_phase,norm_phase] at e
  norm_num at e

/-- Exactly the skew sector disappears at opposite phases. This is a
statement about the value alone, prior to using the velocity. -/
theorem blind_iff (D : Three) (u : ℝ) :
    signal D u = 0 ↔ D = 0 ∨ (upper u + lower u = 0 ∧ Dᵀ = -D) := by
  constructor
  · intro h
    obtain ⟨tr,sk,sy⟩ := gains D u
    rw [h,Matrix.trace_zero] at tr
    have t := (mul_eq_zero.mp tr.symm).resolve_left (trace_gain_ne u)
    have z : upper u ≠ 0 := Complex.exp_ne_zero _
    simp only [h,Matrix.transpose_zero,Matrix.trace_zero,t,mul_zero,zero_smul,
      add_zero,sub_zero] at sy
    have a := (smul_eq_zero.mp sy.symm).resolve_left z
    have b := eq_neg_of_add_eq_zero_right a
    rw [h,Matrix.transpose_zero,sub_self,b,sub_neg_eq_add] at sk
    rcases smul_eq_zero.mp sk.symm with c | c
    · exact Or.inr ⟨(div_eq_zero_iff.mp c).resolve_right (by norm_num),b⟩
    left
    ext i j
    have q := congrArg (fun M : Three => M i j) c
    simp only [Matrix.add_apply,Matrix.zero_apply] at q ⊢
    linear_combination q / 2
  rintro (rfl|⟨e,b⟩)
  · simp [formula,pairPart]
  have t : D.trace = 0 := by
    have q := congrArg Matrix.trace b
    rw [Matrix.trace_transpose,Matrix.trace_neg] at q
    linear_combination q / 2
  rw [formula,pairPart,t,b,eq_neg_of_add_eq_zero_left e]
  ext i j
  simp
  ring

private theorem ratio (u : ℝ) : upper u = Complex.exp (u * I) * lower u := by
  rw [upper,lower,phase,phase,← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem half_turn (D : Three) : signal D Real.pi = 0 ↔ Dᵀ = -D := by
  rw [blind_iff,ratio,Complex.exp_pi_mul_I,neg_one_mul,neg_add_cancel,eq_self,true_and]
  exact or_iff_right_of_imp (by rintro rfl; simp)

/-- Nine spatially separated measurements. The second time is fixed,
and its known common phase is removed before decoding. -/
def samples (x : FrameBoost.S) (y : Fin 9 → FrameBoost.S) (M : Eight) (u : ℝ) :
    NullData.Data := fun a =>
  lower (Real.pi/2) * ((1 + NullData.turn (NullData.direction a)) *
    (waves u x * M * (waves (Real.pi/2) (y a))ᴴ)).trace

def point (n : NullData.Space) : Gauge.Pair := ![I*n 0, -n 1+I*n 2]

private theorem chart_point (n : NullData.Space) :
    chart I (point n) = NullData.turn n := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [chart,point,NullData.turn] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

private theorem point_unit (a : Fin 9) : Gauge.unitPoint (point (NullData.direction a)) := by
  have h := congrArg Complex.ofReal (NullData.unit a)
  simp [Gauge.unitPoint,point,dotProduct,Fin.sum_univ_two,Fin.sum_univ_three] at h ⊢
  ring_nf
  simp [Complex.I_sq]
  linear_combination h

/-- One fixed pole and nine fixed points suffice for the whole orbit.
The expression on the left uses the original Weyl waves. -/
theorem realization :
    ∃ (x : FrameBoost.S) (y : Fin 9 → FrameBoost.S),
      x ∉ Set.range y ∧ ∀ M u, samples x y M u = NullData.read (transport M u 0) := by
  let d := determination.{0,0}.eightCurrent
  obtain ⟨x,hx⟩ := Physics.EightCurrent.chart_onto Moments.pole
    (by simp [Gauge.unitPoint,Moments.pole,Fin.sum_univ_two])
  choose y hy using fun a => Physics.EightCurrent.chart_onto _ (point_unit a)
  have p : chart 1 Moments.pole = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [chart,Moments.pole]
  have left (u : ℝ) : waves u x = (graph 1)ᴴ * phases u := by
    rw [factor,d.waves,hx,phase_zero,one_smul,Complex.ofReal_zero,zero_mul,
      Complex.exp_zero]
    have h := Physics.EightEvent.chart_graph 1 Moments.pole
    rw [p] at h
    rw [h,Matrix.conjTranspose_conjTranspose]
  have right (a : Fin 9) : (waves (Real.pi/2) (y a))ᴴ =
      star (lower (Real.pi/2)) • graph (NullData.turn (NullData.direction a)) := by
    rw [d.waves,hy,Complex.ofReal_div,Complex.ofReal_ofNat,Complex.exp_pi_div_two_mul_I,
      Matrix.conjTranspose_smul,← Physics.EightEvent.chart_graph,chart_point]
    rfl
  refine ⟨x,y,?_,?_⟩
  · rintro ⟨a,rfl⟩
    rw [hy] at hx
    have h := congrArg (fun z : Gauge.Pair => (z 0).re) hx
    simp [point,Moments.pole] at h
  intro M u
  funext a
  have z : phases 0 = 1 := by ext i j; simp [phases,phase_zero,Matrix.diagonal,Matrix.one_apply]
  have one : lower (Real.pi/2) * star (lower (Real.pi/2)) = 1 := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,lower,norm_phase,
      one_pow,Complex.ofReal_one]
  change samples x y M u a = NullData.sample (transport M u 0) (NullData.direction a)
  rw [samples,left,right,Matrix.mul_smul,Matrix.mul_smul,Matrix.trace_smul,
    smul_eq_mul,← mul_assoc,one,one_mul,NullData.sample,transport,z,
    Matrix.conjTranspose_one,mul_one]
  simp only [Matrix.mul_assoc]

theorem equal_time (D : Three) : signal D (Real.pi/2) = 0 ↔ D = 0 := by
  have n : upper (Real.pi/2) + lower (Real.pi/2) ≠ 0 := by
    rw [ratio,Complex.ofReal_div,Complex.ofReal_ofNat,Complex.exp_pi_div_two_mul_I,← add_one_mul]
    refine mul_ne_zero ?_ (Complex.exp_ne_zero _)
    intro h
    have q := congrArg Complex.re h
    simp at q
  simp [blind_iff,n]

/-- Before any readout, each entry evolves with the signed Dirac
frequency of its row. Moving the two times together has zero generator. -/
theorem generators (D : Three) (s t : ℝ) (i j : Fin 8) :
    let rate := (-(frequency i : ℂ) * I) * transport (K D) s t i j
    HasDerivAt (fun u => transport (K D) u t i j) rate s ∧
    HasDerivAt (fun u => transport (K D) s u i j) (-rate) t ∧
    ∀ h, transport (K D) (s+h) (t+h) = transport (K D) s t := by
  refine ⟨?_,?_,fun h => by rw [relative,relative,add_sub_add_right_eq_sub]⟩
  · simp only [relative,phases,Matrix.diagonal_mul]
    simpa [Function.comp_def] using! (mode_derivative (frequency i) (s-t) (K D i j)).scomp s
      ((hasDerivAt_id' s).sub_const t)
  simp only [relative,phases,Matrix.diagonal_mul]
  simpa [Function.comp_def] using! (mode_derivative (frequency i) (s-t) (K D i j)).scomp t
    ((hasDerivAt_id' t).const_sub s)

open Foundation.Root
universe u v

/-- One set of physical probes works for every difference hidden from the currents. The trace of the
decoded data tracks the signed first energy moment at every event. The argument requires no
Hermiticity, positivity or matter-source law. -/
theorem fromRun {L : Type u} {G : Type v} {S : Consequence L G}
    {y : (ℝ → Trial) × AllScales} (r : Entailment.run S y) :
    ∃ (x : FrameBoost.S) (p : Fin 9 → FrameBoost.S), x ∉ Set.range p ∧
    ∀ M, silent M → ∃! D, M = K D ∧
      let Y := fun a => NullData.decode (samples x p M a)
      Y = signal D ∧ (Y (Real.pi/2) = 0 ↔ M = 0) ∧
      ∀ a, recover a (Y a) (velocity D a) = D ∧
        ∀ t q, (Y a).trace = -(upper a + 3 * lower a)/8 * (timeMatrix M t q).trace := by
  have c : Consequences y.2 := by
    rw [((determination.entailment S).complete y |>.mp r).2]
    exact determination.{0,0}.direct.physics _ ((determination.{0,0}.direct.answer _).mpr rfl)
  let d := determination.{u,v}.eightCurrent
  obtain ⟨x,p,h,e⟩ := realization
  refine ⟨x,p,h,?_⟩
  intro M s
  obtain ⟨D,rfl,unique⟩ := (d.reduction.kernel _).mp ((d.physical _).mp s)
  refine ⟨D,⟨rfl,?_⟩,fun A a => unique A a.1⟩
  simp only [e]
  refine ⟨rfl,?_,fun a => ⟨recovery D a,?_⟩⟩
  · change signal D (Real.pi/2) = 0 ↔ K D = 0
    have z : K 0 = 0 := map_zero invisibleMap
    rw [equal_time,← z,d.injectiveK.eq_iff]
  intro t q
  change (signal D a).trace = _
  rw [(gains D a).1,(constant c.affine d s t q).1,(Moments.balance d _ s).1,
    Moments.lost_energy]
  ring

end
end Physics.RelativeFlow
