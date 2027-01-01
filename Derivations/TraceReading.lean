module

public import Derivations.MatterDuality
import Batteries.Tactic.OpenPrivate
import all Derivations.TraceResponse
import all Derivations.MatterDuality
import all Physics.Cascade.Equations

@[expose] public section

/-! Recover the trace using the timelike comparison in Meeting.sample. All pointwise identities
precede restriction to the local solutions in the table. The energy of the recovered block and the
trace of the geometric response are distinct real numbers. -/
open private Physics.TraceResponse.shift Physics.TraceResponse.sym from Derivations.TraceResponse
open private Physics.MatterDuality.symm Physics.MatterDuality.sub from Derivations.MatterDuality
open private Physics.brackets_iff Physics.scalar_live from Physics.Cascade.Equations

namespace Physics.TraceReading
noncomputable section
open TraceResponse MatterDuality
open FieldTheory.Cartan FieldTheory.Cartan.Contractions
open FieldTheory.Cartan.FieldVacuum (curvature Point)
open Foundation.Root Single
set_option maxHeartbeats 1800000

/-- Only the first three antipodal pairs contribute to the energy. -/
def energy (u : NullData.Data) : ℝ :=
  ((u 0 + u 1 + u 2 + u 3 + u 4 + u 5).re) / 8

theorem block (R : Curvature) :
    (Moments.energy (recover R)).re = energy (data R) := by
  rw [recover,Moments.lost_energy]
  norm_num [NullData.decode,Matrix.trace,Fin.sum_univ_three,energy,
    Complex.div_re,Complex.normSq_apply]
  ring

/-- No curvature symmetries or equations of motion are required. -/
theorem scalar (R : Curvature) :
    tr (curvatureRicci R) = 4 * (energy (data R) - curvatureRicci R 0 0) := by
  generalize h : curvatureRicci R = T
  unfold data
  rw [h]
  norm_num [energy,tr,Fin.sum_univ_succ,sign,NullData.flux,NullData.ray,NullData.direction]
  ring

theorem response_trace (H : ℝ) (R : Curvature) :
    tr (response H R) = 12 * H^2 - tr (curvatureRicci R) := by
  have shape : response H R = fun i j => curvatureRicci R i j -
      (tr (curvatureRicci R)/2 - 3*H^2)*lorentzMetric i j := by
    funext i j
    unfold response reverseTrace
    ring
  rw [shape,Physics.TraceResponse.shift]
  ring

/-- The trace of the oriented coframe volume gives an independent
check of the sign and the factor of two. -/
theorem volume {R : Curvature} (l : SkewLeft R) (r : SkewRight R) :
    (∑ a, qVolume R a a) = -2 * tr (curvatureRicci R) := by
  simp only [q_is_trace_reversal R l r,traceReverse,ite_true,mixedRicci,tr,
    Fin.sum_univ_four]
  ring

/-- Before restricting to local solutions, the nine entries and the timelike measurement determine
the entire response, even for nonzero trace. -/
theorem complete (H : ℝ) {R K : Curvature} (r : Algebraic R) (k : Algebraic K) :
    response H R = response H K ↔
      recover R = recover K ∧ curvatureRicci R 0 0 = curvatureRicci K 0 0 := by
  have d := determination.{0,0}.eightCurrent
  have diff : curvatureRicci (R-K) = curvatureRicci R - curvatureRicci K := by
    funext i j
    simp only [curvatureRicci,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
  rw [same,diff,sub_eq_zero,← same_source d r k,equivalent d r k]
  constructor
  · intro h
    exact ⟨by funext a; rw [data,data,h],by rw [h]⟩
  rintro ⟨h,e⟩
  have s : tr (curvatureRicci R) = tr (curvatureRicci K) := by rw [scalar,scalar K,h,e]
  simp only [data,funext_iff,Complex.ofReal_inj] at h
  funext i j
  have p := (NullData.residual d (Physics.MatterDuality.symm r)
    (Physics.MatterDuality.symm k)).mp h i j
  simpa [s,sub_eq_zero] using p

/-- At fixed H, every real response trace occurs among algebraic
curvatures with the given recovered block. -/
theorem arbitrary (H : ℝ) {R : Curvature} (r : Algebraic R) (τ : ℝ) :
    ∃ K : Curvature, Algebraic K ∧ recover K = recover R ∧ tr (response H K) = τ := by
  let c := (τ - tr (response H R))/4
  let S : Tensor := fun i j => c/3 * lorentzMetric i j
  have h : Algebraic (lift S) :=
    algebraic fun i j => by unfold S; rw [Physics.TraceResponse.sym i j]
  have t : tr S = 4*c/3 := by
    norm_num [tr,S,Fin.sum_univ_four,sign,lorentzMetric,FieldTheory.Cartan.lorentzSign]
    ring
  have e : curvatureRicci (R - lift S) =
      fun i j => curvatureRicci R i j - c * lorentzMetric i j := by
    funext i j
    have u : curvatureRicci (R - lift S) i j =
        curvatureRicci R i j - curvatureRicci (lift S) i j := by
      simp only [curvatureRicci,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
    rw [u,ricci,t]
    unfold S
    ring
  refine ⟨R - lift S,Physics.MatterDuality.sub r h,?_,?_⟩
  · have sameData : data (R-lift S) = data R := by
      funext a
      rw [data,data,e,NullData.blind _ _ (NullData.unit a)]
    rw [recover,recover,sameData]
  rw [response_trace,e,Physics.TraceResponse.shift]
  unfold c
  rw [response_trace]
  ring

/-- The comparison itself, before any vacuum equation or regularity. The coefficient a of the
displacement commutator fixes Ricci₀₀ = 3a. The diagonal of the reconstructed block hidden from the
currents supplies the rest. -/
theorem sample {p : Patch} {x : Point} {C : Cov} {k : ℝ} {q : ℝ × Planes}
    (hc : C ∈ Observables.massiveCovariances 5) (s : Meeting.sample p x C k q) :
    let R := curvature p.E p.Γ x
    scalarCurvature p x = 4 * (Moments.energy (recover R)).re - 12*q.1 ∧
    tr (response k R) = -4 * (Moments.energy (recover R)).re := by
  have a := (Physics.bracket_iff k C hc q.1).mp s.2.1
  let R := curvature p.E p.Γ x
  change tr (curvatureRicci R) = _ ∧ tr (response k R) = _
  rw [response_trace,scalar,block,a,show curvatureRicci R 0 0 = -3*k^2 from s.1]
  constructor <;> ring

universe u v
variable {L : Type u} {G : Type v} {S : Consequence L G} {y : (ℝ → Trial) × AllScales}

private theorem base (r : Entailment.run S y) : Consequences y.2 := by
  rw [((determination.entailment S).complete y |>.mp r).2]
  exact determination.{0,0}.direct.physics _ ((determination.{0,0}.direct.answer _).mpr rfl)

/-- One comparison with each scalar field correlation recovers the scalar curvature directly,
without an independent trace or Einstein equation. -/
theorem fromRun (r : Entailment.run S y) (H : ℝ)
    {p : Patch} (hp : p ∈ (y.2.1 H).patches) {x : Point} (hx : x ∈ p.U)
    {C : Cov} (hc : C ∈ (y.2.1 H).scalars) :
    let R := curvature p.E p.Γ x
    ∃! a : ℝ, measuredBracket H C a ∧
      scalarCurvature p x = -12*a ∧ tr (response H R) = 0 := by
  have b := base r
  have ok : C ∈ Observables.massiveCovariances 5 := by
    rw [((determination.entailment S).complete y |>.mp r).2] at hc
    exact hc
  let q := ((y.2.1 H).coefficient,(y.2.1 H).planes)
  have bracket : brackets H (y.2.1 H).pair (y.2.1 H).scalars q := by
    unfold q
    rw [((determination.entailment S).complete y |>.mp r).2]
    exact (Physics.brackets_iff H _).mpr rfl
  have s := (b.meeting H p hp x hx C hc H q).mpr ⟨rfl,bracket⟩
  have m := sample ok s
  have z := ((MatterDuality.retained r H p).mp hp).2.2 x hx
  simp [block,z.1,energy] at m
  refine ⟨q.1,⟨s.2.1,?_,m.2⟩,fun a ha => ?_⟩
  · linarith [m.1]
  exact ((Physics.bracket_iff H C ok a).mp ha.1).trans
    ((Physics.bracket_iff H C ok q.1).mp s.2.1).symm

/-- One scalar field correlation suffices to replace the scalar curvature condition in the local
vacuum equations by the original comparison with a scalar representation. Fixing k to H also works
at scale zero. -/
theorem retained (r : Entailment.run S y) (H : ℝ) (p : Patch) :
    p ∈ (y.2.1 H).patches ↔ regular p ∧ Set.EqOn p.Γ (FieldVacuum.levi p.E) p.U ∧
      ∃ C ∈ (y.2.1 H).scalars, ∀ x ∈ p.U, data (curvature p.E p.Γ x) = 0 ∧
        Meeting.sample p x C H ((y.2.1 H).coefficient,(y.2.1 H).planes) := by
  have law := ((determination.entailment S).complete y |>.mp r).2
  constructor
  · intro hp
    have b := base r
    obtain ⟨g,l,z⟩ := (MatterDuality.retained r H p).mp hp
    obtain ⟨C,hc⟩ := show (y.2.1 H).scalars.Nonempty by rw [law]; exact Physics.scalar_live
    refine ⟨g,l,C,hc,fun x hx => ⟨(z x hx).1,?_⟩⟩
    apply (b.meeting H p hp x hx C hc H _).mpr
    rw [law]
    exact ⟨rfl,(Physics.brackets_iff H _).mpr rfl⟩
  rintro ⟨g,l,C,hc,z⟩
  refine (MatterDuality.retained r H p).mpr ⟨g,l,fun x hx => ⟨(z x hx).1,?_⟩⟩
  obtain ⟨noData,s⟩ := z x hx
  rw [law] at hc s
  have m := (sample hc s).1
  simp [block,noData,energy,determinedLaw,atScale] at m
  linarith

open FieldTheory.Cartan.RawRestrictions FieldTheory.Cartan.FourDimensions

/-- On a regular local geometry with its Levi-Civita connection, the vector row
of any admissible response determines the response trace. Its normalization comes
from the response itself. The formula holds both on and off the vacuum set. -/
theorem original {H : ℝ} {B : RawBiv} {V : RawVec} (ad : Admissible H B V)
    {p : Patch} (reg : regular p) (conn : Set.EqOn p.Γ (FieldVacuum.levi p.E) p.U)
    {x : Point} (hx : x ∈ p.U) :
    let R := curvature p.E p.Γ x
    let Q := (originalVolumes B V (FieldVacuum.torsion p.E p.Γ x) R).2
    Gravity.gain V ≠ 0 ∧ (∑ i, Q i i) / Gravity.gain V = tr (response H R) := by
  obtain ⟨nz,e⟩ := Gravity.sourced_iff ad reg (Gravity.einsteinTensor p H)
  have v := e.mpr ⟨conn,fun _ _ _ _ => rfl⟩ x hx
  refine ⟨nz,?_⟩
  rw [v,response_trace,div_eq_iff nz]
  simp only [Gravity.einsteinTensor,ite_true,Fin.sum_univ_four,scalarCurvature,mixedRicci,tr]
  ring

/-- Data held fixed across scales, even when sampled at a spacetime point. -/
def narrow (z : AllScales) (H : ℝ) (R : Curvature) :=
  ((z.1 H).labels,(z.1 H).pair,(z.1 H).planes,(z.1 H).scalars,
    (z.1 H).report,z.2 H,recover R)

/-- As the scale varies, and the displacement coefficient with it, the scalar curvature takes every
nonnegative value while these data stay fixed at the sampled points: the block hidden from the
currents, the CAR flow, thermal family, scalar field correlations, plane table and report. -/
theorem range (r : Entailment.run S y) (s : ℝ) :
    0 ≤ s ↔ ∃ H : ℝ, ∃ p ∈ (y.2.1 H).patches, ∃ x ∈ p.U,
      narrow y.2 H (curvature p.E p.Γ x) = narrow y.2 0 0 ∧ scalarCurvature p x = s := by
  have b := base r
  constructor
  · intro h
    let H := Real.sqrt (s/12)
    obtain ⟨p,hp,_⟩ := b.geometry.curved H
    obtain ⟨g,_,z⟩ := (MatterDuality.retained r H p).mp hp
    obtain ⟨x,hx⟩ := g.2.1
    refine ⟨H,p,hp,x,hx,?_,?_⟩
    · have zero : data 0 = 0 := by funext a; simp [data,NullData.flux,curvatureRicci]
      unfold narrow recover
      rw [(z x hx).1,zero,((determination.entailment S).complete y |>.mp r).2]
      rfl
    rw [(z x hx).2]
    unfold H
    rw [Real.sq_sqrt (by positivity)]
    ring
  rintro ⟨H,p,hp,x,hx,_,rfl⟩
  rw [b.geometry.scalar H p hp x hx]
  positivity

end
end Physics.TraceReading
