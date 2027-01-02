module

public import Limits.FibreDynamics
import Batteries.Tactic.OpenPrivate
import all Physics.Cascade.Equations

@[expose] public section

/-! The displacement relation on a moving frame uses every ordered
plane. The comparison scale and clock vary independently. -/
open private Physics.brackets_iff Physics.scalar_live from Physics.Cascade.Equations

namespace Physics.FrameMeeting
noncomputable section
open Foundation.Root GravityFlow FrameTrace EightCurrent
open FieldTheory.Vacuum.WeylBasis FieldTheory.Cartan FieldTheory.Cartan.Contractions
open FieldTheory.Cartan.FieldVacuum
open Single (Cov)
set_option maxHeartbeats 1700000
universe u v
variable {L : Type u} {G : Type v} {S : Consequence L G} {y : (ℝ → Trial) × AllScales}
    {i j : Mode}

private theorem base (r : Entailment.run S y) : Consequences y.2 := by
  rw [((determination.entailment S).complete y |>.mp r).2]
  exact determination.{0,0}.direct.physics _ ((determination.{0,0}.direct.answer _).mpr rfl)

def testAt (z : AllScales) (i j : Mode) (H k : ℝ) (p : Point) :=
  ∀ C ∈ (z.1 k).scalars, Meeting.sample (ExpandingCylinder.patch (rate i j H)) p C k
    ((z.1 k).coefficient,(z.1 k).planes)

theorem pointwise (r : Entailment.run S y) (h : ℝ) (d : Adjacent i j) (H k : ℝ) (p : Point) :
    testAt y.2 i j H k p ↔ k^2 = H^2*(1-probability y.2 h i j H (p 0)^2) := by
  have b := base r
  let R := curvature (ExpandingCylinder.E (rate i j H)) (levi (ExpandingCylinder.E (rate i j H))) p
  have e : curvatureRicci R 0 0 = -3 * (H^2*(1-probability y.2 h i j H (p 0)^2)) := by
    have s := ExpandingCylinder.ricci (rate i j H) p 0 0
    change sign 0 * curvatureRicci R 0 0 = _ at s
    simp only [sign,ite_true,neg_mul,one_mul,ExpandingCylinder.acceleration,ExpandingCylinder.rate,
      ExpandingCylinder.h] at s
    rw [measured r h d,← neg_neg (curvatureRicci R 0 0),s]
    rcases d with a|a <;> rw [rate,a] <;> ring
  constructor
  · intro t
    obtain ⟨C,hc⟩ := show (y.2.1 k).scalars.Nonempty by
      rw [((determination.entailment S).complete y |>.mp r).2]
      exact Physics.scalar_live
    have w : curvatureRicci R 0 0 = -3*k^2 := (t C hc).1
    linarith
  intro hk C hc
  obtain ⟨v,hv,_⟩ := b.geometry.curved k
  obtain ⟨g,_,_⟩ := (MatterDuality.retained r k v).mp hv
  obtain ⟨x,hx⟩ := g.2.1
  let q := ((y.2.1 k).coefficient,(y.2.1 k).planes)
  have w : brackets k (y.2.1 k).pair (y.2.1 k).scalars q := by
    unfold q
    rw [((determination.entailment S).complete y |>.mp r).2]
    exact (Physics.brackets_iff k _).mpr rfl
  exact ⟨e.trans (by rw [hk]), ((b.meeting k v hv x hx C hc k q).mpr ⟨rfl,w⟩).2⟩

/-- A single scale must work over the whole chart. -/
theorem global (r : Entailment.run S y) (h : ℝ) (d : Adjacent i j) (H k : ℝ) :
    (∀ p, testAt y.2 i j H k p) ↔ H = 0 ∧ k = 0 := by
  simp only [pointwise r h d]
  constructor
  · intro a
    let q := probability y.2 h i j H
    have e : (fun t => H^2*(1-q t^2)) = fun _ => k^2 :=
      funext fun t => (a (fun _ => t)).symm
    obtain ⟨lo,hi,dq⟩ := logistic r h d H 0
    have w := ((dq.pow 2).const_sub 1).const_mul (H^2)
    change HasDerivAt (fun t => H^2*(1-q t^2)) _ 0 at w
    rw [e] at w
    have f := w.unique (hasDerivAt_const (0:ℝ) (k^2))
    have hz : H = 0 := by
      by_contra n
      have nz : rate i j H ≠ 0 := by rcases d with s|s <;> simp [rate,s,n]
      simp [n,nz,lo.ne',sub_ne_zero.mpr hi.ne'] at f
    have z := a 0
    rw [hz] at z
    exact ⟨hz,by nlinarith⟩
  rintro ⟨rfl,rfl⟩
  simp

/-- At zero clock the response trace is −3. The original comparison holds on the frame, which
does not solve Einstein’s vacuum equations at scale zero. -/
theorem nonvacuum (r : Entailment.run S y) (h : ℝ) (d : Adjacent i j) (p : Point) :
    let v := ExpandingCylinder.patch (rate i j 0)
    let R := curvature v.E v.Γ p
    testAt y.2 i j 0 0 p ∧ scalarCurvature v p = 3 ∧
      TraceResponse.tr (TraceResponse.response 0 R) = -3 ∧
      v ∉ (y.2.1 0).patches := by
  have e := ((FrameTrace.projected r h d 0 0).2 p).2.2
  rw [measured r h d,ExpandingCylinder.u,inv_pow,ExpandingCylinder.radius_sq] at e
  have w : rate i j 0 = 0 := by simp [rate]
  have f : scalarCurvature (ExpandingCylinder.patch (rate i j 0)) p = 3 := by
    rw [e,w]; norm_num [τ]
  refine ⟨(global r h d 0 0).mpr ⟨rfl,rfl⟩ p,f,?_,?_⟩
  · rw [TraceReading.response_trace]
    change 12*(0:ℝ)^2 - scalarCurvature _ p = -3
    rw [f]
    norm_num
  intro hv
  have z := (base r).geometry.scalar 0 _ hv p (Set.mem_univ _)
  linarith

private theorem light (m : ℝ) (p : Point) (a : Fin 9) :
    let v := ExpandingCylinder.patch m
    MatterDuality.data (curvature v.E v.Γ p) a =
      ((2*(ExpandingCylinder.sectional m (p 0)-ExpandingCylinder.acceleration m (p 0)):ℝ):ℂ) := by
  let v := ExpandingCylinder.patch m
  let R := curvature v.E v.Γ p
  have c (i j : Idx) : curvatureRicci R i j =
      if i = j then (if i = 0 then -3 * ExpandingCylinder.acceleration m (p 0)
      else ExpandingCylinder.acceleration m (p 0)+2*ExpandingCylinder.sectional m (p 0)) else 0 := by
    have f := ExpandingCylinder.ricci m p i j
    change sign i * curvatureRicci R i j = _ at f
    unfold sign at f
    split_ifs at f ⊢ <;> linarith
  have h := NullData.unit a
  simp only [dotProduct,Fin.sum_univ_three] at h
  change (NullData.flux (curvatureRicci R) (NullData.direction a):ℂ) = _
  apply congrArg Complex.ofReal
  norm_num [NullData.flux,NullData.ray,Fin.sum_univ_succ,c]
  linear_combination (ExpandingCylinder.acceleration m (p 0)+2*ExpandingCylinder.sectional m (p 0))*h

/-- The singlet amplitude comes from the transition probability. It is
computed for arbitrary clocks, before any compatibility is used. -/
theorem coefficient (r : Entailment.run S y) (h : ℝ) (d : Adjacent i j)
    (H k : ℝ) (p : Point) :
    let v := ExpandingCylinder.patch (rate i j H)
    let z := probability y.2 h i j H (p 0)
    MatterDuality.recover (curvature v.E v.Γ p) = K ((-(W H k z : ℂ)/4) • (1:Three)) := by
  have e : ExpandingCylinder.sectional (rate i j H) (p 0) -
      ExpandingCylinder.acceleration (rate i j H) (p 0) =
      W H k (probability y.2 h i j H (p 0)) := by
    rw [measured r h d]
    unfold W τ ExpandingCylinder.acceleration ExpandingCylinder.sectional
      ExpandingCylinder.rate ExpandingCylinder.h
    rcases d with a|a <;> rw [rate,a] <;> ring
  dsimp only [MatterDuality.recover]
  congr 1
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [NullData.decode,light,e,Matrix.one_apply] <;> ring

theorem amplitude (r : Entailment.run S y) (h : ℝ) (d : Adjacent i j) (H k t : ℝ) :
    let q := probability y.2 h i j H
    HasDerivAt (fun u => W H k (q u))
      ((1-2*H^2+4*H^2*q t)*(-rate i j H * q t * (1-q t))) t := by
  have dq := (logistic r h d H t).2.2
  have dt := (dq.const_mul (6*(2*H^2-1))).const_add (12*(k^2-H^2))
  dsimp only [W,τ]
  convert (dq.pow 2).sub (((dt.sub_const (12*(k^2-H^2))).mul (dq.const_sub 1)).div_const 6) using 1
  ring

def Result (z : AllScales) (h : ℝ) :=
  ∃ i j, Adjacent i j ∧
    (∀ H k, (∀ p, testAt z i j H k p) ↔ H = 0 ∧ k = 0) ∧
    let v := ExpandingCylinder.patch (rate i j 0)
    Projects (probability z h i j 0) v ∧ v ∉ (z.1 0).patches ∧
    ∀ p, let R := curvature v.E v.Γ p
         scalarCurvature v p = 3 ∧ TraceResponse.tr (TraceResponse.response 0 R) = -3 ∧
         MatterDuality.recover R = K ((-1/8:ℂ) • (1:Three))

theorem fromRun (r : Entailment.run S y) (h : ℝ) : Result y.2 h := by
  obtain ⟨_,_,_,i,j,w,_⟩ := GravityFlow.fromRun r h
  have d : Adjacent i j := Or.inl (w.trans BeatMass.visible_eq)
  refine ⟨i,j,d,global r h d,frame r h d 0,(nonvacuum r h d 0).2.2.2,fun p => ?_⟩
  obtain ⟨_,a,b,_⟩ := nonvacuum r h d p
  refine ⟨a,b,?_⟩
  rw [coefficient r h d 0 0 p,measured r h d,ExpandingCylinder.u,inv_pow,ExpandingCylinder.radius_sq]
  norm_num [rate,W,τ]

end
end Physics.FrameMeeting
