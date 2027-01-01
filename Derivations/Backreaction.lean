module

public import Derivations.FixedLambda
public import Derivations.HiddenResponse
public import Derivations.EventMoments
import Batteries.Tactic.OpenPrivate
import all Derivations.FixedLambda

@[expose] public section

open private Physics.FixedLambda.einstein_diff Physics.FixedLambda.scalar_diff
  from Derivations.FixedLambda
open private Physics.PatchConnection.ofPatch from Derivations.PatchConnection
namespace Physics.Backreaction
noncomputable section
open EightCurrent MatterDuality TraceResponse FixedLambda Foundation.Root NullData
open FieldTheory.Cartan FieldTheory.Cartan.Contractions
open FieldTheory.Cartan.FieldVacuum (curvature Point levi)
open scoped Matrix
set_option maxHeartbeats 1600000
universe u v

private theorem facts : EightCurrent.Facts := determination.{0,0}.eightCurrent

private theorem scaled (k : ℝ) {M : Eight} {T : Tensor} (t : Physics.Stress.Reads M T) :
    TraceResponse.Stress fun i j => k * T i j := by
  have w := Physics.Stress.necessary facts t
  refine ⟨fun i j => congrArg _ (w.1 i j),?_⟩
  norm_num [tr,Fin.sum_univ_four,sign]
  linear_combination k * w.2

private theorem same (k : ℝ) {R : Curvature} (r : Algebraic R) {M : Eight} {T : Tensor}
    (t : Physics.Stress.Reads M T) :
    recover R = (k:ℂ) • M ↔ remove (curvatureRicci R) = fun i j => k * T i j := by
  have a := MatterDuality.inverse facts r
  obtain ⟨D,e,_⟩ := (facts.reduction.kernel _).mp ((facts.physical _).mp t.1)
  have s : silent ((k:ℂ) • M) := by
    rw [e,show (k:ℂ) • K D = K ((k:ℂ) • D) from (map_smul invisibleMap (k:ℂ) D).symm]
    exact Physics.Stress.hidden facts _
  have f : TraceResponse.Stress (remove (curvatureRicci R)) := by simpa using scaled 1 a.2.1
  rw [eq_comm,← a.2.2.2 _ s,← separate facts f (scaled k t),← a.2.2.1,funext_iff]
  refine forall_congr' fun i => ?_
  rw [show read (recover R) i = _ from light facts a.2.1 _,map_smul,Pi.smul_apply,smul_eq_mul,
    show read M i = _ from light facts t _,← Complex.ofReal_mul,Complex.ofReal_inj,eq_comm]
  simp only [flux,Finset.mul_sum,mul_left_comm]

theorem vacuum (H : ℝ) {R : Curvature} (r : Algebraic R) :
    (∀ i j, curvatureRicci R i j = 3*H^2*lorentzMetric i j) ↔
      recover R = 0 ∧ tr (curvatureRicci R) = 12*H^2 := by
  have z : recover R = 0 ↔ ∀ i j, remove (curvatureRicci R) i j = 0 := by
    simpa [funext_iff] using same 0 r (MatterDuality.inverse facts r).2.1
  rw [z]
  refine ⟨fun h => ?_,fun ⟨h,t⟩ i j => ?_⟩
  · have t : tr (curvatureRicci R) = 12*H^2 := by
      norm_num [tr,Fin.sum_univ_four,sign,h,lorentzMetric,FieldTheory.Cartan.lorentzSign]; ring
    exact ⟨fun i j => by rw [remove,t,h]; ring,t⟩
  · have a := h i j
    rw [remove,t] at a
    linarith

theorem tenth (H : ℝ) (R : Curvature) (T : Tensor) :
    response H R = T ↔ remove (curvatureRicci R) = remove T ∧
      tr (curvatureRicci R) = 12*H^2 - tr T := by
  constructor
  · rintro rfl
    have t := TraceReading.response_trace H R
    exact ⟨by funext i j; simp only [remove,t,response,reverseTrace]; ring,by rw [t]; ring⟩
  · rintro ⟨h,t⟩
    funext i j
    have a := congrFun (congrFun h i) j
    simp only [remove,response,reverseTrace,t] at a ⊢
    linear_combination a

theorem sourced (H k : ℝ) {R : Curvature} (r : Algebraic R)
    {M : Eight} {T : Tensor} (t : Physics.Stress.Reads M T) :
    response H R = (fun i j => k * T i j) ↔
      recover R = (k:ℂ) • M ∧ tr (curvatureRicci R) = 12*H^2 := by
  have z := (scaled k t).2
  have f : remove (fun i j => k * T i j) = fun i j => k * T i j := by funext i j; simp [remove,z]
  rw [tenth,z,f,sub_zero,same k r t]

theorem onto {M : Eight} (h : Mᴴ = M) (s : silent M) (c : ℝ) :
    ∃ R : Curvature, Algebraic R ∧ recover R = M ∧ tr (curvatureRicci R) = c := by
  obtain ⟨T,t,_⟩ := Physics.Stress.real_slice facts M h s
  obtain ⟨a,e,_⟩ := HiddenResponse.section_of 0 t
  obtain ⟨R,r,f,g⟩ := TraceReading.arbitrary 0 a (-c)
  rw [TraceReading.response_trace] at g
  exact ⟨R,r,f.trans e,by linarith⟩

theorem coupled {v : Single.Patch} (s : Smooth v) (k : ℝ) {M : Point → Eight} {T : Point → Tensor}
    (read : ∀ x ∈ v.U, Physics.Stress.Reads (M x) (T x)) :
    let source := fun x i j => sign i * (k * T x i j)
    (∃ c : ℝ, Sourced v (fun _ => c) source) ↔
      (∀ x ∈ v.U, recover (curvature v.E v.Γ x) = (k:ℂ) • M x) ∧
        ∀ x ∈ v.U, ∀ j, ExpandingCylinder.divergence v source x j = 0 := by
  intro source
  let l := fun x => scalarCurvature v x / 4
  have hidden : (∀ x ∈ v.U, recover (curvature v.E v.Γ x) = (k:ℂ) • M x) ↔ Sourced v l source :=
    forall₂_congr fun x hx => by
      simp only [same k (Physics.PatchConnection.ofPatch s.reg s.levi hx) (read x hx),funext_iff]
      refine forall₂_congr fun i j => ?_
      have g : sign i * lorentzMetric i j = if i = j then 1 else 0 := by
        unfold lorentzMetric sign FieldTheory.Cartan.lorentzSign; split_ifs <;> norm_num
      have f : Gravity.einsteinTensor v 0 x i j + (if i = j then scalarCurvature v x / 4 else 0) =
          sign i * remove (curvatureRicci (curvature v.E v.Γ x)) i j := by
        rw [remove,show tr (curvatureRicci (curvature v.E v.Γ x)) = scalarCurvature v x from rfl,
          mul_sub,mul_left_comm,g,Gravity.einsteinTensor,mixedRicci]
        split <;> ring
      have n : sign i ≠ 0 := by fin_cases i <;> norm_num [sign]
      exact (mul_right_injective₀ n).eq_iff.symm.trans (by rw [← f])
  have key (so : Sourced v l source) := matter s so fun x hx i j => by
    refine DifferentiableAt.congr_of_eventuallyEq ((Physics.FixedLambda.einstein_diff s.reg hx
      (s.limit x hx) s.levi i j).fun_add (g := fun y => if i = j then l y else 0) ?_)
      (Filter.mem_of_superset (s.reg.1.mem_nhds hx) fun y hy => (so y hy i j).symm)
    split
    · have d := (Physics.FixedLambda.scalar_diff s.reg hx (s.limit x hx) s.levi).const_mul (-1/2)
      exact d.congr_of_eventuallyEq (.of_forall fun y => by simp only [l]; ring)
    · exact differentiableAt_const _
  rw [hidden]
  constructor
  · rintro ⟨c,h⟩
    have cs (x) (hx : x ∈ v.U) : l x = c := by
      have a : ∑ i, source x i i = 0 := (scaled k (read x hx)).2
      simp only [← h x hx,Gravity.einsteinTensor,ite_true,Fin.sum_univ_four] at a
      simp only [l,scalarCurvature,Fin.sum_univ_four] at a ⊢
      linarith
    have so : Sourced v l source := fun x hx i j => by rw [cs x hx]; exact h x hx i j
    exact ⟨so,(key so).mp ⟨c,cs⟩⟩
  · rintro ⟨so,z⟩
    obtain ⟨c,e⟩ := (key so).mpr z
    exact ⟨c,fun x hx i j => by rw [← e x hx]; exact so x hx i j⟩

theorem table {L : Type u} {G : Type v} {S : Consequence L G}
    {y : (ℝ → Trial) × AllScales} (r : Entailment.run S y) (H : ℝ) (p : Single.Patch) :
    p ∈ (y.2.1 H).patches ↔ Single.regular p ∧ Set.EqOn p.Γ (levi p.E) p.U ∧ ∀ x ∈ p.U,
      recover (curvature p.E p.Γ x) = 0 ∧ scalarCurvature p x = 12*H^2 := by
  rw [((determination.entailment S).complete y |>.mp r).2]
  refine and_congr_right fun g => and_congr_right fun l => forall₂_congr fun x hx => ?_
  refine Iff.trans ?_ (vacuum H (Physics.PatchConnection.ofPatch g l hx))
  rw [FieldVacuum.curvature_congr p.E g.1 l hx]
  simp only [Single.tangent_metric,neg_mul_neg]

def slow : Eight := Matrix.diagonal ![0,0,0,1,1,0,0,0] - (1/4:ℂ) • 1

def pressure : Tensor := fun i j => if i = j then (if i = 0 then 3/2 else 1/2) else 0

theorem reads_slow : Physics.Stress.Reads slow pressure := by
  rw [show slow = K (Physics.Stress.encode pressure) by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [slow,K,low,Physics.Stress.encode,Physics.Stress.cross,
      Physics.Stress.flow,Physics.Stress.spatial,pressure,Matrix.trace,Matrix.diagonal,
      Fin.sum_univ_succ,Matrix.one_apply]]
  exact Physics.Stress.decode facts _ (fun i j => by fin_cases i <;> fin_cases j <;> rfl)
    (by norm_num [pressure])

theorem closed (H k : ℝ) {M : Eight} {T : Tensor} (t : Physics.Stress.Reads M T) (x : Point) :
    response H (curvature StaticCylinder.patch.E StaticCylinder.patch.Γ x) =
      (fun i j => k * T i j) ↔ H^2 = 1/2 ∧ (k:ℂ) • M = slow := by
  let R := curvature StaticCylinder.patch.E StaticCylinder.patch.Γ x
  have al : Algebraic R := Physics.PatchConnection.ofPatch StaticCylinder.regular (fun _ _ => rfl)
    (Set.mem_univ x)
  have ric (i j) : curvatureRicci R i j = if i = j then (if i = 0 then 0 else 2) else 0 := by
    rw [show R = _ from StaticCylinder.shape x,Gravity.flrw,Gravity.trace_radial]
    fin_cases i <;> fin_cases j <;> norm_num [lorentzMetric,FieldTheory.Cartan.lorentzSign]
  have s : tr (curvatureRicci R) = 6 := by norm_num [tr,Fin.sum_univ_four,sign,ric]
  have m : recover R = slow := (by simpa using same 1 al reads_slow : _ ↔ _).mpr (by
    funext i j
    rw [remove,s,ric]
    fin_cases i <;> fin_cases j <;>
      norm_num [pressure,lorentzMetric,FieldTheory.Cartan.lorentzSign])
  refine (sourced H k al t).trans ?_
  rw [m,s,and_comm]
  exact and_congr ⟨fun h => by linarith,fun h => by linarith⟩ eq_comm

theorem self : slowᴴ = slow ∧ (∀ t x, EventMoments.ReadsAt slow t x pressure) ∧
    ∀ p, response (Real.sqrt (1/2)) (curvature StaticCylinder.patch.E StaticCylinder.patch.Γ p) =
      pressure := by
  refine ⟨?_,fun t x => (EventMoments.reads_iff Affine.facts facts _ t x _).mpr reads_slow,
    fun p => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [slow,Matrix.diagonal,Matrix.one_apply]
  · simpa using (closed (Real.sqrt (1/2)) 1 reads_slow p).mpr
      ⟨Real.sq_sqrt (by norm_num),by rw [Complex.ofReal_one,one_smul]⟩

end
end Physics.Backreaction
