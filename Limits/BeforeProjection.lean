module

public import Derivations.ThermalGauge
public import Limits.Higgs
public import Physics.Cascade.Response
public import Physics.Cascade.EightCurrent
public import Physics.Cascade.EightCircle
import all Physics.Cascade.Response
import all Physics.Cascade.EightCurrent
import all Physics.Cascade.EightCircle

@[expose] public section

namespace Physics.BeforeProjection
noncomputable section
open EightCurrent Gauge Higgs Matrix
open FieldTheory.Vacuum.Geometry FieldTheory.Vacuum.ConcreteWeyl
open Complex (I)
set_option maxHeartbeats 3000000

def axis (k : Fin 3) : Three := Matrix.single k k 1
def hidden (k : Fin 3) := K (axis k)

theorem distinct : Function.Injective axis := by
  intro i j h
  by_contra e
  have d := congrArg (fun A : Three => A i i) h
  simp [axis,Matrix.single_apply] at d
  exact e d.symm

theorem loss (d : EightCurrent.Facts) (pulse : EightPulse.Facts) :
    (∀ k, (hidden k).trace = 0 ∧ silent (hidden k) ∧ history (hidden k) = 0 ∧
      EightPulse.decode (EightPulse.read (hidden k)) = axis k) ∧
    Function.Injective (EightPulse.read ∘ hidden) := by
  constructor
  · intro k
    have inv : Invisible (hidden k) := (d.reduction.kernel _).mpr
      ⟨axis k,rfl,fun _ h => d.injectiveK h.symm⟩
    exact ⟨d.reduction.trace_K _,(d.physical _).mpr inv,
      funext fun r => funext fun z => inv r.val r.property z.val z.property,pulse.inverse _⟩
  · intro i j h
    apply distinct
    rw [← pulse.inverse (axis i),← pulse.inverse (axis j)]
    exact congrArg EightPulse.decode h

theorem compression (k : Fin 3) (z : Pair) :
    observe (hidden k) 1 z = ((Higgs.size z:ℂ)-1) • (1:Two) := by
  have h : (Higgs.size z:ℂ) = z 0 * star (z 0) + z 1 * star (z 1) := by
    rw [Higgs.size,Complex.ofReal_add,Complex.star_def,
      Complex.mul_conj,Complex.mul_conj]
  rw [h]
  ext i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    norm_num [observe,hidden,axis,K,low,EightCurrent.T,Matrix.single_apply,Matrix.trace,
      Matrix.mul_apply,Matrix.one_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,
      Affine.mate,clifford,spinA,spinB,spinC,Complex.star_def] <;>
    ring_nf <;> simp [Complex.I_sq]

theorem unit_iff (z : Pair) : unitPoint z ↔ Higgs.size z = 1 := by
  rw [unitPoint,Fin.sum_univ_two,Complex.star_def,Complex.mul_conj,
    Complex.mul_conj,← Complex.ofReal_add,Complex.ofReal_eq_one]
  rfl

theorem event (d : EightEvent.Facts) (k : Fin 3) (z : Pair) :
    EightEvent.Null (EightEvent.graph (EightEvent.chart 1 z)) ↔
      observe (hidden k) 1 z = 0 := by
  constructor
  · intro h
    rw [d.evaluation] at h
    have e := h (axis k)
    rw [conjTranspose_conjTranspose] at e
    exact e
  · rw [compression,smul_eq_zero,or_iff_left one_ne_zero,sub_eq_zero,Complex.ofReal_eq_one]
    intro h
    exact (d.planes (d.unitary (by simp) ((unit_iff z).mpr h))).1

def response (k : Fin 3) (z : Pair) := observe (hidden k) 1 z *ᵥ z

theorem cubic (k : Fin 3) (z : Pair) : response k z = (Higgs.size z - 1) • z := by
  rw [response,compression,Matrix.smul_mulVec,Matrix.one_mulVec,
    ← Complex.coe_smul,Complex.ofReal_sub,Complex.ofReal_one]

def energy (z : Pair) : ℝ := (Higgs.size z - 1)^2/4

theorem differential (k : Fin 3) (z w : Pair) :
    HasDerivAt (fun t : ℝ => energy (z + t • w)) (pairing (response k z) w) 0 := by
  have e : energy = potential (1/4) (-1) 1 := by
    funext x
    unfold energy potential
    ring
  rw [e,cubic]
  convert variation (1/4) (-1) 1 z w using 1
  simp [pairing,Complex.real_smul]
  ring

def Primitive (k : Fin 3) (V : Pair → ℝ) : Prop :=
  (∀ z, unitPoint z → V z = 0) ∧ ∀ z w : Pair,
    HasDerivAt (fun t : ℝ => V (z + t • w)) (pairing (response k z) w) 0

theorem unique (p : EightPulse.Facts) (k : Fin 3) (V : Pair → ℝ) :
    Primitive k V ↔ V = energy := by
  have zero (z : Pair) (h : unitPoint z) : energy z = 0 := by
    simp [energy,(unit_iff z).mp h]
  constructor
  · rintro ⟨h,d⟩
    funext z
    let u := EightPulse.origin
    let v := z - u
    let f (t : ℝ) := V (u + t • v) - energy (u + t • v)
    have df (t : ℝ) : HasDerivAt f 0 t := by
      have a := (d (u+t • v) v).sub (differential k (u+t • v) v)
      rw [sub_self] at a
      have g : HasDerivAt (fun s : ℝ => s - t) 1 t := (hasDerivAt_id' t).sub_const t
      have b := a.scomp_of_eq t g (by simp)
      simpa [f,Function.comp_def,add_assoc,← add_smul,add_comm t] using! b
    have e := is_const_of_deriv_eq_zero (fun t => (df t).differentiableAt)
      (fun t => (df t).deriv) 1 0
    simpa [f,v,u,h _ p.points.1,zero _ p.points.1,sub_eq_zero] using e
  · rintro rfl
    exact ⟨zero,differential k⟩

theorem stiffness (k : Fin 3) {z : Pair} (hz : unitPoint z) (w : Pair) :
    HasDerivAt (fun t : ℝ => response k (z + t • w)) ((2*pairing z w) • z) 0 := by
  have form (t : ℝ) : Higgs.size (z + t • w) = Higgs.size z + 2*pairing z w*t + Higgs.size w*t^2 := by
    simp [Higgs.size,pairing,Complex.normSq_apply,Complex.real_smul]
    ring
  have d : HasDerivAt (fun t : ℝ => Higgs.size (z + t • w)) (2*pairing z w) 0 := by
    simp_rw [form]
    simpa using! (((hasDerivAt_id' (0:ℝ)).const_mul (2*pairing z w)).const_add (Higgs.size z)).add
      (((hasDerivAt_id' (0:ℝ)).pow 2).const_mul (Higgs.size w))
  simp_rw [cubic]
  have h := (d.sub_const 1).smul (((hasDerivAt_id' (0:ℝ)).smul_const w).const_add z)
  simpa only [zero_smul,add_zero,(unit_iff z).mp hz,sub_self,zero_add] using! h

theorem radial (k : Fin 3) {z : Pair} (hz : unitPoint z) :
    HasDerivAt (fun t : ℝ => response k (z + t • z)) ((2:ℝ) • z) 0 := by
  have e : pairing z z = 1 := by
    simpa [pairing,Higgs.size,Complex.normSq_apply] using (unit_iff z).mp hz
  simpa [e] using stiffness k hz z

theorem spin_test {z : Pair} (hz : unitPoint z) (acc : Pair) :
    Higgs.balance energy z acc ↔ acc = -((3/4:ℝ) • z) := by
  have e : energy = potential (1/4) (-1) 1 := by
    funext x
    unfold energy potential
    ring
  rw [e,Higgs.equation,(unit_iff z).mp hz,add_eq_zero_iff_eq_neg]
  norm_num

end
end Physics.BeforeProjection
