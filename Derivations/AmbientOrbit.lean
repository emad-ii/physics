module

public import Derivations.Joint
public import Derivations.SlotOrbit

@[expose] public section

/-! The full fibre of the ambient doublet test. The time derivative
of one argument of the kernel already fixes the entire radial extension. -/
namespace Physics.AmbientOrbit
noncomputable section
open EightCurrent Gauge Higgs
open FieldTheory.Vacuum.Geometry FieldTheory.Vacuum.ConcreteWeyl
open Complex (I)
open scoped Matrix
set_option maxHeartbeats 3000000

theorem extension (D : Three) (z : Pair) :
    observe (K D) 1 z = (1-(Higgs.size z:ℂ)) • Moments.temporal (K D) := by
  have h : (Higgs.size z:ℂ) = z 0 * star (z 0) + z 1 * star (z 1) := by
    rw [Higgs.size,Complex.ofReal_add,Complex.star_def,Complex.mul_conj,Complex.mul_conj]
  rw [h,Moments.lost_temporal]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [observe,K,EightCurrent.T,low,Matrix.trace,
    Matrix.mul_apply,Matrix.one_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,Affine.mate,
    clifford,spinA,spinB,spinC,Complex.star_def] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

def Normalized (M : Eight) : Prop :=
  ∀ z, observe M 1 z = ((Higgs.size z:ℂ)-1) • (1:Two)

theorem temporal (d : EightCurrent.Facts) (M : Eight) (h : silent M) :
    Normalized M ↔ Moments.temporal M = -1 := by
  obtain ⟨D,rfl,_⟩ := (d.reduction.kernel _).mp ((d.physical _).mp h)
  constructor
  · intro n
    simpa [extension,Higgs.size] using n 0
  · intro t z
    rw [extension,t]
    module

theorem low_iff (D : Three) :
    low D = -1 ↔ D.trace = 1 ∧ ∀ i j, D i j = D j i := by
  constructor
  · intro h
    have a := congrArg (fun M : Two => M 0 0) h
    have b := congrArg (fun M : Two => M 0 1) h
    have c := congrArg (fun M : Two => M 1 0) h
    have d := congrArg (fun M : Two => M 1 1) h
    norm_num [low] at a b c d
    have e : D 1 2 = D 2 1 := by
      apply mul_left_cancel₀ Complex.I_ne_zero
      linear_combination (a-d)/2
    have f : D 2 0 = D 0 2 := by linear_combination (b-c)/2
    have g : D 0 1 = D 1 0 := by
      apply mul_left_cancel₀ Complex.I_ne_zero
      linear_combination (b+c)/2
    refine ⟨by linear_combination -(a+d)/2,?_⟩
    intro i j
    fin_cases i <;> fin_cases j <;> simp [e,f,g]
  · rintro ⟨t,s⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [low,t,s 1 2,s 2 0,s 0 1]

theorem classify (d : EightCurrent.Facts) (D : Three) :
    Normalized (K D) ↔ D.trace = 1 ∧ ∀ i j, D i j = D j i := by
  rw [temporal d _ (Stress.hidden d D),Moments.lost_temporal,low_iff]

theorem rest (d : EightCurrent.Facts) (D : Three) :
    Normalized (K D) ↔ Moments.energy (K D) = -2 ∧ ∀ i, Moments.momentum (K D) i = 0 := by
  rw [classify d,Moments.lost_energy]
  simp only [Moments.lost_momentum,mul_eq_zero,OfNat.ofNat_ne_zero,false_or,sub_eq_zero]
  constructor
  · rintro ⟨t,s⟩
    exact ⟨by rw [t,mul_one],fun _ => s _ _⟩
  · rintro ⟨t,s⟩
    refine ⟨by linear_combination -t/2,?_⟩
    have e : D 1 2 = D 2 1 := s 0
    have f : D 2 0 = D 0 2 := s 1
    have g : D 0 1 = D 1 0 := s 2
    intro i j
    fin_cases i <;> fin_cases j <;> simp [e,f,g]

/-- For every symmetric coefficient, whatever its trace, the radial eigenvalue at a unit point is
minus the signed energy. The common value is twice the trace. It equals the adjacent mass squared 2
exactly at trace one. -/
theorem weight (D : Three) (s : ∀ i j, D i j = D j i) {z : Pair} (hz : unitPoint z) :
    HasDerivAt (fun t : ℝ => observe (K D) 1 (z + t • z) *ᵥ (z + t • z))
      (-Moments.energy (K D) • z) 0 ∧ (-Moments.energy (K D) = 2 ↔ D.trace = 1) := by
  have l : low D = (-D.trace) • (1:Two) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [low,s 1 2,s 2 0,s 0 1]
  have f (x : Pair) : observe (K D) 1 x *ᵥ x = D.trace • BeforeProjection.response 0 x := by
    rw [extension,Moments.lost_temporal,l,BeforeProjection.response,BeforeProjection.compression,
      ← Matrix.smul_mulVec]
    congr 1
    module
  rw [Moments.lost_energy]
  constructor
  · simp only [f]
    have h := (BeforeProjection.radial 0 hz).const_smul D.trace
    convert! h using 1
    rw [← Complex.coe_smul,smul_smul]
    congr 1
    push_cast
    ring
  · exact ⟨fun h => by linear_combination h/2,fun h => by linear_combination 2*h⟩

def magneticLine (B : Fin 3 → ℝ) := (-4:ℂ) • Stress.encode (Stress.magneticForm B)

theorem entry (B : Fin 3 → ℝ) (i j : Fin 3) :
    magneticLine B i j = (B i:ℂ)*B j := by
  rw [magneticLine,Matrix.smul_apply,smul_eq_mul,(Stress.magnetic B).2.2]
  ring

theorem norm {z : Pair} (hz : unitPoint z) :
    SpinProjection.magnetic z ⬝ᵥ SpinProjection.magnetic z = 1 := by
  have e := SpinProjection.energy_fixed hz
  rw [Maxwell.energy,zero_dotProduct] at e
  linarith

theorem magnetic (d : EightCurrent.Facts) {B : Fin 3 → ℝ} (h : B ⬝ᵥ B = 1) :
    Normalized (K (magneticLine B)) := by
  rw [classify d]
  constructor
  · simpa only [Matrix.trace,Matrix.diag_apply,entry,dotProduct,Complex.ofReal_sum,
      Complex.ofReal_mul,Complex.ofReal_one] using congrArg Complex.ofReal h
  · intro i j
    rw [entry,entry,mul_comm]

def force (M : Eight) (z : Pair) := observe M 1 z *ᵥ z

def Primitive (M : Eight) (V : Pair → ℝ) : Prop :=
  (∀ z, unitPoint z → V z = 0) ∧ ∀ z w : Pair,
    HasDerivAt (fun t : ℝ => V (z + t • w)) (pairing (force M z) w) 0

theorem response (p : EightPulse.Facts) {M : Eight} (n : Normalized M) :
    (∀ V, Primitive M V ↔ V = BeforeProjection.energy) ∧
    (∀ z, unitPoint z → HasDerivAt (fun t : ℝ => force M (z + t • z)) ((2:ℝ) • z) 0) := by
  have eq : force M = BeforeProjection.response 0 := by
    funext z
    rw [force,n,BeforeProjection.response,BeforeProjection.compression]
  unfold Primitive
  rw [eq]
  exact ⟨BeforeProjection.unique p 0,fun _ h => BeforeProjection.radial 0 h⟩

end
end Physics.AmbientOrbit
