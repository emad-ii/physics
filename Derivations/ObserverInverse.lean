module

public import Derivations.ObserverData
import Batteries.Tactic.OpenPrivate
import all Derivations.MatterDuality
import all Derivations.PatchConnection

@[expose] public section

/-! A finite inverse for the observer dependence of Ricci.
All nine observers have the same nonzero rapidity. Only the chosen
directions from NullInverse are needed. -/
open private Physics.MatterDuality.symm from Derivations.MatterDuality
open private Physics.PatchConnection.ofPatch from Derivations.PatchConnection

namespace Physics.ObserverInverse
noncomputable section
open ObserverData TraceResponse MatterDuality Foundation.Root
open FieldTheory.Cartan FieldTheory.Cartan.Contractions FieldTheory.Cartan.FieldVacuum
open NullData (Space direction flux)
open Real (cosh sinh)
open scoped Matrix
set_option maxHeartbeats 2100000
universe u v
variable {L : Type u} {G : Type v} {S : Consequence L G} {y : (ℝ → Trial) × AllScales}

abbrev Values := Fin 9 → ℝ

def changes (T : Tensor) (s : ℝ) : Values := fun i => read T (direction i) s - T 0 0

def odd (s : ℝ) (V : Values) (n : Space) :=
  (n 0*(V 0-V 1)+n 1*(V 2-V 3)+n 2*(V 4-V 5))/(2*sinh s*cosh s)

def invert (s : ℝ) (V : Values) : NullData.Data := fun i =>
  (((V i - sinh s*(cosh s-sinh s)*odd s V (direction i))/sinh s^2 : ℝ) : ℂ)

theorem odd_eq (T : Tensor) {s : ℝ} (hs : s ≠ 0) (n : Space) :
    odd s (changes T s) n = oddPart T n := by
  have z := Real.sinh_ne_zero.mpr hs
  have c := Real.cosh_pos s
  rw [odd,div_eq_iff (by positivity)]
  norm_num [changes,shape,oddPart,evenPart,direction,Fin.sum_univ_three]
  ring

/-- An exact replacement for the null samples by timelike differences. -/
theorem inverse (T : Tensor) {s : ℝ} (hs : s ≠ 0) :
    invert s (changes T s) = samples T := by
  funext i
  rw [invert,odd_eq T hs,samples,(derivatives _ _).1,(derivatives _ _).2,changes,shape]
  apply congrArg Complex.ofReal
  rw [div_eq_iff (pow_ne_zero _ (Real.sinh_ne_zero.mpr hs))]
  ring

theorem recover_nine (R : Curvature) {s : ℝ} (hs : s ≠ 0) :
    EightCurrent.K (NullData.decode (invert s (changes (curvatureRicci R) s))) =
      recover R := by rw [inverse _ hs,measured,recover]

/-- Direct measurements cannot distinguish a multiple of the metric. -/
theorem shift (T : Tensor) (k : ℝ) (n : Space) (hn : n ⬝ᵥ n = 1) (s : ℝ) :
    read (fun i j => T i j + k*lorentzMetric i j) n s = read T n s - k := by
  simp only [shape]
  norm_num [oddPart,evenPart,lorentzMetric,FieldTheory.Cartan.lorentzSign,
    Fin.sum_univ_succ]
  simp [dotProduct,Fin.sum_univ_three] at hn
  linear_combination k * sinh s^2 * hn

/-- Two symmetric tensors give the same changes exactly when they differ by a metric multiple. -/
theorem fibre {T U : Tensor} (t : ∀ i j, T i j = T j i) (u : ∀ i j, U i j = U j i)
    {s : ℝ} (hs : s ≠ 0) :
    changes T s = changes U s ↔
      ∀ i j, T i j - U i j = (tr T - tr U)/4 * lorentzMetric i j := by
  constructor
  · intro e
    apply (NullData.residual determination.{0,0}.eightCurrent t u).mp
    have f := congrArg (invert s) e
    rw [inverse T hs,inverse U hs] at f
    intro i
    have w := congrFun f i
    simpa only [samples,light,Complex.ofReal_inj] using w
  intro e
  let k := (tr T - tr U)/4
  have w : T = fun i j => U i j + k*lorentzMetric i j := by
    funext i j
    exact (sub_eq_iff_eq_add'.mp (e i j))
  rw [w]
  funext i
  rw [changes,changes,shift _ _ _ (NullData.unit i)]
  norm_num [lorentzMetric,FieldTheory.Cartan.lorentzSign]
  ring

theorem anchor {T U : Tensor} (t : ∀ i j, T i j = T j i) (u : ∀ i j, U i j = U j i)
    {s : ℝ} (hs : s ≠ 0) :
    T 0 0 = U 0 0 ∧ changes T s = changes U s ↔ T = U := by
  constructor
  · rintro ⟨e,f⟩
    have g := (fibre t u hs).mp f
    have a := g 0 0
    norm_num [e,lorentzMetric,FieldTheory.Cartan.lorentzSign] at a
    have z : tr T - tr U = 0 := by linarith
    funext i j
    exact sub_eq_zero.mp (by rw [g,z,zero_div,zero_mul])
  rintro rfl
  exact ⟨rfl,rfl⟩

def allMatch (k s : ℝ) (T : Tensor) :=
  T 0 0 = -3*k^2 ∧ ∀ i, read T (direction i) s = -3*k^2

theorem all_iff (T : Tensor) (sym : ∀ i j, T i j = T j i) (k : ℝ) {s : ℝ} (hs : s ≠ 0) :
    allMatch k s T ↔ T = fun i j => 3*k^2 * lorentzMetric i j := by
  let U : Tensor := fun i j => 3*k^2 * lorentzMetric i j
  have us : ∀ i j, U i j = U j i := by
    intro i j
    by_cases e : i = j
    · rw [e]
    simp [U,lorentzMetric,e,Ne.symm e]
  have a : U 0 0 = -3*k^2 := by simp [U,lorentzMetric,FieldTheory.Cartan.lorentzSign]
  have v (i : Fin 9) : read U (direction i) s = -3*k^2 := by
    have e := shift 0 (3*k^2) _ (NullData.unit i) s
    simpa [ObserverData.read,ObserverData.contract,U] using e
  change allMatch k s T ↔ T = U
  rw [← anchor sym us hs]
  constructor
  · rintro ⟨e,f⟩
    refine ⟨e.trans a.symm,?_⟩
    funext i
    rw [changes,changes,f,v,a,e]
  rintro ⟨e,f⟩
  refine ⟨e.trans a,fun i => ?_⟩
  have d := congrFun f i
  rw [changes,changes,e,v] at d
  exact sub_left_injective d

theorem retained (r : Entailment.run S y) (H : ℝ) (p : Single.Patch) {s : ℝ} (hs : s ≠ 0) :
    p ∈ (y.2.1 H).patches ↔ Single.regular p ∧ Set.EqOn p.Γ (levi p.E) p.U ∧
      ∀ x ∈ p.U, allMatch H s (curvatureRicci (curvature p.E p.Γ x)) := by
  rw [((determination.entailment S).complete y |>.mp r).2]
  change Single.einstein Single.ground (-(H^2)) p ↔ _
  unfold Single.einstein
  refine and_congr_right fun g => and_congr_right fun l => forall_congr' fun x => forall_congr' fun h => ?_
  have a := Physics.PatchConnection.ofPatch g l h
  rw [all_iff _ (Physics.MatterDuality.symm a) _ hs]
  rw [curvature_congr p.E g.1 l h]
  simp only [funext_iff,Single.tangent_metric,neg_mul_neg]

end
end Physics.ObserverInverse
