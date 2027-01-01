module

public import Derivations.FrameMeeting

@[expose] public section

/-! The passage from an invertible frame to its metric.
The generator is the restriction of the signed five-dimensional
seed to the first four coordinates. The last normal stays fixed. -/
namespace Physics.ObserverMetric
noncomputable section
open FieldTheory.Cartan FieldTheory.Cartan.Contractions FieldTheory.Cartan.FieldVacuum
open Foundation.Root
open Real (cosh sinh)
open scoped Matrix
open NullData (Space)
set_option maxHeartbeats 2400000

def η (v w : Point) := ∑ i, sign i * v i * w i
def metric (E : Frame) (p x y : Point) := η ((E p).symm x) ((E p).symm y)

def IsLorentz (L : Point ≃L[ℝ] Point) := ∀ x y, η (L x) (L y) = η x y

/-- The exact pointwise fibre over a metric. This equivalence imposes
no time orientation or determinant condition. -/
theorem fibre (E F : Frame) (p : Point) :
    metric E p = metric F p ↔ IsLorentz ((F p).trans (E p).symm) := by
  constructor
  · intro h x y
    have e := congrFun (congrFun h (F p x)) (F p y)
    simpa only [metric,ContinuousLinearEquiv.trans_apply,ContinuousLinearEquiv.symm_apply_apply] using e
  intro h
  funext x y
  simpa only [metric,ContinuousLinearEquiv.trans_apply,ContinuousLinearEquiv.apply_symm_apply]
    using h ((F p).symm x) ((F p).symm y)

def spatial (x : Point) : Space := fun i => x i.succ

theorem split (x y : Point) : η x y = -x 0*y 0 + spatial x ⬝ᵥ spatial y := by
  simp [η,spatial,dotProduct,Fin.sum_univ_succ,sign]

def amount (n : Space) (s : ℝ) (x : Point) :=
  sinh s*x 0 + (cosh s-1)*(n ⬝ᵥ spatial x)

def boost (n : Space) (s : ℝ) (x : Point) : Point :=
  Fin.cases (cosh s*x 0 + sinh s*(n ⬝ᵥ spatial x)) (spatial x + amount n s x • n)

theorem preserves (n : Space) (hn : n ⬝ᵥ n = 1) (s : ℝ) (x y : Point) :
    η (boost n s x) (boost n s y) = η x y := by
  rw [split,split]
  change -(cosh s*x 0 + sinh s*(n ⬝ᵥ spatial x))*(cosh s*y 0 + sinh s*(n ⬝ᵥ spatial y)) +
    (spatial x + amount n s x • n) ⬝ᵥ (spatial y + amount n s y • n) = _
  simp only [add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul,
    hn,dotProduct_comm (spatial x) n,amount]
  linear_combination ((n ⬝ᵥ spatial x)*(n ⬝ᵥ spatial y)-x 0*y 0) * Real.cosh_sq_sub_sinh_sq s

theorem undo (n : Space) (hn : n ⬝ᵥ n = 1) (s : ℝ) (x : Point) :
    boost n (-s) (boost n s x) = x := by
  have a : n ⬝ᵥ spatial (boost n s x) = cosh s*(n ⬝ᵥ spatial x)+sinh s*x 0 := by
    change n ⬝ᵥ (spatial x + amount n s x • n) = _
    rw [dotProduct_add,dotProduct_smul,hn,smul_eq_mul,amount]
    ring
  have b : boost n s x 0 = cosh s*x 0 + sinh s*(n ⬝ᵥ spatial x) := rfl
  have c : amount n (-s) (boost n s x) = -amount n s x := by
    rw [amount,a,b,amount,Real.cosh_neg,Real.sinh_neg]
    linear_combination (n ⬝ᵥ spatial x) * Real.cosh_sq_sub_sinh_sq s
  funext i
  cases i using Fin.cases with
  | zero =>
    change cosh (-s)*boost n s x 0 + sinh (-s)*(n ⬝ᵥ spatial (boost n s x)) = _
    rw [a,b,Real.cosh_neg,Real.sinh_neg]
    linear_combination x 0 * Real.cosh_sq_sub_sinh_sq s
  | succ i =>
    change (spatial x + amount n s x • n + amount n (-s) (boost n s x) • n) i = _
    rw [c,neg_smul,add_neg_cancel_right]
    rfl

def change (n : Space) (hn : n ⬝ᵥ n = 1) (s : ℝ) : Point ≃L[ℝ] Point :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := boost n s
    invFun := boost n (-s)
    left_inv := undo n hn s
    right_inv := by intro x; simpa only [neg_neg] using undo n hn (-s) x
    map_add' := by
      intro x y
      funext i
      cases i using Fin.cases <;>
        simp [boost,spatial,amount,dotProduct,Fin.sum_univ_three] <;> ring
    map_smul' := by
      intro a x
      funext i
      cases i using Fin.cases <;>
        simp [boost,spatial,amount,dotProduct,Fin.sum_univ_three] <;> ring }

def reframe (E : Frame) (n : Space) (hn : n ⬝ᵥ n = 1) (s : ℝ) : Frame :=
  fun p => (change n hn s).trans (E p)

theorem same_metric (E : Frame) (n : Space) (hn : n ⬝ᵥ n = 1) (s : ℝ) :
    metric E = metric (reframe E n hn s) := by
  funext p
  apply (fibre _ _ _).mpr
  intro x y
  simp only [reframe,ContinuousLinearEquiv.trans_apply,ContinuousLinearEquiv.symm_apply_apply]
  exact preserves n hn s x y

def observer (n : Space) (s : ℝ) : Point := Fin.cases (cosh s) (sinh s • n)

theorem time_axis (E : Frame) (p : Point) (n : Space) (hn : n ⬝ᵥ n = 1) (s : ℝ) :
    axis (reframe E n hn s) 0 p = E p (observer n s) := by
  change E p (boost n s (Pi.single 0 1)) = _
  congr 1
  funext i
  cases i using Fin.cases <;>
    simp [observer,boost,amount,spatial,dotProduct]

/-- Use the three seed boost planes tangent to the coordinate patch.
The minus sign chooses increasing spatial component at the time axis. -/
def generator (p : Single.Mat × Single.Mat) (n : Space) (x : Point) (i : Idx) : ℝ :=
  -∑ j : Idx, (∑ k : Fin 3, n k * Single.boostMatrix p k.castSucc i.castSucc j.castSucc) * x j

theorem generator_eq (n : Space) (x : Point) :
    generator Single.ground n x = Fin.cases (n ⬝ᵥ spatial x) (x 0 • n) := by
  funext i
  cases i using Fin.cases <;> simp only [Fin.cases_zero,Fin.cases_succ] <;>
    (try rename_i j; fin_cases j) <;>
    norm_num [generator,Single.boostMatrix,Single.from_ground,Single.L,
    Single.space,Single.axis,Single.sg,Single.mark,FieldTheory.RealForm.sign,
    spatial,dotProduct,Fin.sum_univ_four,Fin.sum_univ_three] <;> ring

theorem generated (n : Space) (hn : n ⬝ᵥ n = 1) (x : Point) (s : ℝ) (i : Idx) :
    HasDerivAt (fun t => boost n t x i) (generator Single.ground n (boost n s x) i) s := by
  rw [generator_eq]
  have c := Real.hasDerivAt_cosh s
  have d := Real.hasDerivAt_sinh s
  cases i using Fin.cases with
  | zero =>
    change HasDerivAt (fun t => cosh t*x 0 + sinh t*(n ⬝ᵥ spatial x))
      (n ⬝ᵥ (spatial x + amount n s x • n)) s
    rw [dotProduct_add,dotProduct_smul,hn,smul_eq_mul,amount]
    convert (c.mul_const (x 0)).add (d.mul_const (n ⬝ᵥ spatial x)) using 1
    ring
  | succ j =>
    change HasDerivAt (fun t => spatial x j + amount n t x * n j)
      ((cosh s*x 0 + sinh s*(n ⬝ᵥ spatial x))*n j) s
    exact (((d.mul_const (x 0)).add ((c.sub_const 1).mul_const (n ⬝ᵥ spatial x))).mul_const
      (n j)).const_add _

universe u v
/-- Pulling the frame metric back to the labelled axes gives the
tangent pairing of the seed at every scale. -/
theorem axes {L : Type u} {G : Type v} {S : Consequence L G}
    {y : (ℝ → Trial) × AllScales} (r : Entailment.run S y) (H : ℝ)
    (E : Frame) (p : Point) (i j : Idx) :
    metric E p (axis E i p) (axis E j p) = Single.tangentMetric (y.2.1 H).pair i j := by
  rw [((determination.entailment S).complete y |>.mp r).2]
  change _ = Single.tangentMetric Single.ground i j
  rw [Single.tangent_metric,metric,axis,axis,ContinuousLinearEquiv.symm_apply_apply,
    ContinuousLinearEquiv.symm_apply_apply]
  fin_cases i <;> fin_cases j <;>
    norm_num [η,Fin.sum_univ_four,sign,Pi.single_apply,lorentzMetric] <;> rfl

theorem fromRun {L : Type u} {G : Type v} {S : Consequence L G}
    {y : (ℝ → Trial) × AllScales} (r : Entailment.run S y) (H : ℝ) (E : Frame)
    (n : Space) (hn : n ⬝ᵥ n = 1) (s : ℝ) :
    metric E = metric (reframe E n hn s) ∧
    ∀ x i, HasDerivAt (fun t => boost n t x i) (generator (y.2.1 H).pair n (boost n s x) i) s := by
  rw [((determination.entailment S).complete y |>.mp r).2]
  exact ⟨same_metric E n hn s,fun x => generated n hn x s⟩

end
end Physics.ObserverMetric
