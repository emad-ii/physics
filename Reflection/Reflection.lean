module

public import Reflection.Conservation
public import Reflection.Exchange
public import Reflection.Reading

@[expose] public section

/-!
# The same unsigned operation
The ordered quadratic exchange acts on labels by the score reflection. For the coefficients its sign
is essential, as `sign_needed` shows.
-/
namespace Return
open SignedWords SignedWords.Exchange Physics.TwoClocks
open FieldTheory.Foundation Compatibility
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 4000

def observe (x : Weight) : Fin 8 → ℝ := fun i => (x i : ℝ)/2

/-- Extension to matrices agrees on each real diagonal. -/
theorem diagonal_theta {d : ℕ} (x : Fin (d+3) → ℝ) :
    Operators.reflect (Matrix.diagonal (fun i => (x i : ℂ))) =
    Matrix.diagonal (fun i => (theta (m:=d) x i : ℂ)) := by
  ext i j
  by_cases h : i = j
  · subst j
    simp only [Operators.reflect,Matrix.sub_apply,Matrix.smul_apply,Matrix.diagonal_apply_eq,
      Matrix.one_apply_eq,smul_eq_mul,mul_one,Matrix.trace_diagonal,theta,mean]
    push_cast
    ring
  · simp [Operators.reflect,Matrix.diagonal,h]

theorem exactly_theta (x : Weight) (a : Physics.TwoClocks.Lattice x) :
    observe (mirror (root 7) x) = theta (m:=5) (observe x) := by
  apply (actual_mirror (d:=5) x _).mp
  change Mirrors (n:=8) x (mirror (root 7) x)
  intro i
  have h := a.2
  rw [source_directions.2]
  simp only [mirror,SignedWords.inner,neg_one_mul,Finset.sum_neg_distrib,mul_neg,mul_one]
  norm_num
  have eq : -(∑ j, x j) = 4 * (-((∑ j, x j) / 4)) := by omega
  rw [eq,Int.mul_ediv_cancel_left _ (by decide)]
  omega

/-- All 81 unsigned images in the exchange table are the
opening reflection, including both directions and all fixed coordinates. -/
theorem same_operation (t : Edge) (ht : t ∈ edges) :
    observe t.2.1 = theta (m:=5) (observe t.1) ∧
    observe t.1 = theta (m:=5) (observe t.2.1) := by
  obtain ⟨a,b,e,_⟩ := matches_turn t ht
  have r := reflection (includes 7 (by decide)) b
  rw [e] at r
  rw [← exactly_theta _ (magnitude _ (xdata a).1).1,← exactly_theta _ (magnitude _ (xdata b).1).1,
    r,e]
  exact ⟨rfl,rfl⟩

/-- T is unchanged on the list of 81 weights when the reflection in `root 7` acts on all three
arguments without a sign. By `sign_needed`, a table with this property that also satisfies
`preserves` vanishes on the list of 81 weights. -/
def unsigned (T : Cochain) : Prop :=
  ∀ x ∈ wordList, ∀ y ∈ wordList, ∀ z ∈ wordList,
    T (mirror (root 7) x) (mirror (root 7) y) (mirror (root 7) z) = T x y z

def x₀ : Weight := ![-2,0,0,0,0,-2,0,0]
def y₀ : Weight := ![1,-1,-1,-1,1,1,-1,1]
def z₀ : Weight := ![1,1,1,1,-1,1,1,-1]

theorem witness : x₀ ∈ wordList ∧ y₀ ∈ wordList ∧ z₀ ∈ wordList ∧
    x₀ + y₀ + z₀ = 0 ∧
    decide (Physics.Rotation.sign x₀ y₀%2=1) = false ∧
    decide (Physics.Rotation.sign (mirror (root 7) x₀) (mirror (root 7) y₀)%2=1) = true := by
  decide +kernel

theorem sign_needed {T : Cochain} (h : preserves T) (g : unsigned T) :
    ∀ x ∈ wordList, ∀ y ∈ wordList, ∀ z ∈ wordList, T x y z = 0 := by
  obtain ⟨a,b,c,q,r,s⟩ := witness
  have t := g x₀ a y₀ b z₀ c
  have d := includes 7 (by decide)
  obtain ⟨v,w,_⟩ := (rigidity T).mp h
  rw [w _ (stable d a) _ (stable d b) _ (stable d c),w _ a _ b _ c] at t
  simp only [Cartan,zero_transport d a b c q,q,ite_true,r,s,turn] at t
  norm_num at t
  have e : v = 0 := by linear_combination -t / 2
  intro x hx y hy z hz
  rw [w x hx y hy z hz,e,zero_mul]

#print axioms diagonal_theta
#print axioms same_operation
#print axioms sign_needed
end
end Return
