module

public import Reflection.Operators

@[expose] public section

namespace Return.Operators
open FieldTheory.Vacuum.Finite Matrix
noncomputable section
set_option maxHeartbeats 2000000

/-- A column belongs to the sector if the concrete diagonal number
operator has eigenvalue k on it. -/
abbrev Sector (n k : ℕ) := {w : Bits n // gamma n 1 w w = (k:ℂ)}
abbrev Columns (n k : ℕ) := Matrix (Bits n) (Sector n k) ℂ

def cols (n k : ℕ) : Mat n →ₗ[ℂ] Columns n k where
  toFun A := Matrix.of fun i j => A i j.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem occupied (n k : ℕ) (hk : k ≤ n) : Nonempty (Sector n k) := by
  obtain ⟨s,_,m⟩ := Finset.exists_subset_card_eq
    (s:=Finset.univ (α:=Fin n)) (n:=k) (by simpa using hk)
  let p : Fin n → Bool := fun i => decide (i ∉ s)
  let w := occupation n p
  refine ⟨w,?_⟩
  rw [central,Matrix.sum_apply]
  have a (i : Fin n) : E n i i w w = if i ∈ s then (1:ℂ) else 0 := by
    simpa [p,expectation,w] using word_count n p i
  simp [a,m]

theorem nonzero (n k : ℕ) (hk : k ≤ n) : cols n k 1 ≠ 0 := by
  obtain ⟨w⟩ := occupied n k hk
  intro h
  have e := congrFun (congrFun h w.val) w
  change (1 : Mat n) w.val w.val = 0 at e
  simp at e

theorem action (n k : ℕ) :
    cols n k (gamma n 1) = (k:ℂ) • cols n k 1 := by
  ext i j
  change gamma n 1 i j.val = (k:ℂ) * (1 : Mat n) i j.val
  rw [diagonal_action,j.property]

def reflect {n : ℕ} (A : Algebra n) := A - (2*A.trace/(n:ℂ)) • (1 : Algebra n)
def corrected {n : ℕ} (A : Algebra n) := gamma n A - (A.trace/2) • (1 : Mat n)

def equality (n k : ℕ) : Prop :=
  ∀ A : Algebra n, cols n k (gamma n (reflect A)) = cols n k (corrected A)

theorem actual (n k : ℕ) (hn : 0 < n) (hk : k ≤ n) :
    equality n k ↔ n = 4*k := by
  let D := (cols n k).comp (gamma n)
  have tr : (1 : Algebra n).trace = (n:ℂ) := by simp
  have a := sector n k hn D Matrix.trace 1 (cols n k 1) tr (action n k) (nonzero n k hk)
  simpa only [equality,reflect,corrected,D,LinearMap.comp_apply,map_sub,map_smul] using a

/-- Equality holds vacuously on an empty occupation sector. The bound on the sector
index in the preceding theorem ensures that the sector contains a pattern. -/
theorem vacuous {n k : ℕ} (h : IsEmpty (Sector n k)) : equality n k := by
  intro A
  ext i j
  exact (h.false j).elim

theorem traceless {n : ℕ} (A : Algebra n) (h : A.trace = 0) :
    gamma n (reflect A) = corrected A := by simp [reflect,corrected,h]

#print axioms actual
end
end Return.Operators
