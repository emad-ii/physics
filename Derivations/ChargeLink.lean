module

public import Physics.Cascade.Roots

@[expose] public section

/-! Colour and weak roots in the 240-root system. The simple roots `simple 0`, `simple 1`
and `simple 3` are fixed. For each of the six matchings there is exactly one root s completing the
chain with the prescribed inner products, root exclusions and closure of the 81 coordinates (`only`).
The colour and weak roots satisfy the two closure conditions as well (`base`). The completing root
is `simple 2` after exchange. With the specified normalization, 6Y is zero on the three fixed roots
and 5 on the exchanged root (`charge`). For the 51 remaining coordinates the cubic sum changes from
−1296 to zero under the exchange (`before`). -/
namespace Physics.ChargeLink
open TwoClocks Pairing
set_option maxHeartbeats 16000000

/-- The simple roots of SU(5) on the five modes. -/
def simple (k : Fin 4) : Weight := five k.succ - five k.castSucc

/-- Scalar product of two weights. A root has product 8 with itself. -/
def dot (x y : Weight) : ℤ := ∑ k, x k * y k

/-- For a root s: `simple 0`, `simple 1`, s, `simple 3` in this order form the chain of simple roots
of an SU(5). -/
def Joins (s : Weight) : Prop :=
  dot s (simple 0) = 0 ∧ dot s (simple 1) = -4 ∧ dot s (simple 3) = -4

/-- Neither sum nor difference of s and either of the two neutral roots of the pairing is a root.
For a root s other than these two and their negatives, the operators of s and −s then commute with
those of the two neutral roots. `Joins` excludes these four. -/
def Commutes (i j : Fin 3) (s : Weight) : Prop :=
  ∀ n ∈ [root 0 i, root 2 j], n + s ∉ shell ∧ n - s ∉ shell

/-- The operators of s and −s send each of the 81 coordinates to zero or to one of the 81. -/
def Keeps (s : Weight) : Prop :=
  ∀ x ∈ matter, (x + s ∈ shell → x + s ∈ matter) ∧ (x - s ∈ shell → x - s ∈ matter)

instance : DecidablePred Joins := fun _ => inferInstanceAs (Decidable (_ ∧ _))
instance (i j : Fin 3) : DecidablePred (Commutes i j) := fun s =>
  inferInstanceAs (Decidable (∀ n ∈ [root 0 i, root 2 j], n + s ∉ shell ∧ n - s ∉ shell))

/-- A form of `Keeps` that reads the clock before the list of roots. -/
private def reads (s : Weight) : Bool :=
  matter.all fun x => (K (x + s) % 3 == 1 || decide (x + s ∉ shell)) &&
    (K (x - s) % 3 == 1 || decide (x - s ∉ shell))

private theorem reads_iff (s : Weight) : reads s = true ↔ Keeps s := by
  have m (y : Weight) : (y ∈ shell → y ∈ matter) ↔ K y % 3 = 1 ∨ y ∉ shell := by
    simp only [matter, List.mem_filter, beq_iff_eq]; tauto
  simp only [reads, Keeps, m, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    decide_eq_true_eq]

/-- For each matching exactly one root s completes the chain `simple 0`, `simple 1`, s, `simple 3`,
commutes with the pairing and keeps the 81 coordinates. It is `simple 2` after the exchange. -/
theorem only : ∀ i j : Fin 3, i ≠ j → ∀ s,
    (s ∈ shell ∧ Joins s ∧ Commutes i j s ∧ Keeps s) ↔ s = transported i j (simple 2) := by
  have list : ∀ i j : Fin 3, i ≠ j →
      (shell.filter fun s => decide (Joins s) && (reads s && decide (Commutes i j s))) =
        [transported i j (simple 2)] := by decide +kernel
  intro i j h s
  have m := congrArg (s ∈ ·) (list i j h)
  simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, reads_iff,
    List.mem_singleton, eq_iff_iff] at m
  rw [← m]; tauto

/-- The colour and weak roots also commute with the pairing and keep the 81 coordinates. -/
theorem base : ∀ k ∈ [(0 : Fin 4), 1, 3], Keeps (simple k) ∧
    ∀ i j : Fin 3, i ≠ j → Commutes i j (simple k) := by
  have all : ∀ k ∈ [(0 : Fin 4), 1, 3], reads (simple k) = true ∧
      ∀ i j : Fin 3, i ≠ j → Commutes i j (simple k) := by decide +kernel
  exact fun k h => ⟨(reads_iff _).mp (all k h).1,(all k h).2⟩

/-- The exchange leaves the colour and weak roots unchanged. The label 6Y after the exchange is
zero on them and 5 on the joining root. -/
theorem charge : ∀ i j : Fin 3, i ≠ j →
    (∀ k ∈ [(0 : Fin 4), 1, 3], transported i j (simple k) = simple k ∧ y6 (simple k) = 0) ∧
    y6 (transported i j (transported i j (simple 2))) = 5 := by decide +kernel

/-- Before the exchange `simple 2` also joins colour and weak and commutes with the pairing. It does
not keep the 81 coordinates. For the 51 kernel coordinates the sum of (6Y)³ is −1296 with the labels
before the exchange and 0 with the labels after it. -/
theorem before : ∀ i j : Fin 3, i ≠ j →
    Joins (simple 2) ∧ Commutes i j (simple 2) ∧ ¬Keeps (simple 2) ∧
    ((rest i j).map fun x => y6 x ^ 3).sum = -1296 ∧
    ((rest i j).map fun x => y6 (transported i j x) ^ 3).sum = 0 := by
  have out : reads (simple 2) = false := by decide +kernel
  have facts : ∀ i j : Fin 3, i ≠ j → Joins (simple 2) ∧ Commutes i j (simple 2) ∧
      ((rest i j).map fun x => y6 x ^ 3).sum = -1296 ∧
      ((rest i j).map fun x => y6 (transported i j x) ^ 3).sum = 0 := by decide +kernel
  intro i j h
  obtain ⟨a,b,c⟩ := facts i j h
  exact ⟨a,b,fun k => by simp [(reads_iff _).mpr k] at out,c⟩

end Physics.ChargeLink
