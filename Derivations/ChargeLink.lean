module

public import Physics.Cascade.Roots

@[expose] public section

namespace Physics.ChargeLink
open TwoClocks Pairing
set_option maxHeartbeats 16000000

def simple (k : Fin 4) : Weight := five k.succ - five k.castSucc

def dot (x y : Weight) : ℤ := ∑ k, x k * y k

def Joins (s : Weight) : Prop :=
  dot s (simple 0) = 0 ∧ dot s (simple 1) = -4 ∧ dot s (simple 3) = -4

def Commutes (i j : Fin 3) (s : Weight) : Prop :=
  ∀ n ∈ [root 0 i, root 2 j], n + s ∉ shell ∧ n - s ∉ shell

def Keeps (s : Weight) : Prop :=
  ∀ x ∈ matter, (x + s ∈ shell → x + s ∈ matter) ∧ (x - s ∈ shell → x - s ∈ matter)

instance : DecidablePred Joins := fun _ => inferInstanceAs (Decidable (_ ∧ _))
instance (i j : Fin 3) : DecidablePred (Commutes i j) := fun s =>
  inferInstanceAs (Decidable (∀ n ∈ [root 0 i, root 2 j], n + s ∉ shell ∧ n - s ∉ shell))

private def reads (s : Weight) : Bool :=
  matter.all fun x => (K (x + s) % 3 == 1 || decide (x + s ∉ shell)) &&
    (K (x - s) % 3 == 1 || decide (x - s ∉ shell))

private theorem reads_iff (s : Weight) : reads s = true ↔ Keeps s := by
  have m (y : Weight) : (y ∈ shell → y ∈ matter) ↔ K y % 3 = 1 ∨ y ∉ shell := by
    simp only [matter, List.mem_filter, beq_iff_eq]; tauto
  simp only [reads, Keeps, m, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    decide_eq_true_eq]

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

theorem base : ∀ k ∈ [(0 : Fin 4), 1, 3], Keeps (simple k) ∧
    ∀ i j : Fin 3, i ≠ j → Commutes i j (simple k) := by
  have all : ∀ k ∈ [(0 : Fin 4), 1, 3], reads (simple k) = true ∧
      ∀ i j : Fin 3, i ≠ j → Commutes i j (simple k) := by decide +kernel
  exact fun k h => ⟨(reads_iff _).mp (all k h).1,(all k h).2⟩

theorem charge : ∀ i j : Fin 3, i ≠ j →
    (∀ k ∈ [(0 : Fin 4), 1, 3], transported i j (simple k) = simple k ∧ y6 (simple k) = 0) ∧
    y6 (transported i j (transported i j (simple 2))) = 5 := by decide +kernel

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
