module

public import Determination

@[expose] public section

namespace Physics.Opposite
noncomputable section
open Foundation.Root Dynamics.OneStructure
universe u v
variable {L : Type u} {G : Type v} (S : Consequence L G)

def Question := {T : G → L → Prop // ∀ g l, T g l → S.CI (g,l)}

variable {S} in
def Question.opposite (T : Question S) : Question S :=
  ⟨fun g l => S.CI (g,l) ∧ ¬T.val g l, fun _ _ h => h.1⟩

variable {S} in
open Classical in
def answers (a : G × L) {n : ℕ} (T : Fin n → Question S) : Fin n → Bool :=
  fun i => decide ((T i).val a.1 a.2)

def Neutral {n : ℕ} (w : (Fin n → Bool) → ℝ) : Prop :=
  (∑ f, w f) = 1 ∧ ∀ a, S.CI a → ∀ (T : Fin n → Question S) i,
    w (answers a (Function.update T i (T i).opposite)) = w (answers a T)

theorem balanced_iff (m : S.MU) {d : ℕ} (w : (Fin (d+3) → Bool) → ℝ) :
    Neutral S w ↔ Score.Balanced w := by
  classical
  obtain ⟨a,ha⟩ := m
  refine and_congr_right fun _ => ⟨fun h mask f => ?_,fun h a _ T i => ?_⟩
  · have one (f : Fin (d+3) → Bool) (i b) : w (Function.update f i b) = w f := by
      obtain ⟨T,rfl⟩ : ∃ T : Fin (d+3) → Question S, answers a T = f :=
        ⟨fun i => ⟨fun g l => f i = true ∧ S.CI (g,l),fun _ _ h => h.2⟩,
          funext fun i => by simp [answers, show S.CI (a.1,a.2) from ha]⟩
      have o : answers a (Function.update T i (T i).opposite) =
          Function.update (answers a T) i !(answers a T i) := by
        funext j
        by_cases e : j = i
        · subst j
          rw [answers, Function.update_self, Function.update_self, answers, ← decide_not]
          exact decide_eq_decide.mpr (and_iff_right ha)
        · simp [answers, e]
      by_cases e : b = answers a T i
      · rw [e, Function.update_eq_self]
      · rw [Bool.eq_not.mpr e, ← o, h a ha]
    have some (s : Finset (Fin (d+3))) (g) : w (s.piecewise g f) = w f := by
      induction s using Finset.induction_on with
      | empty => rw [Finset.piecewise_empty]
      | insert i s _ ih => rw [Finset.piecewise_insert, one, ih]
    simpa using some Finset.univ _
  · rw [← h (fun j => xor (answers a (Function.update T i (T i).opposite) j) (answers a T j))
      (answers a T)]
    simp

theorem matches_iff (m : S.MU) {d : ℕ} (p : M d × M d) (w loss c) :
    Score.Matches p w loss c ↔ Neutral S w ∧ loss 1 + loss (-1) = 2 ∧
      (∃ B : (Fin (d+3) → ℝ) → (Fin (d+3) → ℝ) → ℝ, (∀ x y, B x y = B y x) ∧
        (∀ x y z, B (x+y) z = B x z + B y z) ∧ (∀ t : ℝ, ∀ x y, B (t • x) y = t * B x y) ∧
        (∀ x, B x x = Score.cost w loss x) ∧
        ∀ i j, p.1 i j = B (BinaryComparison.label i) (BinaryComparison.label j)) ∧
      AtTheRecord.Complete (Score.shifted w loss c) (fun x => p.2.mulVec x) :=
  and_congr (balanced_iff S m w).symm Iff.rfl
end
end Physics.Opposite
