/-
Source dependence of the cascade

Steps 2–6 and assembly constrain a table and a law. Only the words
condition tests that table against the original consequence system.
The proof below uses the source itself when restoring the words entry.
-/
import Cascade

namespace SourceCheck
open Foundation.Root Physics Physics.Entries Physics.Entailment Equilibrium.Context
universe u v w r
variable {L : Type u} {G : Type v} {A : Type w} {B : Type r}
variable (S : Consequence L G)

/-- Deleting the words condition erases all dependence on the source.
Even the sentence and context types can be changed. -/
theorem erased (T : Consequence A B) (y : Entries.Pair) :
    Holds S {.words}ᶜ y ↔ Holds T {.words}ᶜ y := by
  unfold Holds
  refine and_congr_left' (forall_congr' fun h => forall_congr' fun i =>
    forall_congr' fun hi => ?_)
  cases i with
  | words => exact (hi rfl).elim
  | _ => rfl

/-- The score test at d = 0 requires every three-bit word in the table.
This statement alone gives no witness of attainability in S. -/
theorem triples (y : Entries.Pair) (h : ℝ) (q : Holds S {.words}ᶜ y) :
    ∀ f : Fin 3 → Bool, f ∈ (y.1 h .words : Words) 3 := by
  have scores : Entailment.compatible (y.1 h .words) (y.1 h .scores) :=
    q.1 h .scores (by decide)
  exact (ScoreComparison.closed_iff _).mp (((Comparison.scores_iff _ _).mpr scores 0).1)

/-- With one consistent inference in S, replace the words entry by S's
own attainable patterns. Keep every other entry and the law unchanged. -/
theorem restore (y : Entries.Pair) (q : Holds S {.words}ᶜ y) (m : S.MU) :
    ∃ x, Entailment.run S (x,y.2) ∧
      ∀ h i, i ≠ .words → x h i = y.1 h i := by
  let x (h : ℝ) : Trial := fun i => match i with
    | .words => patterns S
    | i => y.1 h i
  refine ⟨x,⟨?_,q.2⟩,?_⟩
  · intro h i
    have old := q.1 h i
    cases i with
    | words => exact (Corollaries.first S h _).mpr rfl
    | scores =>
      intro d
      obtain ⟨w,loss,c,_,matchesScore⟩ := old (by decide) d
      refine ⟨w,loss,c,fun f _ => ?_,matchesScore⟩
      change f ∈ patterns S (d+3)
      simp [patterns,all_of_mu S m]
    | _ => exact old (by decide)
  · intro h i ne
    cases i <;> first | exact absurd rfl ne | rfl

/-- A single attainable all-true triple suffices for the same conclusion. -/
theorem oneTriple (y : Entries.Pair) (q : Holds S {.words}ᶜ y) :
    Attainable S (fun _ : Fin 3 => true) ↔ ∃ x, Entailment.run S (x,y.2) := by
  constructor
  · intro a
    obtain ⟨x,run,_⟩ := restore S y q (mu_of_true S a 0 rfl)
    exact ⟨x,run⟩
  · rintro ⟨x,run⟩
    exact all_of_mu S ((six S _).mp run).1 _

/-- Soundness at width three at any one scale is equivalent to a full
run of S with this law. The full run may correct the shorter words. -/
theorem sourceTest (y : Entries.Pair) (h : ℝ) (q : Holds S {.words}ᶜ y) :
    (∀ f : Fin 3 → Bool, f ∈ (y.1 h .words : Words) 3 → Attainable S f) ↔
      ∃ x, Entailment.run S (x,y.2) := by
  rw [← oneTriple S y q]
  exact ⟨fun sound => sound _ (triples S y h q _),
    fun a f _ => all_of_mu S (mu_of_true S a 0 rfl) f⟩

/-- A source with no consistent inference has no full run at any law. -/
theorem noRun (m : ¬ S.MU) (z : AllScales) : ¬ ∃ x, Entailment.run S (x,z) :=
  fun ⟨_,r⟩ => m ((six S _).mp r).1

#print axioms erased
#print axioms triples
#print axioms restore
#print axioms oneTriple
#print axioms sourceTest
#print axioms noRun

end SourceCheck
