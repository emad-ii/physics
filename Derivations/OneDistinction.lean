module

public import Derivations.VacuumComparison

@[expose] public section

/- For each pair of backgrounds, the only datum retained is whether
the two vacuum answers differ. Neither value is prescribed. -/
open FieldTheory.Cartan FieldTheory.Cartan.Naturality FieldTheory.Cartan.HigherNaturality
open FieldTheory.Cartan.HigherDimensionWitness Single.Dimension Physics.RealContinuation

namespace Physics.Uniform
noncomputable section
variable {n : ℕ} {H : ℝ}
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000


def distinguishes (H k : ℝ) (r : Biv n × Vec n) : Prop :=
  (uniform n H).vacuum r (probe n H) ≠ (uniform n H).vacuum r (probe n k)

theorem ordinary (H k : ℝ) (hk : k^2 ≠ H^2) {i j : Fin n} (h : i ≠ j) :
    distinguishes H k (tors i j,lin H i j) := by
  have e (c : ℝ) :
      (uniform n H).vacuum (tors i j,lin H i j) (probe n c) ↔ c^2-H^2 = 0 :=
    on_curved fun _ _ => lin_const H _ _ _ _ h
  exact fun z => hk (sub_eq_zero.mp ((e k).mp (z.mp ((e H).mpr (sub_self _)))))

theorem separates_iff (H k : ℝ) (hk : k^2 ≠ H^2) (n : ℕ) :
    Distinguish H n H k ↔ n+1 = 4 := by
  rw [anyTwo]
  simp [hk]

def answer (H k : ℝ) (n : ℕ) (p : Prop) : Prop :=
  ∃ r, (uniform n H).admissible r ∧ (p ↔ distinguishes H k r)

theorem one_answer (H k : ℝ) (hk : k^2 ≠ H^2) (n : ℕ) :
    (∃! p : Prop, answer H k n p) ↔ n+1 = 4 := by
  rw [←separates_iff H k hk n]
  constructor
  · rintro ⟨p,⟨s,hs,_⟩,unique⟩
    have ge : 1 < n := lt_of_not_ge fun l => none_low l hs
    let i : Fin n := ⟨0,by omega⟩
    let j : Fin n := ⟨1,ge⟩
    have ne : i ≠ j := by simp [i,j]
    have q := explicit_admissible H (tors i j,lin H i j) (.inl ⟨i,j,ne,rfl⟩)
    have positive : True = p :=
      unique _ ⟨_,q,iff_of_true trivial (ordinary H k hk ne)⟩
    refine ⟨⟨s,hs⟩,fun r hr => ?_⟩
    change distinguishes H k r
    rw [unique _ ⟨r,hr,Iff.rfl⟩,←positive]
    trivial
  · rintro ⟨⟨r,hr⟩,all⟩
    exact ⟨True,⟨r,hr,iff_of_true trivial (all r hr)⟩,fun _ ⟨s,hs,e⟩ =>
      propext (iff_of_true (e.mpr (all s hs)) trivial)⟩

theorem full_iff (H k : ℝ) (hk : k^2 ≠ H^2) (n : ℕ) :
    (∃! p : Prop, answer H k n p) ↔ ∃! V, realized (uniform n H) V := by
  rw [one_answer H k hk n,uniform_uniqueVacuum]

end
end Physics.Uniform
