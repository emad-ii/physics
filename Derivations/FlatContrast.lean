module

public import Derivations.OneDistinction

@[expose] public section

/- With a positive scale, flat space is a canonical second patch.
At zero scale the comparison works against any nonflat one. -/
open FieldTheory.Cartan FieldTheory.Cartan.Naturality FieldTheory.Cartan.HigherNaturality
open FieldTheory.Cartan.HigherDimensionWitness Single.Dimension Physics.RealContinuation

namespace Physics.Uniform
noncomputable section
variable {n : ℕ} {H : ℝ}
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000

theorem flat (H : ℝ) (p : H ≠ 0) (n : ℕ) :
    (∃! bit : Prop, answer H 0 n bit) ↔ n+1 = 4 :=
  one_answer H 0 (by simpa using (pow_ne_zero 2 p).symm) n

theorem zero (k : ℝ) (p : k ≠ 0) (n : ℕ) :
    (∃! bit : Prop, answer 0 k n bit) ↔ n+1 = 4 :=
  one_answer 0 k (by simpa using pow_ne_zero 2 p) n

theorem actual_answer (H k : ℝ) (hk : k^2 ≠ H^2) (n : ℕ)
    (one : ∃! bit : Prop, answer H k n bit) :
    ∀ r, (uniform n H).admissible r →
      (uniform n H).vacuum r (probe n H) ∧
      ¬ (uniform n H).vacuum r (probe n k) := by
  have dim := (one_answer H k hk n).mp one
  obtain rfl : n = 3 := by omega
  have c := ((uniform_only_four H 3).mpr rfl).2.1
  have ne : (0 : Fin 3) ≠ 1 := by decide
  have q := explicit_admissible H (tors 0 1,lin H 0 1) (.inl ⟨0,1,ne,rfl⟩)
  have u := on_curved (H:=H) (i:=0) (j:=1) (k:=H) (V:=lin H (0 : Fin 3) 1)
    (f:=H^2-H^2) fun e a => lin_const H _ _ _ _ ne
  intro r hr
  have l := (c _ _ q hr _).mp (u.mpr (sub_self _))
  exact ⟨l,fun t => ((separates_iff H k hk 3).mpr rfl).2 r hr (propext (iff_of_true l t))⟩

/-- Swapping the sign, rescaling both arguments, or using a different
non-reference patch leaves the full conclusion unchanged. -/
theorem invariant (H k H' k' : ℝ) (h : k^2 ≠ H^2) (h' : k'^2 ≠ H'^2) (n : ℕ) :
    (∃! p, answer H k n p) ↔ ∃! p, answer H' k' n p := by
  rw [one_answer H k h,one_answer H' k' h']

end
end Physics.Uniform
