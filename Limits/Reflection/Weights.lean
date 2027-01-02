module

public import Limits.Reflection.FiniteChecks

@[expose] public section

namespace SignedWords
open Physics.TwoClocks
set_option maxHeartbeats 6500000
set_option maxRecDepth 4000

theorem exact_inner : ∀ i ∈ directions, ∀ x ∈ keys,
    4 * inner (root i) (word x) = ∑ j, root i j * word x j := by
  decide +kernel

theorem on_support : ∀ e ∈ pairs,
    word e.1 + word e.2 + word (e.1 ^^^ e.2) = 0 ∧
    phase e.1 e.2 = decide (Physics.Rotation.sign (word e.1) (word e.2) % 2 = 1) := by
  decide +kernel

theorem distinct : keys.Nodup := by decide +kernel
theorem independent : wordList.Nodup := by decide +kernel

end SignedWords
