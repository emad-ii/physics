module

public import Reflection.Separation
public import Physics.Cascade.Occupation

@[expose] public section

/-!
# Matching the 81 coordinates
The three moving slots have a common digit minus twice one family indicator.
The first five digits are exactly the balanced digits in Physics.Family.code.
The linear map below reads both parts of Physics.Family.key with the tag doubled.
-/
namespace SignedWords.Packets
open Physics.TwoClocks Physics.Family
set_option maxHeartbeats 2100000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 2048

def fixedDigit (a : Fin 27) (j : ℕ) : ℤ :=
  if a.val = 0 then 0
  else if a.val ≤ 10 then
    if j = (a.val-1)/2 then (if a.val%2=1 then 2 else -2) else 0
  else
    let s (i : ℕ) : ℤ := if (a.val-11).testBit i then 1 else -1
    if j = 4 then -(s 0*s 1*s 2*s 3) else s j

def address (f : Fin 3) (a : Fin 27) : Weight := fun j =>
  if j.val < 5 then fixedDigit a j.val else
  let level : ℤ := if a.val=0 then 2 else if a.val ≤ 10 then 0 else 1
  level - if j.val = 5+f.val then 2 else 0

def wordOf (i : V) := address (slot i).1 (slot i).2

def read (x : Weight) : ℤ × ℤ :=
  (-x 5 - 2*x 6 + 3*x 7,
    x 0 + 8*x 1 + 8^2*x 2 + 8^3*x 3 + 8^4*x 4 - 8^5*(x 5+x 6+x 7))

theorem add_read (x y : Weight) : read (x+y) = read x + read y := by
  ext <;> simp [read] <;> ring

theorem exact_key : ∀ i : V, wordOf i ∈ wordList ∧
    read (wordOf i) = (2*(key i).1,(key i).2) ∧
    weight i = - (wordOf i 5 + wordOf i 6 + wordOf i 7) := by
  decide +kernel

theorem key_injective : Function.Injective key := by
  have t : Function.Injective tag := by unfold Function.Injective; decide +kernel
  have c : Function.Injective Physics.Family.code := by unfold Function.Injective; decide +kernel
  exact fun i j h => Physics.Family.slot_bijective.1
    (Prod.ext (t (congrArg Prod.fst h)) (c (congrArg Prod.snd h)))

theorem inj : Function.Injective wordOf := by
  intro i j e
  have q := congrArg read e
  rw [(exact_key i).2.1,(exact_key j).2.1] at q
  apply key_injective
  have a := Prod.mk.inj q
  exact Prod.ext (by omega) a.2

abbrev W := {x // x ∈ wordList.toFinset}
def point (i : V) : W := ⟨wordOf i,List.mem_toFinset.mpr (exact_key i).1⟩

theorem bijection : Function.Bijective point := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun _ _ h => inj (congrArg Subtype.val h),?_⟩
  have a : Fintype.card V = 81 := by decide +kernel
  rw [a,Fintype.card_coe,List.toFinset_card_of_nodup independent,← source_keys,List.length_map,size.1]

/-- A zero sum of three weights gives a zero sum of their keys. -/
theorem packed {i j k : V} (h : wordOf i + wordOf j + wordOf k = 0) :
    key i + key j + key k = 0 := by
  have e := congrArg read h
  rw [add_read,add_read,(exact_key i).2.1,(exact_key j).2.1,(exact_key k).2.1] at e
  have eq : read 0 = (0,0) := by simp [read]
  rw [eq] at e
  have a := congrArg Prod.fst e
  have b := congrArg Prod.snd e
  simp only [Prod.fst_add,Prod.snd_add] at a b
  exact Prod.ext (by simp only [Prod.fst_add,Prod.fst_zero]; omega) b

noncomputable def equivalence := Equiv.ofBijective point bijection
def signed (i j k : V) : ℂ := Cartan (wordOf i) (wordOf j) (wordOf k)

theorem reindex (f : Weight → ℝ) :
    ∑ i : V, f (wordOf i) = ∑ x ∈ wordList.toFinset, f x := by
  have q := Equiv.sum_comp equivalence (fun x : W => f x.val)
  exact q.trans (Finset.sum_attach wordList.toFinset f)

theorem row (i : V) : ∑ j, ∑ k, ‖signed i j k‖^2 = 20 := by
  have e := (same_response _ (exact_key i).1).2
  unfold amount at e
  unfold signed
  simp_rw [← reindex] at e
  exact e

theorem le (i j k : V) : ‖signed i j k‖^2 ≤ ‖incidence i j k‖^2 := by
  unfold signed Cartan incidence
  by_cases e : wordOf i + wordOf j + wordOf k = 0
  · rw [ite_eq_left e,ite_eq_left (packed e)]
    unfold turn
    split <;> split <;> simp
  · rw [ite_eq_right e]
    simp only [norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
    exact sq_nonneg _

theorem same_size (i j k : V) : ‖signed i j k‖ = ‖incidence i j k‖ := by
  have e (a : V) (_ : a ∈ Finset.univ) :
      ∑ b, ‖signed i a b‖^2 ≤ ∑ b, ‖incidence i a b‖^2 :=
    Finset.sum_le_sum fun b _ => le _ _ _
  have m := (Finset.sum_eq_sum_iff_of_le e).mp ((row i).trans (Physics.Family.diagonal i).symm)
  have t := (Finset.sum_eq_sum_iff_of_le (s:=Finset.univ) (fun b _ => le i j b)).mp
    (m j (Finset.mem_univ _)) k (Finset.mem_univ _)
  nlinarith [norm_nonneg (signed i j k),norm_nonneg (incidence i j k)]

/-- Equal response holds for arbitrary complex superpositions. -/
theorem contraction (x : V → ℂ) :
    (∑ j, ∑ k, ‖∑ i, x i * signed i j k‖ ^ 2) = 20 * ∑ i, ‖x i‖ ^ 2 :=
  Physics.Family.uniform signed same_size x
#print axioms contraction
end SignedWords.Packets
