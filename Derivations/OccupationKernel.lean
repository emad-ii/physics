module

public import Derivations.KernelSymmetry

@[expose] public section

/-! # Occupation charges of the matter kernel

Compare the surviving charges with three copies of the even occupations
and three extra zero weights. Equality with multiplicity characterizes
traceless directions.
-/

namespace Physics.OccupationKernel
open Pairing DeterminantOne KernelSymmetry

/-- Signs ±1 give occupation bits. Even coordinates are halved. -/
def occupation (x : Slots) : Slots := fun a => (x a + x 0 % 2) / 2

def bits : List (Fin 5 → Bool) :=
  ((List.range 32).map fun n i => n.testBit i.val).filter fun x =>
    (Finset.univ.filter fun i => x i).card % 2 == 0

theorem complete : bits.Nodup ∧ bits.length = 16 ∧
    ∀ x : Family.EvenFive, x.val ∈ bits := by decide +kernel

def packet : List Slots := bits.map fun x a => if x a then 1 else 0

def target := packet ++ packet ++ packet ++ [0,0,0]

def source (i j : Fin 3) := free.map fun u => occupation (weights i j u)

theorem representatives : ∀ i j : Fin 3, i ≠ j →
    (source i j).Perm (families.map occupation) := by decide +kernel

private def relative (x : Slots) : Slots := fun a => x a - x 0

private theorem relative_list :
    ((families.map occupation).map relative).Perm (target.map relative) := by
  decide +kernel

private theorem excess :
    (families.map occupation).sum - target.sum = fun _ => (-10 : ℤ) := by
  decide +kernel

noncomputable section

private theorem shift (m : Fin 5 → ℝ) (x : Slots) :
    charge m (relative x) = charge m x - (∑ k, m k) * x 0 := by
  simp [charge,relative,mul_sub,Finset.sum_sub_distrib,Finset.sum_mul]

private theorem total (m : Fin 5 → ℝ) (xs : List Slots) :
    (xs.map (charge m)).sum = charge m xs.sum := by
  induction xs with
  | nil => simp [charge]
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,ih,List.sum_cons]
    simp [charge,mul_add,Finset.sum_add_distrib]

def Matches (i j : Fin 3) (m : Fin 5 → ℝ) :=
  ((source i j).map (charge m)).Perm (target.map (charge m))

theorem matches_iff {i j : Fin 3} (h : i ≠ j) (m : Fin 5 → ℝ) :
    Matches i j m ↔ ∑ k, m k = 0 := by
  have a := (representatives i j h).map (charge m)
  constructor
  · intro p
    have e := (a.symm.trans p).sum_eq
    rw [total,total] at e
    have t : charge m ((families.map occupation).sum - target.sum) = 0 := by
      rw [← sub_eq_zero] at e
      simpa [charge,mul_sub,Finset.sum_sub_distrib] using e
    rw [excess] at t
    simpa [charge,← Finset.sum_mul] using t
  · intro e
    have eq : charge m ∘ relative = charge m := by
      ext x
      simp [shift,e]
    apply a.trans
    have forget (xs : List Slots) :
        (xs.map relative).map (charge m) = xs.map (charge m) := by
      rw [List.map_map,eq]
    simpa only [forget] using relative_list.map (charge m)

theorem cancellation {i j : Fin 3} (h : i ≠ j) (m : Fin 5 → ℝ) :
    Matches i j m ↔ Cancels i j m := by
  rw [matches_iff h,cancels_iff h]

end
end Physics.OccupationKernel
