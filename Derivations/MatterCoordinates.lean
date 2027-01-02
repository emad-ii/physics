module

public import Derivations.OccupationKernel

@[expose] public section

/-! # The 81 coordinates

The clock level and the five transported entries distinguish the original
addresses. In each level they give a vector, a dual, a fourth exterior
power, a second exterior power and two singlets. Counting with the kernel
roles attached also identifies the five links of the signed contraction.
-/

namespace Physics.MatterAction
open Pairing DeterminantOne KernelSymmetry OccupationKernel
open scoped Matrix
set_option maxHeartbeats 4800000
set_option synthInstance.maxSize 1024

abbrev Index := Fin 5
abbrev Edge := {p : Index × Index // p.1 < p.2}
abbrev Site := Fin 3 × (Index ⊕ Index ⊕ Index ⊕ Edge ⊕ Bool)
def vector (k : Fin 3) (a : Index) : Site := (k, .inl a)
def dual (k : Fin 3) (a : Index) : Site := (k, .inr (.inl a))
def fourth (k : Fin 3) (a : Index) : Site := (k, .inr (.inr (.inl a)))
def second (k : Fin 3) (p : Edge) : Site := (k, .inr (.inr (.inr (.inl p))))

def unit (a : Index) : Slots := Pi.single a 1

def weight : Site → Slots
  | (_, .inl a) => unit a
  | (_, .inr (.inl a)) => -unit a
  | (_, .inr (.inr (.inl a))) => 1 - unit a
  | (_, .inr (.inr (.inr (.inl p)))) => unit p.val.1 + unit p.val.2
  | (_, .inr (.inr (.inr (.inr _)))) => 0

/-- The even roots and the sign vectors use different integer scales. -/
def raw (s : Site) : Slots :=
  fun a => 2 * weight s a - match s.2 with
    | .inl _ | .inr (.inl _) => 0
    | .inr (.inr (.inr (.inr b))) => if b then 1 else 0
    | _ => 1

theorem normalize : ∀ s, occupation (raw s) = weight s := by decide +kernel

/-- 0 vanishes, 1 follows its partner, 2 is that partner and 3 is free. -/
def kind : Site → ℕ
  | (_, .inl _) => 0
  | (k, .inr (.inl _)) => ![3,0,2] k
  | (k, .inr (.inr (.inl _))) => ![1,0,3] k
  | _ => 3

def mark : Addr → ℕ
  | .inr (.inl ((0,2),_)) => 1
  | .inr (.inl ((2,0),_)) => 2
  | a => if (anchor a).isSome then 3 else 0

def actual (i j : Fin 3) (a : Addr) := (TwoClocks.K (vertex i j a), KernelSymmetry.weights i j a)
def model (s : Site) := (Cubic.freq s.1,raw s)

theorem identifiable : Function.Injective model := by
  have key : ∀ s t : Site, model s = model t → s = t := by decide +kernel
  exact fun _ _ => key _ _

private theorem census : ∀ i j : Fin 3, i ≠ j →
    Finset.univ.val.map (fun a => (actual i j a, mark a)) =
      Finset.univ.val.map (fun s => (model s, kind s)) := by
  decide +kernel

private theorem match_by_counts {X Y Z : Type} [Fintype X] [Fintype Y] [DecidableEq Z]
    (f : X → Z) (g : Y → Z) (h : Finset.univ.val.map f = Finset.univ.val.map g) :
    ∃ e : X ≃ Y, ∀ a, g (e a) = f a := by
  have counts (z : Z) : Fintype.card {a // f a = z} = Fintype.card {b // g b = z} := by
    have t := congrArg (Multiset.count z) h
    rw [Multiset.count_map, Multiset.count_map] at t
    rw [Fintype.card_subtype,Fintype.card_subtype]
    simpa only [eq_comm, Finset.card, Finset.filter_val] using t
  let k := fun z => Fintype.equivOfCardEq (counts z)
  exact ⟨Equiv.ofFiberEquiv k, Equiv.ofFiberEquiv_map k⟩

theorem layout {i j : Fin 3} (h : i ≠ j) :
    ∃ e : Addr ≃ Site, (∀ a, model (e a) = actual i j a) ∧ (∀ a, kind (e a) = mark a) := by
  obtain ⟨e,p⟩ := match_by_counts _ _ (census i j h)
  exact ⟨e, fun a => congrArg Prod.fst (p a), fun a => congrArg Prod.snd (p a)⟩

theorem uniqueLayout {i j : Fin 3} (h : i ≠ j) :
    ∃! e : Addr ≃ Site, ∀ a, model (e a) = actual i j a := by
  obtain ⟨e,p,_⟩ := layout h
  exact ⟨e,p,fun v q => Equiv.ext fun a => identifiable ((q a).trans (p a).symm)⟩

end Physics.MatterAction
