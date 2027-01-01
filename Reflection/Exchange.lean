module

public import Reflection.Separation
public import Physics.Cascade.SignedAction

@[expose] public section

/-!
# The comparison from ordered pair creation and annihilation
The table `edges` is built without a root reflection or the Cartan cocycle. The sign `negative` of a
moving pair is the parity of the ordered crossing count plus the basis signs of
`Physics.OccupationSigns`. The reverse edge has the opposite sign, so applying the signed operation
twice gives minus one on each moving pair.
-/
namespace SignedWords.Exchange
open Physics.TwoClocks
set_option maxHeartbeats 4000000
set_option maxRecDepth 4500

abbrev Label := Fin 8 × Fin 8 × Bool
abbrev Edge := Weight × Weight × Bool

/-- False is empty, true is full. -/
def endpoint (b : Bool) : Weight := fun _ => if b then 1 else -1

def operation (t : Label) : Weight := fun i =>
  if i = t.1 ∨ i = t.2.1 then -2 * endpoint t.2.2 i else 0

def created (t : Label) := endpoint t.2.2 + operation t

def negative (t : Label) : Bool :=
  let u := endpoint t.2.2
  let cross := ∑ k : Fin 8, if t.1 ≤ k ∧ k < t.2.1 then Physics.OccupationSigns.bit u k else 0
  decide ((Physics.OccupationSigns.twist t.1 t.2.1 u + cross +
    Physics.OccupationSigns.phase u - Physics.OccupationSigns.phase (created t)) % 2 = 1)

def moving := (((List.finRange 8).flatMap fun i =>
  ((List.finRange 8).filter (i < ·)).flatMap fun j =>
  [(i,j,false),(i,j,true)]).filter fun t => decide (joint (operation t) % 3 = 2))

def fixed := wordList.filter fun x =>
  !moving.any (fun t => decide (x = operation t ∨ x = created t))

def edges : List Edge :=
  (moving.flatMap fun t => [(operation t,created t,negative t),
    (created t,operation t,!negative t)]) ++ fixed.map fun x => (x,x,false)

theorem sizes : moving.length = 18 ∧ fixed.length = 45 ∧ edges.length = 81 := by
  decide +kernel

/-- Each of the 81 basis elements occurs once as input and once as output. -/
theorem coverage : (∀ x ∈ wordList, ∃ p ∈ edges, p.2.1 = x) ∧
    (edges.map Prod.fst).Nodup ∧ (edges.map (fun t => t.2.1)).Nodup := by
  decide +kernel

/-- This table inverts the reflection in the root of the empty state, including its signs. -/
theorem matches_turn : ∀ p ∈ edges,
    p.1 ∈ wordList ∧ p.2.1 ∈ wordList ∧ mirror (root 7) p.2.1 = p.1 ∧
      change (root 7) p.2.1 = p.2.2 := by
  decide +kernel

def respects (T : Cochain) : Prop := ∀ a ∈ edges, ∀ b ∈ edges, ∀ c ∈ edges,
  T a.1 b.1 c.1 =
    turn (triple a.2.2 b.2.2 c.2.2) (T a.2.1 b.2.1 c.2.1)

theorem exchange_iff (T : Cochain) :
    respects T ↔ compatible T (root 7) := by
  constructor
  · intro h x hx y hy z hz
    obtain ⟨a,ha,rfl⟩ := coverage.1 _ hx
    obtain ⟨b,hb,rfl⟩ := coverage.1 _ hy
    obtain ⟨c,hc,rfl⟩ := coverage.1 _ hz
    obtain ⟨_,_,u,p⟩ := matches_turn _ ha
    obtain ⟨_,_,v,q⟩ := matches_turn _ hb
    obtain ⟨_,_,w,r⟩ := matches_turn _ hc
    rw [u,v,w,p,q,r]
    exact h _ ha _ hb _ hc
  · intro h a ha b hb c hc
    obtain ⟨_,hx,u,p⟩ := matches_turn _ ha
    obtain ⟨_,hy,v,q⟩ := matches_turn _ hb
    obtain ⟨_,hz,w,r⟩ := matches_turn _ hc
    have t := h _ hx _ hy _ hz
    rwa [u,v,w,p,q,r] at t

theorem seven {i : ℕ} (h : i ∈ directions) (lt : i < 7) : root i ∈ operators := by
  have a := source_directions.1 i h
  exact List.mem_filter.mpr ⟨a.2.2 lt,decide_eq_true a.1⟩

theorem all_equivalent (T : Cochain) :
    ((∀ r ∈ operators, compatible T r) ∧ respects T) ↔
      (∀ r ∈ neutral, compatible T r) := by
  rw [exchange_iff]
  constructor
  · rintro ⟨p,q⟩
    apply (all_turns T).mpr
    intro i hi
    by_cases a : i < 7
    · exact p _ (seven hi a)
    · have b := (bounds i).mp hi
      have e : i = 7 := by omega
      subst i
      exact q
  · intro h
    exact ⟨fun r hr => h r (op_even _ hr).1,h _ (includes 7 (by decide))⟩

/-- Coefficients are otherwise arbitrary. Neither the existence of this
operation nor a coordinate count asserts that a free T must respect it. -/
theorem classification (T : Cochain) :
    ((∀ r ∈ operators, compatible T r) ∧ respects T) ↔ ∃! s : ℂ, agrees T s :=
  (all_equivalent T).trans (all_rigidity T)

theorem extra : (∀ r ∈ operators, compatible alternateSign r) ∧ ¬ respects alternateSign :=
  ⟨op_invariant,fun e => separates ((exchange_iff _).mp e)⟩

#print axioms classification
#print axioms extra
end SignedWords.Exchange
