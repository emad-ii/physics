module

public import Mathlib.Data.Fintype.Pi

@[expose] public section

section
namespace Foundation.Root

universe u v

/-- An inference system specifies which contexts are consistent and which sentences each context
entails. Both predicates are arbitrary. `Physics.Consequences` collects the physical properties of
the law. -/
structure Consequence (L : Type u) (Ctx : Type v) where
  consistent : Ctx → Prop
  valid : Ctx → L → Prop

namespace Consequence

variable {L : Type u} {Ctx : Type v} (S : Consequence L Ctx)

/-- A consistent inference pairs a consistent context with a sentence it entails. -/
def CI (instance_ : Ctx × L) : Prop :=
  S.consistent instance_.1 ∧ S.valid instance_.1 instance_.2

/-- A system has a consistent inference when some consistent context entails some sentence. -/
def MU : Prop := ∃ instance_, S.CI instance_

end Consequence

end Foundation.Root
end

section
namespace Equilibrium.Context
open Foundation.Root
universe u v
variable {L : Type u} {G : Type v} (S : Consequence L G)

def Attainable {n : Nat} (f : Fin n → Bool) : Prop :=
  ∃ (g : G) (c : L) (T : Fin n → G → L → Prop),
    (∀ i a b, T i a b → S.CI (a,b)) ∧ (∀ i, f i = true ↔ T i g c)

theorem attainable_iff {n} (f : Fin n → Bool) :
    Attainable S f ↔ ∃ x, ∀ i, f i = true → S.CI x := by
  constructor
  · rintro ⟨g,c,T,sound,bits⟩
    exact ⟨(g,c),fun i e => sound i g c ((bits i).mp e)⟩
  · rintro ⟨⟨g,c⟩,h⟩
    exact ⟨g,c,fun i a b => f i = true ∧ S.CI (a,b),fun _ _ _ t => t.2,
      fun i => ⟨fun e => ⟨e,h i e⟩,fun t => t.1⟩⟩

theorem all_of_mu (m : S.MU) {n} (f : Fin n → Bool) : Attainable S f := by
  obtain ⟨x,h⟩ := m
  exact (attainable_iff S f).mpr ⟨x,fun _ _ => h⟩

/-- Construct the sound tests directly from a single consistent inference. -/
theorem all_of_mu_direct (m : S.MU) {n} (f : Fin n → Bool) : Attainable S f := by
  obtain ⟨⟨g,c⟩,h⟩ := m
  exact ⟨g,c,fun i a b => f i = true ∧ S.CI (a,b),fun _ _ _ t => t.2,
    fun _ => ⟨fun e => ⟨e,h⟩,fun t => t.1⟩⟩

theorem mu_of_true {n} {f : Fin n → Bool} (a : Attainable S f) (i : Fin n)
    (h : f i = true) : S.MU := by
  obtain ⟨x,t⟩ := (attainable_iff S f).mp a
  exact ⟨x,t i h⟩

theorem everyPattern : S.MU ↔ ∀ n (f : Fin n → Bool), Attainable S f :=
  ⟨fun m _ => all_of_mu S m, fun all =>
    mu_of_true S (all 1 fun _ => true) ⟨0,Nat.zero_lt_succ 0⟩ rfl⟩

/-- Encoding on pairs is total even if one sort is empty. -/
def premise (x : G × L) : Prop := S.consistent x.1
def step (x y : G × L) : Prop := S.valid x.1 y.2

noncomputable def patterns (n : ℕ) : Finset (Fin n → Bool) := by
  classical
  exact Finset.univ.filter (Attainable S)

end Equilibrium.Context
end
