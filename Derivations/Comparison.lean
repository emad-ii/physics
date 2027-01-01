module

@[expose] public section

namespace Physics.Comparison

universe u v w t
variable {R : Type u} {X : Type v} {Y : Type w} {Z : Type t}

def Exact (permits : R → Prop) (read : R → X → Y) (r : R) : Prop :=
  permits r ∧ ∀ x y, read r x ≠ read r y ↔ ∀ s, permits s → read s x ≠ read s y

def Informative (read : X → Y) : Prop := ∃ x y, read x ≠ read y

theorem exact_iff {permits : R → Prop} {read : R → X → Y} {r : R} :
    Exact permits read r ↔ permits r ∧
      ∀ s, permits s → ∀ x y, read s x = read s y → read r x = read r y := by
  constructor
  · rintro ⟨hr,h⟩
    exact ⟨hr,fun s hs x y e => Classical.byContradiction fun ne => (h x y).mp ne s hs e⟩
  · rintro ⟨hr,h⟩
    exact ⟨hr,fun x y => ⟨fun ne s hs e => ne (h s hs x y e),fun all => all r hr⟩⟩

theorem extension (base : X → Y) (extra : R → X → Z)
    (witness : ∃ s, ∀ x y, base x = base y → extra s x = extra s y) (r : R) :
    Exact (fun _ => True) (fun s x => (base x, extra s x)) r ↔
      ∀ x y, base x = base y → extra r x = extra r y := by
  obtain ⟨s,h⟩ := witness
  rw [exact_iff]
  constructor
  · exact fun ⟨_,k⟩ x y e => congrArg Prod.snd (k s trivial x y (Prod.ext e (h x y e)))
  · exact fun k => ⟨trivial,fun _ _ x y e =>
      Prod.ext (Prod.mk.inj e).1 (k x y (Prod.mk.inj e).1)⟩

end Physics.Comparison
