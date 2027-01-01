module

public import Physics.Cascade.Roots

@[expose] public section

namespace Physics.Pairing
noncomputable section
open TwoClocks Rotation Matrix
set_option maxHeartbeats 4800000
set_option synthInstance.maxSize 1024

def orderedForm (i j : Fin 3) : Matrix Addr Addr ℂ :=
  fun u v => contraction i j (vertex i j u) (vertex i j v)

/-- The two leaves of each star have a common coordinate after sign normalization. -/
def anchor : Addr → Option Addr
  | .inl _ => none
  | .inr (.inl ((0,2),l)) => some (.inr (.inl ((2,0),l)))
  | .inr (.inl ((2,0),l)) => some (.inr (.inl ((2,0),l)))
  | .inr v => if (index v).isSome then none else some (.inr v)

def keep (f : Addr → ℂ) (u : Addr) : ℂ := (anchor u).elim 0 f

/-- Take the 46 isolated vertices and one leaf of each of the five stars,
in the same order as the transported list of roots. -/
def free : List Addr :=
  (indices.filter fun u => (neighbors u).isEmpty) ++
    (List.finRange 5).map fun l => .inr (.inl ((2,0),l))

private theorem equations (f : Addr → ℂ) :
    skew (1-P) *ᵥ f = 0 ↔ f = keep f := by
  let y (a b : Fin 3) (l : Fin 5) := f (.inr (.inl ((a,b),l)))
  have row (a : Fin 3) (l : Fin 5) :
      (skew (1-P) *ᵥ f) (.inl (a,l)) =
        ![-y 1 2 l, y 0 2 l - y 2 0 l, y 1 0 l] a := by
    fin_cases a <;> simp [mulVec,dotProduct,skew,Fintype.sum_sum_type,Fintype.sum_prod_type,
      Fin.sum_univ_three,Physics.Pairing.rect,index,orientation,y,ite_mul]
    abel
  have col (r : Output) : (skew (1-P) *ᵥ f) (.inr r) =
      orientation r * (index r).elim 0 (fun k => f (.inl k)) := by
    cases e : index r <;> simp [mulVec,dotProduct,skew,Fintype.sum_sum_type,Physics.Pairing.rect,e,ite_mul]
  constructor
  · intro h
    have c := col
    simp only [h,Pi.zero_apply] at c
    simp only [h,Pi.zero_apply] at row
    funext u
    rcases u with ⟨a,l⟩|⟨⟨a,b⟩,l⟩|l
    · have x := c (.inl ((1,2),l))
      have z := c (.inl ((1,0),l))
      have w := c (.inl ((2,0),l))
      fin_cases a <;> simp [index,orientation,keep,anchor] at x z w ⊢ <;> grind only
    · have x := row 0 l
      have z := row 1 l
      have w := row 2 l
      fin_cases a <;> fin_cases b <;> simp [index,keep,anchor,y] at x z w ⊢ <;> grind only
    · rfl
  · intro h
    funext u
    rcases u with ⟨a,l⟩ | r
    · rw [row]
      unfold y
      rw [h]
      fin_cases a <;> simp [keep,anchor,index]
    · rw [col]
      rw [h]
      cases index r <;> simp [keep,anchor]

/-- The sign change is diagonal and involutive. A vector belongs to the
kernel precisely when its signed coordinates are reconstructed by `keep`.
Each copied coordinate has its anchor's transported weight. -/
def OrderedKernel : Prop := ∀ i j : Fin 3, i ≠ j →
  let w := label ∘ transported i j ∘ vertex i j
  ∃ d : Addr → ℂ, (∀ u, d u ^ 2 = 1) ∧
    (∀ u v, orderedForm i j u v = d u * skew (1-P) u v * d v) ∧
    (∀ f, orderedForm i j *ᵥ f = 0 ↔ d*f = keep (d*f)) ∧
    (∀ u v, anchor u = some v → v ∈ free ∧ w u = w v) ∧
    (∀ f : Addr → ℂ, ∃! g, orderedForm i j *ᵥ g = 0 ∧ ∀ u ∈ free, g u = f u) ∧
    free.Nodup ∧ free.length = 51 ∧ (free.map w).Perm (generation ++ generation ++ generation)

theorem orderedKernel (g : GraphFacts) (signs : SignedContraction) : OrderedKernel := by
  have cert : ∀ i j : Fin 3, i ≠ j →
      let w := label ∘ transported i j ∘ vertex i j
      (∀ u ∈ indices, (anchor u).all fun v => ((free.any fun r => decide (r = v)) && w u == w v)) ∧
      free.map w = labels i j (rest i j) := by decide +kernel
  intro i j h w
  obtain ⟨d,s,e⟩ := signs i j h
  change ∀ u v, orderedForm i j u v = d u * skew (1-P) u v * d v at e
  have ker : ∀ f, orderedForm i j *ᵥ f = 0 ↔ d*f = keep (d*f) := by
    intro f
    rw [← equations,funext_iff,funext_iff]
    apply forall_congr'
    intro u
    have nd : d u ≠ 0 := by intro k; simpa [k] using s u
    simp only [mulVec,dotProduct,e,Pi.mul_apply,Pi.zero_apply,mul_assoc,
      ← Finset.mul_sum,mul_eq_zero,nd,false_or]
  have anchors : ∀ u v, anchor u = some v → v ∈ free ∧ w u = w v := by
    intro u v hv
    have k := (cert i j h).1 u (Physics.Pairing.all_indices u)
    simpa [hv,w] using k
  refine ⟨d,s,e,ker,anchors,?_,by decide +kernel,by decide +kernel,?_⟩
  · have fixed : ∀ v ∈ free, anchor v = some v := by decide +kernel
    have undo (x : Addr → ℂ) : d * (d * x) = x := by
      funext u
      simp only [Pi.mul_apply, ← mul_assoc, ← sq, s, one_mul]
    intro f
    let g := d * keep (d*f)
    have determines (k : Addr → ℂ) (hk : ∀ u ∈ free, k u = f u) :
        keep (d*k) = keep (d*f) := by
      funext u
      unfold keep
      cases hu : anchor u with
      | none => rfl
      | some v => exact congrArg (d v * ·) (hk v (anchors u v hu).1)
    have same (u) (hu : u ∈ free) : g u = f u := by
      have eq := fixed u hu
      simpa only [g,Pi.mul_apply,keep,eq,Option.elim_some] using congrFun (undo f) u
    refine ⟨g,⟨(ker g).mpr ((undo _).trans (determines g same).symm),same⟩,?_⟩
    intro k hk
    exact (undo k).symm.trans (congrArg (d * ·) (((ker k).mp hk.1).trans (determines k hk.2)))
  · rw [(cert i j h).2]
    exact (g.weights i j h).2

end
end Physics.Pairing
