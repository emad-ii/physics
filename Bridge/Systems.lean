module

public import Formulation
public import Physics.Inference.Context

@[expose] public section


noncomputable section
namespace Palomar

universe u v
variable {L : Type u} {G : Type v}

def Consequence.stock (S : Consequence L G) : Foundation.Root.Consequence L G :=
  ⟨S.consistent,S.valid⟩

def systemsEquiv (L : Type u) (G : Type v) : Consequence L G ≃ Foundation.Root.Consequence L G where
  toFun := Consequence.stock
  invFun S := ⟨S.consistent,S.valid⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem mu_stock (S : Consequence L G) : S.MU ↔ S.stock.MU := Iff.rfl

theorem patterns_stock (S : Consequence L G) (n : ℕ) :
    patterns S n = Equilibrium.Context.patterns S.stock n := by
  classical
  ext f
  simp only [patterns, Equilibrium.Context.patterns, Finset.mem_filter]
  rfl

theorem matchesScores_stock (S : Consequence L G) (d : ℕ) (q : M d × M d) :
    matchesScores (patterns S (d+3)) q ↔
      InferenceOpening.matchesScores (Equilibrium.Context.patterns S.stock (d+3)) q := by
  rw [patterns_stock]
  exact Iff.rfl

end Palomar
end
