module

public import Limits.FourteenEvents

@[expose] public section

/- Two distinct positions in a correlation carry more information than
an observation restricted to the diagonal. -/
namespace Physics.EventPairs
noncomputable section
open EightCurrent Matrix
open FieldTheory.Vacuum FieldTheory.Vacuum.ConcreteWeyl FieldTheory.Vacuum.Geometry
open Complex (I)
open scoped ComplexOrder
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 140000


abbrev Signal := Fin 8 → ℂ
abbrev Site := FrameBoost.S
variable {ι : Type} {E : ι → Columns}

def field (E : ι → Columns) (v : Signal) := fun i => E i *ᵥ v
def links (E : ι → Columns) (M : Eight) := fun i j => E i * M * (E j)ᴴ

theorem columns {α : Type} {M N : Matrix (Fin 8) α ℂ} (s : Function.Injective (field E))
    (h : ∀ i, E i * M = E i * N) : M = N := by
  ext i k
  have t : M.col k = N.col k :=
    s (funext fun j => congrArg (fun B => Matrix.col B k) (h j))
  exact congrFun t i

theorem unseen (h : ¬ Function.Injective (field E)) :
    ∃ v : Signal, v ≠ 0 ∧ (vecMulVec v (star v)).PosSemidef ∧
      vecMulVec v (star v) ≠ (0 : Eight) ∧ links E (vecMulVec v (star v)) = 0 := by
  have e : ∃ x y, field E x = field E y ∧ x ≠ y := by
    by_contra! n
    exact h (fun _ _ => n _ _)
  obtain ⟨x,y,eq,ne⟩ := e
  have nz := sub_ne_zero.mpr ne
  refine ⟨x-y,nz,posSemidef_vecMulVec_self_star _,fun t => (vecMulVec_eq_zero.mp t).elim nz (fun l => nz (star_eq_zero.mp l)),?_⟩
  funext i j
  have l : E i *ᵥ x = E i *ᵥ y := congrFun eq i
  simp [links,mul_vecMulVec,mulVec_sub,l]

theorem complete : Function.Injective (links E) ↔ Function.Injective (field E) := by
  constructor
  · intro h
    by_contra n
    obtain ⟨v,_,_,nz,z⟩ := unseen n
    exact nz (h (by rw [z];funext i j;simp [links]))
  · intro s M N e
    have right (j : ι) : M * (E j)ᴴ = N * (E j)ᴴ := by
      apply columns s
      intro i
      rw [←Matrix.mul_assoc,← Matrix.mul_assoc]
      exact congrFun (congrFun e i) j
    apply Matrix.conjTranspose_injective
    apply columns s
    intro i
    simpa only [conjTranspose_mul,conjTranspose_conjTranspose] using congrArg Matrix.conjTranspose (right i)

theorem lower_bound {n : ℕ} {E : Fin n → Columns}
    (s : Function.Injective (links E)) : 4 ≤ n := by
  let f : Signal →ₗ[ℂ] (Fin n → Gauge.Pair) :=
    LinearMap.pi fun i => (E i).mulVecLin
  have bound := LinearMap.finrank_le_finrank_of_injective (f := f) (complete.mp s)
  simp [Module.finrank_pi_fintype] at bound
  omega

end
end Physics.EventPairs
