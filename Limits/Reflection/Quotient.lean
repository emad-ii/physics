module

public import Determination

@[expose] public section

/-!
# The finite Maxwell quotient
The skew pairing is bilinear, so the second coordinate uses transpose.
A Hermitian adjoint enters only in the construction of a left inverse.
-/
namespace Return.Quotient
noncomputable section
open Physics Physics.Pairing
open scoped Matrix
set_option maxHeartbeats 2300000
set_option maxRecDepth 3500

abbrev A := Matrix Output Input ℂ
abbrev X := Addr → ℂ
abbrev I₀ := Input → ℂ
def skewBlock (M : A) : Matrix Addr Addr ℂ := Matrix.fromBlocks 0 (-Mᵀ) M 0
def radical (M : A) := LinearMap.ker (skewBlock M).mulVecLin

def both (M : A) : X →ₗ[ℂ] I₀ × I₀ where
  toFun x := (x ∘ Sum.inl, Mᵀ *ᵥ (x ∘ Sum.inr))
  map_add' x y := by
    change (_,Mᵀ *ᵥ ((x ∘ Sum.inr)+(y ∘ Sum.inr))) = _
    rw [Matrix.mulVec_add]
    rfl
  map_smul' s x := by
    change (_,Mᵀ *ᵥ (s • (x ∘ Sum.inr))) = _
    rw [Matrix.mulVec_smul]
    rfl

theorem kernel {M : A} {L : Matrix Input Output ℂ} (h : L*M = 1) :
    radical M = LinearMap.ker (both M) := by
  ext x
  rw [radical,LinearMap.mem_ker,LinearMap.mem_ker,Matrix.mulVecLin_apply,
      skewBlock,Matrix.fromBlocks_mulVec]
  simp only [Matrix.zero_mulVec,zero_add,add_zero,Matrix.neg_mulVec]
  constructor
  · intro e
    have f : M *ᵥ (x ∘ Sum.inl) = 0 := funext fun i => congrFun e (.inr i)
    have g : -(Mᵀ *ᵥ (x ∘ Sum.inr)) = 0 := funext fun i => congrFun e (.inl i)
    have a := congrArg (fun t => L *ᵥ t) f
    simp only [Matrix.mulVec_mulVec,h,Matrix.one_mulVec,Matrix.mulVec_zero] at a
    exact Prod.ext a (neg_eq_zero.mp g)
  · intro e
    have f : x ∘ Sum.inl = 0 := congrArg Prod.fst e
    have g : Mᵀ *ᵥ (x ∘ Sum.inr) = 0 := congrArg Prod.snd e
    rw [f,g,neg_zero,Matrix.mulVec_zero]
    funext i
    cases i <;> rfl

theorem onto {M : A} {L : Matrix Input Output ℂ} (h : L*M = 1) :
    Function.Surjective (both M) := by
  rintro ⟨x,y⟩
  refine ⟨Sum.elim x (Lᵀ *ᵥ y),Prod.ext rfl ?_⟩
  change Mᵀ *ᵥ (Lᵀ *ᵥ y) = y
  rw [Matrix.mulVec_mulVec,← Matrix.transpose_mul,h,Matrix.transpose_one,Matrix.one_mulVec]

def iso {M : A} {L : Matrix Input Output ℂ} (h : L*M = 1) :
    (X ⧸ radical M) ≃ₗ[ℂ] (I₀ × I₀) :=
  (Submodule.quotEquivOfEq _ _ (kernel h)).trans
    ((both M).quotKerEquivOfSurjective (onto h))

theorem iso_mk {M : A} {L : Matrix Input Output ℂ} (h : L*M = 1) (x : X) :
    iso h (Submodule.Quotient.mk x) = (x ∘ Sum.inl, Mᵀ *ᵥ (x ∘ Sum.inr)) := by
  rw [iso,LinearEquiv.trans_apply,Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]
  rfl

def left (M : A) :=
  (Matrix.diagonal fun u : Input => if u.1 = 1 then (1/2:ℂ) else 1) * Mᴴ

theorem gram {i j : Fin 3} (h : i ≠ j) :
    left (EightBridge.coupling i j) * EightBridge.coupling i j = 1 := by
  rw [left,Matrix.mul_assoc,determination.{0,0}.mixed.gram i j h,Matrix.diagonal_mul_diagonal]
  conv_rhs => rw [← Matrix.diagonal_one]
  apply congrArg Matrix.diagonal
  funext u
  by_cases e : u.1 = 1 <;> norm_num [e]

theorem count {i j : Fin 3} (h : i ≠ j) :
    Module.finrank ℂ (X ⧸ radical (EightBridge.coupling i j)) = 30 ∧
    Module.finrank ℂ (radical (EightBridge.coupling i j)) = 51 := by
  have a : Module.finrank ℂ I₀ = 15 := by simp [I₀,Input]
  have b : Module.finrank ℂ X = 81 := by simp [X,Addr,Input,Output]
  have c := (iso (gram h)).finrank_eq
  rw [Module.finrank_prod,a,show 15+15=(30:ℕ) by rfl] at c
  have d := Submodule.finrank_quotient_add_finrank (radical (EightBridge.coupling i j))
  rw [c,b] at d
  exact ⟨c,by omega⟩

end
end Return.Quotient
