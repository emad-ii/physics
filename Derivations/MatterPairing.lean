module

public import Derivations.MatterAction

@[expose] public section

/-! # The full signed contraction

At each clock level a vector pairs with a covector. The middle covector
is the difference between a fourth exterior power and a dual. Their
transformation laws coincide precisely at determinant one.
-/

namespace Physics.MatterAction
noncomputable section
open Matrix Pairing ThermalGauge
open scoped Matrix
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 2048
variable {i j : Fin 3}

private def leaf (a b : Fin 3) (l : Index) : Addr := .inr (.inl ((a,b),l))

private theorem rows : ∀ i j : Fin 3, i ≠ j → ∀ k : Fin 3, ∀ l : Index, ∃ r : Index,
    actual i j (.inl (k,l)) = model (vector k r) ∧
    (k = 0 → actual i j (leaf 1 2 l) = model (fourth 1 r)) ∧
    (k = 1 → actual i j (leaf 0 2 l) = model (fourth 0 r) ∧
      actual i j (leaf 2 0 l) = model (dual 2 r)) ∧
    (k = 2 → actual i j (leaf 1 0 l) = model (dual 1 r)) := by decide +kernel

private def covector (x : Vector) (k : Fin 3) : Index → ℂ :=
  ![-(x ∘ fourth 1), (x ∘ fourth 0) - (x ∘ dual 2), x ∘ dual 1] k

private def half (x y : Vector) : ℂ := ∑ k, (x ∘ vector k) ⬝ᵥ covector y k

private def block (f g : Matter) : ℂ :=
  (f ∘ Sum.inl) ⬝ᵥ ((skew (1-P) *ᵥ g) ∘ Sum.inl)

private theorem skew_block (f g : Matter) :
    f ⬝ᵥ skew (1-P) *ᵥ g = block f g - block g f := by
  have split : f = Sum.elim (f ∘ Sum.inl) (f ∘ Sum.inr) := by ext a; cases a <;> rfl
  unfold block
  conv_lhs => lhs; rw [split]
  simp only [skew,fromBlocks_mulVec,zero_mulVec,zero_add,add_zero,sumElim_dotProduct_sumElim,
    Function.comp_def,Sum.elim_inl,Matrix.neg_mulVec,dotProduct_neg,dotProduct_transpose_mulVec]
  abel

private theorem entry (f : Matter) (k : Fin 3) (l : Index) :
    (skew (1-P) *ᵥ f) (.inl (k,l)) =
      ![-f (leaf 1 2 l), f (leaf 0 2 l) - f (leaf 2 0 l), f (leaf 1 0 l)] k := by
  fin_cases k <;> simp [mulVec,dotProduct,skew,Fintype.sum_sum_type,Fintype.sum_prod_type,
    Fin.sum_univ_three,Physics.Pairing.rect,index,orientation,leaf,ite_mul]
  abel

private theorem half_block (d : Chart i j) (h : i ≠ j) (f g : Matter) :
    block (alignment i j * f) (alignment i j * g) = half (d.encode f) (d.encode g) := by
  have read (x : Matter) (a : Addr) (s : Site) (e : actual i j a = model s) :
      (alignment i j * x) a = d.encode x s := by
    have eq := identifiable ((d.labels a).trans e)
    simp [Chart.encode,← eq]
  unfold block half dotProduct
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  choose r a b c e using rows i j h k
  have inj : Function.Injective r := by
    intro u v hr
    have z := (a u).trans (by rw [hr,← a v])
    have t := d.place.injective (identifiable (((d.labels _).trans z).trans (d.labels _).symm))
    exact (Prod.mk.inj (Sum.inl.inj t)).2
  let p := Equiv.ofBijective r ((Fintype.bijective_iff_injective_and_card r).mpr ⟨inj,rfl⟩)
  refine Fintype.sum_equiv p _ _ fun l => ?_
  simp only [Function.comp_apply,entry,read f _ _ (a l),show p l = r l from rfl]
  congr 1
  fin_cases k
  · exact congrArg Neg.neg (read g _ _ (b l rfl))
  · exact congrArg₂ (· - ·) (read g _ _ (c l rfl).1) (read g _ _ (c l rfl).2)
  · exact read g _ _ (e l rfl)

private theorem contraction_eq (d : Chart i j) (h : i ≠ j) (f g : Matter) :
    f ⬝ᵥ orderedForm i j *ᵥ g =
      half (d.encode f) (d.encode g) - half (d.encode g) (d.encode f) := by
  rw [← half_block d h,← half_block d h,← skew_block]
  simp only [mulVec,dotProduct,d.form,Pi.mul_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

private theorem half_invariant (u : U 5) (hu : u.val.det = 1) (x y : Vector) :
    half (act u x) (act u y) = half x y := by
  refine Finset.sum_congr rfl fun k _ => ?_
  have eq : covector (act u y) k = contragredient u *ᵥ covector y k := by
    fin_cases k <;> simp [covector,Function.comp_def,dual,fourth,act,complementary,hu,mulVec_neg,mulVec_sub]
  rw [eq]
  change (u.val *ᵥ (x ∘ vector k)) ⬝ᵥ ((u⁻¹).valᵀ *ᵥ covector y k) = _
  have inv : (u⁻¹).val * u.val = 1 := congrArg Subtype.val (inv_mul_cancel u)
  rw [dotProduct_transpose_mulVec,mulVec_mulVec,inv,one_mulVec,dotProduct_comm]

/-- Preserve the original signed bilinear form on arbitrary pairs of vectors. -/
def Isometry (i j : Fin 3) (T : Module.End ℂ Matter) : Prop :=
  ∀ f g, T f ⬝ᵥ orderedForm i j *ᵥ T g = f ⬝ᵥ orderedForm i j *ᵥ g

theorem Chart.isometry (d : Chart i j) (h : i ≠ j) (u : U 5) :
    Isometry i j (d.action u) ↔ Preserves i j (d.action u) := by
  constructor
  · intro p g hg
    apply dotProduct_eq_zero
    intro f
    have e := p (d.action u⁻¹ f) g
    rw [← Module.End.mul_apply,← map_mul,mul_inv_cancel,map_one,Module.End.one_apply,
      hg,dotProduct_zero,dotProduct_comm] at e
    exact e
  · intro p f g
    have hu := (d.stabilizer h u).mp p
    simp only [contraction_eq d h,d.intertwines,half_invariant u hu]

end
end Physics.MatterAction
