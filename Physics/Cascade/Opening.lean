module

public import Physics.Inference.Records

@[expose] public section

/-! ## Recovering the score from the symmetry of yes/no answers and a pairing -/
namespace Physics.Score
noncomputable section
open Dynamics.OneStructure Dynamics.Opening BinaryComparison FieldTheory.Foundation
open scoped Matrix
variable {d : ℕ}
local notation "I" => Fin (d+3)
local notation "V" => (I → ℝ)
local notation "W" => (I → Bool)

/-- Weights that sum to one and are invariant under reversing any set of answers. -/
def Balanced (w : W → ℝ) : Prop :=
  (∑ f, w f) = 1 ∧ ∀ mask f : W, w (fun i => xor (mask i) (f i)) = w f

def cost (w : W → ℝ) (loss : ℝ → ℝ) (x : V) :=
  ∑ f, w f * loss (∑ j, x j * sign f j)

def shifted (w : W → ℝ) (loss : ℝ → ℝ) (c : ℝ) (x : V) (i : I) :=
  cost w loss ((fun j => x j + c) - label i)

/-- A real symmetric pairing represents the costs of displacements.
The unit fixes the scale. The common translation is unknown. -/
def Matches (p : M d × M d) (w : W → ℝ) (loss : ℝ → ℝ) (c : ℝ) : Prop :=
  Balanced w ∧ loss 1 + loss (-1) = 2 ∧
  (∃ B : V → V → ℝ, (∀ x y, B x y = B y x) ∧
    (∀ x y z, B (x+y) z = B x z + B y z) ∧ (∀ t : ℝ, ∀ x y, B (t • x) y = t * B x y) ∧
    (∀ x, B x x = cost w loss x) ∧ ∀ i j, p.1 i j = B (label i) (label j)) ∧
  AtTheRecord.Complete (shifted w loss c) (fun x => p.2 *ᵥ x)

def Facts : Prop := ∀ {d : ℕ} (p : M d × M d) w loss c,
  Matches p w loss c ↔ (∀ f, w f = 1/(Fintype.card (Fin (d+3) → Bool) : ℝ)) ∧
    (∀ t, loss t + loss (-t) = 2*t^2) ∧ c = 1/((d+3:ℕ):ℝ) ∧
    InferenceOpening.matchesScores Finset.univ p

private theorem uniform {w : W → ℝ} (hw : Balanced w) (f : W) :
    w f = 1/(Fintype.card W : ℝ) := by
  have same (g : W) : w g = w f := by
    have e : (fun i => xor (xor (g i) (f i)) (f i)) = g := by
      funext i
      cases g i <;> cases f i <;> rfl
    exact e ▸ hw.2 (fun i => xor (g i) (f i)) f
  have h := hw.1
  rw [Finset.sum_congr rfl (fun i _ => same i), Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_comm] at h
  exact (eq_div_iff (by positivity)).mpr h

private theorem paired {w : W → ℝ} (hw : Balanced w) (loss : ℝ → ℝ) (x : V) :
    2 * cost w loss x = ∑ f, w f * (loss (∑ j, x j * sign f j) + loss (-(∑ j, x j * sign f j))) := by
  let flip : Equiv.Perm W := ⟨fun f i => !(f i), fun f i => !(f i),
    fun f => by funext i; simp,fun f => by funext i; simp⟩
  have neg (f : W) (j : I) : sign (flip f) j = -sign f j := by
    change (if !(f j) then (1:ℝ) else -1) = _
    cases h : f j <;> simp [sign, h]
  simp only [cost, two_mul, mul_add, Finset.sum_add_distrib]
  congr 1
  rw [← Equiv.sum_comp flip]
  simp only [uniform hw, neg, mul_neg, Finset.sum_neg_distrib]

private theorem recovered {w : W → ℝ} {loss : ℝ → ℝ} (hw : Balanced w)
    (h : ∀ t, loss t + loss (-t) = 2*t^2) (z : V) (i : I) :
    cost w loss (z - label i) = score z i := by
  have row (f : W) :
      (∑ j, (z - label i) j * sign f j) = (∑ j, z j * sign f j) - sign f i := by
    simp [label, sub_mul, Finset.sum_sub_distrib, ite_mul]
  apply mul_left_cancel₀ (two_ne_zero (α := ℝ))
  simp only [paired hw, h, row, uniform hw, score, ← Finset.mul_sum]
  ring

theorem centered {c : ℝ} {A : M d}
    (h : AtTheRecord.Complete (fun x : V => score (fun j => x j + c)) (fun x => A *ᵥ x)) :
    c = 1/((d+3:ℕ):ℝ) := by
  let a := 1/((d+3:ℕ):ℝ)
  let x : V := fun _ => c - a
  let y : V := fun _ => 2*(a-c)
  have e : profile (theta x) = profile x :=
    (BinaryComparison.determination.2.2.1 _ _).mpr ((Compatibility.record_iff _ _).mpr (.inr rfl))
  have m : mean x = c - a := by
    simp [mean,x]
    field_simp
  have he : score (fun j => y j + c) = score (fun j => (0:V) j + c) := by
    unfold profile at e
    convert e using 2
    · funext j
      change 2*(a-c)+c = theta x j + a
      rw [theta,m]
      dsimp [x]
      ring
    · funext j
      change 0+c = c-a+a
      ring
  have hy : y = 0 := by
    simpa using (h 0 y).mp ⟨y,he,rfl⟩
  have h0 : 2*(a-c) = 0 := congrFun hy 0
  change c = a
  linarith

theorem facts : Facts := by
  intro d p w loss c
  have shift (hw : Balanced w) (h : ∀ t, loss t + loss (-t) = 2*t^2) :
      shifted w loss c = fun x : Fin (d+3) → ℝ => score (fun j => x j + c) :=
    funext fun x => funext fun i => recovered hw h _ i
  constructor
  · rintro ⟨hw,unit,⟨B,sym,add,hom,q,b⟩,a⟩
    have axis (t : ℝ) :
        2 * B (t • label 0) (t • label 0) = loss t + loss (-t) := by
      rw [q,paired hw]
      conv => rhs; rw [← one_mul (loss t + loss (-t)),← hw.1,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro f _
      simp [label,ite_mul,mul_ite]
      unfold sign
      split <;> simp [add_comm]
    have u : B (label 0) (label 0) = 1 := by
      have v := axis 1
      rw [one_smul,unit] at v
      linarith
    have h (t : ℝ) : loss t + loss (-t) = 2*t^2 := by
      rw [← axis t,hom,sym,hom,u]
      ring
    rw [shift hw h] at a
    have hc := centered a
    refine ⟨uniform hw,h,hc,?_⟩
    subst c
    change matchesTable p
    exact ⟨⟨B,⟨sym,add,fun x i => (q _).trans (recovered hw h x i)⟩,b⟩,a⟩
  · rintro ⟨hw,h,hc,a⟩
    have bal : Balanced w := ⟨by simp [hw], fun mask f => by rw [hw, hw]⟩
    change matchesTable p at a
    obtain ⟨⟨B,⟨sym,add,fit⟩,b⟩,co⟩ := a
    let Vec := Fin (d+3) → ℝ
    have k : (fun x => B x x,B,fun x => p.2 *ᵥ x) ∈
        {r : (Vec → ℝ) × (Vec → Vec → ℝ) × (Vec → Vec) |
          Fits r.1 ∧ Represents r.2.1 ∧ AtTheRecord.Complete profile r.2.2} :=
      ⟨fit,⟨sym,add,fit⟩,co⟩
    rw [BinaryComparison.determination.1,Set.mem_singleton_iff] at k
    have e : B = euclidean := congrArg (fun r => r.2.1) k
    refine ⟨bal,by simpa using h 1,⟨B,sym,add,?_,?_,b⟩,?_⟩
    · intro t x y
      simp [e,euclidean,Finset.mul_sum,mul_assoc]
    · intro x
      have q := (fit (x + label 0) 0).trans (recovered bal h _ _).symm
      simpa only [add_sub_cancel_right] using q
    · rw [shift bal h,hc]
      exact co

theorem supported_iff (allow : W → Prop) (p : M d × M d) :
    (∃ w loss c, (∀ f, w f ≠ 0 → allow f) ∧ Matches p w loss c) ↔
      (∀ f, allow f) ∧ InferenceOpening.matchesScores Finset.univ p := by
  constructor
  · rintro ⟨w,loss,c,mem,m⟩
    obtain ⟨hw,_,_,ok⟩ := (facts p w loss c).mp m
    exact ⟨fun f => mem f (by rw [hw]; positivity),ok⟩
  · rintro ⟨full,ok⟩
    refine ⟨fun _ => 1/(Fintype.card (Fin (d+3) → Bool) : ℝ),fun t => t^2,
      1/((d+3:ℕ):ℝ),fun f _ => full f,(facts ..).mpr ?_⟩
    exact ⟨fun _ => rfl,fun _ => by ring,rfl,ok⟩

end
end Physics.Score
