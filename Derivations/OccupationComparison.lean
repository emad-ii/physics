module

public import Derivations.ScoreComparison
public import Physics.Quantum.Occupation
public import Physics.Frame.Planes

@[expose] public section

noncomputable section
namespace Physics.OccupationComparison
open FieldTheory.Vacuum.Finite FieldTheory.Foundation
open BinaryComparison (score label)
variable {n : ℕ}

def letter (b : Bool) (x : Fin n → ℝ) : Mat n := ∑ i, x i • mode n i b
def dot (x y : Fin n → ℝ) := ∑ i, x i * y i
def number (u : Fin n → ℝ) := letter true u * letter false u
def parityAt (u : Fin n → ℝ) : Mat n := 1 - (2:ℝ) • number u
def mirror (u x : Fin n → ℝ) : Fin n → ℝ := fun i => x i - 2 * dot u x * u i

theorem exchangeSum (b c : Bool) (x y : Fin n → ℝ) :
    letter b x * letter c y + letter c y * letter b x =
    if b = c then 0 else dot x y • (1 : Mat n) := by
  unfold letter
  conv_lhs => rhs; rw [Finset.mul_sum]
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  have both (i j : Fin n) :
      (x i • mode n i b) * (y j • mode n j c) + (y j • mode n j c) * (x i • mode n i b)
       = (x i * y j) • (if (b != c) && decide (i = j) then (1:Mat n) else 0) := by
    rw [← exchange, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
      smul_smul, smul_smul, mul_comm (y j), smul_add]
  simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, both]
  cases b <;> cases c <;> simp [dot, Finset.sum_smul, smul_ite]

theorem nil (b : Bool) (x : Fin n → ℝ) : letter b x * letter b x = 0 := by
  have h := exchangeSum b b x x
  rw [ite_eq_left rfl] at h
  apply smul_right_injective (Mat n) (show (2 : ℝ) ≠ 0 by norm_num)
  simpa only [two_smul, smul_zero] using h

theorem mixed (u x : Fin n → ℝ) :
    letter false u * letter true x + letter true x * letter false u = dot u x • (1 : Mat n) :=
  exchangeSum false true u x

theorem projection (u : Fin n → ℝ) (h : dot u u = 1) : number u * number u = number u := by
  have k := mixed u u
  rw [h,one_smul] at k
  unfold number
  rw [← mul_assoc,mul_assoc (letter true u), eq_sub_of_add_eq k, mul_sub, mul_one,
    ← mul_assoc, nil, zero_mul, sub_zero]

theorem involution (u : Fin n → ℝ) (h : dot u u = 1) : parityAt u * parityAt u = 1 := by
  rw [parityAt,sub_mul,one_mul,mul_sub,mul_one,smul_mul_assoc,mul_smul_comm,projection u h]
  module

theorem reflect (u x : Fin n → ℝ) (h : dot u u = 1) :
    parityAt u * letter true x * parityAt u = letter true (mirror u x) := by
  have a : number u * letter true x =
      dot u x • letter true u + letter true x * number u := by
    unfold number
    have b := exchangeSum true true u x
    rw [ite_eq_left rfl] at b
    rw [mul_assoc,eq_sub_of_add_eq (mixed u x), mul_sub, mul_smul_comm, mul_one,
      ← mul_assoc,eq_neg_of_add_eq_zero_left b, neg_mul,sub_neg_eq_add,mul_assoc]
  have b : letter true u * number u = 0 := by rw [number,← mul_assoc,nil,zero_mul]
  have c : letter true (mirror u x) =
      letter true x - (2 * dot u x) • letter true u := by
    simp only [letter, mirror, sub_smul, mul_smul, Finset.smul_sum, Finset.sum_sub_distrib]
  have d : parityAt u * letter true x = letter true (mirror u x) * parityAt u := by
    rw [c,parityAt,sub_mul,one_mul,smul_mul_assoc,a,mul_sub,mul_one,mul_smul_comm,sub_mul,
      smul_mul_assoc,b,smul_zero,sub_zero]
    module
  rw [d,mul_assoc,involution u h,mul_one]

variable {d : ℕ}
local notation "I" => Fin (d+3)

theorem scoreCAR (z : I → ℝ) (i : I) :
    let v := z - label i
    letter false v * letter true v + letter true v * letter false v =
      score z i • (1 : Mat (d+3)) := by
  intro v
  rw [mixed, BinaryComparison.score_eq]
  rfl

def center (d : ℕ) : Fin (d+3) → ℝ := fun _ => (Real.sqrt (d+3:ℕ))⁻¹

theorem centerProduct (x : I → ℝ) (i : I) : dot (center d) x * center d i = mean x := by
  have n : 0 ≤ ((d+3:ℕ) : ℝ) := by positivity
  unfold dot center mean
  rw [← Finset.mul_sum]
  have h := Real.sq_sqrt n
  rw [show ∀ a b : ℝ, a⁻¹ * b * a⁻¹ = b / a^2 from fun a b => by
    rw [div_eq_mul_inv,← inv_pow]; ring, h]

theorem centerNorm (d : ℕ) : dot (center d) (center d) = 1 := by
  unfold dot center
  simp only [← pow_two, inv_pow, Real.sq_sqrt (by positivity : (0:ℝ) ≤ (d+3:ℕ)),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_inv_cancel₀ (by positivity)

theorem originalMirror (x : I → ℝ) :
    parityAt (center d) * letter true x * parityAt (center d) = letter true (theta x) := by
  rw [reflect _ _ (centerNorm d)]
  congr 1
  funext i
  rw [mirror, mul_assoc, centerProduct, theta]

open ScoreComparison Physics.Comparison
local notation "V" => (I → ℝ)

theorem sphere (A : Lift (d+3))
    (e : Exact (fun _ => True) record A) (x : V) :
    (∀ w v, amp A x w v = point w v) ↔ dot x x = 1 := by
  have k := (exact_anti A).mp e
  constructor
  · intro h
    let w : Word (d+3) := fun _ => false
    have f := h w w
    rw [diagonal,point,ite_eq_left rfl] at f
    exact f
  · intro u w v
    by_cases hv : v = w
    · subst v
      rw [diagonal,point,ite_eq_left rfl]
      exact u
    · rw [noLeak A k _ _ _ hv,point,ite_eq_right hv]

theorem radius (x : V) (unit : dot x x = 1) (i : I) :
    score x i / 2 = 1 - x i := by
  rw [BinaryComparison.score_eq,euclidean]
  have expand (j : I) : (x-label i) j * (x-label i) j =
      x j*x j + (if j = i then 1 - 2*x j else 0) := by
    simp only [Pi.sub_apply,label]
    split <;> ring
  unfold dot at unit
  simp only [expand, Finset.sum_add_distrib,unit,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  ring

theorem orbit (x y : V) (hx : dot x x = 1) (hy : dot y y = 1) (ne : x ≠ y) :
    ∃ u, dot u u = 1 ∧ mirror u x = y := by
  let w := x - y
  have pos : 0 < dot w w := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
    apply Finset.sum_pos'
    · intro j _
      exact mul_self_nonneg _
    · exact ⟨i,Finset.mem_univ _,mul_self_pos.mpr (sub_ne_zero.mpr hi)⟩
  have a : 2 * dot w x = dot w w := by
    have term (i : I) : 2 * (w i * x i) = w i * w i + x i*x i - y i*y i := by
      simp only [w, Pi.sub_apply]
      ring
    unfold dot at *
    rw [Finset.mul_sum]
    simp only [term,Finset.sum_sub_distrib,Finset.sum_add_distrib,hx,hy,add_sub_cancel_right]
  let t := Real.sqrt (dot w w)
  have h : t^2 = dot w w := Real.sq_sqrt pos.le
  have u : t ≠ 0 := (Real.sqrt_pos.mpr pos).ne'
  refine ⟨fun j => w j / t,?_,?_⟩
  · simp only [dot,div_mul_div_comm,← Finset.sum_div,← pow_two t,h]
    exact div_self pos.ne'
  · have b : dot (fun j => w j/t) x = dot w x/t := by
      simp only [dot,div_mul_eq_mul_div,Finset.sum_div]
    funext i
    rw [mirror,b,← mul_div_assoc 2 (dot w x) t,a,← h,pow_two,mul_div_cancel_right₀ _ u,
      mul_div_cancel₀ _ u]
    simp [w]

end Physics.OccupationComparison
end

noncomputable section
namespace Physics.OccupationPlanes
open Single OccupationComparison

def u (i : J) (s : ℝ) : Vec := fun j =>
  ((axis 0) j + s * (space i) j) / Real.sqrt 2

theorem unit (i : J) (s : ℝ) (hs : s ^ 2 = 1) : dot (u i s) (u i s) = 1 := by
  have sq (a b : ℝ) : (a + s*b)/Real.sqrt 2 * ((a + s*b)/Real.sqrt 2) =
      (a*a + 2*s*a*b + b*b)/2 := by
    rw [div_mul_div_comm, ← pow_two (Real.sqrt 2),Real.sq_sqrt (by norm_num)]
    linear_combination b*b/2 * hs
  simp only [dot, u, sq, ← Finset.sum_div, Finset.sum_add_distrib]
  simp [axis,space,mul_ite,Fin.succ_ne_zero]

theorem conjugation (i : J) (s : ℝ) (hs : s ^ 2 = 1) (x : Vec) :
    parityAt (u i s) * letter true x * parityAt (u i s)
      = letter true (mirror (u i s) x) :=
  reflect _ _ (unit i s hs)

def bisector (i : J) : Single.Mat := fun k j =>
  (mirror (u i 1) (axis j) k - mirror (u i (-1)) (axis j) k)/2

private theorem act (i : J) (s : ℝ) (j k : Ix) :
    mirror (u i s) (axis j) k =
      axis j k - (axis 0 j + s * space i j) * (axis 0 k + s * space i k) := by
  have a : dot (u i s) (axis j) = u i s j := by simp [dot,axis,mul_ite]
  rw [mirror,a,mul_assoc,u,u,div_mul_div_comm,← pow_two (Real.sqrt 2), Real.sq_sqrt (by norm_num)]
  ring

theorem boost (i : J) : bisector i = boostMatrix ground i := by
  ext k j
  rw [bisector,act,act,boostMatrix,from_ground,L]
  by_cases hj : j = 0
  · subst j
    simp [sg,mark,FieldTheory.RealForm.sign,space,axis,Ne.symm (Fin.succ_ne_zero i)]
    split_ifs <;> ring
  · simp [sg,mark,FieldTheory.RealForm.sign,space,axis,hj]
    split_ifs <;> ring

theorem planes (i j : J) :
    bisector i * bisector j - bisector j * bisector i = standard i j := by
  rw [boost,boost]
  exact boostBracket i j

def rotation (i j : J) := bisector i * bisector j - bisector j * bisector i

theorem displacement (h : ℝ) :
    (h • rotation 0 3) * (h • rotation 1 3) - (h • rotation 1 3) * (h • rotation 0 3) =
    (-(h^2)) • rotation 0 1 := by
  have e (c : ℝ) (i j : J) : c • rotation i j = L c (space i) (space j) := by
    rw [rotation,planes,standard]
    ext a b
    simp [L]
  rw [e, e, e]
  apply bracketL
  all_goals norm_num [space,q_axis,axis,sg,mark,FieldTheory.RealForm.sign]

end Physics.OccupationPlanes
end
