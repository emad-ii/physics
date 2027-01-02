module

public import Limits.Reflection.Reading
public import Limits.FiniteOrbit
public import Solution

@[expose] public section

/-! A coordinate reversal followed by the score reflection. A single block
indicator detects periodicity on the entire real vector space. -/
namespace Return.Orbit
noncomputable section
open FieldTheory.Foundation FiniteOrbit Function
open scoped Matrix
variable {d : ℕ}
local notation "I" => Fin (d+3)
local notation "V" => I → ℝ

def sign (A : Finset I) (i : I) : ℝ := if i ∈ A then -1 else 1
def reverse (A : Finset I) (x : V) : V := fun i => sign A i * x i
def turn (A : Finset I) (x : V) : V := theta (reverse A x)
def drift (A : Finset I) (x : V) := mean (reverse A x)

private theorem sums (A : Finset I) (a b : ℝ) :
    (∑ i, if i ∈ A then a else b) = A.card * a + ((↑(d+3 : ℕ) : ℝ) - A.card) * b := by
  calc
    _ = ∑ i, ((if i ∈ A then a-b else 0) + b) := by
      apply Finset.sum_congr rfl
      intro i _
      split <;> ring
    _ = _ := by
      rw [Finset.sum_add_distrib,← Finset.sum_filter]
      simp
      ring

private theorem twice (A : Finset I) (x : V) (i : I) :
    turn A (turn A x) i = x i - 2 * (sign A i * drift A x + drift A (turn A x)) := by
  have sq : sign A i ^ 2 = 1 := by simp [sign]
  change sign A i * (sign A i * x i - 2 * drift A x) - 2 * drift A (turn A x) = _
  linear_combination x i * sq

private theorem next (A : Finset I) (x : V) :
    drift A (turn A x) = mean x + (4*A.card / (↑(d+3 : ℕ) : ℝ) - 2)*drift A x := by
  have h : reverse A (turn A x) = fun i => x i - 2 * drift A x * sign A i := by
    funext i
    change sign A i * (sign A i * x i - 2 * drift A x) = _
    unfold sign; split <;> ring
  have s : ∑ i, sign A i = A.card * (-1) + ((↑(d+3 : ℕ) : ℝ)-A.card)*1 := sums _ _ _
  have pos : (↑(d+3 : ℕ) : ℝ) ≠ 0 := by positivity
  change mean (reverse A (turn A x)) = _
  rw [h,mean,Finset.sum_sub_distrib,← Finset.mul_sum,s,mean]
  field_simp
  ring

private theorem recurrence (A : Finset I) (x : V) :
    drift A (turn A (turn A x)) =
      (4*A.card / (↑(d+3 : ℕ) : ℝ) - 2)*drift A (turn A x) - drift A x := by
  rw [next A (turn A x), show mean (turn A x) = -drift A x from mean_theta _]
  ring

private theorem fourth (A : Finset I)
    (a : 4*A.card / (↑(d+3 : ℕ) : ℝ) - 2 = 0) (x : V) : (turn A)^[4] x = x := by
  funext i
  simp only [iterate_succ_apply',iterate_zero_apply]
  rw [twice,twice,recurrence A (turn A x),recurrence,a]
  ring

private theorem sixth (A : Finset I)
    (a : 4*A.card / (↑(d+3 : ℕ) : ℝ) - 2 = -1 ∨
       4*A.card / (↑(d+3 : ℕ) : ℝ) - 2 = 1) (x : V) : (turn A)^[6] x = x := by
  funext i
  simp only [iterate_succ_apply',iterate_zero_apply]
  rw [twice,twice,twice,recurrence A (turn A (turn A (turn A x))),
    recurrence A (turn A (turn A x)),recurrence A (turn A x),recurrence]
  rcases a with a | a <;> rw [a] <;> ring

def indicator (A : Finset I) (p : ℚ × ℚ) : V := fun i => if i ∈ A then p.1 else p.2

private theorem restrict (A : Finset I) (p : ℚ × ℚ) :
    turn A (indicator A p) = indicator A (step (2*(A.card : ℚ)/(d+3 : ℕ)-1) p) := by
  have e : reverse A (indicator A p) = fun i => if i ∈ A then -(p.1:ℝ) else (p.2:ℝ) := by
    funext i
    by_cases h : i ∈ A <;> simp [reverse,indicator,sign,h]
  funext i
  rw [turn,e,theta,mean,sums]
  have pos : (0:ℝ) < (d:ℝ)+3 := by positivity
  by_cases h : i ∈ A <;> simp [indicator,step,h] <;> field_simp <;> ring

private theorem necessary {A : Finset I} (lo : 0 < A.card) (hi : A.card < d+3)
    (f : (Set.range fun j : ℕ => (turn A)^[j] (indicator A (1,0))).Finite) :
    d+3 ∣ 4*A.card := by
  let c := 2*(A.card : ℚ)/(d+3 : ℕ)-1
  have inj : Injective (indicator A) := by
    obtain ⟨i,a⟩ := Finset.card_pos.mp lo
    obtain ⟨j,_,b⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show A.card < (Finset.univ : Finset I).card by simpa using hi)
    intro x y e
    apply Prod.ext
    · simpa [indicator,a] using congrFun e i
    · simpa [indicator,b] using congrFun e j
  have it (j : ℕ) : (turn A)^[j] (indicator A (1,0)) = indicator A ((step c)^[j] (1,0)) := by
    induction j with
    | zero => rfl
    | succ j ih => rw [iterate_succ_apply',ih,restrict,iterate_succ_apply']
  simp only [it,Set.range_comp'] at f
  exact width_dvd (by omega) lo ((Set.finite_image_iff inj.injOn).mp f)

private theorem finite_of_period {A : Finset I} {m : ℕ}
    (p : m = 4 ∨ m = 6) (h : ∀ x, (turn A)^[m] x = x) :
    (Set.range fun j : ℕ => (turn A)^[j] (indicator A (1,0))).Finite := by
  have hp : IsPeriodicPt (turn A) m (indicator A (1,0)) := h _
  apply (Set.finite_range (fun i : Fin m => (turn A)^[i.val] (indicator A (1,0)))).subset
  rintro _ ⟨i,rfl⟩
  exact ⟨⟨i % m,Nat.mod_lt i (by omega)⟩,hp.iterate_mod_apply i⟩

/-- For a nonempty proper block the arithmetic condition is sufficient on
all real inputs, even when the entries within each block vary. -/
theorem period_iff (A : Finset I) (lo : 0 < A.card) (hi : A.card < d+3) :
    (∃ m : ℕ, (m = 4 ∨ m = 6) ∧ ∀ x, (turn A)^[m] x = x) ↔ d+3 ∣ 4*A.card := by
  constructor
  · rintro ⟨m,p,h⟩
    exact necessary lo hi (finite_of_period p h)
  · rintro ⟨q,e⟩
    have lt : q < 4 := by
      apply Nat.lt_of_mul_lt_mul_left (a:=d+3)
      omega
    have pos : 0 < q := Nat.pos_of_ne_zero (by intro k; rw [k,mul_zero] at e; omega)
    have eq : 4*A.card / (↑(d+3 : ℕ) : ℝ) = (q:ℝ) := by
      apply (div_eq_iff (by positivity : (↑(d+3 : ℕ) : ℝ) ≠ 0)).mpr
      rw [mul_comm (q:ℝ)]
      exact_mod_cast e
    interval_cases q
    · exact ⟨6,.inr rfl,sixth A (.inl (by rw [eq]; norm_num))⟩
    · exact ⟨4,.inl rfl,fourth A (by rw [eq]; norm_num)⟩
    · exact ⟨6,.inr rfl,sixth A (.inr (by rw [eq]; norm_num))⟩

/-- One orbit suffices to decide whether the operation has finite order. -/
theorem indicator_iff (A : Finset I) (lo : 0 < A.card) (hi : A.card < d+3) :
    (Set.range fun j : ℕ => (turn A)^[j] (indicator A (1,0))).Finite ↔
      ∃ m : ℕ, (m = 4 ∨ m = 6) ∧ ∀ x, (turn A)^[m] x = x := by
  refine ⟨fun f => (period_iff A lo hi).mpr (necessary lo hi f),?_⟩
  rintro ⟨m,p,h⟩
  exact finite_of_period p h

def reflected (p : Palomar.M d × Palomar.M d) (A : Finset I) (x : V) :=
  p.2 *ᵥ reverse A x

/-- With the matrix forced by the public score equations, periodicity of
any two-coordinate reversal is equivalent to preservation of the integral grid. -/
theorem paired {L G : Type*} (S : Palomar.Consequence L G)
    {p : Palomar.M d × Palomar.M d} (h : Palomar.matchesScores (Palomar.patterns S (d+3)) p)
    (A : Finset I) (card : A.card = 2) (large : 4 < d+3) :
    (∃ m : ℕ, (m = 4 ∨ m = 6) ∧ ∀ x, (reflected p A)^[m] x = x) ↔
      Closed (d+3) := by
  have e := ((Physics.scored S.stock d p).mp ((Palomar.matchesScores_stock S d p).mp h)).2
  have f : reflected p A = turn A := by
    funext x
    rw [e,reflected]
    exact thetaMatrix_action _
  rw [f,period_iff A (by omega) (by omega),card,closed_iff large]
  constructor
  · intro h
    have le := Nat.le_of_dvd (by decide : 0 < 4*2) h
    have b : d ≤ 5 := by omega
    interval_cases d <;> norm_num at *
  · intro h
    rw [h]

end
end Return.Orbit
