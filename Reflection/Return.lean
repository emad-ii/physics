module

public import Physics.Cascade.Clocks

@[expose] public section


namespace Return
open Physics.TwoClocks

def Mirrors {n : ℕ} (x y : Fin n → ℤ) : Prop :=
  ∀ i, (n : ℤ) * (y i - x i) = -2 * ∑ j, x j

def Grid {n : ℕ} (x : Fin n → ℤ) : Prop :=
  (∀ i j, x i % 2 = x j % 2) ∧ (∑ j, x j) % 4 = 0

def Closed (n : ℕ) : Prop :=
  ∀ x : Fin n → ℤ, Grid x → ∃ y, Grid y ∧ Mirrors x y

theorem grid_eight (x : Weight) : Grid x ↔ Lattice x := by
  exact and_congr ⟨fun h i => h i 0, fun h i j => (h i).trans (h j).symm⟩ Iff.rfl

theorem one_pair {n : ℕ} (large : 4 < n) (x y : Fin n → ℤ)
    (total : ∑ i, x i = 4) (back : Mirrors x y) : n = 8 := by
  let i : Fin n := ⟨0, by omega⟩
  have b := back i
  rw [total] at b
  have h : (n : ℤ) ∣ 8 := ⟨x i - y i, by linear_combination b⟩
  have d : n ∣ 8 := by exact_mod_cast h
  have le : n ≤ 8 := Nat.le_of_dvd (by decide) d
  interval_cases n <;> norm_num at *

private theorem pair {n : ℕ} (large : 4 < n) :
    ∃ x : Fin n → ℤ, Grid x ∧ ∑ i, x i = 4 := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  let x : Fin n → ℤ := fun i => (if i = a then 2 else 0) + (if i = b then 2 else 0)
  have total : ∑ i, x i = 4 := by norm_num [x,Finset.sum_add_distrib]
  refine ⟨x, ⟨?_, by rw [total]; decide⟩, total⟩
  intro i j
  unfold x
  split_ifs <;> decide

theorem integral_eight (x : Weight) : (∃ y, Mirrors x y) ↔ (∑ i, x i) % 4 = 0 := by
  constructor
  · rintro ⟨y,h⟩
    have := h 0
    norm_num at this
    omega
  · intro h
    refine ⟨fun i => x i - (∑ j, x j)/4, ?_⟩
    intro i
    norm_num
    omega

theorem closed_eight (x : Weight) (h : Lattice x) : ∃! y, Lattice y ∧ Mirrors x y := by
  let t := (∑ j, x j)/4
  have total : ∑ j, x j = 4*t := by
    have := h.2
    unfold t
    omega
  refine ⟨fun i => x i - t, ⟨⟨?_,?_⟩,?_⟩,?_⟩
  · intro i
    have := h.1 i
    change (x i - t) % 2 = (x 0 - t) % 2
    omega
  · rw [Finset.sum_sub_distrib, total]
    norm_num
    omega
  · intro i
    rw [total]
    push_cast
    ring
  · intro y hy
    funext i
    have eq := hy.2 i
    rw [total] at eq
    norm_num at eq
    omega

theorem closed_iff {n : ℕ} (large : 4 < n) : Closed n ↔ n = 8 := by
  constructor
  · intro h
    obtain ⟨x,hx,s⟩ := pair large
    obtain ⟨y,_,e⟩ := h x hx
    exact one_pair large x y s e
  · rintro rfl x hx
    obtain ⟨y,⟨hy,e⟩,_⟩ := closed_eight x ((grid_eight x).mp hx)
    exact ⟨y,(grid_eight y).mpr hy,e⟩

theorem first_order {r m : ℕ} (hr : 2 ≤ r) (hm : 2 ≤ m) :
    Closed ((r+1)*m) ↔ r = 3 ∧ m = 2 := by
  have a : 3*m ≤ (r+1)*m := Nat.mul_le_mul_right _ (by omega)
  rw [closed_iff (by omega)]
  constructor
  · intro h
    have e : m = 2 := by omega
    subst m
    omega
  · rintro ⟨rfl,rfl⟩
    rfl

theorem odd_fails : ¬∃ y, Mirrors ![1,-1,-1,-1,-1,-1,-1,-1] y := by
  rw [integral_eight]
  norm_num [Fin.sum_univ_succ]

theorem signed_word (x y : Weight) (h : ∑ i, x i = 4) :
    Mirrors x y ↔ ∀ i, y i = x i - 1 := by
  unfold Mirrors
  rw [h]
  constructor <;> intro p i <;> have := p i <;> norm_num at * <;> omega

def p (x : Weight) := (∑ i, x i)/4
def q (x : Weight) := (x 3 + x 4)/2

theorem clock_formula (x : Weight) (hx : Lattice x) : K x = 5*p x - q x := by
  have h := hx.2
  have u := hx.1 3
  have v := hx.1 4
  simp only [K,high,low,p,q,Fin.sum_univ_succ] at *
  norm_num at *
  omega

theorem packets : ∀ x ∈ shell, K x % 3 = 1 ↔
    (p x, q x) = (-1,0) ∨ (p x, q x) = (0,-1) ∨ (p x, q x) = (1,1) := by
  decide +kernel

theorem sector {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (n k : ℕ) (hn : 0 < n) (D : V →ₗ[ℂ] W) (tr : V → ℂ) (I : V) (J : W)
    (trace : tr I = n) (central : D I = (k:ℂ) • J) (live : J ≠ 0) :
    (∀ A, D (A - (2*tr A/(n:ℂ)) • I) = D A - (tr A / 2) • J) ↔ n = 4*k := by
  have nz : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [map_sub,map_smul,central,smul_smul,sub_right_inj]
  constructor
  · intro h
    have e := smul_left_injective ℂ live (h I)
    rw [trace] at e
    field_simp at e
    have t : (n:ℂ) = 4*k := by linear_combination -e
    exact_mod_cast t
  · intro h A
    apply congrArg (fun z : ℂ => z • J)
    have e : (n:ℂ) = 4*k := by exact_mod_cast h
    field_simp
    linear_combination -tr A * e

theorem score (u v : ℝ) :
    6*u^2 + 2*v^2 = (-2*u)^2 + (u-v)^2 + (u+v)^2 ∧
    6*u^2 + 2*v^2 = (3/2)*(u-v)^2 + (1/2)*(3*u+v)^2 := by
  constructor <;> ring

theorem ambiguity {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    ((u-v)^2 = 1 ∧ (3*u+v)^2 = 81) ↔
      (u = 5/2 ∧ v = 3/2) ∨ (u = 2 ∧ v = 3) := by
  constructor
  · rintro ⟨a,b⟩
    have l : 3*u+v = 9 := (sq_eq_sq₀ (by positivity) (by norm_num)).mp (by linarith)
    have split : (u-v-1)*(u-v+1) = 0 := by nlinarith
    rcases mul_eq_zero.mp split with e|e
    · left; constructor <;> linarith
    · right; constructor <;> linarith
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> norm_num

#print axioms one_pair
#print axioms closed_eight
#print axioms first_order
#print axioms odd_fails
#print axioms packets
#print axioms sector
#print axioms score
#print axioms ambiguity
end Return
