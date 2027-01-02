module

public import Determination

@[expose] public section

/-! The matrices M on the eight modes have 64 complex entries. Density and current show 55
independent combinations of them, and 9 are hidden from the currents. One event gives four complex numbers, so
thirteen events give at most 52. Fourteen events that give all 55 are listed here.

At the phase r and the point with unit quaternion U, `observe M` is C + E(U) + r P(U) + r̄ Q(U),
with E quadratic in U and P, Q linear. Suppose that it is zero at the fourteen events. The eight
units give E = -C on them and Q = -P. The other six events express the mixed terms of E through P.
These terms satisfy three commutator relations with i, j, k, and together with two linear relations
for P they force P = 0. Then E = -C at every unit quaternion, and `observe M` is zero at all phases
and points. -/
namespace Physics.FourteenEvents
noncomputable section
open Matrix EightCurrent FieldTheory.Vacuum.Geometry FieldTheory.Vacuum.ConcreteWeyl
open Gauge (Pair Two unitPoint)
open Complex (I)
local macro "lin " t:term : tactic => `(tactic| linear_combination (norm := module) $t:term)

/-- The quaternion s₀ + s₁ i + s₂ j + s₃ k as the pair of complex numbers (s₀ + s₁ i, s₂ + s₃ i). -/
def point (s : Fin 4 → ℝ) : Pair := ![s 0 + s 1 * I,s 2 + s 3 * I]

private def e : Fin 4 → Two := ![1,!![I,0;0,-I],!![0,-1;1,0],!![0,I;I,0]]
private def J : Columns := fun i j => if j = ![3,4] i then 1 else 0
private def N (k : Fin 3) : Columns := fun i j => if j = ![k.castAdd 5,k.natAdd 5] i then 1 else 0
private def W (a : Fin 4) : Columns := ∑ k, clifford k * e a * N k
private def br (x : Two) : Two →ₗ[ℂ] Two := LinearMap.mulLeft ℂ x - LinearMap.mulRight ℂ x
private def P (M : Eight) (a : Fin 4) : Two := W a * M * Jᴴ
private def Q (M : Eight) (a : Fin 4) : Two := J * M * (W a)ᴴ
private def S (M : Eight) (a b : Fin 4) : Two := W a * M * (W b)ᴴ

private theorem columns (r : ℂ) (s) : T r (point s) = J + r • ∑ a, (s a : ℂ) • W a := by
  ext i j
  simp only [W,Matrix.add_apply,Matrix.smul_apply,Matrix.mul_apply,Fin.sum_univ_four,
    Fin.sum_univ_three,Fin.sum_univ_two,smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp [T,J,N,e,point,clifford,spinA,spinB,spinC,Affine.mate,
    mulVec,dotProduct,Matrix.one_apply] <;> grind [Complex.I_sq]

private theorem reading (M : Eight) {r : ℂ} (hr : r * star r = 1) (s) :
    observe M r (point s) = J * M * Jᴴ + r • ∑ a, (s a : ℂ) • P M a +
      star r • ∑ a, (s a : ℂ) • Q M a + ∑ b, ∑ a, (s a * s b : ℂ) • S M a b := by
  have t (X : Columns) : (J + r • X) * M * (J + r • X)ᴴ =
      J * M * Jᴴ + r • (X * M * Jᴴ) + star r • (J * M * Xᴴ) + (r * star r) • (X * M * Xᴴ) := by
    simp only [conjTranspose_add,conjTranspose_smul,Matrix.add_mul,Matrix.mul_add,
      Matrix.smul_mul,Matrix.mul_smul]
    module
  rw [observe,columns,t,hr,one_smul]
  simp only [conjTranspose_sum,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
    Matrix.sum_mul,Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul,Finset.smul_sum,smul_smul,P,Q,S]
  simp only [mul_comm]

private theorem fold (k) : e 1 * clifford k * e 1 + e 2 * clifford k * e 2 +
    e 3 * clifford k * e 3 = clifford k := by
  fin_cases k <;> simp [e,clifford,spinA,spinB,spinC]

private theorem skew : (e 0)ᴴ = 1 ∧ (e 1)ᴴ = -e 1 ∧ (e 2)ᴴ = -e 2 ∧ (e 3)ᴴ = -e 3 ∧
    ∀ k, (clifford k)ᴴ = -clifford k := by
  refine ⟨?_,?_,?_,?_,fun k => ?_⟩
  on_goal 5 => fin_cases k
  all_goals ext i j; fin_cases i <;> fin_cases j <;> simp [e,clifford,spinA,spinB,spinC]

private theorem first (M : Eight) : P M 0 = e 1 * P M 1 + e 2 * P M 2 + e 3 * P M 3 ∧
    Q M 0 = -(Q M 1 * e 1 + Q M 2 * e 2 + Q M 3 * e 3) := by
  have p (k) : clifford k * e 0 = e 1 * (clifford k * e 1) + e 2 * (clifford k * e 2) +
      e 3 * (clifford k * e 3) := by
    simp only [← Matrix.mul_assoc,fold]; exact Matrix.mul_one _
  have f (M) : P M 0 = e 1 * P M 1 + e 2 * P M 2 + e 3 * P M 3 := by
    simp only [P,W,p,Matrix.sum_mul,Matrix.mul_sum,Matrix.add_mul,Finset.sum_add_distrib,
      Matrix.mul_assoc]
  have q (a) : Q M a = (P Mᴴ a)ᴴ := by simp [P,Q,Matrix.mul_assoc]
  refine ⟨f M,?_⟩
  simp only [q,f Mᴴ,conjTranspose_add,conjTranspose_mul,skew,Matrix.mul_neg,neg_add]

private abbrev Cyclic (a b c : Fin 4) :=
  (a,b,c) = (1,2,3) ∨ (a,b,c) = (2,3,1) ∨ (a,b,c) = (3,1,2)

private theorem turn {a b c : Fin 4} (h : Cyclic a b c) (X : Two) :
    e 0 * X * (e 0)ᴴ + e a * X * (e a)ᴴ - e b * X * (e b)ᴴ - e c * X * (e c)ᴴ =
        (-2 * (e a * X).trace) • e a ∧
      e a * X * (e b)ᴴ + e b * X * (e a)ᴴ - e 0 * X * (e c)ᴴ - e c * X * (e 0)ᴴ =
        (-2 * (e a * X).trace) • e b ∧
      e a * X * (e c)ᴴ + e c * X * (e a)ᴴ + e 0 * X * (e b)ᴴ + e b * X * (e 0)ᴴ =
        (-2 * (e a * X).trace) • e c := by
  rw [Matrix.eta_fin_two X]
  rcases h with h | h | h <;> cases h <;> refine ⟨?_,?_,?_⟩ <;> simp only [skew] <;>
    simp [e,Matrix.trace_fin_two,Matrix.one_fin_two] <;> grind [Complex.I_sq]

private theorem second (M : Eight) {a b c : Fin 4} (h : Cyclic a b c) {U V : Two}
    (x : S M 0 0 + S M a a - S M b b - S M c c = 0)
    (y : S M a b + S M b a - S M 0 c - S M c 0 = (4*I) • U)
    (z : S M a c + S M c a + S M 0 b + S M b 0 = (4*I) • V) : br (e b) U + br (e c) V = 0 := by
  have g (k l : Fin 3) : br (e a) (clifford k * e a * (clifford l)ᴴ) +
      br (e b) (clifford k * e b * (clifford l)ᴴ) +
      br (e c) (clifford k * e c * (clifford l)ᴴ) = 0 := by
    have o : br (e 1) (clifford k * e 1 * clifford l) + br (e 2) (clifford k * e 2 * clifford l) +
        br (e 3) (clifford k * e 3 * clifford l) = 0 := by
      have u := congrArg (· * clifford l) (fold k)
      have v := congrArg (clifford k * ·) (fold l)
      simp only [Matrix.add_mul,Matrix.mul_add] at u v
      simp only [br,LinearMap.sub_apply,LinearMap.mulLeft_apply,LinearMap.mulRight_apply,
        ← Matrix.mul_assoc] at u v ⊢
      lin u - v
    simp only [skew,Matrix.mul_neg,map_neg]
    rcases h with h | h | h <;> cases h <;> lin (-1:ℂ) • o
  have s (a b) : S M a b = ∑ k, ∑ l, clifford k * (e a * (N k * M * (N l)ᴴ) * (e b)ᴴ) *
      (clifford l)ᴴ := by
    simp only [S,W,conjTranspose_sum,conjTranspose_mul,Matrix.sum_mul,Matrix.mul_sum,
      Matrix.mul_assoc]
    rw [Finset.sum_comm]
  have r : br (e a) (S M 0 0 + S M a a - S M b b - S M c c) +
      br (e b) (S M a b + S M b a - S M 0 c - S M c 0) +
      br (e c) (S M a c + S M c a + S M 0 b + S M b 0) = 0 := by
    simp only [s,← Finset.sum_add_distrib,← Finset.sum_sub_distrib,← Matrix.mul_add,
      ← Matrix.mul_sub,← Matrix.add_mul,← Matrix.sub_mul,turn h,map_sum,Matrix.mul_smul,
      Matrix.smul_mul,map_smul,← smul_add,g,smul_zero,Finset.sum_const_zero]
  rw [x,y,z,map_zero,zero_add,map_smul,map_smul,← smul_add] at r
  exact (smul_eq_zero.mp r).resolve_left (by simp)

private theorem core (P : Fin 4 → Two) (h : P 0 = e 1 * P 1 + e 2 * P 2 + e 3 * P 3)
    (k : P 0 = -(P 1 * e 1 + P 2 * e 2 + P 3 * e 3))
    (x : br (e 2) (P 0 + P 3) + br (e 3) (P 0 - P 2) = 0)
    (y : br (e 3) (P 0 + P 1) + br (e 1) (P 0 - P 3) = 0)
    (z : br (e 1) (P 0 + P 2) + br (e 2) (P 0 - P 1) = 0) : ∀ a, P a = 0 := by
  have hI := Complex.I_sq
  simp [← Matrix.ext_iff,Fin.forall_fin_succ,e,br,Matrix.mul_apply,vecMul,dotProduct,
    Fin.sum_univ_succ] at h k x y z ⊢
  grind

/-- Real coordinates of the fourteen points: the eight units ±1, ±i, ±j, ±k and the six points
(1 ± i ± j ± k)/2 whose three signs are not all equal. -/
def quad : Fin 14 → Fin 4 → ℝ :=
  ![![1,0,0,0],![-1,0,0,0],![0,1,0,0],![0,-1,0,0],![0,0,1,0],![0,0,-1,0],![0,0,0,1],![0,0,0,-1],
    ![1/2,-1/2,1/2,1/2],![1/2,1/2,-1/2,-1/2],![1/2,1/2,-1/2,1/2],![1/2,-1/2,1/2,-1/2],
    ![1/2,1/2,1/2,-1/2],![1/2,-1/2,-1/2,1/2]]

/-- The phase is 1 at the eight units and i at the six other points. -/
def phase (j : Fin 14) : ℂ := if j < 8 then 1 else I

private theorem unit (j) : phase j * star (phase j) = 1 ∧ unitPoint (point (quad j)) := by
  refine ⟨by unfold phase; split_ifs <;> simp,?_⟩
  fin_cases j <;> norm_num [quad,unitPoint,point,Fin.sum_univ_two,Complex.conj_ofNat] <;>
    grind [Complex.I_sq]

private theorem visible (M : Eight) (h : ∀ j, observe M (phase j) (point (quad j)) = 0) :
    Invisible M := by
  have q (j) := (reading M (unit j).1 (quad j)).symm.trans (h j)
  have u (a) : S M a a = -(J * M * Jᴴ) ∧ Q M a = -P M a := by
    have p := q ⟨2*a,by omega⟩
    have n := q ⟨2*a+1,by omega⟩
    fin_cases a <;> simp [quad,phase,Fin.sum_univ_succ] at p n ⊢ <;>
      exact ⟨by lin (1/2:ℂ) • (p+n),by lin (1/2:ℂ) • (p-n)⟩
  have q8 := q 8; have q9 := q 9; have q10 := q 10
  have q11 := q 11; have q12 := q 12; have q13 := q 13
  simp [quad,phase,Fin.sum_univ_succ,u] at q8 q9 q10 q11 q12 q13
  have a1 : S M 1 2 + S M 2 1 = (4*I) • P M 0 := by lin (-1:ℂ) • (q8+q9+q10+q11)
  have a2 : S M 1 3 + S M 3 1 = (4*I) • P M 0 := by lin (-1:ℂ) • (q8+q9+q12+q13)
  have a3 : S M 2 3 + S M 3 2 = (4*I) • P M 0 := by lin (-1:ℂ) • (q10+q11+q12+q13)
  have b1 : S M 0 1 + S M 1 0 = (-4*I) • P M 1 := by lin q10 - q11 + q12 - q13
  have b2 : S M 0 2 + S M 2 0 = (-4*I) • P M 2 := by lin q8 - q9 + q12 - q13
  have b3 : S M 0 3 + S M 3 0 = (-4*I) • P M 3 := by lin q8 - q9 + q10 - q11
  have o := (first M).2
  simp only [u,Matrix.neg_mul,← neg_add,neg_neg] at o
  have p := core (P M) (first M).1 (neg_eq_iff_eq_neg.mp o)
    (second M (.inl rfl) (by simp [u]) (by lin a1 - b3) (by lin a2 + b2))
    (second M (.inr (.inl rfl)) (by simp [u]) (by lin a3 - b1) (by lin a1 + b3))
    (second M (.inr (.inr rfl)) (by simp [u]) (by lin a2 - b2) (by lin a3 + b1))
  rw [p,smul_zero] at a1 a2 a3 b1 b2 b3
  intro r hr z hz
  obtain ⟨s,rfl⟩ : ∃ s, point s = z := ⟨![(z 0).re,(z 0).im,(z 1).re,(z 1).im],by
    funext i; fin_cases i <;> simp [point]⟩
  have t : (s 0*s 0+s 1*s 1+s 2*s 2+s 3*s 3 : ℂ) = 1 := by
    simp [unitPoint,point,Fin.sum_univ_two] at hz
    linear_combination hz + (s 1^2+s 3^2 : ℂ) * Complex.I_sq
  rw [reading M hr]
  simp only [u,p,Fin.sum_univ_four,smul_zero,neg_zero,add_zero]
  lin (s 0*s 1:ℂ) • b1 + (s 0*s 2:ℂ) • b2 + (s 0*s 3:ℂ) • b3 +
    (s 1*s 2:ℂ) • a1 + (s 1*s 3:ℂ) • a2 + (s 2*s 3:ℂ) • a3 - t • (J * M * Jᴴ : Two)

/-- The density and current of M vanish at every time and point exactly when `observe M` is zero
at the fourteen events. -/
theorem fourteen (M : Eight) : silent M ↔ ∀ j, observe M (phase j) (point (quad j)) = 0 :=
  (determination.{0,0}.eightCurrent.physical M).trans
    ⟨fun h j => h _ (unit j).1 _ (unit j).2,visible M⟩

/-- The values of `observe M` at the fourteen events and the nine pulse measurements of M determine
all 64 entries of M. -/
theorem complete (M N : Eight) (h : ∀ j, observe M (phase j) (point (quad j)) =
    observe N (phase j) (point (quad j))) (p : EightPulse.read M = EightPulse.read N) : M = N := by
  have r := determination.{0,0}.tomography.reconstruct
  have m := r M N (visible _ fun j => by
    rw [observe,Matrix.mul_sub,Matrix.sub_mul]; exact sub_eq_zero.mpr (h j))
  rw [p] at m
  exact m.trans (r N N fun _ _ _ _ => by simp [observe]).symm

/-- A unit phase and a point of the three-sphere. The phase at time t is exp(it). -/
abbrev Event := {r : ℂ // r * star r = 1} × {z : Pair // unitPoint z}

/-- Fourteen is the least number n for which some n events have this property: a matrix whose
density and current vanish at these events has zero density and current at every time and point. -/
theorem least : IsLeast {n | ∃ e : Fin n → Event, ∀ M,
    (∀ j, history M (e j).1 (e j).2 = 0) → silent M} 14 := by
  refine ⟨⟨fun j => (⟨_,(unit j).1⟩,⟨_,(unit j).2⟩),fun M => (fourteen M).mpr⟩,?_⟩
  rintro n ⟨e,h⟩
  let d := determination.{0,0}.eightCurrent
  let f : Eight →ₗ[ℂ] Fin n → Two := LinearMap.pi fun j =>
    LinearMap.proj (e j).2 ∘ₗ LinearMap.proj (e j).1 ∘ₗ history
  have k : LinearMap.ker f ≤ LinearMap.range invisibleMap := fun M m =>
    have ⟨D,x,_⟩ := (d.reduction.kernel M).mp ((d.physical M).mp (h M fun j => congrFun m j))
    ⟨D,x.symm⟩
  have a := f.finrank_range_add_finrank_ker
  have b := Submodule.finrank_mono k
  have c := (LinearMap.range f).finrank_le
  rw [LinearMap.finrank_range_of_inj (f := invisibleMap) d.injectiveK] at b
  simp [Module.finrank_matrix,Module.finrank_pi_fintype] at a b c
  omega

end
end Physics.FourteenEvents
