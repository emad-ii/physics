module

public import Derivations.FixedLambda
import Batteries.Tactic.OpenPrivate
import all Derivations.StaticCylinder

@[expose] public section

/-! Two mixed stress tensors exchange energy or momentum. Given a common
normalization of their exchange, the contracted Bianchi identity fixes their
relative gravitational coupling. A connected family of isolated pair tests
propagates the equality, leaving one overall scale.

For an explicit test, split the static magnetic stress by the complementary
probabilities of two ordered CAR transitions. The split is prescribed. It
does not identify these tensors with stresses derived from a matter action. -/
open private Physics.StaticCylinder.connection Physics.StaticCylinder.axis_eq
  from Derivations.StaticCylinder

namespace Physics.CommonCoupling
noncomputable section
open Foundation.Root Single FixedLambda
open FieldTheory.Cartan FieldTheory.Cartan.Contractions FieldTheory.Cartan.FieldVacuum
open ExpandingCylinder (divergence)
universe u v

abbrev StressField := Point → Idx → Idx → ℝ

def weighted (A B : StressField) (a b : ℝ) : StressField :=
  fun x i j => a * A x i j + b * B x i j

/-- The two tensors are given in units for which their local transfers cancel.
Neither gravitational coefficient occurs in this condition. -/
structure Exchange (p : Patch) (A B : StressField) : Prop where
  left : ∀ x ∈ p.U, ∀ i j, DifferentiableAt ℝ (fun y => A y i j) x
  right : ∀ x ∈ p.U, ∀ i j, DifferentiableAt ℝ (fun y => B y i j) x
  balance : ∀ x ∈ p.U, ∀ j, divergence p B x j = -divergence p A x j
  transfer : ∃ x ∈ p.U, ∃ j, divergence p A x j ≠ 0

section
variable {p : Patch} {A B : StressField}

/-- The derivative and both connection terms are linear for constant coefficients. -/
theorem divergence_weighted (a b : ℝ) {x : Point} (j : Idx)
    (da : ∀ i, DifferentiableAt ℝ (fun y => A y i j) x)
    (db : ∀ i, DifferentiableAt ℝ (fun y => B y i j) x) :
    divergence p (weighted A B a b) x j =
      a * divergence p A x j + b * divergence p B x j := by
  unfold divergence weighted
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [along, fderiv_fun_add ((da i).const_mul a) ((db i).const_mul b),
    fderiv_const_mul (da i), fderiv_const_mul (db i)]
  simp only [add_apply,smul_apply,smul_eq_mul,along]
  rw [mul_add a,mul_add b,add_add_add_comm (a * _) (a * _),add_right_inj,
    Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- With actual exchange the conserved combinations form the diagonal line.
No assumption on the sign or nonvanishing of either coefficient is needed. -/
theorem conserved_iff (e : Exchange p A B) (a b : ℝ) :
    (∀ x ∈ p.U, ∀ j, divergence p (weighted A B a b) x j = 0) ↔ a = b := by
  have eq (x) (hx : x ∈ p.U) (j) :
      divergence p (weighted A B a b) x j = (a-b) * divergence p A x j := by
    rw [divergence_weighted a b j (fun i => e.left x hx i j) (fun i => e.right x hx i j),
      e.balance x hx j]
    ring
  constructor
  · intro h
    obtain ⟨x,hx,j,t⟩ := e.transfer
    exact sub_eq_zero.mp ((mul_eq_zero.mp ((eq x hx j).symm.trans (h x hx j))).resolve_right t)
  · intro h x hx j
    rw [eq x hx j,h,sub_self,zero_mul]

/-- In a sourced solution with exchange, a constant cosmological term and a
common coupling are equivalent. This does not assume that a solution exists. -/
theorem constant_iff (s : Smooth p) (e : Exchange p A B) {a b : ℝ} {l : Point → ℝ}
    (eq : Sourced p l (weighted A B a b)) :
    (∃ c, ∀ x ∈ p.U, l x = c) ↔ a = b :=
  (FixedLambda.matter s eq (fun x hx i j =>
    ((e.left x hx i j).const_mul a).fun_add ((e.right x hx i j).const_mul b))).trans
      (conserved_iff e a b)

theorem equal (s : Smooth p) (e : Exchange p A B) {a b l : ℝ}
    (eq : Sourced p (fun _ => l) (weighted A B a b)) : a = b :=
  (constant_iff s e eq).mp ⟨l,fun _ _ => rfl⟩

end

/-- Each edge has a two-sector realization, possibly on its own patch.
Only such isolated exchanges are used. A single simultaneous cancellation
in a many-sector system would not give the pairwise conclusion. -/
theorem network {ι : Type*} (κ : ι → ℝ) (edge : ι → ι → Prop)
    (test : ∀ i j, edge i j → ∃ p A B l, Smooth p ∧ Exchange p A B ∧
      Sourced p (fun _ => l) (weighted A B (κ i) (κ j)))
    (connected : ∀ i j, Relation.EqvGen edge i j) (i j : ι) :
    κ i = κ j := by
  have path := connected i j
  clear connected
  induction path with
  | rel i j h =>
    obtain ⟨_,_,_,_,s,e,eq⟩ := test i j h
    exact equal s e eq
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih jh => exact ih.trans jh


/-! ### A test on the unit cylinder -/

private theorem smooth : Smooth StaticCylinder.patch := by
  refine ⟨StaticCylinder.regular,fun _ _ => rfl,?_,isPreconnected_univ⟩
  intro p _ i a b
  change DifferentiableAt ℝ (fderiv ℝ (fun y => levi StaticCylinder.E y i a b)) p
  rw [StaticCylinder.connection]
  have e : fderiv ℝ (StaticCylinder.Γ i a b) = fun _ => StaticCylinder.Γ i a b :=
    funext fun _ => (StaticCylinder.Γ i a b).fderiv
  rw [e]
  exact differentiableAt_const _

/-- A time-dependent share of the static magnetic triad stress. -/
def portion (q : ℝ → ℝ) : StressField :=
  fun p i j => q (p 0) * StaticCylinder.total p i j

private theorem portion_eq (q : ℝ → ℝ) (p : Point) (i j : Idx) :
    portion q p i j = q (p 0) * ExpandingCylinder.weight i j := by
  rw [portion,StaticCylinder.total,SpinOrbit.isotropic (StaticCylinder.unit p),
    Cylinder.components,ExpandingCylinder.weight]
  split_ifs <;> ring

private theorem portion_diff {q : ℝ → ℝ} {p : Point} {a : ℝ} (dq : HasDerivAt q a (p 0))
    (i j : Idx) : DifferentiableAt ℝ (fun x => portion q x i j) p := by
  simp only [portion_eq]
  exact ((dq.mul_const (ExpandingCylinder.weight i j)).comp_hasFDerivAt p
    ((StaticCylinder.c 0).hasFDerivAt (x := p))).differentiableAt

set_option maxHeartbeats 1600000 in
theorem divergence_portion {q : ℝ → ℝ} {p : Point} {a : ℝ} (dq : HasDerivAt q a (p 0))
    (j : Idx) :
    divergence StaticCylinder.patch (portion q) p j = if j = 0 then -(3/2:ℝ)*a else 0 := by
  have deriv (i : Idx) : along StaticCylinder.E i (fun x => portion q x i j) p =
      (if i = 0 then a else 0) * ExpandingCylinder.weight i j := by
    have g := (dq.mul_const (ExpandingCylinder.weight i j)).comp_hasFDerivAt p
      ((StaticCylinder.c 0).hasFDerivAt (x := p))
    simp only [portion_eq,along]
    change fderiv ℝ ((fun t => q t * ExpandingCylinder.weight i j) ∘ StaticCylinder.c 0) p _ = _
    rw [g.fderiv,StaticCylinder.axis_eq]
    fin_cases i <;> norm_num [StaticCylinder.c,StaticCylinder.scale,Pi.single_apply]
  simp only [divergence,StaticCylinder.patch,StaticCylinder.connection,deriv]
  simp only [portion_eq]
  fin_cases j <;> norm_num [Fin.sum_univ_four,ExpandingCylinder.weight,sign,StaticCylinder.Γ,
    StaticCylinder.δ,StaticCylinder.coord]
  ring

private theorem sourced_total (l a : ℝ) :
    Sourced StaticCylinder.patch (fun _ => l) (fun x i j => a * StaticCylinder.total x i j) ↔
      l = 3/2 ∧ a = 1 := by
  have shift (p : Point) (i j : Idx) :
      Gravity.einsteinTensor StaticCylinder.patch 0 p i j + (if i = j then l else 0) =
        StaticCylinder.total p i j + (if i = j then l-3/2 else 0) := by
    rw [← StaticCylinder.realized, Gravity.einsteinTensor, Gravity.einsteinTensor,
      Real.sq_sqrt (by norm_num)]
    split_ifs <;> ring
  unfold Sourced
  simp only [shift]
  constructor
  · intro h
    have t := h 0 (Set.mem_univ _) 0 0
    have s := h 0 (Set.mem_univ _) 1 1
    norm_num [StaticCylinder.total,SpinOrbit.isotropic (StaticCylinder.unit 0),
      Cylinder.components] at t s
    constructor <;> linarith
  · rintro ⟨rfl,rfl⟩ p _ i j
    simp

open FieldTheory.Vacuum.WeylBasis (Mode)
open GravityFlow (probability Adjacent rate)
variable {L : Type u} {G : Type v} {S : Consequence L G} {y : (ℝ → Trial) × AllScales}
    {i j : Mode}

/-- The temporal transfer between the two portions is nonzero at every
event exactly when the clock rate is nonzero. -/
theorem current (r : Entailment.run S y) (h : ℝ) (d : Adjacent i j) (H : ℝ) (p : Point) :
    let q := probability y.2 h i j H (p 0)
    let J := divergence StaticCylinder.patch (portion (probability y.2 h i j H)) p 0
    J = 3/2 * rate i j H * q * (1-q) ∧ (J ≠ 0 ↔ H ≠ 0) := by
  obtain ⟨lo,hi,dq⟩ := GravityFlow.logistic r h d H (p 0)
  dsimp only
  rw [divergence_portion dq,ite_eq_left rfl]
  constructor
  · ring
  · constructor
    · rintro n rfl
      simp [rate] at n
    · intro moving
      have ne : rate i j H ≠ 0 := by
        rcases d with e | e <;> simp [rate,e,moving]
      exact mul_ne_zero (by norm_num)
        (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr ne) lo.ne') (sub_pos.mpr hi).ne')

/-- For opposite CAR transitions the shares sum to one. When the clock moves
there is a nonzero time component of the exchange in the cylinder frame. -/
theorem exchange (r : Entailment.run S y) (h : ℝ) (d : Adjacent i j)
    {H : ℝ} (moving : H ≠ 0) :
    Exchange StaticCylinder.patch (portion (probability y.2 h i j H))
      (portion (probability y.2 h j i H)) := by
  let q := probability y.2 h i j H
  let w := probability y.2 h j i H
  let f := fun t => -rate i j H * q t * (1-q t)
  have dq (t) : HasDerivAt q (f t) t := (GravityFlow.logistic r h d H t).2.2
  have dw (t) : HasDerivAt w (-(f t)) t := by
    have op : w = fun t => 1 - q t := by
      funext u
      exact eq_sub_of_add_eq' (GravityFlow.opposite r h d.ne H u)
    rw [op]
    exact (dq t).const_sub 1
  refine ⟨fun p _ => portion_diff (dq (p 0)),fun p _ => portion_diff (dw (p 0)),?_,?_⟩
  · intro p _ k
    rw [divergence_portion (dw (p 0)),divergence_portion (dq (p 0))]
    split_ifs <;> ring
  · exact ⟨0,Set.mem_univ _,0,(current r h d H 0).2.mpr moving⟩

/-- The absolute value one uses the unit cylinder and its normalized magnetic
stress. The abstract exchange argument alone fixes only equality. -/
theorem calibration (r : Entailment.run S y) (h : ℝ) (d : Adjacent i j)
    {H : ℝ} (moving : H ≠ 0) (l a b : ℝ) :
    Sourced StaticCylinder.patch (fun _ => l)
      (weighted (portion (probability y.2 h i j H)) (portion (probability y.2 h j i H)) a b) ↔
      l = 3/2 ∧ a = 1 ∧ b = 1 := by
  have join (k : ℝ) :
      weighted (portion (probability y.2 h i j H)) (portion (probability y.2 h j i H)) k k =
        fun p u v => k * StaticCylinder.total p u v := by
    funext p u v
    rw [weighted,portion,portion,← mul_add,← add_mul,GravityFlow.opposite r h d.ne H (p 0),one_mul]
  constructor
  · intro eq
    have same := equal smooth (exchange r h d moving) eq
    subst b
    rw [join,sourced_total] at eq
    exact ⟨eq.1,eq.2,eq.2⟩
  · rintro ⟨e,rfl,rfl⟩
    rw [join,sourced_total]
    exact ⟨e,rfl⟩

/-- With the very same pair of modes and a stopped clock, unequal couplings
are possible. Only their sum is determined. -/
theorem stationary_iff (r : Entailment.run S y) (h : ℝ) (ne : i ≠ j) (l a b : ℝ) :
    Sourced StaticCylinder.patch (fun _ => l)
      (weighted (portion (probability y.2 h i j 0)) (portion (probability y.2 h j i 0)) a b) ↔
      l = 3/2 ∧ a + b = 2 := by
  have half {m n : Mode} (e : m ≠ n) (t : ℝ) : probability y.2 h m n 0 t = 1/2 := by
    rw [probability,GravityFlow.weight r h _ e]
    simp [Settling.angle]
  have join :
      weighted (portion (probability y.2 h i j 0)) (portion (probability y.2 h j i 0)) a b =
        fun p u v => ((a+b)/2) * StaticCylinder.total p u v := by
    funext p u v
    rw [weighted,portion,portion,half ne,half ne.symm]
    ring
  rw [join,sourced_total,div_eq_iff (by norm_num : (2:ℝ) ≠ 0),one_mul]

/-- Every run supplies a pair on which the proposed split tests both
coefficients. The test is conditional on the construction and clock choice. -/
theorem fromRun (r : Entailment.run S y) (h : ℝ) {H : ℝ} (moving : H ≠ 0) :
    ∃ i j : Mode, Adjacent i j ∧
      Exchange StaticCylinder.patch (portion (probability y.2 h i j H))
        (portion (probability y.2 h j i H)) ∧
      ∀ l a b : ℝ, Sourced StaticCylinder.patch (fun _ => l)
        (weighted (portion (probability y.2 h i j H)) (portion (probability y.2 h j i H)) a b) ↔
          l = 3/2 ∧ a = 1 ∧ b = 1 := by
  obtain ⟨_,_,_,i,j,gap,_⟩ := GravityFlow.fromRun r h
  have d : Adjacent i j := Or.inl (gap.trans BeatMass.visible_eq)
  exact ⟨i,j,d,exchange r h d moving,calibration r h d moving⟩

end
end Physics.CommonCoupling
