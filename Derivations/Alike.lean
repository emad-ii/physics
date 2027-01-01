module

public import Derivations.Corollaries

@[expose] public section

namespace Physics.Alike
noncomputable section
open Dynamics.OneStructure Dynamics.Opening BinaryComparison FieldTheory.Foundation
open scoped Matrix
variable {d : ℕ} {w : (Fin (d+3) → Bool) → ℝ} {r c : ℝ}

def Average (w : (Fin (d+3) → Bool) → ℝ) (r : ℝ) : Prop :=
  (∑ f, w f) = 1 ∧ ∀ i j, i ≠ j → ∑ f, w f * (sign f i * sign f j) = r

theorem symmetric (one : ∑ f, w f = 1)
    (sym : ∀ (e : Equiv.Perm (Fin (d+3))) f, w (f ∘ e) = w f) : ∃ r, Average w r := by
  obtain ⟨_,r,h⟩ := uniform_entries (Matrix.of fun i j => ∑ f, w f * (sign f i * sign f j))
    fun e i j => Fintype.sum_equiv (e.symm.arrowCongr (.refl _)) _ _ fun f =>
      congrArg (· * (sign f (e i) * sign f (e j))) (sym e f).symm
  exact ⟨r,one,fun i j ne => (h i j).trans (ite_eq_right ne)⟩

def gram (d : ℕ) (r : ℝ) : M d := Matrix.of fun i j => if i = j then 1 else r

theorem gram_iff : gram d r = (pair d).1 ↔ r = 0 :=
  ⟨fun e => by simpa [gram, pair] using congrFun (congrFun e 0) 1,fun e => e ▸ rfl⟩

def form (r : ℝ) (x y : Fin (d+3) → ℝ) : ℝ := (1-r) * ∑ i, x i * y i + r * ((∑ i, x i) * ∑ i, y i)

theorem cost_eq (h : Average w r) (x : Fin (d+3) → ℝ) :
    Score.cost w (fun t => t^2) x = form r x x := by
  have g (i j) : ∑ f, w f * (sign f i * sign f j) = (1-r) * (if i = j then 1 else 0) + r := by
    split_ifs with e
    · have s (f : Fin (d+3) → Bool) : sign f j * sign f j = 1 := by unfold sign; split <;> norm_num
      simp [e, s, h.1]
    · simp [h.2 i j e]
  trans ∑ i, ∑ j, x i * x j * ∑ f, w f * (sign f i * sign f j)
  · simp only [Score.cost, pow_two, Finset.sum_mul_sum]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_comm.trans ?_
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun f _ => by ring
  · simp [g, form, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_comm]

theorem mirror_iff (h : Average w r) (T : M d) :
    AtTheRecord.Complete (Score.shifted w (fun t => t^2) c) (fun x => T *ᵥ x) ↔
      (r ≠ 1 ∧ 1 + (d+2)*r ≠ 0) ∧ c = 1/((d+3:ℕ):ℝ) ∧ T = (pair d).2 := by
  let q := Score.shifted w (fun t => t^2) c
  let a (x : Fin (d+3) → ℝ) := -(2*(mean x + c - 1/((d+3:ℕ):ℝ)))
  have val (x : Fin (d+3) → ℝ) (t : ℝ) (i) : Score.shifted w (fun t => t^2) t x i = form r x x +
      (1+(d+2)*r) * (2*t*∑ j, x j + ((d+3)*t-2)*t) - 2*((1-r)*x i + r*∑ j, x j) + 1 := by
    simp [Score.shifted, cost_eq h, form, label, sub_mul, mul_sub, add_mul, mul_add,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have move (x) (t : ℝ) : q (fun j => x j + t) = q x ↔ 1+(d+2)*r = 0 ∨ t = 0 ∨ t = a x := by
    have e (i) : q (fun j => x j + t) i - q x i = (1+(d+2)*r) * (t * ((d+3) * (t - a x))) := by
      rw [show q (fun j => x j + t) i = Score.shifted w (fun t => t^2) (t+c) x i by
        simp only [q, Score.shifted, add_assoc], val, show q x i = _ from val x c i]
      simp only [a, mean]; push_cast; field_simp; ring
    simp [funext_iff, ← sub_eq_zero (b := q x _), e, show (d:ℝ)+3 ≠ 0 by positivity,
      sub_eq_zero (b := a x)]
  have main (r1 : r ≠ 1) (r2 : 1+(d+2)*r ≠ 0) (hc : c = 1/((d+3:ℕ):ℝ)) :
      AtTheRecord.Complete q (fun x => T *ᵥ x) ↔ T = (pair d).2 := by
    refine Iff.trans ?_ (Compatibility.matrix_iff T)
    have same (x y) : q y = q x ↔ Compatibility.observe y = Compatibility.observe x := by
      rw [Compatibility.record_iff, show theta x = fun j => x j + a x from
        funext fun j => by simp only [theta, a, hc]; ring]
      refine ⟨fun e => ?_,?_⟩
      · obtain ⟨t,rfl⟩ : ∃ t, y = fun j => x j + t := ⟨y 0 - x 0,funext fun i => by
          have k := (sub_eq_zero.mpr (congrFun e i)).trans (sub_eq_zero.mpr (congrFun e 0)).symm
          simp only [q, val] at k
          exact mul_left_cancel₀ (sub_ne_zero.mpr r1.symm) (by linarith)⟩
        exact (((move x t).mp e).resolve_left r2).imp (fun e => by simp [e]) (fun e => by rw [e])
      · rintro (rfl | rfl)
        exacts [rfl,(move x _).mpr (.inr (.inr rfl))]
    simp only [AtTheRecord.Complete, same]
  refine ⟨fun k => ?_,fun ⟨⟨r1,r2⟩,hc,e⟩ => (main r1 r2 hc).mpr e⟩
  have zero (y) (e : q y = q 0) : y 0 = 0 :=
    congrFun (by simpa using (k 0 y).mp ⟨y,e,rfl⟩ : y = 0) 0
  have r1 : r ≠ 1 := fun e => absurd
    (zero (label 0 - label 1) (funext fun i => by simp [q, val, form, e, label])) (by simp [label])
  have r2 : 1+(d+2)*r ≠ 0 := fun e => by simpa using zero _ ((move 0 1).mpr (.inl e))
  have hc := zero _ ((move 0 _).mpr (.inr (.inr rfl)))
  simp only [a, mean, Pi.zero_apply, Finset.sum_const_zero, zero_div, zero_add] at hc
  have hc : c = 1/((d+3:ℕ):ℝ) := by linarith
  exact ⟨⟨r1,r2⟩,hc,(main r1 r2 hc).mp k⟩

def Reads (p : M d × M d) (w : (Fin (d+3) → Bool) → ℝ) (c : ℝ) : Prop :=
  (∃ B : (Fin (d+3) → ℝ) → (Fin (d+3) → ℝ) → ℝ, (∀ x y, B x y = B y x) ∧
    (∀ x y z, B (x+y) z = B x z + B y z) ∧ (∀ t : ℝ, ∀ x y, B (t • x) y = t * B x y) ∧
    (∀ x, B x x = Score.cost w (fun t => t^2) x) ∧ ∀ i j, p.1 i j = B (label i) (label j)) ∧
  AtTheRecord.Complete (Score.shifted w (fun t => t^2) c) (fun x => p.2 *ᵥ x)

theorem matches_iff (p : M d × M d) :
    Score.Matches p w (fun t => t^2) c ↔ Score.Balanced w ∧ Reads p w c :=
  and_congr_right fun _ => and_iff_right (by norm_num)

theorem reads_iff (h : Average w r) (p : M d × M d) : Reads p w c ↔
    (r ≠ 1 ∧ 1 + (d+2)*r ≠ 0) ∧ c = 1/((d+3:ℕ):ℝ) ∧ p = (gram d r,(pair d).2) := by
  have b (i j) : form r (label i) (label j) = gram d r i j := by
    by_cases e : i = j <;> simp [form, label, gram, e, Ne.symm]
  have sym (x y : Fin (d+3) → ℝ) : form r x y = form r y x := by simp only [form, mul_comm]
  have add (x y z : Fin (d+3) → ℝ) : form r (x+y) z = form r x z + form r y z := by
    simp only [form, Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring
  have pol {A : (Fin (d+3) → ℝ) → (Fin (d+3) → ℝ) → ℝ} (s : ∀ x y, A x y = A y x)
      (a : ∀ x y z, A (x+y) z = A x z + A y z) (x y) :
      2 * A x y = A (x+y) (x+y) - A x x - A y y := by
    rw [a, s x (x+y), s y (x+y), a, a, s y x]; ring
  rw [Reads, mirror_iff h, Prod.ext_iff]
  constructor
  · rintro ⟨⟨B,s,a,-,o,e⟩,q,hc,m⟩
    refine ⟨q,hc,Matrix.ext fun i j => (e i j).trans (Eq.trans ?_ (b i j)),m⟩
    refine mul_left_cancel₀ two_ne_zero ((pol s a _ _).trans (Eq.trans ?_ (pol sym add _ _).symm))
    simp only [o, cost_eq h]
  · rintro ⟨q,hc,e,m⟩
    exact ⟨⟨form r,sym,add,fun t x y => by
      simp only [form, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]; ring,
      fun x => (cost_eq h x).symm,fun i j => (congrFun (congrFun e i) j).trans (b i j).symm⟩,q,hc,m⟩

theorem rest {w : (Fin (2+3) → Bool) → ℝ} (h : Average w r) (x : Trial)
    (q : AtTheRecord.Complete (Score.shifted w (fun t => t^2) c) fun y => (x .scores 2).2 *ᵥ y)
    (s : Source) (k : ℝ) : (∀ i, 3 ≤ number i → Entailment.step s k i x) ↔
      x .index = (2,x .scores 2) ∧ ∀ i, 4 ≤ number i → x i = values k i := by
  rw [Corollaries.rest]
  exact and_iff_right ((mirror_iff h _).mp q).2.2

def mixed (d : ℕ) (r : ℝ) (f : Fin (d+3) → Bool) : ℝ :=
  (1-r) * (1/(Fintype.card (Fin (d+3) → Bool) : ℝ)) +
    ((if f = fun _ => true then r/2 else 0) + if f = fun _ => false then r/2 else 0)

theorem mixed_average (d : ℕ) (r : ℝ) : Average (mixed d r) r := by
  refine ⟨by simp [mixed, Finset.sum_add_distrib]; field_simp; ring,fun i j ne => ?_⟩
  have z := reading_delta i j
  rw [reading, ite_eq_right ne] at z
  have z := (div_eq_zero_iff.mp z).resolve_right (by positivity)
  simp only [mixed, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, mul_assoc, ← Finset.mul_sum]
  rw [z]
  simp [sign]

theorem half (d : ℕ) : (∀ f, 0 < mixed d (1/2) f) ∧ (∃ f g, mixed d (1/2) f ≠ mixed d (1/2) g) ∧
    Reads (gram d (1/2),(pair d).2) (mixed d (1/2)) (1/((d+3:ℕ):ℝ)) ∧
    gram d (1/2) ≠ (pair d).1 := by
  refine ⟨fun f => ?_,⟨fun _ => true,fun i => decide (i = 0),?_⟩,
    (reads_iff (mixed_average d _) _).mpr ⟨⟨by norm_num,by positivity⟩,rfl,rfl⟩,
    fun e => by simpa using gram_iff.mp e⟩
  · exact add_pos_of_pos_of_nonneg (mul_pos (by norm_num) (by positivity)) (by positivity)
  · have a (b) : (fun i : Fin (d+3) => decide (i = 0)) ≠ fun _ => b := fun h => by
      cases b <;> simpa using (congrFun h 0).trans (congrFun h 1).symm
    simp [mixed, a, funext_iff]
end
end Physics.Alike
