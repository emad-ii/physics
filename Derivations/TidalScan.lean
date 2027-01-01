module

public import Derivations.ObserverResponse
import Batteries.Tactic.OpenPrivate
import all Derivations.PatchConnection

@[expose] public section

/-! Read the uncontracted tidal tensor in the original axes. The observer
changes at a fixed event. Only spatial probes are needed in the inverse. -/
open private Physics.PatchConnection.ofPatch from Derivations.PatchConnection

namespace Physics.TidalScan
noncomputable section
open TraceResponse ObserverData ObserverInverse
open FieldTheory.Cartan FieldTheory.Cartan.Contractions FieldTheory.Cartan.FieldVacuum
open NullData (Space direction)
open scoped Matrix
set_option maxHeartbeats 900000

def slot (R : Curvature) (i j : Idx) : Tensor := fun a b => R i a j b
def scan (R : Curvature) (n : Space) (s : ℝ) (i j : Idx) :=
  read (slot R i j) n s

theorem trace (R : Curvature) (n : Space) (s : ℝ) :
    tr (scan R n s) = read (curvatureRicci R) n s := by
  simp only [tr,scan,ObserverData.read,contract,slot,curvatureRicci,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro i _
  change sign i * (_ * _) = _ * (sign i * _)
  ring

theorem radial {R : Curvature} (h : SkewRight R) (n : Space) (s : ℝ) (i : Idx) :
    ∑ j, ObserverMetric.observer n s j * scan R n s i j = 0 := by
  let u := ObserverMetric.observer n s
  have z (a : Idx) : ∑ j, ∑ b, u j * (u a * u b * R i a j b) = 0 := by
    apply eq_zero_of_neg_eq
    rw [← Finset.sum_neg_distrib,Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro b _
    rw [h i a b j]
    ring
  simp only [scan,ObserverData.read,contract,slot,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun a _ => z a

def symSlot (R : Curvature) (i j : Idx) : Tensor :=
  fun a b => (R i a j b + R i b j a)/2

private theorem symmetric (R : Curvature) (i j a b : Idx) :
    symSlot R i j a b = symSlot R i j b a := by simp [symSlot,add_comm]

theorem polarized (R : Curvature) (n : Space) (s : ℝ) (i j : Idx) :
    read (symSlot R i j) n s = scan R n s i j := by
  let u := ObserverMetric.observer n s
  have z : ∑ a, ∑ b, u a * u b * R i b j a = ∑ a, ∑ b, u a * u b * R i a j b := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp only [scan,ObserverData.read,contract,symSlot,slot,← mul_div_assoc,mul_add,
    Finset.sum_add_distrib,← Finset.sum_div]
  unfold u at z
  rw [z]
  ring

/-- Polarization sees precisely this cyclic correction before the algebraic
Bianchi identity is used. -/
theorem correction {R : Curvature} (h : SkewRight R) (i a j b : Idx) :
    2*(symSlot R i j a b - symSlot R i b a j) =
      3*R i a j b - bianchiRow R i a j b := by
  unfold symSlot bianchiRow
  rw [h i b j a,h i a b j]
  ring

def record (R : Curvature) (s : ℝ) (i j : Idx) : ℝ × Values :=
  (R i 0 j 0, fun k => scan R (direction k) s i j - R i 0 j 0)

private theorem pack (R : Curvature) (s : ℝ) (i j : Idx) :
    record R s i j = (symSlot R i j 0 0,changes (symSlot R i j) s) := by
  have e : symSlot R i j 0 0 = R i 0 j 0 := by unfold symSlot; ring
  apply Prod.ext
  · exact e.symm
  funext k
  change _ - R i 0 j 0 = ObserverData.read (symSlot R i j) (direction k) s - _
  rw [polarized,e]

/-- Ten timelike observers and the spatial block of each tidal form suffice. -/
theorem inverse {R S : Curvature} (r : Algebraic R) (q : Algebraic S)
    {s : ℝ} (hs : s ≠ 0) :
    (∀ i j, i ≠ 0 → j ≠ 0 → record R s i j = record S s i j) ↔ R = S := by
  constructor
  · intro e
    have p (i j : Idx) (hi : i ≠ 0) (hj : j ≠ 0) :
        symSlot R i j = symSlot S i j := by
      apply (anchor (symmetric R i j) (symmetric S i j) hs).mp
      simpa only [pack,Prod.mk.injEq] using e i j hi hj
    have step (i a j b : Idx) (hi : i ≠ 0) (hj : j ≠ 0) (hb : b ≠ 0) :
        R i a j b = S i a j b := by
      have t := correction r.2.1 i a j b
      rw [p i j hi hj,p i b hi hb,correction q.2.1,r.2.2.2,q.2.2.2] at t
      linarith
    have spatial (i a j b : Idx) (hi : i ≠ 0) (hj : j ≠ 0) :
        R i a j b = S i a j b := by
      by_cases hb : b = 0
      · subst b
        by_cases ha : a = 0
        · subst a
          exact congrArg Prod.fst (e i j hi hj)
        rw [r.2.2.1,q.2.2.1]
        exact step j 0 i a hj hi ha
      exact step i a j b hi hj hb
    have left (i a j b : Idx) (hi : i ≠ 0) : R i a j b = S i a j b := by
      by_cases hj : j = 0
      · subst j
        by_cases hb : b = 0
        · subst b
          linarith [r.2.1 i a 0 0,q.2.1 i a 0 0]
        rw [r.2.1,q.2.1,spatial i a b 0 hi hb]
      exact spatial i a j b hi hj
    funext i a j b
    by_cases hi : i = 0
    · subst i
      by_cases ha : a = 0
      · subst a
        linarith [r.1 0 0 j b,q.1 0 0 j b]
      rw [r.1,q.1,left a 0 j b ha]
    exact left i a j b hi
  rintro rfl _ _ _ _
  rfl

theorem patch {v : Single.Patch} (g : Single.regular v) (e : Set.EqOn v.Γ (levi v.E) v.U)
    {x : Point} (hx : x ∈ v.U) {S : Curvature} (q : Algebraic S) {s : ℝ} (hs : s ≠ 0) :
    (∀ i j, i ≠ 0 → j ≠ 0 → record (curvature v.E v.Γ x) s i j = record S s i j) ↔
      curvature v.E v.Γ x = S :=
  inverse (Physics.PatchConnection.ofPatch g e hx) q hs

end
end Physics.TidalScan
