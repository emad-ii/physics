module

public import Derivations.Comparison
public import Derivations.OneVacuum

@[expose] public section

namespace Physics.Uniform
open Physics.Comparison
noncomputable section

def probe (n : ℕ) (k : ℝ) : {v : Patch n // regular v} :=
  ⟨curved n k,curved_regular n k⟩

def Separates (H : ℝ) (n : ℕ) : Prop :=
  (∃ r, (uniform n H).admissible r) ∧ ∀ r, (uniform n H).admissible r →
    (uniform n H).vacuum r (probe n H) ≠ (uniform n H).vacuum r (probe n (Real.sqrt (H^2+1)))

private theorem linearProbes (H : ℝ) (n : ℕ) (hn : 2 ≤ n) :
    ∃ r, (uniform n H).admissible r ∧ (uniform n H).vacuum r (probe n H) ∧
      ¬(uniform n H).vacuum r (probe n (Real.sqrt (H^2+1))) := by
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have hij : i ≠ j := by simp [i,j]
  have test (k : ℝ) : (uniform n H).vacuum (tors i j,lin H i j) (probe n k) ↔ k^2-H^2 = 0 :=
    on_curved fun e a => lin_const H _ _ _ _ hij
  refine ⟨(tors i j,lin H i j),explicit_admissible H _ (.inl ⟨i,j,hij,rfl⟩),
    (test H).mpr (sub_self _),mt (test _).mp ?_⟩
  rw [Real.sq_sqrt (by positivity)]
  linarith

private theorem detects {X : Type*} {p q : X → Prop} {a b : X}
    (live : Informative p) (same : ∀ x y, q x = q y → p x = p y)
    (yes : q a) (no : ¬q b) : p a ≠ p b := by
  intro e
  have fixed (x) : p x = p b := by
    by_cases h : q x
    · exact (same x a (propext (iff_of_true h yes))).trans e
    · exact same x b (propext (iff_of_false h no))
  obtain ⟨x,y,ne⟩ := live
  exact ne ((fixed x).trans (fixed y).symm)

private theorem separates_of_exact (H : ℝ) (n : ℕ)
    (h : ∃ r, Exact (uniform n H).admissible (uniform n H).vacuum r ∧
      Informative ((uniform n H).vacuum r)) : Separates H n := by
  obtain ⟨r,hr,live⟩ := h
  have lo : ¬ n ≤ 1 := fun hn => none_low hn hr.1
  obtain ⟨s,hs,yes,no⟩ := linearProbes H n (by omega)
  have ne := detects live ((exact_iff.mp hr).2 s hs) yes no
  exact ⟨⟨r,hr.1⟩,(hr.2 _ _).mp ne⟩

private theorem four_of_separates (H : ℝ) (n : ℕ) (h : Separates H n) : n + 1 = 4 := by
  obtain ⟨⟨r,hr⟩,test⟩ := h
  have lo : ¬ n ≤ 1 := fun hn => none_low hn hr
  by_contra ne
  obtain rfl | hi : n = 2 ∨ 3 < n := by omega
  · have ad := explicit_admissible H (tors (0 : Fin 2) 1,lin H 0 1) (.inl ⟨0,1,by decide,rfl⟩)
    have reject (k) : ¬(uniform 2 H).vacuum (tors 0 1 + area,lin H 0 1) (probe 2 k) := by
      intro hv
      have x0 : (0 : Pt 2) ∈ (curved 2 k).U := by simp [curved,speed]
      have q := (hv 0 x0 ![0,1]).1 0 1
      change tors 0 1 0 1 (datum (torsion (curved 2 k) 0) _ ![0,1]) + area 0 1 _ = 0 at q
      rw [curved_torsion x0,tors_zero] at q
      simp [area,datum,sg] at q
    exact test (tors 0 1 + area,lin H 0 1) (admissible_area ad)
      (propext (iff_of_false (reject _) (reject _)))
  · obtain ⟨i,j,k,l,hij,hik,hil,hjk,hjl,hkl⟩ := slots hi
    have quadratic (c) := on_curved (H := H) (i := i) (j := j) (k := c)
      (V := lin H i j - quad H i j k l) (f := c^2-H^2-(c^2-H^2)^2) fun e a => by
        rw [Pi.sub_apply,Pi.sub_apply,lin_const H _ _ _ _ hij,
          quad_const H _ _ _ _ hij hik hil hjk hjl hkl,sub_mul (c^2-H^2)]
    refine test (tors i j,lin H i j - quad H i j k l)
      (explicit_admissible H _ (.inr ⟨i,j,k,l,hij,hik,hil,hjk,hjl,hkl,rfl⟩))
      (propext (iff_of_true ((quadratic H).mpr (by ring)) ((quadratic (Real.sqrt (H^2+1))).mpr ?_)))
    rw [Real.sq_sqrt (by positivity)]
    ring

theorem exactVacuum (H : ℝ) (n : ℕ) :
    (∃ r, Exact (uniform n H).admissible (uniform n H).vacuum r ∧
      Informative ((uniform n H).vacuum r)) ↔ n + 1 = 4 := by
  refine ⟨fun h => four_of_separates H n (separates_of_exact H n h),fun e => ?_⟩
  obtain rfl : n = 3 := by omega
  obtain ⟨r,hr,yes,no⟩ := linearProbes H 3 (by decide)
  let C := fun s : Biv 3 × Vec 3 => Admissible H s.1 s.2
  have same (s) (hs : (uniform 3 H).admissible s) (x : (uniform 3 H).Field) :
      (uniform 3 H).vacuum r x = (uniform 3 H).vacuum s x :=
    propext ((vacuumFour H C r hr x).trans (vacuumFour H C s hs x).symm)
  refine ⟨r,exact_iff.mpr ⟨hr,fun s hs x y eq => ?_⟩,
    probe 3 H,probe 3 (Real.sqrt (H^2+1)),fun eq => no (eq.mp yes)⟩
  exact (same s hs x).trans (eq.trans (same s hs y).symm)

theorem twoProbes (H : ℝ) (n : ℕ) : Separates H n ↔ n + 1 = 4 :=
  ⟨four_of_separates H n,fun e => separates_of_exact H n ((exactVacuum H n).mpr e)⟩

theorem stable_iff_exact (H : ℝ) (n : ℕ) :
    Entailment.stable (uniform n H) ↔
      ∃ r, Exact (uniform n H).admissible (uniform n H).vacuum r ∧
        Informative ((uniform n H).vacuum r) :=
  (uniform_stable H n).trans (exactVacuum H n).symm

end
end Physics.Uniform
