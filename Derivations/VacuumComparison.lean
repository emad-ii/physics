module

public import Derivations.Comparison
public import Derivations.Corollaries

@[expose] public section

namespace Physics.Uniform
open Physics.Comparison
noncomputable section

def probe (n : ℕ) (k : ℝ) : {v : Patch n // regular v} :=
  ⟨curved n k,curved_regular n k⟩

def Distinguish (H : ℝ) (n : ℕ) (a b : ℝ) : Prop :=
  (∃ r, (uniform n H).admissible r) ∧ ∀ r, (uniform n H).admissible r →
    (uniform n H).vacuum r (probe n a) ≠ (uniform n H).vacuum r (probe n b)

def Separates (H : ℝ) (n : ℕ) : Prop :=
  Distinguish H n H (Real.sqrt (H^2+1))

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

private theorem admissibleQuadratic {n : ℕ} (H c : ℝ) {i j k l : Fin n}
    (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l)
    (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l) :
    Admissible H (tors i j) (c • lin H i j - quad H i j k l) := by
  have t : Admissible H (tors i j) (lin H i j) :=
    explicit_admissible H (tors i j,lin H i j) (.inl ⟨i,j,ij,rfl⟩)
  refine ⟨t.bivector_natural,?_,t.bivector_proper,?_,t.detects,?_,?_⟩
  · intro a d dd ds
    obtain ⟨A,hA⟩ := natural_lin H ij a d dd ds
    obtain ⟨B,hB⟩ := natural_quad H ij ik il jk jl kl a d dd ds
    exact ⟨c • A - B,fun x => by simp only [Pi.sub_apply,Pi.smul_apply,hA,hB]; rfl⟩
  · intro M hM d a
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_sub,Finset.sum_sub_distrib]
    simp_rw [mul_left_comm _ c]
    rw [← Finset.mul_sum,proper_lin H ij M hM,proper_quad H ij ik il jk jl kl M hM]
  · by_contra bad
    have miss (s : ℝ) : c * (s-H^2) - (s-H^2)^2 = c * (0-H^2) - (0-H^2)^2 := by
      obtain ⟨a,b,d⟩ := const_facts (n:=n) s
      have e := Classical.byContradiction (fun e =>
        bad ⟨const s,a,b,d,Fin.succ,0,e⟩)
      simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at e
      rw [← const_nil, lin_const H _ _ _ _ ij, lin_const H _ _ _ _ ij,
        quad_const H _ _ _ _ ij ik il jk jl kl, quad_const H _ _ _ _ ij ik il jk jl kl,
        rows_one, rows_one, Matrix.det_one] at e
      simpa using e
    have impossible : (-2 : ℝ) = 0 := by linear_combination miss 1 + miss (-1)
    norm_num at impossible
  · intro e a
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    rw [lin_const H _ _ _ _ ij, quad_const H _ _ _ _ ij ik il jk jl kl]
    ring

private theorem distinguishFour (H a b : ℝ) :
    Distinguish H 3 a b ↔ ¬(a^2 = H^2 ↔ b^2 = H^2) := by
  let r : Biv 3 × Vec 3 := (tors 0 1,lin H 0 1)
  have hr : (uniform 3 H).admissible r :=
    explicit_admissible H r (.inl ⟨0,1,by decide,rfl⟩)
  have linTest (x : ℝ) : (uniform 3 H).vacuum r (probe 3 x) ↔ x^2-H^2 = 0 :=
    on_curved fun e u => lin_const H _ _ _ _ (by decide : (0 : Fin 3) ≠ 1)
  let C := fun s : Biv 3 × Vec 3 => Admissible H s.1 s.2
  have test (s) (hs : (uniform 3 H).admissible s) (x : ℝ) :
      (uniform 3 H).vacuum s (probe 3 x) ↔ x^2 = H^2 :=
    (vacuumFour H C s hs _).trans ((vacuumFour H C r hr _).symm.trans
      ((linTest x).trans sub_eq_zero))
  constructor
  · exact fun h eq => h.2 r hr (propext ((test _ hr a).trans (eq.trans (test _ hr b).symm)))
  · exact fun ne => ⟨⟨r,hr⟩,fun s hs e =>
      ne ((test s hs a).symm.trans ((iff_of_eq e).trans (test s hs b)))⟩

theorem anyTwo (H : ℝ) (n : ℕ) (a b : ℝ) :
    Distinguish H n a b ↔ n + 1 = 4 ∧ ¬(a^2 = H^2 ↔ b^2 = H^2) := by
  by_cases dim : n = 3
  · subst n
    exact (distinguishFour H a b).trans (and_iff_right rfl).symm
  refine ⟨fun h => False.elim ?_,fun h => by omega⟩
  obtain ⟨⟨r,hr⟩,test⟩ := h
  have lo : ¬ n ≤ 1 := fun hn => none_low hn hr
  obtain rfl | hi : n = 2 ∨ 3 < n := by omega
  · have ad := explicit_admissible H (tors (0 : Fin 2) 1,lin H 0 1) (.inl ⟨0,1,by decide,rfl⟩)
    have reject (x) : ¬(uniform 2 H).vacuum (tors 0 1 + area,lin H 0 1) (probe 2 x) := by
      intro hv
      have x0 : (0 : Pt 2) ∈ (curved 2 x).U := by simp [curved,speed]
      have q := (hv 0 x0 ![0,1]).1 0 1
      change tors 0 1 0 1 (datum (torsion (curved 2 x) 0) _ ![0,1]) + area 0 1 _ = 0 at q
      rw [curved_torsion x0,tors_zero] at q
      simp [area,datum,sg] at q
    exact test (tors 0 1 + area,lin H 0 1) (admissible_area ad)
      (propext (iff_of_false (reject _) (reject _)))
  · obtain ⟨i,j,k,l,ij,ik,il,jk,jl,kl⟩ := slots hi
    let c := (a^2-H^2)+(b^2-H^2)
    let V := c • lin H i j - quad H i j k l
    have q (x : ℝ) : (uniform n H).vacuum (tors i j,V) (probe n x) ↔
        c*(x^2-H^2)-(x^2-H^2)^2 = 0 := by
      apply on_curved
      intro e u
      simp only [V,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      rw [lin_const H _ _ _ _ ij,quad_const H _ _ _ _ ij ik il jk jl kl]
      ring
    have eq : c*(a^2-H^2)-(a^2-H^2)^2 = c*(b^2-H^2)-(b^2-H^2)^2 := by dsimp [c];ring
    exact test (tors i j,V) (admissibleQuadratic H c ij ik il jk jl kl) (by rw [propext (q a),propext (q b),eq])

theorem twoProbes (H : ℝ) (n : ℕ) : Separates H n ↔ n + 1 = 4 := by
  rw [Separates,anyTwo,Real.sq_sqrt (by positivity)]
  simp

theorem exactVacuum (H : ℝ) (n : ℕ) :
    (∃ r, Exact (uniform n H).admissible (uniform n H).vacuum r ∧
      Informative ((uniform n H).vacuum r)) ↔ n + 1 = 4 := by
  refine ⟨fun h => (twoProbes H n).mp (separates_of_exact H n h),fun e => ?_⟩
  obtain rfl : n = 3 := by omega
  obtain ⟨r,hr,yes,no⟩ := linearProbes H 3 (by decide)
  let C := fun s : Biv 3 × Vec 3 => Admissible H s.1 s.2
  have same (s) (hs : (uniform 3 H).admissible s) (x : (uniform 3 H).Field) :
      (uniform 3 H).vacuum r x = (uniform 3 H).vacuum s x :=
    propext ((vacuumFour H C r hr x).trans (vacuumFour H C s hs x).symm)
  refine ⟨r,exact_iff.mpr ⟨hr,fun s hs x y eq => ?_⟩,
    probe 3 H,probe 3 (Real.sqrt (H^2+1)),fun eq => no (eq.mp yes)⟩
  exact (same s hs x).trans (eq.trans (same s hs y).symm)

theorem stable_iff_exact (H : ℝ) (n : ℕ) :
    Entailment.stable (uniform n H) ↔
      ∃ r, Exact (uniform n H).admissible (uniform n H).vacuum r ∧
        Informative ((uniform n H).vacuum r) :=
  (uniform_stable H n).trans (exactVacuum H n).symm

end
end Physics.Uniform
