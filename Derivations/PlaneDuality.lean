module

public import Physics.Cascade.Geometry

@[expose] public section

/- The two actions of the Hodge star on curvature.
The two skew pairs give a six by six matrix. The tensor identity below
uses pair exchange. The connection supplies it on each regular patch. -/
namespace Physics.PlaneDuality
noncomputable section
open Single FieldTheory.Cartan FieldTheory.Cartan.Contractions FieldTheory.Cartan.FieldVacuum
set_option maxHeartbeats 1800000

/-- Complement of the internal plane, with indices raised by the metric. -/
def internal (K : Curvature) : Curvature := fun a b i j =>
  (1/2) * ∑ c, ∑ d, epsilon a b c d * sign c * sign d * K c d i j
/-- Complement of the spacetime plane. This is the Hodge dual. -/
def dual (K : Curvature) : Curvature := fun a b i j =>
  (1/2) * ∑ k, ∑ l, epsilon i j k l * sign k * sign l * K a b k l

def tracePart (K : Curvature) : Prop := ∀ a b,
  curvatureRicci K a b = (∑ i, mixedRicci K i i)/4 * lorentzMetric a b

def P : Fin 6 → Idx × Idx := ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]

private theorem pairs {K L : Curvature} (kl : SkewLeft K) (kr : SkewRight K)
    (ll : SkewLeft L) (lr : SkewRight L)
    (h : ∀ p q, K (P p).1 (P p).2 (P q).1 (P q).2 = L (P p).1 (P p).2 (P q).1 (P q).2) : K = L := by
  have ex : ∀ a b : Idx, a < b → ∃ p, P p = (a,b) := by decide
  have right (a b : Idx) (s : a < b) (i j : Idx) : K a b i j = L a b i j := by
    obtain ⟨p,hp⟩ := ex a b s
    have g (i j : Idx) (t : i < j) : K a b i j = L a b i j := by
      obtain ⟨q,hq⟩ := ex i j t
      simpa [hp,hq] using h p q
    rcases lt_trichotomy i j with t | t | t
    · exact g i j t
    · subst t; linarith [kr a b i i,lr a b i i]
    · rw [kr,lr,g j i t]
  funext a b i j
  rcases lt_trichotomy a b with s | s | s
  · exact right a b s i j
  · subst s; linarith [kl a a i j,ll a a i j]
  · rw [kl,ll,right b a s]

private theorem skew (a b c d : Idx) : epsilon a b c d = -epsilon b a c d := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [epsilon,FieldTheory.Cartan.Contractions.inversion]

private theorem rows (K : Curvature) (l : SkewLeft K) (i j : Idx) :
    internal K 0 1 i j = K 2 3 i j ∧ internal K 0 2 i j = -K 1 3 i j ∧
    internal K 0 3 i j = K 1 2 i j ∧ internal K 1 2 i j = -K 0 3 i j ∧
    internal K 1 3 i j = K 0 2 i j ∧ internal K 2 3 i j = -K 0 1 i j := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
    norm_num [internal,Fin.sum_univ_four,epsilon,FieldTheory.Cartan.Contractions.inversion,sign] <;>
    linarith [l 2 3 i j,l 1 3 i j,l 1 2 i j,l 0 3 i j,l 0 2 i j,l 0 1 i j]

private theorem columns (K : Curvature) (r : SkewRight K) (a b : Idx) :
    dual K a b 0 1 = K a b 2 3 ∧ dual K a b 0 2 = -K a b 1 3 ∧
    dual K a b 0 3 = K a b 1 2 ∧ dual K a b 1 2 = -K a b 0 3 ∧
    dual K a b 1 3 = K a b 0 2 ∧ dual K a b 2 3 = -K a b 0 1 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
    norm_num [dual,Fin.sum_univ_four,epsilon,FieldTheory.Cartan.Contractions.inversion,sign] <;>
    linarith [r a b 2 3,r a b 1 3,r a b 1 2,r a b 0 3,r a b 0 2,r a b 0 1]

/-- Einstein's equation without its trace is a duality of the connection. -/
theorem dual_iff {K : Curvature} (l : SkewLeft K) (r : SkewRight K)
    (p : ∀ a b i j, K a b i j = K i j a b) :
    internal K = dual K ↔ tracePart K := by
  have z (a i j : Idx) : K a a i j = 0 := by linarith [l a a i j]
  have w (a b i : Idx) : K a b i i = 0 := by linarith [r a b i i]
  have flip (a b i j : Idx) : K b a j i = K a b i j := by rw [l,r,neg_neg]
  constructor
  · intro e
    have t (a b i j : Idx) : internal K a b i j = dual K a b i j :=
      congrFun (congrFun (congrFun (congrFun e a) b) i) j
    have q (i j : Idx) := rows K l i j
    have c (a b : Idx) := columns K r a b
    have d1 := t 0 1 2 3; have d2 := t 0 2 1 3; have d3 := t 0 3 1 2
    have m1 := t 0 1 0 2; have m2 := t 0 1 0 3; have m3 := t 0 2 0 3
    have m4 := t 0 1 1 2; have m5 := t 0 1 1 3; have m6 := t 0 2 1 2
    simp only [(q 2 3).1,(q 1 3).2.1,(q 1 2).2.2.1,(q 0 2).1,(q 0 3).1,(q 0 3).2.1,(q 1 2).1,
      (q 1 3).1,(q 1 2).2.1,(c 0 1).2.2.2.2.2,(c 0 2).2.2.2.2.1,(c 0 3).2.2.2.1,
      (c 0 1).2.1,(c 0 1).2.2.1,(c 0 2).2.2.1,(c 0 1).2.2.2.1,(c 0 1).2.2.2.2.1,
      (c 0 2).2.2.2.1] at d1 d2 d3 m1 m2 m3 m4 m5 m6
    intro a b
    fin_cases a <;> fin_cases b <;>
      norm_num [curvatureRicci,mixedRicci,Fin.sum_univ_four,lorentzMetric,FieldTheory.Cartan.lorentzSign,sign,z,w] <;>
      linarith [
        flip 0 1 0 1,l 1 0 1 2,l 1 0 1 3,r 1 2 1 0,r 1 3 1 0,flip 0 2 0 2,flip 0 2 1 2,l 2 0 2 3,
        flip 1 2 0 2,flip 1 2 1 2,l 2 1 2 3,r 2 3 2 0,r 2 3 2 1,flip 0 3 0 3,flip 0 3 1 3,
        flip 0 3 2 3,flip 1 3 0 3,flip 1 3 1 3,flip 1 3 2 3,flip 2 3 0 3,flip 2 3 1 3,flip 2 3 2 3,
        p 0 1 0 2,p 0 1 0 3,p 0 1 1 2,p 0 1 1 3,p 0 1 2 3,p 0 2 0 3,p 0 2 1 2,p 0 2 1 3,p 0 2 2 3,
        p 0 3 1 2,p 0 3 1 3,p 0 3 2 3,p 1 2 1 3,p 1 2 2 3,p 1 3 2 3]
  · intro e
    have e00 := e 0 0; have e11 := e 1 1; have e22 := e 2 2; have e33 := e 3 3
    have e01 := e 0 1; have e02 := e 0 2; have e03 := e 0 3
    have e12 := e 1 2; have e13 := e 1 3; have e23 := e 2 3
    norm_num [curvatureRicci,mixedRicci,Fin.sum_univ_four,lorentzMetric,FieldTheory.Cartan.lorentzSign,sign,z,w]
      at e00 e11 e22 e33 e01 e02 e03 e12 e13 e23
    have il : SkewLeft (internal K) := fun a b i j => by
      simp only [internal,skew a b,neg_mul,Finset.sum_neg_distrib,mul_neg]
    have ir : SkewRight (internal K) := fun a b i j => by
      simp only [internal,r _ _ i j,mul_neg,Finset.sum_neg_distrib]
    have dl : SkewLeft (dual K) := fun a b i j => by
      simp only [dual,l a b,mul_neg,Finset.sum_neg_distrib]
    have dr : SkewRight (dual K) := fun a b i j => by
      simp only [dual,skew i j,neg_mul,Finset.sum_neg_distrib,mul_neg]
    refine pairs il ir dl dr fun x y => ?_
    have q (i j : Idx) := rows K l i j
    have c (a b : Idx) := columns K r a b
    fin_cases x <;> fin_cases y <;> simp only [P,Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,(q _ _).1,(q _ _).2.1,(q _ _).2.2.1,
      (q _ _).2.2.2.1,(q _ _).2.2.2.2.1,(q _ _).2.2.2.2.2,(c _ _).1,(c _ _).2.1,(c _ _).2.2.1,
      (c _ _).2.2.2.1,(c _ _).2.2.2.2.1,(c _ _).2.2.2.2.2] <;>
      linarith [
        flip 0 1 0 1,l 1 0 1 2,l 1 0 1 3,r 1 2 1 0,r 1 3 1 0,flip 0 2 0 2,flip 0 2 1 2,l 2 0 2 3,
        flip 1 2 0 2,flip 1 2 1 2,l 2 1 2 3,r 2 3 2 0,r 2 3 2 1,flip 0 3 0 3,flip 0 3 1 3,
        flip 0 3 2 3,flip 1 3 0 3,flip 1 3 1 3,flip 1 3 2 3,flip 2 3 0 3,flip 2 3 1 3,flip 2 3 2 3,
        p 0 1 0 2,p 0 1 0 3,p 0 1 1 2,p 0 1 1 3,p 0 1 2 3,p 0 2 0 3,p 0 2 1 2,p 0 2 1 3,p 0 2 2 3,
        p 0 3 1 2,p 0 3 1 3,p 0 3 2 3,p 1 2 1 3,p 1 2 2 3,p 1 3 2 3]

private theorem exchange {K : Curvature} (l : SkewLeft K) (r : SkewRight K)
    (c : ∀ a i j k, bianchiRow K a i j k = 0) : ∀ a b i j, K a b i j = K i j a b := by
  intro a b i j
  have p := c a b i j
  have q := c b a i j
  have u := c i j a b
  have v := c j i a b
  unfold bianchiRow at p q u v
  rw [l b a i j,r b i j a,l b j a i] at q
  rw [l i a b j,r a i b j,l i b j a,r b i j a] at u
  rw [l j i a b,l j a b i,r j b i a] at v
  linear_combination (p-q-u+v)/2

/-- The connection identities supply the three symmetries needed above. -/
theorem patch_trace {v : Patch} (g : regular v) (e : Set.EqOn v.Γ (levi v.E) v.U)
    {x : Point} (hx : x ∈ v.U) :
    internal (curvature v.E v.Γ x) = dual (curvature v.E v.Γ x) ↔
      tracePart (curvature v.E v.Γ x) := by
  obtain ⟨op,_,lg,frame,dualE⟩ := g
  have l := curvature_left v.E v.Γ op lg hx
  have r := curvature_right v.E v.Γ x
  apply dual_iff l r
  apply exchange l r
  rw [curvature_congr v.E op e hx]
  exact levi_bianchi v.E x (frame x hx) (dualE x hx)

def patches (c : ℝ) : Set Patch :=
  {v | regular v ∧ Set.EqOn v.Γ (levi v.E) v.U ∧
    ∀ x ∈ v.U, internal (curvature v.E v.Γ x) = dual (curvature v.E v.Γ x) ∧
      -(scalarCurvature v x / 12) = c}

/-- For an arbitrary tensor the trace-free equation and its scalar measurement
    determine the whole contraction. -/
theorem contraction_iff (c : ℝ) (K : Curvature) :
    (tracePart K ∧ -((∑ i, mixedRicci K i i) / 12) = c) ↔
    ∀ a b, curvatureRicci K a b = -3 * c * lorentzMetric a b := by
  constructor
  · rintro ⟨t,k⟩ a b
    rw [t,← k]
    ring
  · intro ric
    have d (i : Idx) : mixedRicci K i i = -3 * c := by
      have m : lorentzMetric i i = sign i := by rw [lorentzMetric, ite_eq_left rfl]; rfl
      rw [mixedRicci, ric, m]
      unfold sign
      split <;> ring
    have s : (∑ i, mixedRicci K i i) = -12 * c := by
      simp only [d, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num [Idx]
      ring
    refine ⟨fun a b => ?_,?_⟩
    · rw [ric,s]
      ring
    · rw [s]
      ring

/-- The two duals and the scalar contraction characterize the patch
for any real coefficient, before specializing to the scalar bracket. -/
theorem patch_iff (c : ℝ) (v : Patch) :
    v ∈ patches c ↔ einstein ground c v := by
  constructor
  · rintro ⟨g,e,all⟩
    refine ⟨g,e,fun x hx i j => ?_⟩
    rw [← curvature_congr v.E g.1 e hx, tangent_metric]
    exact (contraction_iff c _).mp
      ⟨(patch_trace g e hx).mp (all x hx).1, (all x hx).2⟩ i j
  · rintro ⟨g,e,h⟩
    refine ⟨g,e,fun x hx => ?_⟩
    have ric (i j : Idx) : curvatureRicci (curvature v.E v.Γ x) i j =
        -3 * c * lorentzMetric i j := by
      rw [curvature_congr v.E g.1 e hx,h x hx,tangent_metric]
    obtain ⟨t,s⟩ := (contraction_iff c _).mpr ric
    exact ⟨(patch_trace g e hx).mpr t,s⟩

end
end Physics.PlaneDuality
