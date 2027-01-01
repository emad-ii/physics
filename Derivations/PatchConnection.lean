module

public import Derivations.TraceResponse
import Batteries.Tactic.OpenPrivate
import all Derivations.TraceResponse
import all Physics.Cartan.Restrictions

@[expose] public section

/-! The curvature of a regular local geometry with its own metric connection carries an internal
plane and a spacetime plane, and rotating either one into its complement gives the same result
exactly when the trace-free Ricci tensor vanishes. Among these geometries, the duality together with
the scalar curvature 12 H² selects the ones retained at H. When the covariant derivative of the
curvature has zero Ricci tensor, the second Bianchi identity gives the source-free Yang–Mills
equation. -/
open private Physics.TraceResponse.exchange from Derivations.TraceResponse
open private FieldTheory.Cartan.RawVacuum.shifted_skew_left FieldTheory.Cartan.RawVacuum.shifted_skew_right from Physics.Cartan.Restrictions

namespace Physics.PatchConnection
noncomputable section
open Foundation.Root Single
open FieldTheory.Cartan FieldTheory.Cartan.Contractions FieldTheory.Cartan.FieldVacuum
open TraceResponse (Algebraic)
universe u v
set_option maxHeartbeats 1600000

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
theorem dual_iff {K : Curvature} (h : Algebraic K) :
    internal K = dual K ↔ tracePart K := by
  obtain ⟨l,r,p,_⟩ := h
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

private theorem ofPatch {v : Patch} (g : regular v) (e : Set.EqOn v.Γ (levi v.E) v.U)
    {x : Point} (hx : x ∈ v.U) : Algebraic (curvature v.E v.Γ x) := by
  obtain ⟨op,_,lg,frame,dualE⟩ := g
  have h := Physics.TraceResponse.exchange
    (FieldTheory.Cartan.RawVacuum.shifted_skew_left v.E v.Γ op lg hx 0)
    (FieldTheory.Cartan.RawVacuum.shifted_skew_right v.E v.Γ x 0)
    (shifted_bianchi v.E v.Γ op e hx (frame x hx) (dualE x hx) (0^2))
  have e : shifted v.E v.Γ x 0 = curvature v.E v.Γ x := by
    funext a b i j
    simp [shifted,constantCurvature]
  rwa [e] at h

/-- On every local solution of Einstein’s vacuum equations in the table, the curvature of its own
connection is self-dual in this sense at every point. It uses two derivatives of the frame. -/
theorem fromRun {z : AllScales} (geo : GeometryFacts z) {H : ℝ} {v : Patch}
    (hv : v ∈ (z.1 H).patches) {x : Point} (hx : x ∈ v.U) :
    internal (curvature v.E v.Γ x) = dual (curvature v.E v.Γ x) := by
  refine (dual_iff (ofPatch ((geo.fields H v).mp hv).choose (geo.connection H v hv) hx)).mpr fun a b => ?_
  have s := geo.scalar H v hv x hx
  rw [scalarCurvature] at s
  rw [s,geo.ricci H v hv x hx a b]
  ring

/-- The converse. A regular local geometry with its own metric connection belongs to the solution
table at H exactly when that connection has the duality and the scalar curvature is 12 H². The nine
trace-free Einstein equations are the duality. -/
theorem retained_iff {L : Type u} {G : Type v} {S : Consequence L G}
    {y : (ℝ → Trial) × AllScales} (r : Entailment.run S y) (H : ℝ) (v : Patch) :
    v ∈ (y.2.1 H).patches ↔ regular v ∧ Set.EqOn v.Γ (levi v.E) v.U ∧
      ∀ x ∈ v.U, internal (curvature v.E v.Γ x) = dual (curvature v.E v.Γ x) ∧
        scalarCurvature v x = 12 * H^2 := by
  rw [((determination.entailment S).complete y |>.mp r).2]
  have geo : GeometryFacts determinedLaw := (determination.{0,0}.direct.physics _
    ((determination.{0,0}.direct.answer _).mpr rfl)).geometry
  constructor
  · intro hv
    exact ⟨hv.1,hv.2.1,fun x hx => ⟨fromRun geo hv hx,geo.scalar H v hv x hx⟩⟩
  · rintro ⟨g,e,all⟩
    refine ⟨g,e,fun x hx i j => ?_⟩
    have a := ofPatch g e hx
    have t := (dual_iff a).mp (all x hx).1 i j
    have s := (all x hx).2
    rw [scalarCurvature] at s
    rw [← curvature_congr v.E g.1 e hx,t,s,tangent_metric,neg_mul_neg]
    ring

/-- Differentiate once more. N e stands for the covariant derivative of the
curvature along e, and `cyclic` is the second Bianchi identity. When the Ricci
tensor stays constant the connection has no Yang–Mills source. -/
theorem no_source (N : Idx → Curvature) (right : ∀ e, SkewRight (N e))
    (pair : ∀ e a b i j, N e a b i j = N e i j a b)
    (cyclic : ∀ e i j a b, N e a b i j + N i a b j e + N j a b e i = 0)
    (ricci : ∀ e a b, curvatureRicci (N e) a b = 0) (a b j : Idx) :
    ∑ e, sign e * N e a b e j = 0 := by
  have h (e : Idx) : N e a b e j = -(N a e j b e) - N b e j e a := by
    rw [pair]; linear_combination cyclic e a b e j
  have p := ricci a j b
  have q := ricci b j a
  unfold curvatureRicci at p q
  simp only [h]
  have s1 (e : Idx) : N a e j b e = -N a e j e b := right a e j b e
  simp only [s1,mul_sub,neg_neg,Finset.sum_sub_distrib]
  exact (congrArg₂ (· - ·) p q).trans (sub_zero 0)

end
end Physics.PatchConnection
