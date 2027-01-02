/-
Observation as inference
Run after building Cascade and Solution with
    lake env lean -DwarningAsError=true Extensions/ObservationBridge.lean

The only source is a consequence system. A query selects judgments and
keeps the original consistency and validity requirements. The code uses
the same run, law, and solution across all successful queries. The indexed
answers retain information that the unrestricted run by itself discards.
The finite measurement part supplies a representation of the records,
without treating counting statistics as predictions of the next record.

Reading guide
* fromOneObservation and fromInference give the starting theorems.
  active_iff is the restriction argument. sameRow keeps the original
  equations and the very same state at every nonzero real scale.
* singleton, joint, implication and separates specify what is retained.
  A negative membership answer means absence of a valid judgment in
  that context. It need not be an inference of the negated sentence.
* code_energy, intersection, complement and faithful construct a fixed
  encoding of finite events in the field algebra. The complement is
  relative to the projection of the event being conditioned on.
* support handles fixed tests. finiteRecord and optimalRecord give
  conditional counting and its unique optimum for a nonempty event.
  fromReports specializes to exactly one supported label per trial.
* continuations proves the limit of inference from the past alone.
  The examples vary the consequence relation outside the fixed history.
-/
import Cascade
import Solution

namespace ObservationBridge
noncomputable section
open Palomar
universe u v w
variable {L : Type u} {G : Type v} {S : Consequence L G} {y : Physics.Entries.Pair}

/-- A question narrows the judgments under consideration. This is a new
consequence system in the branch's sense, on the original carriers. -/
def select (S : Consequence L G) (P : G × L → Prop) : Consequence L G :=
  ⟨S.consistent, fun g l => S.valid g l ∧ P (g,l)⟩

theorem selected (S : Consequence L G) (P : G × L → Prop) :
    (select S P).MU ↔ ∃ x, S.CI x ∧ P x := by
  constructor
  · rintro ⟨x,c,t,p⟩
    exact ⟨x,⟨c,t⟩,p⟩
  · rintro ⟨x,⟨c,t⟩,p⟩
    exact ⟨x,c,t,p⟩

/-- The exact same recovered table and law are tested at every event. -/
def active (S : Consequence L G) (y : Physics.Entries.Pair) (P : G × L → Prop) : Prop :=
  Physics.Recovery.run (select S P).stock y

theorem run_iff (S : Consequence L G) (y : Physics.Entries.Pair) :
    Physics.Recovery.run S.stock y ↔ S.MU ∧ y = (Physics.values, Physics.determinedLaw) := by
  rw [Physics.Recovery.complete, Physics.SoundDistinction.distinction_iff]
  rfl

theorem active_iff (r : Physics.Recovery.run S.stock y) (P : G × L → Prop) :
    active S y P ↔ ∃ x, S.CI x ∧ P x := by
  rw [active, run_iff, and_iff_left ((run_iff S y).mp r).2, selected]

/-- Equivalently ask the branch's direct law predicate on the event.
This version needs no filtered consequence system. -/
theorem direct (r : Physics.Recovery.run S.stock y) (P : G × L → Prop) :
    Physics.Direct.fitsLaw (fun x => S.CI x ∧ P x) y.2 ↔ active S y P := by
  rw [Physics.Direct.complete, Physics.SoundDistinction.distinction_iff, active_iff r]
  exact and_iff_left (congrArg Prod.snd ((run_iff S y).mp r).2)

/-- The corresponding statement for the public physical model. -/
theorem publicLaw :
    ∃! z : Candidate, ∀ (L : Type u) (G : Type v) (S : Consequence L G) (P : G × L → Prop),
      ∀ a : Candidate, a ∈ physicalModels (select S P) ↔
        (∃ x, S.CI x ∧ P x) ∧ a = z := by
  obtain ⟨z,h,one⟩ := Physics.oneLaw.{u,v}
  have ans (L : Type u) (G : Type v) (S : Consequence L G) (P : G × L → Prop) (a : Candidate) :
      a ∈ physicalModels (select S P) ↔ (∃ x, S.CI x ∧ P x) ∧ a = z := by
    rw [h, ← selected]
    exact and_congr_left' ⟨fun ⟨g,l,hg⟩ => ⟨(g,l),hg⟩, fun ⟨⟨g,l⟩,hg⟩ => ⟨g,l,hg⟩⟩
  refine ⟨z,ans,fun z' k => ?_⟩
  let S : Consequence PUnit.{u+1} PUnit.{v+1} := ⟨fun _ => True, fun _ _ => True⟩
  have e : ∃ x, S.CI x ∧ True := ⟨(PUnit.unit,PUnit.unit),⟨trivial,trivial⟩,trivial⟩
  exact ((ans _ _ S (fun _ => True) z').mp
    ((k _ _ S (fun _ => True) z').mpr ⟨e,rfl⟩)).2

/-- Singletons recover every particular judgment, including negative answers. -/
theorem singleton (r : Physics.Recovery.run S.stock y) (x : G × L) :
    active S y (fun t => t = x) ↔ S.CI x := by
  rw [active_iff r]
  exact ⟨fun ⟨_,c,e⟩ => e ▸ c,fun c => ⟨x,c,rfl⟩⟩

/-- One record must witness all tests at once. The index type can be infinite. -/
theorem joint (r : Physics.Recovery.run S.stock y) {I : Type w}
    {A : I → Type*} (T : (i : I) → G × L → A i) (a : ∀ i, A i) :
    active S y (fun x => ∀ i, T i x = a i) ↔
      ∃ x, S.CI x ∧ ∀ i, T i x = a i :=
  active_iff r _

theorem implication (r : Physics.Recovery.run S.stock y) (P Q : G × L → Prop) :
    (¬active S y (fun x => P x ∧ ¬Q x)) ↔ (∀ x, S.CI x → P x → Q x) := by
  classical
  rw [active_iff r]
  simp

/-- Equality of the complete indexed observations is exactly equality
of the consistent-inference relations. -/
theorem separates {T : Consequence L G} {z : Physics.Entries.Pair}
    (r : Physics.Recovery.run S.stock y) (s : Physics.Recovery.run T.stock z) :
    active S y = active T z ↔ S.CI = T.CI := by
  constructor
  · intro e
    funext w
    exact propext ((singleton r w).symm.trans (e.symm ▸ singleton s w))
  · intro e
    funext P
    exact propext (by rw [active_iff r,active_iff s,e])

/-- The full original solution survives every successful restriction.
The scale H, geometry, fields, report and state are held fixed. -/
theorem sameRow {H : ℝ} {n p C g b a} (r : Physics.Recovery.run S.stock y)
    (row : Physics.geometric S.stock H n p C g b a) :
    H ≠ 0 ∧ a = y.2.2 H ∧ ∀ P,
      Physics.geometric (select S P).stock H n p C g b a ↔ active S y P := by
  obtain ⟨m,eq⟩ := (run_iff S y).mp r
  have live := (mu_stock S).mp m
  have sol := (Physics.determination.geometric_iff S.stock H ..).mp row
  have full := sol.2
  rw [Physics.rows,live.fullSupport] at full
  have prof := ((Physics.projected H n p C g b a).mp full).2
  refine ⟨sol.1,by rw [eq];exact prof,fun P => ?_⟩
  rw [active_iff r,← selected,mu_stock]
  constructor
  · intro h
    exact ((Physics.determination.domain (select S P).stock H).mp ⟨_,_,_,_,_,_,h⟩).1
  · intro u
    apply (Physics.determination.geometric_iff (select S P).stock H ..).mpr
    exact ⟨sol.1,by rw [Physics.rows,u.fullSupport];exact full⟩

/-- The existential is outside the universal quantifier over all events.
No geometric input, list of observations, or positive scale is assumed. -/
def Complete (S : Consequence L G) (y : Physics.Entries.Pair) : Prop :=
  Physics.Recovery.run S.stock y ∧ Physics.Derived y.2 ∧
  (∀ P, active S y P ↔ ∃ x, S.CI x ∧ P x) ∧
  ∀ H : ℝ, (∃ n p C g b, Physics.geometric S.stock H n p C g b (y.2.2 H) ∧
    ∀ P, Physics.geometric (select S P).stock H n p C g b (y.2.2 H) ↔
      ∃ x, S.CI x ∧ P x) ↔ H ≠ 0

theorem fromInference (S : Consequence L G) : S.MU ↔ ∃! y, Complete S y := by
  constructor
  · intro m
    have live := (mu_stock S).mp m
    obtain ⟨y,⟨e,d⟩,_⟩ := (Physics.equationsFromInference S.stock).mp live
    have r := (Physics.Recovery.original S.stock y).mpr ((Physics.Comparison.run_iff S.stock y).mpr e)
    refine ⟨y,⟨r,d,active_iff r,fun H => ?_⟩,fun z h =>
      ((run_iff S z).mp h.1).2.trans ((run_iff S y).mp r).2.symm⟩
    constructor
    · rintro ⟨_,_,_,_,_,h,_⟩
      exact (sameRow r h).1
    · intro nz
      obtain ⟨n,p,C,g,b,a,h⟩ := (Physics.determination.domain S.stock H).mpr ⟨live,nz⟩
      obtain ⟨_,eq,all⟩ := sameRow r h
      subst a
      exact ⟨n,p,C,g,b,h,fun P => (all P).trans (active_iff r P)⟩
  · rintro ⟨y,h,_⟩
    exact ((run_iff S y).mp h.1).1

/-- A pair of deterministic reporters with the same context and labels.
All judgments counted as observations here are internal inferences. -/
def reporter (a : Bool) : Consequence Bool Unit := ⟨fun _ => True,fun _ b => b = a⟩

theorem lostWithoutIndex :
    ∃ z, (∀ a, Physics.Recovery.run (reporter a).stock z) ∧
      active (reporter true) z (fun x => x.2 = true) ∧
      ¬active (reporter false) z (fun x => x.2 = true) := by
  have r (a : Bool) := (run_iff (reporter a) (Physics.values,Physics.determinedLaw)).mpr
    ⟨⟨((),a),trivial,rfl⟩,rfl⟩
  refine ⟨_,r,(active_iff (r true) _).mpr ⟨((),true),⟨trivial,rfl⟩,rfl⟩,?_⟩
  rw [active_iff (r false)]
  rintro ⟨x,⟨_,h⟩,eq⟩
  exact Bool.noConfusion (eq.symm.trans h)

end
end ObservationBridge

namespace ObservationBridge
noncomputable section
open Equilibrium.Heat FieldTheory.Vacuum.WeylBasis

abbrev Word (n : ℕ) := Fin n → Bool

private def tone (i : ℕ) : Mode := (Physics.Frequency.attained i).choose

private theorem tone_spec (i : ℕ) : omega (tone i) = -((i : ℝ)+3/2) :=
  (Physics.Frequency.attained i).choose_spec

/-- All widths use the same ordered list of four-mode blocks. -/
def modes (n : ℕ) : (Fin n × Fin 4) ↪ Mode where
  toFun p := tone (4*p.1.val + p.2.val)
  inj' := by
    rintro ⟨i,k⟩ ⟨j,l⟩ h
    have e := congrArg omega h
    dsimp only at e
    rw [tone_spec,tone_spec] at e
    have eq : 4*i.val + k.val = 4*j.val + l.val := by
      exact_mod_cast (show ((4*i.val + k.val : ℕ) : ℝ) = ((4*j.val + l.val : ℕ) : ℝ) by linarith)
    exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))

/-- A true bit fills the outer pair, a false bit the inner pair. -/
def code (n : ℕ) : Word n ↪ (Fin n × Fin 4 → Bool) where
  toFun x p := if p.2 = 0 ∨ p.2 = 3 then x p.1 else !(x p.1)
  inj' := by
    intro x y h
    funext i
    simpa using congrFun h (i,0)

theorem code_prefix {n m : ℕ} (h : n ≤ m) (x : Word m) (i : Fin n) (j : Fin 4) :
    modes m (i.castLE h,j) = modes n (i,j) ∧
    code m x (i.castLE h,j) = code n (fun k => x (k.castLE h)) (i,j) := ⟨rfl,rfl⟩

private theorem mode_gap {n : ℕ} (i : Fin n) (j : Fin 4) :
    gap (modes n (i,j)) = 4 * (i.val : ℝ) + (j.val : ℝ) + 3/2 := by
  change |omega (tone (4*i.val+j.val))| = _
  rw [tone_spec,abs_neg,abs_of_nonneg (by positivity)]
  push_cast
  rfl

theorem code_energy (n : ℕ) (x : Word n) :
    levels (modes n) (code n x) = ∑ i : Fin n, (8 * (i.val : ℝ) + 6) := by
  rw [levels,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  have c (j : Fin 4) : code n x (i,j) = if j = 0 ∨ j = 3 then x i else !(x i) := rfl
  simp_rw [mode_gap,c]
  cases hi : x i <;> norm_num [Fin.sum_univ_succ] <;> ring

theorem flat (n : ℕ) (b : Temp) (x y : Word n) :
    table (resolved.family b) (modes n) (code n x) =
    table (resolved.family b) (modes n) (code n y) := by
  change table (state b.val) (modes n) (code n x) =
    table (state b.val) (modes n) (code n y)
  rw [table_eq,Equilibrium.ThermalTable.gibbs,
    Equilibrium.ThermalTable.gibbs,code_energy,code_energy]

theorem positive (n : ℕ) (b : Temp) (x : Word n) :
    0 < table (resolved.family b) (modes n) (code n x) :=
  (table_facts (modes n) b).positive.1 _

end
end ObservationBridge

namespace ObservationBridge
noncomputable section
open Equilibrium.Heat Equilibrium.ThermalTable
open FieldTheory.Vacuum FieldTheory.Vacuum.WeylBasis FieldTheory.Vacuum.WeylOccupation
universe u v
variable {L : Type u} {G : Type v} {S : Palomar.Consequence L G} {y : Physics.Entries.Pair}
variable {ι : Type} {n : ℕ}

/-- Any finite trial list can be addressed before the answers are given.
Different trial labels remain distinct even for identical judgments. -/
def addresses (ι : Type) [Fintype ι] : ι ↪ Word (Fintype.card ι) where
  toFun i j := decide (j = Fintype.equivFin ι i)
  inj' := by
    intro i k eq
    have t := congrFun eq (Fintype.equivFin ι i)
    exact (Fintype.equivFin ι).injective (by simpa using t)

def encode (e : ι ↪ Word n) := e.trans (code n)

/-- Every trial is assigned a projection before any system is supplied. -/
def atom (e : ι ↪ Word n) (i : ι) : FieldAlgebra :=
  block (modes n) (encode e i)

def proj (e : ι ↪ Word n) (A : Finset ι) : FieldAlgebra := ∑ i ∈ A, atom e i

theorem atom_ne (e : ι ↪ Word n) (i : ι) : atom e i ≠ 0 :=
  block_nonzero _ _

theorem atom_mul [DecidableEq ι] (e : ι ↪ Word n) (i j : ι) :
    atom e i * atom e j = if i = j then atom e i else 0 := by
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl]
    exact (block_proj _ _).isIdempotentElem.eq
  · rw [ite_eq_right h]
    exact Equilibrium.Heat.disjoint _ ((encode e).injective.ne h)

theorem onAtom [DecidableEq ι] (e : ι ↪ Word n) (A : Finset ι) (i : ι) :
    atom e i * proj e A = if i ∈ A then atom e i else 0 := by
  simp [proj, Finset.mul_sum, atom_mul, Finset.sum_ite_eq]

theorem intersection [DecidableEq ι] (e : ι ↪ Word n) (A B : Finset ι) :
    proj e A * proj e B = proj e (A ∩ B) := by
  change (∑ i ∈ A, atom e i) * proj e B = _
  rw [Finset.sum_mul]
  simp_rw [onAtom]
  rw [← Finset.sum_filter]
  have h : A.filter (fun i => i ∈ B) = A ∩ B := by ext; simp
  rw [h]
  rfl

theorem projection (e : ι ↪ Word n) (A : Finset ι) : IsStarProjection (proj e A) := by
  classical
  rw [isStarProjection_iff']
  constructor
  · exact (intersection e A A).trans (by rw [Finset.inter_self])
  · change star (∑ i ∈ A, atom e i) = _
    rw [star_sum]
    exact Finset.sum_congr rfl fun i _ => (block_proj (modes n) (encode e i)).isSelfAdjoint.star_eq

theorem complement [DecidableEq ι] (e : ι ↪ Word n) {A B : Finset ι} (h : B ⊆ A) :
    proj e (A \ B) = proj e A - proj e B := by
  exact eq_sub_of_add_eq (Finset.sum_sdiff h)

theorem faithful (e : ι ↪ Word n) : Function.Injective (proj e) := by
  classical
  intro A B h
  ext i
  have t := congrArg (atom e i * ·) h
  rw [onAtom,onAtom] at t
  by_cases a : i ∈ A <;> by_cases b : i ∈ B <;>
    simp [a,b,atom_ne e i,Ne.symm (atom_ne e i)] at t ⊢

/-- All uses of the state refer to the actual output of the run. -/
def weight (y : Physics.Entries.Pair) (H : ℝ) (b : Temp) (X : FieldAlgebra) : ℝ :=
  ((y.2.2 H).family b X).re

def unitWeight (n : ℕ) (b : Temp) : ℝ :=
  table (resolved.family b) (modes n) (code n (fun _ => false))

theorem unitWeight_pos (n : ℕ) (b : Temp) : 0 < unitWeight n b :=
  positive n b _

theorem weight_atom (r : Physics.Recovery.run S.stock y) (H : ℝ) (b : Temp)
    (e : ι ↪ Word n) (i : ι) :
    weight y H b (atom e i) = unitWeight n b := by
  rw [((run_iff S y).mp r).2]
  exact flat n b (e i) _

theorem weight_proj (r : Physics.Recovery.run S.stock y) (H : ℝ) (b : Temp)
    (e : ι ↪ Word n) (A : Finset ι) :
    weight y H b (proj e A) = (A.card : ℝ) * unitWeight n b := by
  unfold proj weight
  rw [map_sum,Complex.re_sum]
  change (∑ i ∈ A, weight y H b (atom e i)) = _
  simp_rw [weight_atom r]
  simp

/-- Algebraic ratio identity. As a conditional probability we use it
with A nonempty and B contained in A. No temperature limit is needed. -/
theorem ratio (r : Physics.Recovery.run S.stock y) (H : ℝ) (b : Temp)
    (e : ι ↪ Word n) (A B : Finset ι) :
    weight y H b (proj e B) / weight y H b (proj e A) =
      (B.card : ℝ) / (A.card : ℝ) := by
  rw [weight_proj r,weight_proj r,mul_div_mul_right _ _ (unitWeight_pos n b).ne']

/-- Scalar functions of a trial list are all read from the same atoms.
The denominator is positive for nonempty A, as checked in finiteRecord. -/
def observable (e : ι ↪ Word n) (A : Finset ι) (f : ι → ℝ) : FieldAlgebra :=
  ∑ i ∈ A, (f i : ℂ) • atom e i

theorem mean (r : Physics.Recovery.run S.stock y) (H : ℝ) (b : Temp)
    (e : ι ↪ Word n) (A : Finset ι) (f : ι → ℝ) :
    weight y H b (observable e A f) / weight y H b (proj e A) =
        (∑ i ∈ A, f i) / (A.card : ℝ) := by
  rw [weight_proj r]
  have t : weight y H b (observable e A f) = (∑ i ∈ A, f i) * unitWeight n b := by
    unfold weight observable
    rw [map_sum,Complex.re_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,smul_eq_mul,Complex.re_ofReal_mul]
    exact congrArg (f i * ·) (weight_atom r H b e i)
  rw [t,mul_div_mul_right _ _ (unitWeight_pos n b).ne']

/-- On every nonempty finite event the cascade's own optimization problem
for a restriction with constant likelihood has a unique uniform solution. -/
theorem optimal (r : Physics.Recovery.run S.stock y) (H : ℝ) (b : Temp)
    (e : ι ↪ Word n) [Fintype ι] [Nonempty ι] (p : ι → ℝ) :
    Best (table ((y.2.2 H).family b) (modes n)) (encode e) (fun _ => 1) p ↔
      p = (fun _ => 1 / (Fintype.card ι : ℝ)) := by
  rw [((run_iff S y).mp r).2]
  change Best (table (resolved.family b) (modes n)) (encode e) (fun _ => 1) p ↔ _
  have full : Full (table (resolved.family b) (modes n)) := (table_facts (modes n) b).positive
  rw [bayes_iff (encode e) full (fun _ => one_pos)]
  have val (i : ι) : table (resolved.family b) (modes n) (encode e i) = unitWeight n b :=
    flat n b (e i) _
  have he : posterior (table (resolved.family b) (modes n)) (encode e) (fun _ => 1) =
      fun _ => 1 / (Fintype.card ι : ℝ) := by
    funext i
    simp only [posterior,evidence,val,mul_one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    rw [← mul_div_mul_right 1 (Fintype.card ι : ℝ) (unitWeight_pos n b).ne',one_mul]
  rw [he]

end
end ObservationBridge

namespace ObservationBridge
noncomputable section
open Equilibrium.Heat Equilibrium.ThermalTable FieldTheory.Vacuum.WeylOccupation
open scoped Classical
universe u v
variable {L : Type u} {G : Type v} {S : Palomar.Consequence L G} {y : Physics.Entries.Pair}
variable {ι : Type} [Fintype ι] {n : ℕ}

/-- An indexed question. Index by joint outcomes for support or by
trial and label for frequencies. An index is counted once whenever at
least one judgment witnesses its question. -/
def kept (S : Palomar.Consequence L G) (y : Physics.Entries.Pair)
    (R : ι → G × L → Prop) : Finset ι :=
  Finset.univ.filter fun i => active S y (R i)

def records (S : Palomar.Consequence L G) (R : ι → G × L → Prop) : Finset ι :=
  Finset.univ.filter fun i => ∃ x, S.CI x ∧ R i x

theorem recovered (r : Physics.Recovery.run S.stock y) (R : ι → G × L → Prop) :
    kept S y R = records S R := by
  ext i
  simp only [kept,records,Finset.mem_filter,active_iff r]

/-- Every fixed, finite joint test can be used as the measurement alphabet.
The word is recovered exactly when the corresponding atom survives. -/
theorem support (r : Physics.Recovery.run S.stock y) (T : G × L → Word n)
    (f : Word n) :
    atom (Function.Embedding.refl (Word n)) f *
      proj (Function.Embedding.refl (Word n)) (kept S y (fun w x => T x = w)) ≠ 0 ↔
      ∃ x, S.CI x ∧ T x = f := by
  rw [onAtom,recovered r]
  simp only [records,Finset.mem_filter,Finset.mem_univ,true_and]
  split
  · exact iff_of_true (atom_ne _ _) (by assumption)
  · simp_all

/-- As an observable in the actual field algebra, conditioning retains
both the full algebra of events and the multiplicity of their indices. -/
theorem finiteRecord (r : Physics.Recovery.run S.stock y) (H : ℝ) (b : Temp)
    (e : ι ↪ Word n) (R : ι → G × L → Prop) :
    let A := kept S y R
    let B := records S R
    IsStarProjection (proj e A) ∧
    (0 < weight y H b (proj e A) ↔ B.Nonempty) ∧
    (∀ P : ι → Prop, weight y H b (proj e (A.filter P)) / weight y H b (proj e A) =
      ((B.filter P).card : ℝ) / (B.card : ℝ)) ∧
    (∀ f : ι → ℝ, weight y H b (observable e A f) / weight y H b (proj e A) =
      (∑ i ∈ B, f i) / (B.card : ℝ)) := by
  rw [recovered r]
  refine ⟨projection _ _,?_,fun _ => ratio r H b e _ _,fun f => mean r H b e _ f⟩
  rw [weight_proj r, mul_pos_iff_of_pos_right (unitWeight_pos n b)]
  exact Nat.cast_pos.trans Finset.card_pos

/-- Conditional probabilities are used only on nonempty events. -/
theorem optimalRecord (r : Physics.Recovery.run S.stock y) (H : ℝ) (b : Temp)
    (e : ι ↪ Word n) (R : ι → G × L → Prop) (live : (records S R).Nonempty) :
    let A := kept S y R
    let j := (Function.Embedding.subtype (· ∈ A)).trans e
    ∀ p : ↥A → ℝ,
    Best (table ((y.2.2 H).family b) (modes n)) (encode j) (fun _ => 1) p ↔
      p = fun _ => 1 / (A.card : ℝ) := by
  have live' : (kept S y R).Nonempty := by rw [recovered r];exact live
  let _ : Nonempty ↥(kept S y R) := ⟨⟨_,live'.choose_spec⟩⟩
  intro A j p
  simpa only [Fintype.card_coe] using (optimal r H b j p)

/-- On a fixed set of trial labels, a valid reply to each query must be
a consistent inference. Query addresses are specified for all candidate
answers. No answers enter the query. -/
def asks {J : Type} {B : Type} (g : J → B → G × L) (i : J × B) (x : G × L) : Prop :=
  x = g i.1 i.2

section Trials
variable {J B : Type} [Fintype J] [Fintype B]
variable {T : Palomar.Consequence L G}

theorem asked (r : Physics.Recovery.run T.stock y) (g : J → B → G × L) (i : J × B) :
    i ∈ kept T y (asks g) ↔ T.CI (g i.1 i.2) := by
  rw [kept,Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
  exact singleton r _

/-- This is a count of trials, including repeats, with no prior
supply of a sequence of outcomes or of measured frequencies. -/
def occurrences (T : Palomar.Consequence L G) (g : J → B → G × L) (P : J × B → Prop) : Finset J :=
  Finset.univ.filter fun j => ∃ l, T.CI (g j l) ∧ P (j,l)

theorem count (r : Physics.Recovery.run T.stock y) (g : J → B → G × L)
    (unique : ∀ j, ∃! l, T.CI (g j l)) (P : J × B → Prop) :
    ((kept T y (asks g)).filter P).card = (occurrences T g P).card := by
  refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
  · rintro ⟨j,l⟩ h
    obtain ⟨a,p⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,l,(asked r g _).mp a,p⟩
  · rintro ⟨j,l⟩ h ⟨k,d⟩ h' eq
    change j = k at eq
    subst k
    exact Prod.ext rfl ((unique j).unique ((asked r g _).mp (Finset.mem_filter.mp h).1)
      ((asked r g _).mp (Finset.mem_filter.mp h').1))
  · intro j h
    obtain ⟨l,t,p⟩ := (Finset.mem_filter.mp h).2
    exact ⟨(j,l),Finset.mem_filter.mpr ⟨(asked r g _).mpr t,p⟩,rfl⟩

theorem total (r : Physics.Recovery.run T.stock y) (g : J → B → G × L)
    (unique : ∀ j, ∃! l, T.CI (g j l)) :
    (kept T y (asks g)).card = Fintype.card J := by
  have h := count r g unique (fun _ => True)
  have all : occurrences T g (fun _ => True) = Finset.univ := by
    ext j
    simpa [occurrences] using (unique j).exists
  rw [all,Finset.card_univ] at h
  simpa using h

/-- Exact trial frequencies at every positive inverse temperature. The
only trial-specific inputs are the queries and the consequence relation.
The fixed address for (trial,label) is independent of both. -/
theorem empirical (r : Physics.Recovery.run T.stock y) (g : J → B → G × L) [Nonempty J]
    (unique : ∀ j, ∃! l, T.CI (g j l)) (H : ℝ) (b : Temp) :
    let A := kept T y (asks g)
    let e := addresses (J × B)
    0 < weight y H b (proj e A) ∧
    ∀ P : J × B → Prop,
      weight y H b (proj e (A.filter P)) / weight y H b (proj e A) =
        ((occurrences T g P).card : ℝ) / (Fintype.card J : ℝ) := by
  intro A e
  constructor
  · rw [weight_proj r]
    apply mul_pos _ (unitWeight_pos _ _)
    rw [show A.card = Fintype.card J from total r g unique]
    exact_mod_cast Fintype.card_pos
  · intro P
    rw [ratio r]
    dsimp only [A]
    rw [count r g unique,total r g unique]

/-- One observed inference already supplies MU. The hypothesis of a unique
label per trial is only used for the single-reply counting convention. -/
theorem fromReports (T : Palomar.Consequence L G) (g : J → B → G × L) [Nonempty J]
    (unique : ∀ j, ∃! l, T.CI (g j l)) :
    ∃! y, Complete T y ∧ ∀ (H : ℝ) (b : Temp),
      let A := kept T y (asks g)
      let e := addresses (J × B)
      0 < weight y H b (proj e A) ∧
      ∀ P : J × B → Prop,
        weight y H b (proj e (A.filter P)) / weight y H b (proj e A) =
          ((occurrences T g P).card : ℝ) / (Fintype.card J : ℝ) := by
  obtain ⟨j⟩ := ‹Nonempty J›
  obtain ⟨l,c⟩ := (unique j).exists
  obtain ⟨y,h,one⟩ := (fromInference T).mp ⟨g j l,c⟩
  exact ⟨y,⟨h,empirical h.1 g unique⟩,fun z a => one z a.1⟩

end Trials
end
end ObservationBridge

namespace ObservationBridge
noncomputable section
open Palomar
universe u v

/-- The premise is literally one observation understood as an inference.
Neither an independent observation space nor a second law occurs. -/
theorem fromOneObservation {L : Type u} {G : Type v} {S : Consequence L G}
    {x : G × L} (obs : S.CI x) :
    ∃! y, Complete S y ∧
      (∀ t, active S y (fun w => w = t) ↔ S.CI t) ∧
      ∀ P : G × L → Prop, Physics.Direct.fitsLaw (fun w => S.CI w ∧ P w) y.2 ↔ ∃ w, S.CI w ∧ P w := by
  obtain ⟨y,h,one⟩ := (fromInference S).mp ⟨x,obs⟩
  exact ⟨y,⟨h,singleton h.1,fun P => (direct h.1 P).trans (active_iff h.1 P)⟩,
    fun z hz => one z hz.1⟩

section Extensions
variable {m n : ℕ}

/-- A history and a continuation, each recorded as unique valid replies.
There is no external outcome function in the definition of the model. -/
def transcript (a : Word m) (b : Word n) : Consequence Bool (Fin m ⊕ Fin n) :=
  ⟨fun _ => True,fun j l => l = Sum.elim a b j⟩

/-- Even fixing every earlier reply, the full original solution and
the complete recovered run leaves every future word possible across
the permitted consequence systems. All future observations are themselves
consistent inferences. A past event can be any predicate on past records. -/
theorem continuations (a : Word m) (n : ℕ) (hn : 0 < n) :
    ∃ y : Physics.Entries.Pair, Physics.Derived y.2 ∧
      (∀ b : Word n, Physics.Recovery.run (transcript a b).stock y ∧
        (∀ i l, (transcript a b).CI (.inr i,l) ↔ l = b i) ∧
        (∀ P : Fin m × Bool → Prop,
          active (transcript a b) y (fun x =>
            ∃ i, x.1 = Sum.inl i ∧ P (i,x.2)) ↔ ∃ i, P (i,a i))) ∧
      ∀ H : ℝ, (∃ k p C g r, ∀ b : Word n,
        Physics.geometric (transcript a b).stock H k p C g r (y.2.2 H)) ↔ H ≠ 0 := by
  let b₀ : Word n := fun _ => false
  have live (b : Word n) : (transcript a b).MU :=
    ⟨(.inr ⟨0,hn⟩,b ⟨0,hn⟩),trivial,rfl⟩
  obtain ⟨y,h,_⟩ := (fromInference _).mp (live b₀)
  have orig := ((run_iff _ _).mp h.1).2
  have run (b : Word n) := (run_iff (transcript a b) y).mpr ⟨live b,orig⟩
  refine ⟨y,h.2.1,fun b => ⟨run b,fun _ _ => ⟨fun c => c.2,fun c => ⟨trivial,c⟩⟩,?_⟩,?_⟩
  · intro P
    rw [active_iff (run b)]
    constructor
    · rintro ⟨⟨j,l⟩,⟨_,t⟩,i,e,p⟩
      change j = Sum.inl i at e
      subst j
      change l = a i at t
      exact ⟨i, t ▸ (show P (i,l) from p)⟩
    · rintro ⟨i,p⟩
      exact ⟨(.inl i,a i),⟨trivial,rfl⟩,i,rfl,p⟩
  · intro H
    constructor
    · rintro ⟨_,_,_,_,_,row⟩
      exact (sameRow (run b₀) (row b₀)).1
    · intro nz
      obtain ⟨k,p,C,g,r,row,_⟩ := (h.2.2.2 H).mpr nz
      refine ⟨k,p,C,g,r,fun b => ?_⟩
      have base := (mu_stock _).mp (live b₀)
      have now := (mu_stock _).mp (live b)
      rw [Physics.geometric,base.fullSupport] at row
      rw [Physics.geometric,now.fullSupport]
      exact row
end Extensions

end

#print axioms fromOneObservation
#print axioms publicLaw
#print axioms fromInference
#print axioms sameRow
#print axioms joint
#print axioms implication
#print axioms separates
#print axioms support
#print axioms intersection
#print axioms complement
#print axioms faithful
#print axioms finiteRecord
#print axioms optimalRecord
#print axioms fromReports
#print axioms lostWithoutIndex
#print axioms continuations

end ObservationBridge
