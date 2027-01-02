module

public import Derivations.Direct

@[expose] public section

/- Eliminate the pattern entry by substitution. Every score is supported on
patterns attainable in the same inference system, at the same width.
The remaining entries admit a unique lift to the original equation. -/
namespace Physics.InferenceLink
noncomputable section
open Foundation.Root Single Equilibrium.Heat
open Equilibrium.Context (patterns Attainable)
universe u v
variable {L : Type u} {G : Type v} (S : Consequence L G)

structure Row where
  pairs : Pairs
  index : Chosen
  patches : Set Patch
  scalars : Set Cov
  planes : ℝ × Planes

def erase (x : Trial) : Row := ⟨x .scores,x .index,x .fields,x .operators,x .planes⟩

def insert (a : Words) (r : Row) : Trial
  | .words => a
  | .scores => r.pairs
  | .index => r.index
  | .fields => r.patches
  | .operators => r.scalars
  | .planes => r.planes

theorem erase_insert (a : Words) (r : Row) : erase (insert a r) = r := rfl

theorem insert_erase (x : Trial) : insert (x .words) (erase x) = x := by
  funext i
  cases i <;> rfl

/-- The scores are evaluated on the attainable patterns of S. Substituting
those patterns for a coordinate preserves the premise, as `determines` proves. -/
def equations (h : ℝ) (r : Row) : Prop :=
  (∀ d, Corollaries.Fits S d (r.pairs d)) ∧
  (Comparison.index h r.index.1 ∧ HEq r.index.2 (r.pairs r.index.1)) ∧
  Comparison.fields h r.index.1 r.patches ∧
  Comparison.operators r.index.2 r.scalars ∧
  PlaneComparison.samples r.patches r.scalars r.planes

theorem scores (h : ℝ) (r : Row) :
    Comparison.step S h .scores (insert (patterns S) r) ↔
      ∀ d, Corollaries.Fits S d (r.pairs d) :=
  (Comparison.step_iff S h .scores _).trans (Corollaries.scores S h _ rfl)

theorem lift_iff (h : ℝ) (r : Row) (a : Words) :
    (∀ i, Comparison.step S h i (insert a r)) ↔ a = patterns S ∧ equations S h r := by
  constructor
  · intro q
    have e : a = patterns S := (Corollaries.first S h _).mp
      ((Comparison.step_iff S h .words _).mp (q _))
    subst a
    exact ⟨rfl,(scores S h r).mp (q _),q .index,q .fields,q .operators,q .planes⟩
  · rintro ⟨rfl,u,n,f,c,p⟩ i
    cases i with
    | words => exact (Comparison.step_iff S h .words _).mpr ((Corollaries.first S h _).mpr rfl)
    | scores => exact (scores S h r).mpr u
    | index => exact n
    | fields => exact f
    | operators => exact c
    | planes => exact p

theorem determines (h : ℝ) (r : Row) (e : equations S h r) :
    S.MU ∧ r.pairs = pair := by
  have m (d) := (Corollaries.onePairing S d _).mp (e.1 d)
  exact ⟨(m 0).1,funext fun d => (m d).2⟩

def assembled (x : ℝ → Row) (z : AllScales) : Prop :=
  ∀ a : ℝ → Words, Assembles (fun h => insert (a h) (x h)) z

theorem assembly (x : ℝ → Row) (z : AllScales) (a : ℝ → Words) :
    assembled x z ↔ Assembles (fun h => insert (a h) (x h)) z :=
  ⟨fun q => q a,fun q _ => q⟩

def satisfies (x : ℝ → Row) (z : AllScales) : Prop :=
  (∀ h, equations S h (x h)) ∧ assembled x z

def expand (x : ℝ → Row) (h : ℝ) : Trial := insert (patterns S) (x h)

theorem expand_iff (x : ℝ → Row) (z : AllScales) :
    satisfies S x z ↔ Comparison.run S (expand S x,z) := by
  refine and_congr ?_ (assembly x z fun _ => patterns S)
  exact forall_congr' fun h => ((lift_iff S h (x h) (patterns S)).trans
    (and_iff_right rfl)).symm

theorem lossless (x : ℝ → Trial) (z : AllScales) :
    Comparison.run S (x,z) ↔ satisfies S (erase ∘ x) z ∧ x = expand S (erase ∘ x) := by
  rw [expand_iff]
  constructor
  · intro r
    have e : x = expand S (erase ∘ x) := by
      funext h
      have p : x h .words = patterns S := (Corollaries.first S h _).mp
        ((Comparison.step_iff S h .words _).mp (r.1 h _))
      exact (insert_erase _).symm.trans (congrArg (fun a => insert a (erase (x h))) p)
    exact ⟨by rw [←e];exact r,e⟩
  · exact fun ⟨p,e⟩ => e.symm ▸ p

theorem direct (z : AllScales) :
    Direct.fitsLaw S.CI z ↔ ∃! x, satisfies S x z := by
  rw [Recovery.returned]
  constructor
  · rintro ⟨x,p,u⟩
    exact ⟨erase ∘ x,((lossless S x z).mp p).1,fun y h =>
      congrArg (fun g => erase ∘ g) (u _ ((expand_iff S y z).mp h))⟩
  · rintro ⟨x,p,u⟩
    refine ⟨expand S x,(expand_iff S x z).mp p,fun y h => ?_⟩
    obtain ⟨a,e⟩ := (lossless S y z).mp h
    exact e.trans (congrArg (expand S) (u _ a))

theorem complete (x : ℝ → Row) (z : AllScales) :
    satisfies S x z ↔ S.MU ∧ x = erase ∘ values ∧ z = determinedLaw := by
  constructor
  · intro q
    obtain ⟨m,h⟩ := (Comparison.complete S _).mp ((expand_iff S x z).mp q)
    exact ⟨m,congrArg (fun p : (ℝ → Trial) × AllScales => erase ∘ p.1) h,congrArg Prod.snd h⟩
  · rintro ⟨m,rfl,rfl⟩
    exact ((lossless S values _).mp ((Comparison.complete S _).mpr ⟨m,rfl⟩)).1

theorem models (z : AllScales) : Direct.fitsLaw S.CI z ↔ ∃ x, satisfies S x z := by
  refine ⟨fun f => ((direct S z).mp f).exists,?_⟩
  rintro ⟨x,p⟩
  exact (direct S z).mpr ⟨x,p,fun y q =>
    ((complete S _ _).mp q).2.1.trans ((complete S _ _).mp p).2.1.symm⟩

theorem same_law : S.MU ↔ ∃! z, ∃ x, satisfies S x z := by
  rw [←Direct.inference S]
  exact existsUnique_congr (models S)

theorem exactly_one : S.MU ↔ ∃! y : (ℝ → Row) × AllScales, satisfies S y.1 y.2 := by
  constructor
  · intro m
    refine ⟨(erase ∘ values,determinedLaw),(complete S _ _).mpr ⟨m,rfl,rfl⟩,fun y p => ?_⟩
    have e := ((complete S _ _).mp p).2
    exact Prod.ext e.1 e.2
  · exact fun ⟨_,q,_⟩ => ((complete S _ _).mp q).1
end
end Physics.InferenceLink
