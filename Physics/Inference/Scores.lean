module

public import Physics.Frame.Configuration

@[expose] public section

section
namespace Compatibility
open AtTheRecord FieldTheory.Foundation
open scoped Matrix BigOperators
noncomputable section
variable {d : ℕ}
local notation "I" => Fin (d + 3)
local notation "V" => (I → ℝ)
local notation "M" => Matrix I I ℝ

theorem same_start (h : Single.Cal) (p : M × M) :
    first p ↔ Dynamics.OneStructure.readings h d p := by
  rw [first_iff,Dynamics.OneStructure.readings_iff]

/-- Recover the two matrix entries directly from the readings. -/
theorem same_start_of_gram (h : Single.Cal) (p : M × M) :
    first p ↔ Dynamics.OneStructure.readings h d p := by
  have gram : (∀ i j, p.1 i j = Dynamics.Opening.reading i j) ↔ p.1 = 1 := by
    constructor
    · intro e
      ext i j
      rw [e i j,Dynamics.Opening.reading_delta,Matrix.one_apply]
    · intro e i j
      rw [e,Matrix.one_apply,Dynamics.Opening.reading_delta]
  rw [first, gram, matrix_iff, Dynamics.OneStructure.readings_iff, Prod.ext_iff]

open Single hiding Report
open Single.Dimension Dynamics.OneStructure Dynamics.SignedExtension

/-- All data live in their own dimension before transport. -/
def beginAt (h : Cal) (k : ℕ) (x : Start h k) : Prop :=
  first x.1 ∧ x.2.1 ∈ Observables.acceptedCovariances (0 : Index k) ∧
    ∃ b : (reference h k).Response,
      (reference h k).admissible b ∧ (reference h k).vacuum b x.2.2

theorem same_beginning (h : Cal) (k : ℕ) (x : Start h k) :
    beginAt h k x ↔ begins h k x := by
  rw [beginAt, begins, same_start h x.1]

/-- Preserve the paired matrices, scalar field correlation and local geometry simultaneously. No
label count or calibrating value is fixed here. -/
def fromRecords (h : Cal) (n : ℕ) (p : Mat × Mat) (C : Cov) (v : Patch) : Prop :=
  ∃ (k : ℕ) (x : Start h k) (hd : Pass (reference h k)),
    n = k+3 ∧ beginAt h k x ∧
      p = (transport h k hd x).1 ∧ C = (transport h k hd x).2.1 ∧
      v = (transport h k hd x).2.2.val

theorem fromRecords_iff (h : Cal) (n : ℕ) (p : Mat × Mat) (C : Cov) (v : Patch) :
    fromRecords h n p C v ↔
    (∃ k : ℕ, n = k+3 ∧ Pass (reference h k)) ∧
      seed h p ∧ ScalarTest p C ∧ vacuum h v := by
  constructor
  · rintro ⟨k,x,hd,hn,hb,hp,hC,hv⟩
    have hk := selected h k hd
    subst k
    change p = x.1 at hp
    change C = x.2.1 at hC
    change v = x.2.2.val at hv
    rw [hp,hC,hv]
    exact ⟨⟨2,hn,hd⟩,(starts_iff h x).mp ((same_beginning h 2 x).mp hb)⟩
  · rintro ⟨hn,hp,hC,hv⟩
    let x : Start h 2 := (p,C,⟨v,hv.1⟩)
    exact ⟨2,x,fourPass h,(label_iff h n).mp hn,
      (same_beginning h 2 x).mpr ((starts_iff h x).mpr ⟨hp,hC,hv⟩),rfl,rfl,rfl⟩

/-- The record and configuration comparisons hold for the same tuples. -/
theorem same_question (h : Cal) (n : ℕ) (p : Mat × Mat) (C : Cov) (g : Geometry) :
    (fromRecords h n p C g.patch ∧ readCoefficient h C g.coefficient ∧
       readPlanes p C g.planes) ↔ kinematics h n p C g := by
  rw [fromRecords_iff, kinematics, compareGeometry]
  exact ⟨fun ⟨⟨a,b,c,d⟩,e,f⟩ => ⟨a,b,c,e,f,d⟩,
         fun ⟨a,b,c,e,f,d⟩ => ⟨⟨a,b,c,d⟩,e,f⟩⟩

end
end Compatibility
end

section
namespace Equilibrium
open Single hiding Report
open Compatibility Dynamics.SolutionLaw
open FieldTheory.Vacuum.ModeReadings
open scoped ComplexOrder

/-- First come the relations on the label count, matrices, scalar field correlation, bracket
coefficient, planes and local geometry, then the relations on velocity and state. In the last
line the weight of u equals the state’s value on `field u * star (field u)`. -/
def question (h : Cal) (n : ℕ) (p : Mat × Mat) (C : Cov)
    (g : Geometry) (r : Report) : Prop :=
  (fromRecords h n p C g.patch ∧
    readCoefficient h C g.coefficient ∧ readPlanes p C g.planes) ∧
  (fits (solution h) r.1 ∧ reads Set.univ r.2.1 ∧
    ∀ u, r.2.2 u = r.2.1 (field u * star (field u)))

/-- For any relation Q, the laws that describe exactly its full set of completions, with at
least one completion at every scale. -/
def answersTo (Q : Cal → ℕ → (Mat × Mat) → Cov → Geometry → Report → Prop) :
    Set (Cal → Law) :=
  {L | (∀ h, ∃ n p C g r, Q h n p C g r) ∧
       (∀ h n p C g r, Q h n p C g r ↔ (L h).covers n p C g r)}

/-- There is exactly one law. Its entries are the label count, pairing and reflection, all
scalar field correlations, bracket coefficient, rotation planes, all local solutions of Einstein’s
vacuum equations, and the free chiral triple. -/
theorem lawOfPhysics :
    answersTo question =
      {fun h : Cal => (⟨5, ground, Observables.massiveCovariances 5, -(h.val ^ 2),
        standard, {v | einstein ground (-(h.val ^ 2)) v}, answer⟩ : Law)} := by
  have eq : question = accepts := by
    funext h n p C g r
    exact propext (and_congr (same_question h n p C g) Iff.rfl)
  rw [eq]
  apply Set.ext
  intro L
  change ((∀ h, ∃ n p C g r, accepts h n p C g r) ∧ describes L) ↔ L = selectedLaw
  exact ⟨fun e => (describes_iff L).mp e.2,
    fun e => ⟨attained_everywhere, (describes_iff L).mpr e⟩⟩

end Equilibrium
end

section
namespace InferenceOpening
noncomputable section
open FieldTheory.Foundation AtTheRecord
open Single hiding Report
open Single.Dimension Dynamics.OneStructure Dynamics.SolutionLaw
open FieldTheory.Vacuum.ModeReadings
open scoped Matrix BigOperators

variable {S : Type*} (valid : S → Prop) (entails : S → S → Prop)

def beginAt (h : Cal) (k : ℕ) (x : Start h k) : Prop :=
  matchesScores (patterns valid entails (k+3)) x.1 ∧
    x.2.1 ∈ Observables.acceptedCovariances (0 : Index k) ∧
    ∃ b : (reference h k).Response,
      (reference h k).admissible b ∧ (reference h k).vacuum b x.2.2

def starts (h : Cal) (n : ℕ) (p : Mat × Mat) (C : Cov) (v : Patch) : Prop :=
  ∃ (k : ℕ) (x : Start h k) (hd : Pass (reference h k)),
    n = k+3 ∧ beginAt valid entails h k x ∧
      p = (transport h k hd x).1 ∧ C = (transport h k hd x).2.1 ∧
      v = (transport h k hd x).2.2.val

def question (h : Cal) (n : ℕ) (p : Mat × Mat) (C : Cov)
    (g : Geometry) (r : Report) : Prop :=
  (starts valid entails h n p C g.patch ∧
    readCoefficient h C g.coefficient ∧ readPlanes p C g.planes) ∧
  (fits (solution h) r.1 ∧ Equilibrium.reads Set.univ r.2.1 ∧
    ∀ u, r.2.2 u = r.2.1 (field u * star (field u)))

/-- The complete comparison is pointwise exact, also when MU fails. -/
private theorem same (h : Cal) (n : ℕ) (p : Mat × Mat) (C : Cov)
    (g : Geometry) (r : Report) :
    question valid entails h n p C g r ↔
      MU valid entails ∧ Equilibrium.question h n p C g r := by
  constructor
  · rintro ⟨⟨⟨k,x,hd,hn,⟨hpair,rest⟩,tr⟩,reads⟩,free⟩
    obtain ⟨mu,first⟩ := (entry valid entails x.1).mp hpair
    exact ⟨mu,⟨⟨k,x,hd,hn,⟨first,rest⟩,tr⟩,reads⟩,free⟩
  · rintro ⟨mu,⟨⟨k,x,hd,hn,⟨first,rest⟩,tr⟩,reads⟩,free⟩
    exact ⟨⟨⟨k,x,hd,hn,⟨(entry valid entails x.1).mpr ⟨mu,first⟩,rest⟩,tr⟩,reads⟩,free⟩

private theorem exact_answer (L : Cal → Equilibrium.Law) :
    L ∈ Equilibrium.answersTo (question valid entails) ↔ MU valid entails ∧ L = Equilibrium.selectedLaw := by
  have eq (mu : MU valid entails) : question valid entails = Equilibrium.question := by
    funext h n p C g r
    exact propext ((same valid entails h n p C g r).trans (and_iff_right mu))
  have baseReport : L ∈ Equilibrium.answersTo Equilibrium.question ↔ L = Equilibrium.selectedLaw := by
    rw [Equilibrium.lawOfPhysics]
    exact Set.mem_singleton_iff
  constructor
  · intro hl
    let h : Cal := ⟨1,zero_lt_one⟩
    obtain ⟨n,p,C,g,r,good⟩ := hl.1 h
    have mu := ((same valid entails h n p C g r).mp good).1
    exact ⟨mu,baseReport.mp (eq mu ▸ hl)⟩
  · rintro ⟨mu,e⟩
    rw [eq mu]
    exact baseReport.mpr e

/-- Whenever the system admits a consistent inference,
`Equilibrium.selectedLaw` is the unique answer. -/
theorem determination (mu : MU valid entails) :
    Equilibrium.answersTo (question valid entails) = {Equilibrium.selectedLaw} := by
  ext L
  rw [exact_answer]
  exact ⟨fun h => h.2,fun e => ⟨mu,e⟩⟩

end
end InferenceOpening
end
