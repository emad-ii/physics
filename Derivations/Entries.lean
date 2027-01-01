module

public import Derivations.Corollaries

@[expose] public section

/-! Determination of the table and law by subsets of the six steps

Keep the assembly equations and vary the subset of the six steps. Exactly one table with its
law requires all six and a consistent inference (`whole`). Steps 2 through 6 already determine
the law for every inference system (`law_iff`), with 128 first entries per scale (`LowWidths.count`).
Steps 4 through 6 leave at most the pairing matrix free (`lastThree`). A further predicate preserves
the unique solution exactly when it holds there (`withPredicate`). -/
namespace Physics.Entries
noncomputable section
open Foundation.Root Single Dynamics.OneStructure Equilibrium.Heat RealContinuation Entailment
open Equilibrium.Context (patterns)
open Observables (massiveCovariances)
universe u v
variable {L : Type u} {G : Type v} (S : Consequence L G)

/-- A table at every real scale and a law over all real scales. -/
abbrev Pair := (ℝ → Trial) × AllScales
/-- The determined table and law. -/
def found : Pair := (values,determinedLaw)

/-- A pair solves all six steps exactly when S has a consistent inference and the pair is `found`. -/
theorem six (y : Pair) : run S y ↔ S.MU ∧ y = found :=
  Entailment.chain S y

/-- Intersecting the solution set with a predicate on the same pair preserves that set or makes
it empty. -/
theorem seventh (P : Pair → Prop) : (∀ y, run S y ∧ P y ↔ run S y) ∨ ∀ y, ¬(run S y ∧ P y) := by
  simp only [six]
  exact (em (P found)).imp (fun p y => and_iff_left_of_imp fun q => q.2 ▸ p) fun p y q => p (q.1.2 ▸ q.2)

/-- The same equivalence with any further predicate on the existing table and law. -/
theorem withPredicate (P : Pair → Prop) :
    (∃! y, run S y ∧ P y) ↔ S.MU ∧ P found := by
  constructor
  · rintro ⟨y,⟨r,p⟩,_⟩
    obtain ⟨m,rfl⟩ := (six S y).mp r
    exact ⟨m,p⟩
  · rintro ⟨m,p⟩
    exact ⟨found,⟨(six S found).mpr ⟨m,rfl⟩,p⟩,fun y h => ((six S y).mp h.1).2⟩

/-- The steps for the entries in J at every scale, together with the assembly equations. -/
def Holds (J : Set Node) (y : Pair) : Prop :=
  (∀ h, ∀ i ∈ J, step (source S) h i (y.1 h)) ∧ Assembles y.1 y.2

/-- The scalar field correlation with b = s = 1. -/
def unit : Cov := FieldTheory.Scalar.RoundClosed.massiveResolvent 1 one_pos

/-- For each entry i and every real number c, a table where the steps of the other five hold
(`free`). For i from 3 to 6 this needs a consistent inference of S. Without step 1 the patterns
below width 3 may be missing. Without 2 or 3 the pairing in the law may be c times the determined
one. Without 4 the geometries and the coefficient may be those of another scale c. Without 5 one
correlation is enough. Without 6 the coefficient may be any c. -/
def table (i : Node) (c h : ℝ) (j : Node) : Value j :=
  match i, j with
  | .words, .words => fun n => {_f | c = 0 → 3 ≤ n}
  | .scores, .scores => fun d => (c • 1,(pair d).2)
  | .scores, .index | .index, .index => (2,(c • 1,ground.2))
  | .fields, .fields => values c .fields
  | .fields, .planes => values c .planes
  | .operators, .operators => {C | C ∈ massiveCovariances 5 ∧ (c = 0 → C = unit)}
  | .planes, .planes => (c,standard)
  | _, .words => patterns S
  | _, j => values h j

/-- These tables with the laws assembled from them. -/
def other (i : Node) (c : ℝ) : Pair := (table S i c,fun h =>
  let x := table S i c h
  ⟨(x .index).1 + 3,(x .index).2,x .operators,(x .planes).1,(x .planes).2,x .fields,Equilibrium.answer⟩,
  fun _ => resolved)

private def always : Consequence Unit Unit := ⟨fun _ => True,fun _ _ => True⟩
private theorem base (h : ℝ) (j : Node) : step (source always) h j (values h) :=
  ((six always found).mpr ⟨⟨((),()),trivial,trivial⟩,rfl⟩).1 h j
private theorem two : unit ∈ massiveCovariances 5 ∧ (2:ℂ) • unit ∈ massiveCovariances 5 ∧
    (2:ℂ) • unit ≠ unit := by
  refine ⟨⟨1,1,one_pos,one_pos,fun f => by simp [unit]⟩,
    ⟨1/2,1,by norm_num,one_pos,fun f => by simp [unit]⟩,fun e => ?_⟩
  have c := (Equilibrium.Round.probes_exact (C := unit) (p := (⟨1,one_pos⟩,⟨1,one_pos⟩))
    (fun f => by simp [unit]) _).mp ((Equilibrium.Round.probes_exact (p := (⟨1/2,by norm_num⟩,⟨1,one_pos⟩))
      (fun f => by rw [← e]; simp [unit]) _).mpr rfl)
  norm_num at c

/-- For the table and law `other S i c` every step but step i holds. This uses a consistent
inference of S unless i is entry 1 or 2. -/
theorem free {J : Set Node} {i : Node} (out : i ∉ J) (m : S.MU ∨ i = .words ∨ i = .scores) (c : ℝ) :
    Holds S J (other S i c) := by
  refine ⟨fun h j hj => ?_,fun h => ?_⟩
  · have ne : j ≠ i := fun e => out (e ▸ hj)
    obtain ⟨a,_,r⟩ : Meeting.samples _ _ _ := base h .planes
    change step _ h j (table S i c h)
    cases j <;> cases i <;> first
      | exact (ne rfl).elim
      | exact (Corollaries.first S h _).mpr rfl
      | exact (Corollaries.index _ h _).mpr rfl
      | exact base h .fields
      | exact base h .operators
      | exact (Corollaries.scores S h _ rfl).mpr fun d =>
          (Corollaries.onePairing S d _).mpr ⟨by simpa using m,rfl⟩
      | exact fun d => have ⟨w,l,b,_,k⟩ := (base h .scores : compatible _ _) d
          ⟨w,l,b,fun _ _ => (Finset.mem_filter_univ _).mpr fun _ => Nat.le_add_left 3 d,k⟩
      | exact ⟨a,⟨unit,two.1,fun _ => rfl⟩,fun v hv x hx D hD => r v hv x hx D hD.1⟩
      | exact base h .planes
      | exact base c .planes
  · cases i <;> exact ⟨rfl,((builds_iff h (atScale h,resolved)).mpr rfl).2⟩

/-- The pairs `other S i c` are not all equal. For any z some c gives a pair other than z, and for
entries 2 to 6 one with a law other than that of z. -/
theorem differ (i : Node) (z : Pair) :
    ∃ c, other S i c ≠ z ∧ ((other S i c).2 = z.2 → i = .words) := by
  by_contra! n
  have k c : (other S i c).2 = z.2 := (em (other S i c = z)).elim (congrArg Prod.snd) fun e => (n c e).1
  have eq {X} (r : Equilibrium.Law → X) :=
    congrArg (fun z : AllScales => r (z.1 0)) ((k 0).trans (k 1).symm)
  cases i with
  | words =>
    have f c : other S .words c = z := by_contra fun e => (n c e).2 rfl
    exact absurd (congrArg (fun y : Pair => ((y.1 0 .words : Words) 0).card) ((f 0).trans (f 1).symm))
      (show Finset.card ({_f | (0:ℝ) = 0 → 3 ≤ 0} : Finset (Fin 0 → Bool)) ≠
        Finset.card ({_f | (1:ℝ) = 0 → 3 ≤ 0} : Finset (Fin 0 → Bool)) by simp)
  | scores | index =>
    exact absurd (eq (·.pair.1 0 0)) (show ((0:ℝ) • (1:Mat)) 0 0 ≠ ((1:ℝ) • (1:Mat)) 0 0 by simp)
  | fields => exact absurd (eq (·.coefficient)) (show -(0:ℝ)^2 ≠ -1^2 by norm_num)
  | operators =>
    exact two.2.2 (((Set.ext_iff.mp (eq (·.scalars)) _).mpr ⟨two.2.1,fun k => absurd k one_ne_zero⟩).2 rfl)
  | planes => exact zero_ne_one (eq (·.coefficient))

/-- Each of the six is needed. When S has a consistent inference, for each entry i the other five
steps and the assembly equations also hold for some table and law without step i. Their law is the
determined one exactly for entry 1. -/
theorem needed (m : S.MU) (i : Node) : ∃ y, Holds S {i}ᶜ y ∧ (¬∀ h, step (source S) h i (y.1 h)) ∧
    (y.2 = determinedLaw ↔ i = .words) := by
  obtain ⟨c,ne,l⟩ := differ S i found
  have a := free S (J := {i}ᶜ) (i := i) (fun k => k rfl) (.inl m) c
  exact ⟨_,a,fun k => ne ((six S _).mp ⟨fun h j => (em (j = i)).elim (fun e => e ▸ k h) (a.1 h j),a.2⟩).2,
    l,by rintro rfl; rfl⟩

/-- The steps in J with the assembly equations have a solution exactly when S has a consistent
inference or J lacks step 1 or step 2. These two together carry the hypothesis on S. -/
theorem solvable {J : Set Node} : (∃ y, Holds S J y) ↔ S.MU ∨ .words ∉ J ∨ .scores ∉ J := by
  constructor
  · rintro ⟨y,a,_⟩
    by_contra! no
    exact no.1 ((Corollaries.onePairing S 0 _).mp ((Corollaries.scores S 0 _
      ((Corollaries.first S 0 _).mp (a 0 _ no.2.1))).mp (a 0 _ no.2.2) 0)).1
  · rintro (m|out|out)
    exacts [have r := (six S found).mpr ⟨m,rfl⟩; ⟨_,fun h i _ => r.1 h i,r.2⟩,
      ⟨_,free S out (.inr (.inl rfl)) 0⟩,⟨_,free S out (.inr (.inr rfl)) 0⟩]

/-- The steps in J with the assembly equations have exactly one solution exactly when S has a
consistent inference and J is all six. -/
theorem whole (J : Set Node) : (∃! y, Holds S J y) ↔ S.MU ∧ J = Set.univ := by
  refine ⟨fun ⟨y,a,one⟩ => ?_,fun ⟨m,e⟩ => ?_⟩
  · have key i (m : S.MU ∨ i = .words ∨ i = .scores) : i ∈ J := by_contra fun out =>
      have ⟨c,ne,_⟩ := differ S i y; ne (one _ (free S out m c))
    have m := ((solvable S).mp ⟨y,a⟩).resolve_right (by simp [key])
    exact ⟨m,Set.eq_univ_of_forall fun i => key i (.inl m)⟩
  · simpa [e,Holds,run] using (Physics.determination.entailment S).determined.mp m

/-- Steps 2 to 6 with the assembly equations determine the law and the entries 2 to 6 for every S,
and give the first entry all patterns at every width from three. -/
theorem five {J : Set Node} (sub : ∀ i, i ≠ .words → i ∈ J) {y : Pair} (a : Holds S J y) :
    y.2 = determinedLaw ∧ (∀ h i, i ≠ .words → y.1 h i = values h i) ∧
      ∀ h d, (y.1 h .words : Words) (d+3) = Finset.univ := by
  have q h d := (a.1 h .scores (sub _ (by simp)) : compatible _ _) d
  have r : run always (fun h i => match i with | .words => cube | i => y.1 h i,y.2) := by
    refine ⟨fun h i => ?_,a.2⟩
    have k := a.1 h i
    cases i with
    | words => exact base h .words
    | scores => exact fun d => have ⟨w,l,c,_,m⟩ := q h d; ⟨w,l,c,fun f _ => Finset.mem_univ f,m⟩
    | _ => exact k (sub _ (by simp))
  have e := ((six always _).mp r).2
  refine ⟨congrArg Prod.snd e,fun h i ne => ?_,fun h d => ?_⟩
  · have k := congrFun (congrFun (congrArg Prod.fst e) h) i
    cases i <;> first | exact absurd rfl ne | exact k
  · obtain ⟨w,l,c,mem,m⟩ := q h d
    refine Finset.eq_univ_of_forall fun f => mem f ?_
    rw [((Physics.determination.{0,0}.score _ w l c).mp m).1]; positivity

/-- Steps 4, 5 and 6 with the assembly equations determine the law except for its pairing matrix,
for every S. Step 4 has a geometry only in dimension four, step 5 has a correlation only for the
determined reflection, and step 6 needs at least one of each. -/
theorem lastThree {J : Set Node} (sub : {.fields,.operators,.planes} ⊆ J) {y : Pair} (a : Holds S J y) :
    ∃ B : ℝ → Mat, y.2 = (fun h => {atScale h with pair := (B h,ground.2)},determinedLaw.2) := by
  have e h : y.1 h .index = (2,((y.1 h .index : Chosen).2.1,ground.2)) := by
    obtain ⟨⟨v,hv,_⟩,⟨C,hC⟩,_⟩ : Meeting.samples _ _ _ := a.1 h .planes (sub (by simp))
    exact Prod.ext (onlyFour h _ ((a.1 h .fields (sub (by simp)) v).mp hv).choose) (Prod.ext rfl
      ((Corollaries.reflection _).mp ⟨C,(a.1 h .operators (sub (by simp)) C).mp hC⟩))
  let x (h : ℝ) : Trial := fun i =>
    match i with | .words => cube | .scores => pair | .index => (2,ground) | i => y.1 h i
  have r : run always (x,fun h => {y.2.1 h with pair := ground},y.2.2) := by
    refine ⟨fun h i => ?_,fun h => ?_⟩
    · have k := a.1 h i
      have b := base h i
      cases i with
      | words | scores | index => exact b
      | planes => exact k (sub (by simp))
      | _ => replace k := k (sub (by simp)); rw [step,e h] at k; exact k
    · obtain ⟨l,k⟩ := a.2 h
      rw [e h] at l
      exact ⟨congrArg (fun z : Equilibrium.Law => {z with pair := ground}) l,k⟩
  have d := congrArg Prod.snd ((six always _).mp r).2
  refine ⟨fun h => (y.1 h .index : Chosen).2.1,Prod.ext (funext fun h => ?_) (congrArg Prod.snd d :)⟩
  exact (congrArg (fun z : AllScales => ({z.1 h with pair := (y.2.1 h).pair} : Equilibrium.Law)) d).trans
    (congrArg (fun p => {atScale h with pair := p})
      ((congrArg Equilibrium.Law.pair (a.2 h).1).trans (congrArg Prod.snd (e h))))

/-- Entries 2 to 6 with the assembly equations determine the law for every S, also when S has no
consistent inference. -/
theorem lawFree : ∃! z : AllScales, ∃ x, Holds S {.words}ᶜ (x,z) := by
  obtain ⟨y,a⟩ := (solvable S (J := {.words}ᶜ)).mpr (.inr (.inl (by simp)))
  exact ⟨y.2,⟨y.1,a⟩,fun z ⟨x,b⟩ => (five S (fun _ => id) b).1.trans (five S (fun _ => id) a).1.symm⟩

/-- Among all subsets of the six steps, exactly two can determine a unique law with the
assembly equations. Steps 2 through 6 suffice for every S. All six do so exactly when S has a
consistent inference. The table is quantified inside the law, so its uniqueness is a separate
question (`whole`). -/
theorem law_iff (J : Set Node) :
    (∃! z : AllScales, ∃ x, Holds S J (x,z)) ↔
      J = {.words}ᶜ ∨ (S.MU ∧ J = Set.univ) := by
  constructor
  · rintro ⟨z,⟨x,a⟩,one⟩
    have must (i : Node) (ne : i ≠ .words) (m : S.MU ∨ i = .scores) : i ∈ J := by
      by_contra out
      obtain ⟨c,_,diff⟩ := differ S i (x,z)
      have ok := free S out (m.imp_right Or.inr) c
      exact ne (diff (one _ ⟨_,ok⟩))
    by_cases seen : .words ∈ J
    · have scores : .scores ∈ J := must .scores (by decide) (.inr rfl)
      have m := ((solvable S).mp ⟨_,a⟩).resolve_right (by simp [seen,scores])
      right
      refine ⟨m,Set.eq_univ_of_forall fun i => ?_⟩
      exact (eq_or_ne i .words).elim (fun e => e.symm ▸ seen) (fun ne => must i ne (.inl m))
    · left
      apply Set.Subset.antisymm
      · exact fun i hi e => seen ((show i = .words from e) ▸ hi)
      intro i ne
      by_contra out
      obtain ⟨c,_,diff⟩ := differ always i (x,z)
      have ok := free always out (.inl ⟨((),()),trivial,trivial⟩) c
      have h : Holds S J (other always i c) := by
        refine ⟨fun t j hj => ?_,ok.2⟩
        have hj' := ok.1 t j hj
        cases j with
        | words => exact (seen hj).elim
        | _ => exact hj'
      exact ne (diff (one _ ⟨_,h⟩))
  · rintro (rfl | ⟨m,rfl⟩)
    · exact lawFree S
    · obtain ⟨y,a,one⟩ := (whole S Set.univ).mpr ⟨m,rfl⟩
      refine ⟨y.2,⟨y.1,a⟩,?_⟩
      rintro z ⟨x,h⟩
      exact congrArg Prod.snd (one (x,z) h)

/-! ## The 128 first entries at each scale

Step 2 reads widths `d + 3`. Step 1 relates the patterns to the inference system.
With steps 2–6 and assembly fixed, the only free data are the subsets of patterns
of lengths zero, one and two, independently at each scale. -/
namespace LowWidths

/-- A subset of the possible patterns at each of widths 0, 1 and 2. -/
abbrev Low := Finset (Fin 0 → Bool) × Finset (Fin 1 → Bool) × Finset (Fin 2 → Bool)

/-- Every longer pattern occurs. -/
def extend (z : Low) : Words
  | 0 => z.1
  | 1 => z.2.1
  | 2 => z.2.2
  | _+3 => Finset.univ

/-- Fill in the first entry and keep the other five at their determined values. -/
def put (f : ℝ → Low) (h : ℝ) : Trial
  | .words => extend (f h)
  | i => values h i

def restrict (a : Words) : Low := (a 0, a 1, a 2)

/-- Tables and laws satisfying steps 2–6 and assembly. -/
abbrev Reduced := { y : Pair // Holds S {Node.words}ᶜ y }

/-- Every assignment of the short patterns gives a solution with the determined law. -/
theorem assign (f : ℝ → Low) :
    Holds S {Node.words}ᶜ (put f, determinedLaw) := by
  refine ⟨?_, ((six always found).mpr ⟨⟨((),()),trivial,trivial⟩,rfl⟩).2⟩
  intro h i hi
  cases i with
  | words => exact False.elim (hi rfl)
  | scores => exact fun d => (base h .scores : compatible cube pair) d
  | index => exact base h .index
  | fields => exact base h .fields
  | operators => exact base h .operators
  | planes => exact base h .planes

/-- Reading the first three widths at every scale is a bijection.
Its inverse assembles every assignment with the same law. -/
def classify : Reduced S ≃ (ℝ → Low) where
  toFun y h := restrict (y.val.1 h .words)
  invFun f := ⟨(put f, determinedLaw), assign S f⟩
  left_inv := by
    rintro ⟨y,hy⟩
    obtain ⟨law,rest,high⟩ := five S (fun _ => id) hy
    apply Subtype.ext
    refine Prod.ext ?_ law.symm
    change put (fun h => restrict (y.1 h .words)) = y.1
    funext h i
    cases i with
    | words =>
      change extend (restrict (y.1 h .words)) = (y.1 h .words : Words)
      funext n
      match n with
      | 0 | 1 | 2 => rfl
      | d+3 => exact (high h d).symm
    | scores => exact (rest h .scores (by simp)).symm
    | index => exact (rest h .index (by simp)).symm
    | fields => exact (rest h .fields (by simp)).symm
    | operators => exact (rest h .operators (by simp)).symm
    | planes => exact (rest h .planes (by simp)).symm
  right_inv := fun _ => rfl

/-- Count the distinct first entries at any given scale among all solutions of
steps 2–6 and assembly. The numbers of patterns are 1, 2 and 4, giving 2⁷ choices. -/
theorem count (h : ℝ) :
    (Set.range (fun y : Reduced S => (y.val.1 h .words : Words))).ncard = 128 := by
  have eq : Set.range (fun y : Reduced S => (y.val.1 h .words : Words)) = Set.range extend := by
    ext a
    constructor
    · rintro ⟨y,rfl⟩
      obtain ⟨f,rfl⟩ := (classify S).symm.surjective y
      exact ⟨f h,rfl⟩
    · rintro ⟨z,rfl⟩
      exact ⟨(classify S).symm (fun _ => z),rfl⟩
  have inj : Function.Injective extend := fun _ _ e => congrArg restrict e
  rw [eq]
  change (Set.range extend).ncard = 128
  rw [Set.ncard_range_of_injective inj, Nat.card_eq_fintype_card]
  simp [Low, Fintype.card_finset]

def fullLow : Low := (Finset.univ, Finset.univ, Finset.univ)

/-- Restoring the first step ties existence to the inference system and
fills the three low widths at every scale. -/
theorem restored_iff (f : ℝ → Low) :
    run S (put f, determinedLaw) ↔ S.MU ∧ f = fun _ => fullLow := by
  rw [six]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · exact fun h => congrArg (fun z : Pair => fun t => restrict (z.1 t .words)) h
  rintro rfl
  refine Prod.ext ?_ rfl
  change put (fun _ => fullLow) = values
  funext h i
  cases i with
  | words =>
    change extend fullLow = cube
    funext n
    match n with
    | 0 | 1 | 2 | _+3 => rfl
  | _ => rfl

open Equilibrium.Context (Attainable all_of_mu)

/-- The first entry contains all shorter prefixes of its triples. -/
def Restricts (A : Words) : Prop :=
  ∀ (n : ℕ) (lt : n < 3) (g : Fin 3 → Bool), g ∈ A 3 →
    (fun i : Fin n => g (Fin.castLE lt.le i)) ∈ A n

private theorem fill {A : Words} (h : Restricts A) (a : A 3 = Finset.univ)
    (n : ℕ) (lt : n < 3) : A n = Finset.univ := by
  refine Finset.eq_univ_of_forall fun b => ?_
  let g : Fin 3 → Bool := fun i => if he : i.val < n then b ⟨i.val, he⟩ else false
  have u := h n lt g (by rw [a]; exact Finset.mem_univ _)
  have e : (fun i : Fin n => g (Fin.castLE lt.le i)) = b := by
    funext i
    change (if he : i.val < n then b ⟨i.val, he⟩ else false) = b i
    rw [dite_eq_left i.isLt]
  rw [e] at u
  exact u

/-- The all-yes triple is attainable exactly when S has a consistent inference. -/
theorem triple_iff : Attainable S (fun _ : Fin 3 => true) ↔ S.MU := by
  refine ⟨?_, fun m => all_of_mu S m _⟩
  rintro ⟨g, c, T, sound, pattern⟩
  exact ⟨(g,c), sound 0 g c ((pattern 0).mp rfl)⟩

/-- On solutions of steps 2–6 and assembly, step 1 is equivalent to attainability
of the all-yes triple and retention of each triple’s shorter prefixes at every scale. -/
theorem first_iff (y : Reduced S) :
    run S y.val ↔ Attainable S (fun _ : Fin 3 => true) ∧
      ∀ h, Restricts (y.val.1 h .words) := by
  obtain ⟨f, rfl⟩ := (classify S).symm.surjective y
  change run S (put f, determinedLaw) ↔ Attainable S (fun _ : Fin 3 => true) ∧
      ∀ h, Restricts (extend (f h))
  rw [restored_iff, triple_iff]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro rfl h n lt g _
    match n with
    | 0 | 1 | 2 => exact Finset.mem_univ _
    | d+3 => omega
  · intro hp
    funext h
    have force := fill (hp h) rfl
    exact Prod.ext (force 0 (by decide)) (Prod.ext (force 1 (by decide)) (force 2 (by decide)))

end LowWidths

/-- The same six-step equivalence projected from the full determination theorem.
The deletion witnesses above use the direct proof in `six`. -/
theorem six_of_determination (y : Pair) : run S y ↔ S.MU ∧ y = found :=
  (Physics.determination.entailment S).complete y

/-- At every scale the laws for parameters zero and one differ whenever
the omitted entry is one of steps 2 through 6. -/
theorem distinguishAt (i : Node) (h : ℝ)
    (e : (other S i 0).2.1 h = (other S i 1).2.1 h) : i = .words := by
  have eq {X} (r : Equilibrium.Law → X) := congrArg r e
  cases i with
  | words => rfl
  | scores | index =>
    exact absurd (eq (·.pair.1 0 0)) (show ((0:ℝ) • (1:Mat)) 0 0 ≠ ((1:ℝ) • (1:Mat)) 0 0 by simp)
  | fields => exact absurd (eq (·.coefficient)) (show -(0:ℝ)^2 ≠ -1^2 by norm_num)
  | operators =>
    exact False.elim <| two.2.2 (((Set.ext_iff.mp (eq (·.scalars)) _).mpr ⟨two.2.1,fun k => absurd k one_ne_zero⟩).2 rfl)
  | planes => exact False.elim <| zero_ne_one (eq (·.coefficient))

end
end Physics.Entries
