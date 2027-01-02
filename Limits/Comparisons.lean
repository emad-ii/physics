module

public import Cascade

@[expose] public section

namespace Physics.Scope
noncomputable section
open Foundation.Root
universe u v
variable {L : Type u} {G : Type v} (S : Consequence L G)

theorem fixedWidth_iff (S : Palomar.Consequence L G) (n : ℕ) :
    (∃ T : Fin n → G → L → Prop, (∀ i a b, T i a b → S.CI (a,b)) ∧
      ∀ f : Fin n → Bool, ∃ a b, ∀ i, f i = true ↔ T i a b) ↔
    ∃ e : (Fin n → Bool) ↪ G × L, ∀ f i, f i = true → S.CI (e f) := by
  constructor
  · rintro ⟨T,sound,all⟩
    choose a b h using all
    have inj : Function.Injective (fun f => (a f,b f)) := by
      intro f g eq
      obtain ⟨x,y⟩ := Prod.mk.inj eq
      funext i
      exact Bool.eq_iff_iff.mpr ((h f i).trans (by rw [x,y,h]))
    exact ⟨⟨_,inj⟩,fun f i p => sound i _ _ ((h f i).mp p)⟩
  · rintro ⟨e,h⟩
    refine ⟨fun i a b => ∃ f, e f = (a,b) ∧ f i = true,?_,fun f => ?_⟩
    · rintro i a b ⟨f,eq,p⟩
      exact eq ▸ h f i p
    · refine ⟨(e f).1,(e f).2,fun i => ⟨fun p => ⟨_,rfl,p⟩,?_⟩⟩
      rintro ⟨g,eq,p⟩
      exact (e.injective (show e g = e f from eq)) ▸ p

theorem fixedPredicates_iff (S : Palomar.Consequence L G) :
    (∃ T : ℕ → G → L → Prop, (∀ i a b, T i a b → S.CI (a,b)) ∧
      ∀ n (f : Fin n → Bool), ∃ a b, ∀ i : Fin n, f i = true ↔ T i.val a b) ↔
    Infinite {x // S.CI x} := by
  constructor
  · rintro ⟨T,sound,all⟩
    have single (n : ℕ) : ∃ x : {x // S.CI x}, ∀ i ≤ n, T i x.val.1 x.val.2 ↔ i = n := by
      obtain ⟨a,b,h⟩ := all (n+1) fun i => decide (i.val = n)
      have eq (i : ℕ) (hi : i ≤ n) : T i a b ↔ i = n := by
        simpa using (h ⟨i,Nat.lt_succ_of_le hi⟩).symm
      exact ⟨⟨(a,b),sound n a b ((eq n le_rfl).mpr rfl)⟩,eq⟩
    choose x hx using single
    apply Infinite.of_injective x
    have bound {i j : ℕ} (h : x i = x j) (le : i ≤ j) : i = j := by
      have p := (hx i i le_rfl).mpr rfl
      rw [h] at p
      exact (hx j i le).mp p
    exact fun i j h => (le_total i j).elim (bound h) (fun le => (bound h.symm le).symm)
  · intro h
    let Words := Σ n : ℕ, Fin n → Bool
    obtain ⟨f,hf⟩ := Countable.exists_injective_nat Words
    let e : Words ↪ {x // S.CI x} := (⟨f,hf⟩ : Words ↪ ℕ).trans (Infinite.natEmbedding _)
    let T (i : ℕ) (a : G) (b : L) :=
      ∃ w : Words, (e w).val = (a,b) ∧ ∃ j : Fin w.1, j.val = i ∧ w.2 j = true
    refine ⟨T,?_,fun n g => ?_⟩
    · rintro i a b ⟨w,eq,_⟩
      exact eq ▸ (e w).property
    · let w : Words := ⟨n,g⟩
      refine ⟨(e w).val.1,(e w).val.2,fun i => ⟨fun p => ⟨w,rfl,i,rfl,p⟩,?_⟩⟩
      rintro ⟨z,eq,j,r,p⟩
      obtain rfl : z = w := e.injective (Subtype.ext eq)
      exact (show j = i from Fin.ext r) ▸ p

def retained (J : Set Node) (y : Entries.Pair) : Prop :=
  (∀ h, ∀ i ∈ J, Comparison.step S h i (y.1 h)) ∧ Assembles y.1 y.2

theorem retained_iff (J : Set Node) (y : Entries.Pair) :
    retained S J y ↔ Entries.Holds S J y := by
  simp only [retained,Entries.Holds,Comparison.step_iff]

theorem twoOutputs {J : Set Node} {i : Node} (missing : i ∉ J) (later : i ≠ .words) (m : S.MU) :
    ∃ y z, retained S J y ∧ retained S J z ∧ ∀ h : ℝ, y.2.1 h ≠ z.2.1 h :=
  ⟨Entries.other S i 0,Entries.other S i 1,
    (retained_iff S _ _).mpr (Entries.free S missing (.inl m) 0),
    (retained_iff S _ _).mpr (Entries.free S missing (.inl m) 1),
    fun h e => later (Entries.distinguishAt S i h e)⟩

open Equilibrium.Heat

def outputs (J : Set Node) (z : Candidate) : Prop :=
  ∃ y, retained S J y ∧ z = Comparison.positive y.2

theorem outputs_full (z : Candidate) : outputs S Set.univ z ↔ z ∈ physicalModels S := by
  rw [Comparison.models_iff]
  have all (y : Entries.Pair) : retained S Set.univ y ↔ Comparison.run S y := by
    simp only [retained,Comparison.run,Set.mem_univ,forall_true_left]
  simp only [outputs,all]
  refine ⟨fun ⟨y,p⟩ => ⟨y,p,fun t q => ?_⟩,ExistsUnique.exists⟩
  exact ((Comparison.complete S _).mp q.1).2.trans ((Comparison.complete S _).mp p.1).2.symm

theorem oneLaw_iff (J : Set Node) :
    (∃! law : Candidate, ∀ (L : Type u) (G : Type v) (T : Consequence L G) (z : Candidate),
      outputs T J z ↔ T.MU ∧ z = law) ↔ J = Set.univ := by
  let yes : Consequence PUnit.{u+1} PUnit.{v+1} := ⟨fun _ => True,fun _ _ => True⟩
  have m : yes.MU := ⟨(PUnit.unit,PUnit.unit),trivial,trivial⟩
  constructor
  · rintro ⟨law,h,_⟩
    refine Set.eq_univ_of_forall fun i => by_contra fun out => ?_
    by_cases e : i = .words
    · let no : Consequence PUnit.{u+1} PUnit.{v+1} := ⟨fun _ => True,fun _ _ => False⟩
      have ok := (retained_iff no _ _).mpr (Entries.free no out (.inr (.inl e)) 0)
      obtain ⟨⟨_,_,bad⟩,_⟩ := (h _ _ no _).mp ⟨_,ok,rfl⟩
      exact bad
    · obtain ⟨y,t,a,b,ne⟩ := twoOutputs yes out e m
      have eq := ((h _ _ yes _).mp ⟨y,a,rfl⟩).2.trans ((h _ _ yes _).mp ⟨t,b,rfl⟩).2.symm
      exact ne 1 (congrArg (fun z : Candidate => z.1 ⟨1,one_pos⟩) eq)
  · rintro rfl
    have full (L : Type u) (G : Type v) (T : Consequence L G) (z : Candidate) :
        outputs T Set.univ z ↔ T.MU ∧ z = Comparison.positive determinedLaw := by
      rw [outputs_full,Comparison.models_iff,Comparison.positive_iff]
    exact ⟨_,full,fun z h => ((full _ _ yes z).mp ((h _ _ yes z).mpr ⟨m,rfl⟩)).2⟩

theorem preservesModels_iff (J : Set Node) :
    (∃ e : Candidate ↪ Palomar.Candidate,
      ∀ (L : Type u) (G : Type v) (T : Palomar.Consequence L G) (z : Palomar.Candidate),
        z ∈ Palomar.physicalModels T ↔ ∃ w, outputs T.stock J w ∧ z = e w) ↔ J = Set.univ := by
  obtain ⟨f,models⟩ := Cascade.law_iff.{u,v}
  let yes : Palomar.Consequence PUnit.{u+1} PUnit.{v+1} := ⟨fun _ => True,fun _ _ => True⟩
  have m : yes.MU := ⟨(PUnit.unit,PUnit.unit),trivial,trivial⟩
  constructor
  · rintro ⟨e,h⟩
    apply (oneLaw_iff.{u,v} J).mp
    obtain ⟨law,_,eq⟩ := (h _ _ yes _).mp ((models _ _ yes _).mpr ⟨m,rfl⟩)
    have same (L : Type u) (G : Type v) (T : Consequence L G) (z : Candidate) :
        outputs T J z ↔ T.MU ∧ z = law := by
      let U : Palomar.Consequence L G := ⟨T.consistent,T.valid⟩
      have bridge := (h L G U (e z)).symm.trans (models L G U (e z))
      rw [eq,e.injective.eq_iff] at bridge
      exact Iff.trans ⟨fun k => ⟨z,k,rfl⟩,fun ⟨_,k,q⟩ => e.injective q ▸ k⟩ bridge
    exact ⟨law,same,fun z hz => ((same _ _ yes.stock z).mp ((hz _ _ yes.stock z).mpr ⟨m,rfl⟩)).2⟩
  · rintro rfl
    refine ⟨f,fun L G T z => ?_⟩
    rw [models]
    simp only [outputs_full,Comparison.models_iff,Comparison.positive_iff]
    exact ⟨fun ⟨q,k⟩ => ⟨_,⟨q,rfl⟩,k⟩,fun ⟨_,⟨q,k⟩,l⟩ => ⟨q,k ▸ l⟩⟩

theorem outputs_of_mu (m : S.MU) {J : Set Node}
    (keep : ∀ i : Node, i ≠ .words → i ∈ J) (z : Candidate) :
    outputs S J z ↔ z = Comparison.positive determinedLaw := by
  have full : Comparison.run S Entries.found :=
    (Comparison.complete S Entries.found).mpr ⟨m,rfl⟩
  constructor
  · rintro ⟨y,⟨tests,assembly⟩,rfl⟩
    let restored (h : ℝ) : Trial
      | .words => values h .words
      | i => y.1 h i
    have passes : Comparison.run S (restored,y.2) := by
      refine ⟨?_,assembly⟩
      intro h i
      cases i with
      | words => exact full.1 h .words
      | scores =>
        intro d
        exact ⟨(full.1 h .scores d).1,(tests h .scores (keep _ (by decide)) d).2⟩
      | index => exact tests h .index (keep _ (by decide))
      | fields => exact tests h .fields (keep _ (by decide))
      | operators => exact tests h .operators (keep _ (by decide))
      | planes => exact tests h .planes (keep _ (by decide))
    have e := congrArg Prod.snd ((Comparison.complete _ _).mp passes).2
    exact congrArg Comparison.positive e
  · rintro rfl
    exact ⟨Entries.found,⟨fun h i _ => full.1 h i,full.2⟩,rfl⟩

theorem onMU (m : S.MU) (J : Set Node) :
    (∃! z, outputs S J z) ↔ ∀ i : Node, i ≠ .words → i ∈ J := by
  constructor
  · intro one i later
    by_contra out
    obtain ⟨y,z,a,b,ne⟩ := twoOutputs S out later m
    have same := one.unique
      (show outputs S J (Comparison.positive y.2) from ⟨y,a,rfl⟩)
      (show outputs S J (Comparison.positive z.2) from ⟨z,b,rfl⟩)
    exact ne 1 (congrArg (fun v : Candidate => v.1 ⟨1,one_pos⟩) same)
  · intro keep
    simp only [outputs_of_mu S m keep]
    exact existsUnique_eq

theorem retained_onMU (m : S.MU) (J : Set Node) :
    (∃! y, retained S J y) ↔ J = Set.univ := by
  constructor
  · intro one
    refine Set.eq_univ_of_forall fun i => by_contra fun out => ?_
    have both (c : ℝ) : retained S J (Entries.other S i c) :=
      (retained_iff S _ _).mpr (Entries.free S out (.inl m) c)
    have same := one.unique (both 0) (both 1)
    have e := Entries.distinguishAt S i 0 (congrArg (fun v : Entries.Pair => v.2.1 0) same)
    subst i
    have zero (c : ℝ) :
        (fun _ : Fin 0 => false) ∈ (Entries.other S .words c).1 0 .words 0 ↔
          (c = 0 → 3 ≤ (0 : ℕ)) :=
      Finset.mem_filter_univ (fun _ : Fin 0 => false)
    have yes := (zero 1).mpr (fun h => (one_ne_zero h).elim)
    rw [← same] at yes
    exact (by decide : ¬3 ≤ (0 : ℕ)) ((zero 0).mp yes rfl)
  · rintro rfl
    have eq (y : Entries.Pair) : retained S Set.univ y ↔ Comparison.run S y := by
      simp only [retained,Comparison.run,Set.mem_univ,forall_true_left]
    simp only [eq,Comparison.complete,m,true_and]
    exact existsUnique_eq

end
end Physics.Scope

/-
Source dependence of the cascade

Steps 2–6 and assembly constrain a table and a law. Only the words
condition tests that table against the original consequence system.
The proof below uses the source itself when restoring the words entry.
-/

namespace SourceCheck
open Foundation.Root Physics Physics.Entries Physics.Entailment Equilibrium.Context
universe u v w r
variable {L : Type u} {G : Type v} {A : Type w} {B : Type r}
variable (S : Consequence L G)

/-- Deleting the words condition erases all dependence on the source.
Even the sentence and context types can be changed. -/
theorem erased (T : Consequence A B) (y : Entries.Pair) :
    Holds S {.words}ᶜ y ↔ Holds T {.words}ᶜ y := by
  unfold Holds
  refine and_congr_left' (forall_congr' fun h => forall_congr' fun i =>
    forall_congr' fun hi => ?_)
  cases i with
  | words => exact (hi rfl).elim
  | _ => rfl

/-- The score test at d = 0 requires every three-bit word in the table.
This statement alone gives no witness of attainability in S. -/
theorem triples (y : Entries.Pair) (h : ℝ) (q : Holds S {.words}ᶜ y) :
    ∀ f : Fin 3 → Bool, f ∈ (y.1 h .words : Words) 3 := by
  have scores : Entailment.compatible (y.1 h .words) (y.1 h .scores) :=
    q.1 h .scores (by decide)
  exact (ScoreComparison.closed_iff _).mp (((Comparison.scores_iff _ _).mpr scores 0).1)

/-- With one consistent inference in S, replace the words entry by S's
own attainable patterns. Keep every other entry and the law unchanged. -/
theorem restore (y : Entries.Pair) (q : Holds S {.words}ᶜ y) (m : S.MU) :
    ∃ x, Entailment.run S (x,y.2) ∧
      ∀ h i, i ≠ .words → x h i = y.1 h i := by
  let x (h : ℝ) : Trial := fun i => match i with
    | .words => patterns S
    | i => y.1 h i
  refine ⟨x,⟨?_,q.2⟩,?_⟩
  · intro h i
    have old := q.1 h i
    cases i with
    | words => exact (Corollaries.first S h _).mpr rfl
    | scores =>
      intro d
      obtain ⟨w,loss,c,_,matchesScore⟩ := old (by decide) d
      refine ⟨w,loss,c,fun f _ => ?_,matchesScore⟩
      change f ∈ patterns S (d+3)
      simp [patterns,all_of_mu S m]
    | _ => exact old (by decide)
  · intro h i ne
    cases i <;> first | exact absurd rfl ne | rfl

/-- A single attainable all-true triple suffices for the same conclusion. -/
theorem oneTriple (y : Entries.Pair) (q : Holds S {.words}ᶜ y) :
    Attainable S (fun _ : Fin 3 => true) ↔ ∃ x, Entailment.run S (x,y.2) := by
  constructor
  · intro a
    obtain ⟨x,run,_⟩ := restore S y q (mu_of_true S a 0 rfl)
    exact ⟨x,run⟩
  · rintro ⟨x,run⟩
    exact all_of_mu S ((six S _).mp run).1 _

/-- Soundness at width three at any one scale is equivalent to a full
run of S with this law. The full run may correct the shorter words. -/
theorem sourceTest (y : Entries.Pair) (h : ℝ) (q : Holds S {.words}ᶜ y) :
    (∀ f : Fin 3 → Bool, f ∈ (y.1 h .words : Words) 3 → Attainable S f) ↔
      ∃ x, Entailment.run S (x,y.2) := by
  rw [← oneTriple S y q]
  exact ⟨fun sound => sound _ (triples S y h q _),
    fun a f _ => all_of_mu S (mu_of_true S a 0 rfl) f⟩

/-- A source with no consistent inference has no full run at any law. -/
theorem noRun (m : ¬ S.MU) (z : AllScales) : ¬ ∃ x, Entailment.run S (x,z) :=
  fun ⟨_,r⟩ => m ((six S _).mp r).1

end SourceCheck
