module

public import Cascade
public import Derivations.LawReturn
public import Derivations.FiniteReturns
public import Derivations.ScalarBlind
public import Derivations.StationaryCoherence

@[expose] public section

namespace Physics.Scope
noncomputable section
open Foundation.Root Entries.LowWidths
universe u v
variable {L : Type u} {G : Type v} (S : Consequence L G)

/-- Every pattern with an affirmative answer needs its own consistent inference.
The all-false pattern can use any remaining pair. -/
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

/-- One list of predicates is used for every width and every pattern. -/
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

theorem uniqueRun_iff (J : Set Node) :
    (∃! y, retained S J y) ↔ S.MU ∧ J = Set.univ := by
  simp only [retained_iff]
  exact Entries.whole S J

theorem uniqueOutput_iff (J : Set Node) :
    (∃! z, ∃ x, retained S J (x,z)) ↔ J = {.words}ᶜ ∨ (S.MU ∧ J = Set.univ) := by
  simp only [retained_iff]
  exact Entries.law_iff S J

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
    (∃ e : Palomar.Candidate ≃ Candidate,
      ∀ (L : Type u) (G : Type v) (T : Palomar.Consequence L G) (z : Palomar.Candidate),
        z ∈ Palomar.physicalModels T ↔ outputs T.stock J (e z)) ↔ J = Set.univ := by
  obtain ⟨f,models⟩ := Cascade.models_iff.{u,v}
  constructor
  · rintro ⟨e,h⟩
    apply (oneLaw_iff.{u,v} J).mp
    have same (L : Type u) (G : Type v) (T : Consequence L G) (z : Candidate) :
        outputs T J z ↔ T.MU ∧ z = e (f.symm (Comparison.positive determinedLaw)) := by
      let U : Palomar.Consequence L G := ⟨T.consistent,T.valid⟩
      have bridge := h L G U (e.symm z)
      rw [e.apply_symm_apply,models,Comparison.positive_iff] at bridge
      exact bridge.symm.trans (and_congr_right' (f.eq_symm_apply.symm.trans
        e.symm_apply_eq))
    refine ⟨_,same,fun z hz => ?_⟩
    let T : Consequence PUnit.{u+1} PUnit.{v+1} := ⟨fun _ => True,fun _ _ => True⟩
    exact ((same _ _ T z).mp ((hz _ _ T z).mpr ⟨⟨(PUnit.unit,PUnit.unit),trivial,trivial⟩,rfl⟩)).2
  · rintro rfl
    refine ⟨f,fun L G T z => ?_⟩
    rw [models,outputs_full,Comparison.models_iff]

def downstream (x : ℝ → Trial) (z : AllScales) : Prop := retained S {.words}ᶜ (x,z)

theorem downstream_iff (x : ℝ → Trial) (z : AllScales) :
    downstream S x z ↔ ∃ f, x = put f ∧ z = determinedLaw := by
  rw [downstream,retained_iff]
  constructor
  · intro h
    obtain ⟨f,e⟩ := (classify S).symm.surjective ⟨(x,z),h⟩
    exact ⟨f,Prod.mk.inj (congrArg Subtype.val e.symm)⟩
  · rintro ⟨f,rfl,rfl⟩
    exact assign S f

theorem output_iff (z : AllScales) : (∃ x, downstream S x z) ↔ z = determinedLaw := by
  simp only [downstream_iff]
  exact ⟨fun ⟨_,_,_,e⟩ => e,fun e => ⟨_,fun _ => fullLow,rfl,e⟩⟩

theorem distinctHistories :
    ∃ x y, x ≠ y ∧ downstream S x determinedLaw ∧ downstream S y determinedLaw := by
  let f : ℝ → Low := fun _ => (∅,∅,∅)
  let g : ℝ → Low := fun _ => fullLow
  refine ⟨put f,put g,?_,(downstream_iff S _ _).mpr ⟨f,rfl,rfl⟩,
    (downstream_iff S _ _).mpr ⟨g,rfl,rfl⟩⟩
  intro e
  have eq := congrArg (fun x : ℝ → Trial => (x 0 .words : Words) 1) e
  exact Finset.univ_nonempty.ne_empty eq.symm

theorem fullRun_iff (x : ℝ → Trial) (z : AllScales) :
    Comparison.run S (x,z) ↔ downstream S x z ∧ S.MU ∧ ∀ h, Restricts (x h .words) := by
  rw [Comparison.run_iff,downstream,retained_iff]
  have restore (d : Entries.Holds S {.words}ᶜ (x,z)) :
      Entailment.run S (x,z) ↔ S.MU ∧ ∀ h, Restricts (x h .words) := by
    exact (first_iff S ⟨(x,z),d⟩).trans (and_congr_left' (triple_iff S))
  constructor
  · intro r
    have d : Entries.Holds S {.words}ᶜ (x,z) := ⟨fun h i _ => r.1 h i,r.2⟩
    exact ⟨d,(restore d).mp r⟩
  · exact fun ⟨d,h⟩ => (restore d).mpr h

theorem models_iff :
    ∃ e : Palomar.Candidate ≃ Equilibrium.Heat.Candidate,
      ∀ (L : Type u) (G : Type v) (T : Palomar.Consequence L G) (p : Palomar.Candidate),
        p ∈ Palomar.physicalModels T ↔ T.MU ∧
          ∃ z, (∃ x, downstream T.stock x z) ∧ e p = Comparison.positive z := by
  obtain ⟨e,h⟩ := Cascade.law_iff.{u,v}
  refine ⟨e,fun L G T p => ?_⟩
  simp only [output_iff,exists_eq_left,h L G T p]

end
end Physics.Scope
