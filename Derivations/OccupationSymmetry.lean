module

public import Derivations.OccupationRecords
public import Physics.Thermal.Boundary

@[expose] public section

/-! Fix the field evolution, its vacuum and each occupation projection. A reconstruction
rule is a predicate on states. If the predicate is preserved by every symmetry of those data
and has one answer, its answer is fixed by each mode reflection. This determines the state from
its finite tables. A closed collection allowing mixtures may have many members. It has a unique
invariant member when the members are normalized and share their tables. -/
namespace Physics.OccupationSymmetry
noncomputable section
open FieldTheory.Vacuum FieldTheory.Vacuum.WeylBasis FieldTheory.Vacuum.WeylOccupation
open Equilibrium.Heat
open scoped ComplexOrder
local notation "A" => FieldAlgebra
local notation "St" => State FieldAlgebra
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000
open OccupationRecords

/-- Every occupation projection belongs to the centralizer of the functional. -/
def Centers (φ : St) : Prop := ∀ i X, φ (number i * X) = φ (X * number i)

/-- Each bit admits two positive branches with definite opposite readings. Their sum
recovers the expectation of every observable, including observables outside the record. -/
def CanRecord (φ : St) : Prop := ∀ i, ∃ u v : St,
    (∀ X, φ X = u X + v X) ∧ u (number i) = 0 ∧ v (1-number i) = 0

/-- When two bits agree with certainty, the first commutes inside expectations with every
observable commuting with the second. -/
theorem copied (ψ : St) (i j : Mode) (X : A) (hc : Commute (number j) X)
    (hm : ψ ((number i - number j)^2) = 0) :
    ψ (number i * X) = ψ (X * number i) := by
  have sa : star (number i - number j) = number i - number j := by
    rw [star_sub,(number_proj i).isSelfAdjoint.star_eq,(number_proj j).isSelfAdjoint.star_eq]
  have h : ψ (star (number i - number j) * (number i - number j)) = 0 := by
    rw [sa,← pow_two,hm]
  have l := null_left ψ _ h X
  have r := null_right ψ _ h X
  rw [sa,sub_mul,map_sub,hc.eq] at l
  rw [mul_sub,map_sub] at r
  exact (sub_eq_zero.mp l).trans (sub_eq_zero.mp r).symm

/-- Resolving each bit without changing the unconditioned functional is equivalent to centrality. -/
theorem record_iff (φ : St) : CanRecord φ ↔ Centers φ := by
  constructor
  · intro h i X
    obtain ⟨u,v,add,hu,hv⟩ := h i
    obtain ⟨a,b⟩ := annihilated u (number_proj i) hu X
    obtain ⟨c,d⟩ := annihilated v (number_proj i).one_sub hv X
    rw [sub_mul,one_mul,map_sub] at c
    rw [mul_sub,mul_one,map_sub] at d
    rw [add,add (X * number i),a,b,← sub_eq_zero.mp c,← sub_eq_zero.mp d]
  · intro h i
    have n := number_proj i
    have e := n.isIdempotentElem.eq
    refine ⟨corner φ (1-number i),corner φ (number i),?_,?_,?_⟩
    · intro X
      rw [corner_eq φ n.one_sub,corner_eq φ n,sub_mul,one_mul,mul_sub,mul_one,sub_mul,
        map_sub,map_sub,map_sub,h i X, mul_assoc (number i) X,h i (X * number i),
        mul_assoc X (number i),e]
      abel
    · rw [corner_eq φ n.one_sub,sub_mul,one_mul,e,sub_self,zero_mul,map_zero]
    · rw [corner_eq φ n,mul_sub,mul_one,e,sub_self,zero_mul,map_zero]

private theorem measured (φ : St) {P : A} (hP : IsStarProjection P) :
    (φ P).im = 0 := by
  have h : star (φ P) = φ P := by rw [← map_star,hP.isSelfAdjoint.star_eq]
  have a := congrArg Complex.im h
  rw [Complex.star_def,Complex.conj_im] at a
  linarith

section
variable {I : Type} [DecidableEq I]

private theorem equalMass (a : I → A) (hex : Exchange a) (φ χ : State A)
    (hφ1 : φ 1 = χ 1)
    (hφ : ∀ i, φ (star (a i) * a i) = 0) (hχ : ∀ i, χ (star (a i) * a i) = 0)
    (ls : List (Bool × I)) : φ (word a ls) = χ (word a ls) := by
  induction hn : ls.length using Nat.strong_induction_on generalizing ls with
  | h n ih =>
    cases ls with
    | nil => simp [word,hφ1]
    | cons l ls =>
      obtain ⟨b,i⟩ := l
      cases b
      · have h := move_to_right a hex i ls
        have hshort : ∀ us : List (Bool × I), us.length < ls.length + 1 →
            φ (word a us) = χ (word a us) := by
          intro us hlt
          exact ih us.length (by simpa [← hn] using hlt) us rfl
        have hc := contract_congr a i φ χ ls [] (ls.length + 1) (by simp) hshort
        simp only [word,one_mul] at hc
        simp only [word,letter,Bool.false_eq_true,ite_false]
        rw [h,map_add,map_add,hc]
        congr 1
        rw [← smul_mul_assoc, null_right φ _ (hφ i), null_right χ _ (hχ i)]
      · simp only [word,letter,ite_true]
        rw [null_left φ _ (hφ i), null_left χ _ (hχ i)]

end
variable {ι : Type} [Fintype ι] [DecidableEq ι] (e : ι ↪ Mode)

/-- The original field operators indexed by an arbitrary finite selection. -/
def modes (e : ι ↪ Mode) := fun i => algebraMode (e i)
omit [Fintype ι] in
private theorem exchangeE : FermionExchange (modes e) := by
  rintro ⟨b,i⟩ ⟨c,j⟩
  simpa only [modes,letter,e.injective.eq_iff] using algebraMode_exchange (b,e i) (c,e j)

private def tag (n : ι → Bool) := fun i => if n i then !(plus (e i)) else plus (e i)

private def kill (n : ι → Bool) := signedAnnihilator (tag e n) (modes e)
omit [Fintype ι] [DecidableEq ι] in
private theorem kill_eq (n : ι → Bool) (j : ι) :
    kill e n j = if n j then star (lower (e j)) else lower (e j) := by
  cases h : n j <;> cases g : plus (e j) <;>
    simp [kill,tag,signedAnnihilator,modes,lower,h,g]
omit [DecidableEq ι] in
private theorem killed (φ : St) (n : ι → Bool) (j : ι) :
    corner φ (block e n) (star (kill e n j) * kill e n j) = 0 := by
  have t : block e n * number (e j) = if n j then block e n else 0 :=
    spectral_event e n (Finset.nodup_toList _) (by simp)
  rw [corner_eq φ (block_proj e n),kill_eq]
  by_cases h : n j = true
  · rw [ite_eq_left h,star_star,eq_sub_of_add_eq (mixed (e j)),mul_sub,mul_one,t,
      ite_eq_left h,sub_self,zero_mul,map_zero]
  · rw [ite_eq_right h,← number,t,ite_eq_right h,zero_mul,map_zero]

/-- Equal tables give equal expectations after conditioning on each pattern, with its
probability still included. This applies to arbitrary states and handles zero weights. -/
theorem sameCorners (φ χ : St) (ht : table φ e = table χ e) (n : ι → Bool)
    (ls : List (Bool × ι)) :
    corner φ (block e n) (word (modes e) ls) = corner χ (block e n) (word (modes e) ls) := by
  have p := block_proj e n
  have unit : corner φ (block e n) 1 = corner χ (block e n) 1 := by
    rw [corner_eq φ p,corner_eq χ p,mul_one,p.isIdempotentElem.eq]
    exact Complex.ext (congrFun ht n) ((measured φ p).trans (measured χ p).symm)
  have a : word (kill e n) (ls.map (relabel (tag e n))) = word (modes e) ls := by
    induction ls with
    | nil => rfl
    | cons l ls ih =>
      have hr : relabel (tag e n) (relabel (tag e n) l) = l := by
        rcases l with ⟨b,i⟩
        cases h : tag e n i <;> simp [relabel,h]
      rw [List.map_cons, word,ih,kill,relabel_letter,hr,word]
  rw [← a]
  exact equalMass (kill e n) (relabel_exchange (tag e n) _ (exchangeE e)) _ _ unit
    (killed e φ n) (killed e χ n) _

omit [Fintype ι] [DecidableEq ι] in
private theorem centralEvent {φ : St} (c : Centers φ) (n : ι → Bool) (l : List ι) :
    ∀ X, φ (event e n l * X) = φ (X * event e n l) := by
  induction l with
  | nil => intro X; rw [event,one_mul,mul_one]
  | cons j js ih =>
    have cv (Y : A) : φ (click (e j) (n j) * Y) = φ (Y * click (e j) (n j)) := by
      unfold click
      split
      · exact c _ Y
      · rw [sub_mul,one_mul,mul_sub,mul_one,map_sub,map_sub,c _ Y]
    intro X
    rw [event,mul_assoc,ih,mul_assoc,cv,mul_assoc]

private theorem sumCorners {φ : St} (c : Centers φ) (X : A) :
    ∑ n : ι → Bool, corner φ (block e n) X = φ X := by
  have h (n : ι → Bool) : corner φ (block e n) X = φ (X * block e n) := by
    have he (Y : A) : φ (block e n * Y) = φ (Y * block e n) :=
      centralEvent e c n Finset.univ.toList Y
    rw [corner_eq φ (block_proj e n),mul_assoc,he,mul_assoc,(block_proj e n).isIdempotentElem.eq]
  simp_rw [h]
  rw [← map_sum,← Finset.mul_sum,exhaustive,mul_one]

/-- Two central functionals with the same table agree on every product of operators
on those modes. -/
theorem finiteUnique {φ χ : St} (a : Centers φ) (b : Centers χ) (p : table φ e = table χ e)
    (l : List (Bool × ι)) : φ (word (modes e) l) = χ (word (modes e) l) := by
  rw [← sumCorners e a,← sumCorners e b]
  exact Finset.sum_congr rfl (fun n _ => sameCorners e φ χ p n l)

/-- The inclusion of a finite set of actual modes. -/
def incl (s : Finset Mode) : ↥s ↪ Mode := ⟨Subtype.val,Subtype.val_injective⟩

/-- Arbitrary finite tables determine the whole functional under occupation centrality.
No positivity of individual event weights is required beyond positivity of the functional. -/
theorem completeUnique {φ χ : St} (a : Centers φ) (b : Centers χ)
    (p : ∀ s : Finset Mode, table φ (incl s) = table χ (incl s)) : φ = χ := by
  classical
  have main (l : List (Bool × Mode)) : φ (word algebraMode l) = χ (word algebraMode l) := by
    let s := (l.map Prod.snd).toFinset
    have restrict (m : List (Bool × Mode)) (h : ∀ k ∈ m, k.2 ∈ s) :
        ∃ w, word (modes (incl s)) w = word algebraMode m := by
      induction m with
      | nil => exact ⟨[],rfl⟩
      | cons k m ih =>
        obtain ⟨w,hw⟩ := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
        refine ⟨(k.1,⟨k.2,h k (List.mem_cons_self ..)⟩)::w,?_⟩
        rw [word,hw,word]
        rfl
    obtain ⟨w,hw⟩ := restrict l (fun j hj => List.mem_toFinset.mpr (List.mem_map.mpr ⟨j,hj,rfl⟩))
    rw [← hw]
    exact finiteUnique _ a b (p s) w
  ext X
  apply closure_minimal (s := (↑(Submodule.span ℂ (Set.range (word algebraMode))) : Set A))
    (t := {Y | φ Y = χ Y}) _ (isClosed_eq (map_continuous φ) (map_continuous χ)) (mode_words_dense X)
  intro Y hY
  change φ Y = χ Y
  change Y ∈ Submodule.span ℂ (Set.range (word algebraMode)) at hY
  induction hY using Submodule.span_induction with
  | mem y hy => obtain ⟨ls,rfl⟩ := hy; exact main ls
  | zero => simp
  | add _ _ _ _ h k => rw [map_add,map_add,h,k]
  | smul _ _ _ h => rw [map_smul,map_smul,h]

/-- The complete Gibbs occupation table on each finite set, including the empty one. -/
def GivenTables (b : ℝ) (φ : St) : Prop := ∀ s : Finset Mode,
    table φ (incl s) = Equilibrium.ThermalTable.gibbs b (levels (incl s))

/-- Reconstruction from all Gibbs tables and positive definite-outcome branches. -/
theorem thermal (b : ℝ) (φ : St) : CanRecord φ ∧ GivenTables b φ ↔ φ = state b := by
  have c : Centers (state b) := fun i X => ((spec b).2 i).central X
  have t : GivenTables b (state b) := fun s => table_eq (incl s) b
  constructor
  · rintro ⟨h,p⟩
    exact completeUnique ((record_iff φ).mp h) c (fun s => (p s).trans (t s).symm)
  · rintro rfl
    exact ⟨(record_iff _).mpr c,t⟩

open FieldTheory.Vacuum.FieldEvolution

/-- Complex-linear star automorphisms of the completed field algebra. -/
abbrev Sym := A ≃⋆ₐ[ℂ] A

/-- The input includes the individual occupation projections as distinguished elements. -/
def Keeps (g : Sym) : Prop :=
  (∀ j, g (number j) = number j) ∧
  (∀ t X, fieldEvolution t (g X) = g (fieldEvolution t X)) ∧
  (∀ X, completedWeylState (g X) = completedWeylState X)

/-- Pull a state back along a symmetry. -/
def act (g : Sym) (φ : St) := Universal.pullback g.toStarAlgHom φ

/-- The rule admits the pullback of every answer under all symmetries of the input. -/
def Respects (R : St → Prop) : Prop :=
  ∀ g : Sym, Keeps g → ∀ φ, R φ → R (act g φ)

private theorem reflect_star (i : Mode) : star (reflection i) = reflection i := by
  simp only [reflection,star_sub,star_add,star_one,(number_proj i).isSelfAdjoint.star_eq]

def flipU (i : Mode) : unitary A :=
  ⟨reflection i,by constructor <;> rw [reflect_star,involution]⟩

/-- Conjugation by the mode reflection 1 − 2Nᵢ. -/
def flip (i : Mode) : Sym := Unitary.conjStarAlgAut ℂ A (flipU i)

theorem flip_apply (i : Mode) (X : A) : flip i X = reflection i * X * reflection i := by
  change reflection i * X * star (reflection i) = _
  rw [reflect_star]

private theorem flipNumber (i j : Mode) : flip i (number j) = number j := by
  have c : Commute (number i) (number j) := by
    by_cases h : j = i
    · subst j; exact Commute.refl _
    · exact event_comm (number_proj i) true (show Commute (lower j) (number i) from other h true)
  have d : Commute (reflection i) (number j) :=
    (Commute.one_left _).sub_left (c.add_left c)
  rw [flip_apply,d.eq,mul_assoc,involution,mul_one]

private theorem flipTime (i : Mode) (t : ℝ) (X : A) :
    fieldEvolution t (flip i X) = flip i (fieldEvolution t X) := by
  have h := spectral_mul (spectral_star (lower_spectrum i)) (lower_spectrum i) t
  have n : fieldEvolution t (number i) = number i := by simpa [number,Evolution.phase] using h
  rw [flip_apply,flip_apply,map_mul,map_mul,reflection,map_sub,map_one,map_add,n]

private theorem flipVacuum (i : Mode) (X : A) :
    completedWeylState (flip i X) = completedWeylState X := by
  have u : completedWeylState 1 = 1 := GlobalOccupation.vacuumState_one
  have mix (l : Mode) : algebraMode l * star (algebraMode l) +
      star (algebraMode l) * algebraMode l = 1 := by
    simpa [letter] using algebraMode_exchange (false,l) (true,l)
  have rd (l : Mode) : completedWeylState (algebraMode l * star (algebraMode l)) =
      if plus l then 1 else 0 := by
    change GlobalOccupation.vacuumState (physicalField (completedBasis l) *
      star (physicalField (completedBasis l))) = _
    rw [physicalField_basis,GlobalOccupation.signed_reading,modePositive_label]
    simp [plus]
  have z : completedWeylState (number i) = 0 := signed_null plus algebraMode _ u mix rd i
  have a := annihilated _ (number_proj i) z
  rw [flip_apply]
  have d : completedWeylState (reflection i * X * reflection i) =
      completedWeylState (reflection i * (reflection i * X)) := by
    let Y := reflection i * X
    change completedWeylState (Y * reflection i) = completedWeylState (reflection i * Y)
    simp only [reflection,sub_mul,mul_sub,one_mul,mul_one,add_mul,mul_add,map_sub,map_add,
      (a Y).1, (a Y).2]
  rw [d,←mul_assoc,involution,one_mul]

/-- Each individual phase reversal preserves the stated input. -/
theorem keeps (i : Mode) : Keeps (flip i) := ⟨flipNumber i,flipTime i,flipVacuum i⟩

private theorem centralOfFixed (φ : St) (fixed : ∀ i, act (flip i) φ = φ) : Centers φ := by
  intro i X
  have a := DFunLike.congr_fun (fixed i) (X * reflection i)
  change φ (flip i (X * reflection i)) = φ (X * reflection i) at a
  rw [flip_apply,← mul_assoc,mul_assoc (reflection i * X),involution,mul_one] at a
  simp only [reflection,sub_mul,mul_sub,one_mul,mul_one,add_mul,mul_add,map_sub,map_add] at a
  linear_combination (-1/2:ℂ) * a

private theorem rule_centers {R : St → Prop} {φ : St} (r : Respects R) (h : R φ)
    (u : ∀ ψ, R ψ → ψ = φ) : Centers φ :=
  centralOfFixed φ (fun i => u _ (r _ (keeps i) _ h))

/-- Two single-valued rules that respect the data and agree on every table agree on all
observables. The argument applies to arbitrary common tables. -/
theorem all_rules {R Q : St → Prop} {φ ψ : St}
    (r : Respects R) (q : Respects Q)
    (u : ∀ χ, R χ ↔ χ = φ) (v : ∀ χ, Q χ ↔ χ = ψ)
    (p : ∀ s : Finset Mode, table φ (incl s) = table ψ (incl s)) :
    φ = ψ :=
  completeUnique (rule_centers r ((u φ).mpr rfl) (fun χ => (u χ).mp))
    (rule_centers q ((v ψ).mpr rfl) (fun χ => (v χ).mp)) p

/-- Every symmetry-preserving rule with exactly one answer and the Gibbs tables gives
the same state. -/
theorem thermal_rules {R : St → Prop} {b : ℝ} (r : Respects R)
    (p : ∀ φ, R φ → GivenTables b φ) (u : ∃! φ, R φ) :
    ∀ φ, R φ ↔ φ = state b := by
  obtain ⟨φ,h,u⟩ := u
  have a := rule_centers r h u
  have e : φ = state b := (thermal b φ).mp ⟨(record_iff φ).mpr a,p φ h⟩
  intro ψ
  rw [← e]
  exact ⟨u ψ,fun t => t.symm ▸ h⟩

/-- A different answer with the Gibbs tables has a distinct reflected partner. -/
theorem dichotomy {R : St → Prop} {b : ℝ} {φ : St}
    (r : Respects R) (h : R φ) (p : GivenTables b φ) :
    φ = state b ∨ ∃ i, R (act (flip i) φ) ∧ act (flip i) φ ≠ φ := by
  by_cases z : ∀ i, act (flip i) φ = φ
  · exact Or.inl ((thermal b φ).mp ⟨(record_iff φ).mpr (centralOfFixed φ z),p⟩)
  push Not at z
  obtain ⟨i,ne⟩ := z
  exact Or.inr ⟨i,r _ (keeps i) _ h,ne⟩

open Filter

open scoped Topology

/-- The midpoint of any two answers is also an answer. -/
def Mixable (R : St → Prop) : Prop := ∀ φ ψ, R φ → R ψ →
  ∃ χ, R χ ∧ ∀ X, χ X + χ X = φ X + ψ X

/-- The set of answers viewed in the topology of pointwise convergence on observables. -/
def ensemble (R : St → Prop) : Set (A → ℂ) :=
  {f | ∃ φ, R φ ∧ (fun X => φ X) = f}

private theorem commuteFlips (i j : Mode) (X : A) :
    flip i (flip j X) = flip j (flip i X) := by
  have a : flip i (reflection j) = reflection j := by
    rw [reflection,map_sub,map_one,map_add,flipNumber]
  rw [flip_apply j X,map_mul,map_mul,a,←flip_apply]

private theorem twiceFlip (i : Mode) (X : A) : flip i (flip i X) = X := by
  rw [flip_apply,flip_apply,←mul_assoc,←mul_assoc,involution,one_mul,mul_assoc,involution,mul_one]

private theorem localSigns {R : St → Prop} (r : Respects R) (m : Mixable R)
    (h : ∃ φ, R φ) (s : Finset Mode) :
    ∃ φ, R φ ∧ ∀ j ∈ s, ∀ X, φ (flip j X) = φ X := by
  induction s using Finset.induction_on with
  | empty => obtain ⟨φ,a⟩ := h; exact ⟨φ,a,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨φ,a,n⟩ := ih
    obtain ⟨χ,c,e⟩ := m φ _ a (r _ (keeps i) _ a)
    change ∀ X, χ X + χ X = φ X + φ (flip i X) at e
    refine ⟨χ,c,?_⟩
    intro j hj X
    have d := e (flip j X)
    rcases Finset.mem_insert.mp hj with z|z
    · subst j
      rw [twiceFlip,add_comm (φ _),←e] at d
      linear_combination (1/2:ℂ) * d
    · rw [n j z,commuteFlips,n j z,←e] at d
      linear_combination (1/2:ℂ) * d

/-- Average over finite sets of signs, then take a pointwise cluster point. -/
private theorem some_symmetric {R : St → Prop} (r : Respects R) (m : Mixable R)
    (h : ∃ φ, R φ) (cl : IsClosed (ensemble R)) (one : ∀ φ, R φ → φ 1 = 1) :
    ∃ φ, R φ ∧ Centers φ := by
  choose w hw hold using localSigns r m h
  have subset : ensemble R ⊆ envelope := by
    rintro _ ⟨φ,a,rfl⟩
    exact bounded φ (one φ a)
  have cp := compact.of_isClosed_subset cl subset
  let v := fun s X => w s X
  have mem : ∀ᶠ s in (atTop : Filter (Finset Mode)), v s ∈ ensemble R :=
    Eventually.of_forall (fun s => ⟨w s,hw s,rfl⟩)
  obtain ⟨_,⟨φ,b,rfl⟩,hf⟩ := cp.exists_mapClusterPt
    (u := v) (f := atTop) (le_principal_iff.mpr (mem_map.mpr mem))
  let k := comap v (𝓝 (fun X => φ X)) ⊓ atTop
  have : k.NeBot := neBot_inf_comap_iff_map'.mpr hf
  have t : Tendsto v k (𝓝 (fun X => φ X)) := tendsto_iff_comap.mpr inf_le_left
  refine ⟨φ,b,centralOfFixed φ ?_⟩
  intro i
  ext X
  have ev : ∀ᶠ s in k, ({i} : Finset Mode) ≤ s :=
    (eventually_ge_atTop _).filter_mono inf_le_right
  exact tendsto_nhds_unique_of_eventuallyEq ((tendsto_pi_nhds.mp t) (flip i X))
    ((tendsto_pi_nhds.mp t) X) (ev.mono (fun s hs => hold s i (hs (Finset.mem_singleton_self _)) X))

private theorem all_records (g : Sym) (k : Keeps g) (φ : St) {ι : Type}
    [Fintype ι] (e : ι ↪ Mode) : table (act g φ) e = table φ e := by
  funext n
  have h : ∀ l : List ι, g (event e n l) = event e n l := by
    intro l
    induction l with
    | nil => simp [event]
    | cons i l ih =>
      rw [event,map_mul,ih]
      unfold click
      split <;> simp [k.1]
  show (φ (g (block e n))).re = _
  rw [block,h]; rfl

/-- The functional is fixed by all symmetries of the marked data. -/
def Invariant (φ : St) := ∀ g, Keeps g → act g φ = φ

/-- The symmetry condition on a state is exactly occupation centrality. -/
theorem invariant_iff (φ : St) : Invariant φ ↔ Centers φ := by
  constructor
  · exact fun h => centralOfFixed φ (fun i => h _ (keeps i))
  intro h g k
  have c : Centers (act g φ) := by
    intro i X
    show φ (g (number i * X)) = φ (g (X * number i))
    rw [map_mul g,map_mul g,k.1,h]
  exact completeUnique c h (fun _ => all_records g k φ _)

private theorem invariantThermal (b : ℝ) (φ : St) :
    GivenTables b φ ∧ Invariant φ ↔ φ = state b := by
  rw [invariant_iff, ← record_iff, and_comm,thermal]

/-- At positive inverse temperature, the Gibbs tables and marked symmetry characterize KMS. -/
theorem invariantKMS (b : ℝ) (hb : 0 < b) (φ : St) :
    GivenTables b φ ∧ Invariant φ ↔ KMS fieldEvolution b φ := by
  rw [invariantThermal,kms_iff hb]

/-- Finite sign averages and compactness give an invariant answer. Common finite
tables make that invariant answer unique. -/
theorem uniqueInvariant {R : St → Prop} (r : Respects R) (m : Mixable R)
    (h : ∃ φ, R φ) (cl : IsClosed (ensemble R)) (u : ∀ φ, R φ → φ 1 = 1)
    (same : ∀ φ ψ, R φ → R ψ → ∀ s : Finset Mode, table φ (incl s) = table ψ (incl s)) :
    ∃! φ, R φ ∧ Invariant φ := by
  obtain ⟨φ,a,c⟩ := some_symmetric r m h cl u
  exact ⟨φ,⟨a,(invariant_iff φ).mpr c⟩,fun ψ v =>
    completeUnique ((invariant_iff ψ).mp v.2) c (same ψ φ v.1 a)⟩

end
end Physics.OccupationSymmetry
