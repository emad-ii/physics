module

public import Physics.Thermal.Statistics

@[expose] public section

/-! Read a field observable as a function of the occupation record. For each complete
record, positivity and the values of the individual occupation projections fix a unique state.
The resulting positive unital map sends finite events to cylinder indicators. Its values are
continuous in the product topology, even on the completed field algebra. -/
namespace Physics.OccupationRecords
noncomputable section
open FieldTheory.Vacuum FieldTheory.Vacuum.WeylBasis FieldTheory.Vacuum.WeylOccupation
open Equilibrium.Heat
open scoped ComplexOrder
local notation "A" => FieldAlgebra
local notation "St" => State FieldAlgebra
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000
open Filter
open scoped Topology

/-- Compression by P gives a positive functional of weight φ (star P * P), without renormalization. -/
def corner (φ : St) (P : A) : St where
  toLinearMap :=
    { toFun := fun x => φ (star P * x * P)
      map_add' := by intros; simp [mul_add, add_mul]
      map_smul' := by intros; simp }
  monotone' := by
    intro x y h
    exact φ.monotone (star_left_conjugate_le_conjugate h _)

/-- For a projection, compression is two-sided multiplication. -/
theorem corner_eq (φ : St) {P : A} (hp : IsStarProjection P) (X : A) :
    corner φ P X = φ (P * X * P) := by
  change φ (star P * X * P) = _
  rw [hp.isSelfAdjoint.star_eq]

private def writeBit (i : Mode) (b : Bool) : A := if b then star (lower i) else lower i

private theorem write_aux (i : Mode) (b : Bool) :
    click i b + star (writeBit i b) * writeBit i b = 1 ∧
    click i b * writeBit i b = writeBit i b := by
  have n : number i * lower i = 0 := by rw [number,mul_assoc,square,mul_zero]
  have m : lower i * number i = lower i := by
    rw [number,← mul_assoc,eq_sub_of_add_eq (mixed i),sub_mul,one_mul,n,sub_zero]
  cases b
  · exact ⟨sub_add_cancel _ _, by change (1-number i) * lower i = _; rw [sub_mul,one_mul,n,sub_zero];rfl⟩
  · constructor
    · change number i + star (star (lower i)) * star (lower i) = 1
      rw [star_star,add_comm,mixed]
    · change number i * star (lower i) = star (lower i)
      simpa only [star_mul,(number_proj i).isSelfAdjoint.star_eq] using congrArg star m

private def setBit (φ : St) (i : Mode) (b : Bool) : St :=
  corner φ (click i b) + corner φ (writeBit i b)

private theorem apply_bit (φ : St) (i : Mode) (b : Bool) (X : A) :
    setBit φ i b X = φ (click i b * X * click i b) + φ (star (writeBit i b) * X * writeBit i b) := by
  change corner φ (click i b) X + _ = _
  rw [corner_eq φ (click_proj i b)]; rfl

private theorem setBit_other (φ : St) (i : Mode) (b : Bool) (X : A)
    (hc : Commute X (click i b)) (hw : Commute X (writeBit i b)) : setBit φ i b X = φ X := by
  rw [apply_bit,← map_add,mul_assoc (star _) X _,hw.eq,mul_assoc (click i b) X, hc.eq,
    ← mul_assoc (click i b) _ _,← mul_assoc (star _) _ _,(click_proj i b).isIdempotentElem.eq,←add_mul,
    (write_aux i b).1,one_mul]

private theorem setBit_here (φ : St) (i : Mode) (b : Bool) :
    setBit φ i b (click i b) = φ 1 := by
  rw [apply_bit,mul_assoc (star _), (write_aux i b).2,
     (click_proj i b).isIdempotentElem.eq,(click_proj i b).isIdempotentElem.eq,
     ← map_add,(write_aux i b).1]

/-- A complete pattern of occupied and empty modes. -/
abbrev Answers := Mode → Bool

private theorem finite_prepare (p : Answers) (s : Finset Mode) :
    ∃ φ : St, φ 1 = 1 ∧ ∀ i ∈ s, φ (click i (p i)) = 1 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨completedWeylState,GlobalOccupation.vacuumState_one,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨φ,u,r⟩ := ih
    refine ⟨setBit φ i (p i), (setBit_other _ _ _ _ (Commute.one_left _) (Commute.one_left _)).trans u,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with h|h
    · subst j; exact (setBit_here _ _ _).trans u
    · have o := other (show i ≠ j from fun e => hi (e.symm ▸ h)) (p j)
      have q := click_proj j (p j)
      apply Eq.trans _ (r j h)
      apply setBit_other _ _ _ _ (event_comm q _ o)
      unfold writeBit
      split
      · unfold Commute SemiconjBy
        simpa only [star_mul,q.isSelfAdjoint.star_eq] using congrArg star o.eq
      · exact o.symm

/-- Compactness passes from arbitrary finite prescriptions to simultaneous ones. -/
private theorem prepare (p : Answers) : ∃ φ : St, φ 1 = 1 ∧ ∀ i, φ (click i (p i)) = 1 := by
  choose w hw hr using finite_prepare p
  have m : ∀ᶠ s in (atTop : Filter (Finset Mode)), (fun x => w s x) ∈ envelope :=
    Eventually.of_forall fun s => bounded _ (hw s)
  let v := fun d x => w d x
  obtain ⟨f,_,hf⟩ := compact.exists_mapClusterPt
    (u := v) (f := atTop) (le_principal_iff.mpr (mem_map.mpr m))
  let k := comap v (𝓝 f) ⊓ atTop
  have : k.NeBot := neBot_inf_comap_iff_map'.mpr hf
  have h : Tendsto v k (𝓝 f) := tendsto_iff_comap.mpr inf_le_left
  have t (x : A) : Tendsto (fun d => w d x) k (𝓝 (f x)) :=
    (tendsto_pi_nhds.mp h) x
  let φ : St :=
    { toLinearMap :=
        { toFun := f
          map_add' := fun x y =>
            tendsto_nhds_unique_of_eventuallyEq (t (x+y)) ((t x).add (t y))
              (Eventually.of_forall fun d => map_add (w d) x y)
          map_smul' := fun c x =>
            tendsto_nhds_unique_of_eventuallyEq (t (c • x)) (tendsto_const_nhds.smul (t x))
              (Eventually.of_forall fun d => map_smul (w d) c x) }
      monotone' := fun x y le =>
        le_of_tendsto_of_tendsto (t x) (t y) (Eventually.of_forall fun d => (w d).monotone le) }
  refine ⟨φ,?_,fun i => ?_⟩
  · exact tendsto_nhds_unique_of_eventuallyEq (t 1) tendsto_const_nhds (Eventually.of_forall hw)
  · apply tendsto_nhds_unique_of_eventuallyEq (t (click i (p i))) tendsto_const_nhds
    have ev : ∀ᶠ s in k, ({i} : Finset Mode) ≤ s :=
      (eventually_ge_atTop _).filter_mono inf_le_right
    exact ev.mono (fun s hs => hr s i (hs (Finset.mem_singleton_self _)))

/-- Each individual mode has its prescribed definite occupation. -/
def Records (φ : St) (p : Answers) : Prop :=
  φ 1 = 1 ∧ ∀ i, φ (number i) = if p i then 1 else 0

private theorem has_record (p : Answers) : ∃ φ : St, Records φ p := by
  obtain ⟨φ,u,h⟩ := prepare p
  refine ⟨φ,u,?_⟩
  intro i
  specialize h i
  cases e : p i
  · rw [e] at h
    change φ (1-number i) = 1 at h
    rw [map_sub,u] at h
    exact sub_eq_self.mp h
  · rw [e] at h
    exact h

private theorem underlying {φ : St} {p : Answers} (h : Records φ p) (i : Mode) :
    φ (algebraMode i * star (algebraMode i)) = if (if p i then !(plus i) else plus i) then 1 else 0 := by
  have e : algebraMode i * star (algebraMode i) + star (algebraMode i) * algebraMode i = 1 := by
    simpa [letter] using algebraMode_exchange (false,i) (true,i)
  have u := h.2 i
  have b := congrArg φ e
  rw [map_add,h.1] at b
  cases v : plus i <;> cases w : p i <;>
    simp only [number,lower,signedAnnihilator,v,w,Bool.false_eq_true,ite_false,ite_true,
      Bool.not_true,Bool.not_false,star_star] at u ⊢
  · exact u
  · exact u
  · rw [u,add_zero] at b; exact b
  · rw [u] at b; exact add_eq_right.mp b

private theorem record_unique {φ ψ : St} {p : Answers} (h : Records φ p) (k : Records ψ p) : φ = ψ :=
  signed_CStar_unique (fun i => if p i then !(plus i) else plus i) algebraMode
    algebraMode_exchange φ ψ h.1 k.1 (underlying h) (underlying k) mode_words_dense

/-- Complex-valued functions of a complete occupation record. -/
abbrev Out := Answers → ℂ

private def readout : A →ₚ[ℂ] Out where
  toLinearMap :=
    { toFun := fun X p => (has_record p).choose X
      map_add' := by intros; funext; exact map_add _ _ _
      map_smul' := by intros; funext; exact map_smul _ _ _ }
  monotone' := fun _ _ h p => (has_record p).choose.monotone h

private def evalAt (E : A →ₚ[ℂ] Out) (p : Answers) : St where
  toLinearMap :=
    { toFun := fun X => E X p
      map_add' := by intros; rw [map_add]; rfl
      map_smul' := by intros; rw [map_smul]; rfl }
  monotone' := fun _ _ h => E.monotone h p

/-- The unit and the individual occupations specify exactly one positive linear map. -/
theorem readout_unique :
    ∃! E : A →ₚ[ℂ] Out, E 1 = 1 ∧ ∀ i p, E (number i) p = if p i then 1 else 0 := by
  refine ⟨readout,⟨funext (fun p => (has_record p).choose_spec.1),
      fun i p => (has_record p).choose_spec.2 i⟩,?_⟩
  rintro E ⟨u,b⟩
  ext X p
  have h := record_unique (φ := evalAt E p) (p:=p) ⟨congrFun u p,fun i => b i p⟩
    (has_record p).choose_spec
  exact DFunLike.congr_fun h X

section
variable (w : Answers → St) (hw : ∀ p, Records (w p) p)

include hw

private theorem productContinuous (l : List (Bool × Mode)) :
    Continuous (fun p => w p (word algebraMode l)) := by
  classical
  let s := (l.map Prod.snd).toFinset
  let a := fun j : ↥s => algebraMode j.1
  have ex : FermionExchange a := by
    rintro ⟨b,i⟩ ⟨c,j⟩
    simpa only [a, letter, Subtype.val_inj] using algebraMode_exchange (b,i.1) (c,j.1)
  have restrict (m : List (Bool × Mode)) (h : ∀ k ∈ m, k.2 ∈ s) :
      ∃ u, word a u = word algebraMode m := by
    induction m with
    | nil => exact ⟨[],rfl⟩
    | cons k m ih =>
      obtain ⟨u,hu⟩ := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
      refine ⟨(k.1,⟨k.2,h k (List.mem_cons_self ..)⟩)::u,?_⟩
      rw [word,hu,word]
      rfl
  obtain ⟨u,hu⟩ := restrict l (fun j hj => List.mem_toFinset.mpr (List.mem_map.mpr ⟨j,hj,rfl⟩))
  rw [← hu]
  apply continuous_iff_continuousAt.mpr
  intro p
  have ev : ∀ᶠ q in 𝓝 p, ∀ i ∈ s, q i = p i := by
    refine (Filter.eventually_all_finite s.finite_toSet).mpr (fun i _ => ?_)
    exact (continuous_apply i).continuousAt.eventually
      ((isOpen_discrete {p i}).eventually_mem (Set.mem_singleton _))
  apply Filter.EventuallyEq.continuousAt (y := w p (word a u))
  filter_upwards [ev] with q hq
  apply signed_word_unique (fun j : ↥s => if p j then !(plus j) else plus j) a ex (w q) (w p)
    (hw q).1 (hw p).1 _ (fun j => underlying (hw p) j.1)
  intro j
  rw [← hq j.1 j.property]
  exact underlying (hw q) j.1

private theorem allContinuous (X : A) : Continuous (fun p => w p X) := by
  apply continuous_of_uniform_approx_of_continuous
  intro u hu
  obtain ⟨ε,hε,he⟩ := Metric.mem_uniformity_dist.mp hu
  obtain ⟨Y,hy,d⟩ := Metric.mem_closure_iff.mp (mode_words_dense X) ε hε
  refine ⟨fun p => w p Y, ?_, ?_⟩
  · clear d
    change Y ∈ Submodule.span ℂ (Set.range (word algebraMode)) at hy
    induction hy using Submodule.span_induction with
    | mem y h => obtain ⟨ls,rfl⟩ := h; exact productContinuous w hw ls
    | zero => simp only [map_zero]; exact continuous_const
    | add _ _ _ _ a b => simp only [map_add]; exact a.add b
    | smul c _ _ a => simp only [map_smul]; exact (continuous_const (y := c)).smul a
  · intro p
    apply he
    rw [dist_eq_norm,← map_sub]
    have m := bounded (w p) (hw p).1 (X-Y)
    rw [Metric.mem_closedBall,dist_zero_right] at m
    exact lt_of_le_of_lt m (by rwa [←dist_eq_norm])
end

/-- A projection of zero probability annihilates both sides of every expectation. -/
theorem annihilated (φ : St) {P : A} (hP : IsStarProjection P) (hz : φ P = 0) (X : A) :
    φ (P * X) = 0 ∧ φ (X * P) = 0 := by
  have e : φ (star P * P) = 0 := by rw [hP.isSelfAdjoint.star_eq,hP.isIdempotentElem.eq,hz]
  exact ⟨by simpa only [hP.isSelfAdjoint.star_eq] using null_left φ P e X, null_right φ P e X⟩

section
variable (w : Answers → St) (hw : ∀ p, Records (w p) p)

include hw

private theorem determinate (p : Answers) (i : Mode) (X : A) :
    w p (number i * X) = (if p i then w p X else 0) ∧
    w p (X * number i) = (if p i then w p X else 0) := by
  have r := (hw p).2 i
  by_cases b : p i = true
  · rw [ite_eq_left b] at r ⊢
    have z : w p (1-number i) = 0 := by rw [map_sub,(hw p).1,r,sub_self]
    obtain ⟨e,f⟩ := annihilated (w p) (number_proj i).one_sub z X
    rw [sub_mul,one_mul,map_sub] at e
    rw [mul_sub,mul_one,map_sub] at f
    exact ⟨(sub_eq_zero.mp e).symm,(sub_eq_zero.mp f).symm⟩
  · rw [ite_eq_right b] at r ⊢
    exact annihilated _ (number_proj i) r X

private theorem eventRead (p : Answers) {ι : Type} (e : ι ↪ Mode) (n : ι → Bool) (js : List ι) :
    w p (event e n js) = 1 ↔ ∀ i ∈ js, n i = p (e i) := by
  induction js with
  | nil => simp [event,(hw p).1]
  | cons j js ih =>
    have q := (determinate w hw p (e j) (event e n js)).2
    simp only [event,click,List.forall_mem_cons]
    cases v : n j <;> cases r : p (e j) <;>
      simp [r] at q <;> simp [mul_sub, mul_one, map_sub, q,ih]

private theorem eventReadZero (p : Answers) {ι : Type} (e : ι ↪ Mode) (n : ι → Bool) (js : List ι) :
    w p (event e n js) = 0 ∨ w p (event e n js) = 1 := by
  induction js with
  | nil => simp [event,(hw p).1]
  | cons j js ih =>
    have q := (determinate w hw p (e j) (event e n js)).2
    simp only [event,click]
    cases v : n j <;> cases r : p (e j) <;>
      simp [r] at q <;> simp [mul_sub,mul_one,map_sub,q,ih]

private theorem eventExact (p : Answers) {ι : Type} [Fintype ι] [DecidableEq ι] (e : ι ↪ Mode) (n : ι → Bool) :
    w p (block e n) = if n = p ∘ e then 1 else 0 := by
  classical
  have k : w p (block e n) = 1 ↔ n = p ∘ e := by
    rw [block,eventRead w hw]
    simp [funext_iff]
  split
  · exact k.mpr ‹_›
  · exact (eventReadZero w hw p e n Finset.univ.toList).resolve_right
      (fun h => ‹n ≠ p ∘ e› (k.mp h))
end

/-- Every complete pattern is realized by exactly one normalized state. -/
theorem definite (p : Answers) : ∃! φ : St, Records φ p := by
  obtain ⟨φ,h⟩ := has_record p
  exact ⟨φ,h,fun _ k => record_unique k h⟩

/-- Continuity, all finite event readings and occupation centrality follow from these values. -/
theorem readout_properties (E : A →ₚ[ℂ] Out) (u : E 1 = 1)
    (b : ∀ i p, E (number i) p = if p i then 1 else 0) :
    (∀ X, Continuous (E X)) ∧
    (∀ {ι : Type} [Fintype ι] [DecidableEq ι] (e : ι ↪ Mode) (n : ι → Bool) (p : Answers),
      E (block e n) p = if n = p ∘ e then 1 else 0) ∧
    (∀ i X, E (number i * X) = E (X * number i)) := by
  have w : ∀ p, Records (evalAt E p) p := fun p => ⟨congrFun u p,fun i => b i p⟩
  refine ⟨allContinuous _ w,fun e n p => eventExact _ w p e n,fun i X => ?_⟩
  funext p
  have h := determinate _ w p i X
  exact h.1.trans h.2.symm

end
end Physics.OccupationRecords
