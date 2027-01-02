module

public import EventSeparation

@[expose] public section

/-!
# What follows for the full class of consistent inferences?

Based on emad-ii/physics at 4e8e6a45004ee39c838cffda888e5829a8737dbf.
The uniqueness theorem Physics.oneLaw is used unchanged. This module
introduces no axioms.

## Results

All names are under Physics. Start with JointField.all_inferences.

* JointField.all_inferences constructs one consequence relation before
  choosing any geometry or sites. Its two inputs are operators. For every
  finite set in any admitted patch, a smooth compactly supported family
  of commuting self-adjoint operators makes every pairwise answer correct.
  The criterion is positivity of the thermal mean of (X-Y)†(X-Y).
* JointField.unconditioned proves the comparison in the original state
  for all delays. The proof uses a positive-weight joint projection
  as a lower bound. The statistic itself has no conditioning parameter.
* JointField.full_class proves simultaneous support of all finite patterns
  with one set of windows and one circuit. The outcomes fix a subsequent
  inference uniquely. JointField.separates specializes to two events.
* NormalProfiles.carrier proves the exact public clock equation and
  report for the histories in this construction, including their time
  dependence. The patch event indexes a family of histories.
* LocalGerms.public_records concerns the different question of solving
  the curved Weyl equation throughout a common open restriction. The
  exact local criterion is nonzero solution germs except at most one
  event. A restriction can have disconnected components.
* InferenceFreedom.all_iff and InferenceFreedom.not_forced explain why
  unconstrained inference data alone do not certify field evolution.

## Scope

No family of available preparations is supplied to the main theorem.
Windows are constructed from open neighbourhoods and a finite sample.
The field algebra supplies the operators, state, flow, joint spectrum
and gates. The assignment of those operators to regions is exhibited
as a possible smooth test family. The equations for physicalModels do
not describe a process that installs this assignment. The treatment
of a clock history at each event does not prove the curved Weyl PDE
for a single spinor field on the whole domain.

## Verification

Build MeasurementBridge.lean and EventSeparation.lean as described at
the start of EventSeparation.lean, then run from the same project root

    lake env lean -DwarningAsError=true -o .lake/build/lib/lean/JointPreparations.olean JointPreparations.lean
    lake env leanchecker -v JointPreparations

An optional dependency audit uses the companion BridgeAudit.lean

    lake env lean --run BridgeAudit.lean JointPreparations
-/

/-!
# Which field data can occur in consistent inferences?

We use the full class of Palomar consequence relations. Any inhabited
relation on extra context and sentence data occurs exactly, preserving the
old consistent inferences on projection and the entire public model set.
So existence in this class includes every solution as well as every
nonsolution. A physical preparation theorem would have to connect those
data to the evolution used by the measurement.
-/

namespace Physics.InferenceFreedom
open Palomar LocalInteraction
noncomputable section
universe u v
set_option maxHeartbeats 700000

variable {L : Type u} {G : Type v} {S : Consequence L G} {z : Palomar.Candidate}
  {X Y : Type}

/-- Extra context x and sentence y carry exactly the relation R. -/
def extend (S : Consequence L G) (R : X → Y → Prop) :
    Consequence (L × Y) (G × X) where
  consistent g := S.consistent g.1
  valid g l := S.valid g.1 l.1 ∧ R g.2 l.2

theorem exact_ci (R : X → Y → Prop) (g : G) (l : L) (x : X) (y : Y) :
    (extend S R).CI ((g,x),(l,y)) ↔ S.CI (g,l) ∧ R x y := by
  exact and_assoc.symm

theorem projection (R : X → Y → Prop) (hR : ∃ x y, R x y) (g : G) (l : L) :
    (∃ x y, (extend S R).CI ((g,x),(l,y))) ↔ S.CI (g,l) := by
  obtain ⟨x,y,h⟩ := hR
  exact ⟨fun ⟨_,_,a⟩ => ((exact_ci R ..).mp a).1,
    fun a => ⟨x,y,(exact_ci R ..).mpr ⟨a,h⟩⟩⟩

theorem same_models (S : Consequence L G) (R : X → Y → Prop) (hR : ∃ x y, R x y) :
    Palomar.physicalModels (extend S R) = Palomar.physicalModels S := by
  obtain ⟨_,law,_⟩ := Physics.oneLaw.{u,v}
  ext w
  rw [law,law]
  refine and_congr_left' ?_
  constructor
  · rintro ⟨⟨g,_⟩,⟨l,_⟩,a,b,_⟩
    exact ⟨g,l,a,b⟩
  · rintro ⟨g,l,a,b⟩
    obtain ⟨x,y,r⟩ := hR
    exact ⟨(g,x),(l,y),a,b,r⟩

/-- Every nonempty relation occurs exactly in the inference class of
this particular law, even with the original inferences preserved. -/
theorem any_relation (hz : z ∈ Palomar.physicalModels S)
    (R : X → Y → Prop) (hR : ∃ x y, R x y) :
    ∃ T : Consequence (L × Y) (G × X),
      Palomar.physicalModels T = {z} ∧
      (∀ g l x y, T.CI ((g,x),(l,y)) ↔ S.CI (g,l) ∧ R x y) ∧
      (∀ x y, (∃ g l, T.CI ((g,x),(l,y))) ↔ R x y) := by
  obtain ⟨law,ok,_⟩ := Physics.oneLaw.{u,v}
  obtain ⟨⟨g,l,c,v⟩,rfl⟩ := (ok _ _ S z).mp hz
  refine ⟨extend S R,?_,exact_ci R,fun x y => ?_⟩
  · rw [same_models S R hR]
    ext w
    rw [ok]
    exact and_iff_right ⟨g,l,c,v⟩
  · exact ⟨fun ⟨_,_,h⟩ => ((exact_ci R ..).mp h).2,
      fun r => ⟨g,l,(exact_ci R ..).mpr ⟨⟨c,v⟩,r⟩⟩⟩

/-- An exact test for any proposed restriction on the data. The left
side quantifies over *all* consequence relations of the indicated types.
One system admitting the entire product suffices for the forward direction. -/
theorem all_iff (hz : z ∈ Palomar.physicalModels S) (P : X → Y → Prop) :
    (∀ T : Consequence (L × Y) (G × X), z ∈ Palomar.physicalModels T →
      ∀ g l x y, T.CI ((g,x),(l,y)) → P x y) ↔ ∀ x y, P x y := by
  refine ⟨fun h x y => ?_,fun h _ _ _ _ x y _ => h x y⟩
  obtain ⟨T,ht,_,all⟩ := any_relation hz (fun (_ : X) (_ : Y) => True) ⟨x,y,trivial⟩
  obtain ⟨g,l,k⟩ := (all x y).mpr trivial
  exact h T (ht.symm ▸ Set.mem_singleton z) g l x y k

open Palomar.Spin AnySpacetime
open scoped Matrix

/-- Values and Weyl residuals at finitely many sites can be prescribed
independently, with smooth compact support in the specified open set. -/
theorem residuals {H : ℝ} {V : Spacetime} (a : Cartan.accepts H V)
    (s : Finset (Point V.1)) {U : Set (Point V.1)} (op : IsOpen U)
    (inside : ∀ x ∈ s, x ∈ U) (w r : Point V.1 → TwoSpin) :
    ∃ ψ, Test U ψ ∧ ∀ x ∈ s, ψ x = w x ∧
      weyl (LocalInteraction.brackets V.2.E x) (differential V.2.E ψ x) (ψ x) = r x := by
  let d (x : Point V.1) (i : Tetrad) :=
    Sum.elim (fun _ => r x) (fun _ => 0) i -
      AnySpacetime.lift (LocalInteraction.brackets V.2.E x) i *ᵥ w x
  obtain ⟨ψ,t,k⟩ := interpolate s w (fun x => toChart V.2.E x (d x)) op inside
  refine ⟨ψ,t,fun x hx => ⟨(k x hx).1,?_⟩⟩
  have eq : differential V.2.E ψ x = d x := by
    funext i
    rw [differential,(k x hx).2.fderiv,toChart_axis (Cartan.onlyThree _ _ a.1)]
  simp only [eq,(k x hx).1,weyl,d,sub_add_cancel,Fintype.sum_sum_type,
    Finset.univ_unique,Finset.sum_singleton,AnySpacetime.S,Sum.elim_inl,Sum.elim_inr,
    Matrix.one_mulVec,Matrix.mulVec_zero,Finset.sum_const_zero,add_zero]

/-- Vanishing field value need not mean vanishing Weyl residual. -/
theorem violation {H : ℝ} {V : Spacetime} (a : Cartan.accepts H V)
    {x : Point V.1} (hx : x ∈ V.2.U) :
    ∃ ψ, Test V.2.U ψ ∧ ψ x = 0 ∧ ¬ SolvesAt V.2.E ψ x := by
  obtain ⟨ψ,t,k⟩ := residuals a {x} a.2.1.1 (by simpa using hx)
    (fun _ => 0) (fun _ => 1)
  obtain ⟨val,defect⟩ := k x (Finset.mem_singleton_self _)
  exact ⟨ψ,t,val,fun he => one_ne_zero (defect.symm.trans he)⟩

/-- Holding a field as a sentence component does not give a device
access to its point values. This definition only asks whether the entire
field occurs in some consistent inference. -/
def occurs {F : Type} (T : Consequence (L × F) (G × Unit)) (ψ : F) : Prop :=
  ∃ g l, T.CI ((g,()),(l,ψ))

/-- A single system carries the whole function space. Another carries
precisely the global Weyl solutions. Both have the original public law.
Even the former contains smooth fields giving all nonconstant binary
responses at two distinct sites while solving the equation at both sites.
It also contains smooth fields violating the equation at any chosen site. -/
theorem public_fields (hz : z ∈ Palomar.physicalModels S)
    {h : Cal} {m p C g rep} (cov : (z.1 h).covers m p C g rep) :
    ∃ T U : Consequence (L × (Point g.patch.1 → TwoSpin)) (G × Unit),
      Palomar.physicalModels T = {z} ∧ Palomar.physicalModels U = {z} ∧
      (∀ ψ, occurs T ψ) ∧ (∀ ψ, occurs U ψ ↔ Solution g.patch ψ) ∧
      (∀ x ∈ g.patch.2.U, ∀ y ∈ g.patch.2.U, x ≠ y →
        ∀ R : TwoSpin → Bool, (∃ u w, R u ≠ R w) →
          ∃ ψ, occurs T ψ ∧ Test g.patch.2.U ψ ∧
            SolvesAt g.patch.2.E ψ x ∧ SolvesAt g.patch.2.E ψ y ∧ R (ψ x) ≠ R (ψ y)) ∧
      (∀ x ∈ g.patch.2.U, ∃ ψ, occurs T ψ ∧ Test g.patch.2.U ψ ∧ ψ x = 0 ∧
        ¬ SolvesAt g.patch.2.E ψ x ∧ ¬ Solution g.patch ψ ∧ ¬ occurs U ψ) := by
  have row := (hz.2 h m p C g rep (z.2 h)).mpr ⟨cov,rfl⟩
  obtain ⟨_,_,_,accept,_⟩ := row.1.1
  obtain ⟨T,ht,_,all⟩ := any_relation hz
    (fun (_ : Unit) (_ : Point g.patch.1 → TwoSpin) => True) ⟨(),0,trivial⟩
  obtain ⟨U,hu,_,sol⟩ := any_relation hz
    (fun (_ : Unit) => Solution g.patch) ⟨(),0,zero_solution g.patch⟩
  have full : ∀ ψ, occurs T ψ := fun ψ => (all () ψ).mpr trivial
  refine ⟨T,U,ht,hu,full,sol (),?_,?_⟩
  · intro x hx y hy ne R nc
    obtain ⟨ψ,k⟩ := (response_iff accept R hx hy).mpr ⟨ne,nc⟩
    exact ⟨ψ,full ψ,k⟩
  · intro x hx
    obtain ⟨ψ,t,val,bad⟩ := violation accept hx
    have fails : ¬ Solution g.patch ψ := fun k => bad (k.2 x hx)
    exact ⟨ψ,full ψ,t,val,bad,fails,fun k => fails ((sol () ψ).mp k)⟩

/-- Thus universal quantification over consistent inferences of this
type cannot force the Weyl equation on their attached field data. -/
theorem not_forced (hz : z ∈ Palomar.physicalModels S)
    {h : Cal} {m p C g rep} (cov : (z.1 h).covers m p C g rep) :
    ¬ (∀ T : Consequence (L × (Point g.patch.1 → TwoSpin)) (G × Unit),
      z ∈ Palomar.physicalModels T →
      ∀ ψ, occurs T ψ → Test g.patch.2.U ψ → Solution g.patch ψ) := by
  intro forced
  obtain ⟨T,_,ht,_,_,_,_,violations⟩ := public_fields hz cov
  have row := (hz.2 h m p C g rep (z.2 h)).mpr ⟨cov,rfl⟩
  obtain ⟨_,_,_,accept,_⟩ := row.1.1
  obtain ⟨x,hx⟩ := accept.2.1.2.1
  obtain ⟨ψ,payload,t,_,_,fails,_⟩ := violations x hx
  exact fails (forced T (ht.symm ▸ Set.mem_singleton z) ψ payload t)

end
end Physics.InferenceFreedom

namespace Physics.LocalGerms
open Palomar LocalInteraction LocalRuns
open scoped Topology Matrix
noncomputable section
universe u v
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000

/-!
# Exact local solutions and finite event patterns

The sole field existence premise concerns a single point at a time, with
no prescribed value except that the field does not vanish there. A common
open subpatch is constructed before the choice of amplitudes. The patch
can be disconnected. The equation is proved throughout its domain.
-/

variable {V : Spacetime}

/-- A nonvanishing solution germ. No initial surface, normalization or
joint realization with any other germ is part of this hypothesis. -/
def LiveAt (V : Spacetime) (x : Point V.1) : Prop :=
  ∃ U : Set (Point V.1), IsOpen U ∧ x ∈ U ∧ U ⊆ V.2.U ∧
    ∃ ψ, Solution (subpatch V U) ψ ∧ ψ x ≠ 0

/-- Scalar multiplication is constant on the whole domain in this lemma. -/
theorem rescale {ψ : Point V.1 → TwoSpin} (h : Solution V ψ) (c : ℝ) :
    Solution V (c • ψ) := by
  refine ⟨fun x hx => (h.1 x hx).const_smul c,fun x hx => ?_⟩
  have d (i : Spin.Tetrad) :
      differential V.2.E (c • ψ) x i = c • differential V.2.E ψ x i := by
    rw [differential,fderiv_const_smul (h.1 x hx)]
    rfl
  have e := congrArg (c • ·) (h.2 x hx)
  simpa only [SolvesAt,AnySpacetime.weyl,Pi.smul_apply,d,Matrix.mulVec_smul,
    ← smul_add,← Finset.smul_sum,smul_zero] using e

/-- Matching a solution on a neighbourhood transports the first-order
equation. In particular no derivative matching is assumed separately. -/
theorem locality {n : ℕ} {E : Frame n} {φ ψ : Point n → TwoSpin} {x : Point n}
    (eq : φ =ᶠ[𝓝 x] ψ) (h : SolvesAt E ψ x) : SolvesAt E φ x := by
  have d : differential E φ x = differential E ψ x := by
    funext i
    rw [differential,differential,eq.fderiv_eq]
  rw [SolvesAt,d,eq.self_of_nhds]
  exact h

/-- Use disjoint open neighbourhoods to glue a family of exact solutions.
Outside their union the function is irrelevant to the differential equation. -/
theorem glue {ι : Type} (U : ι → Set (Point V.1))
    (op : ∀ i, IsOpen (U i))
    (sep : ∀ i j x, x ∈ U i → x ∈ U j → i = j)
    (f : ι → Point V.1 → TwoSpin) (sol : ∀ i, Solution (subpatch V (U i)) (f i)) :
    ∃ ψ, Solution (subpatch V (⋃ i, U i)) ψ ∧ ∀ i, Set.EqOn ψ (f i) (U i) := by
  let ψ : Point V.1 → TwoSpin := fun x => Classical.epsilon fun p =>
    ∃ i, x ∈ U i ∧ f i x = p
  have agrees (i : ι) : Set.EqOn ψ (f i) (U i) := by
    intro x hx
    have e : ∃ p, ∃ j, x ∈ U j ∧ f j x = p := ⟨_,i,hx,rfl⟩
    obtain ⟨j,hj,h⟩ := Classical.epsilon_spec e
    obtain rfl := sep i j x hx hj
    exact h.symm
  have near (x : Point V.1) (hx : x ∈ ⋃ i, U i) :
      ∃ i, x ∈ U i ∧ ψ =ᶠ[𝓝 x] f i := by
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    exact ⟨i,hi,Filter.mem_of_superset ((op i).mem_nhds hi) (fun _ h => agrees i h)⟩
  refine ⟨ψ,⟨?_,?_⟩,agrees⟩
  · intro x hx
    obtain ⟨i,hi,e⟩ := near x hx
    exact ((sol i).1 x hi).congr_of_eventuallyEq e
  · intro x hx
    obtain ⟨i,hi,e⟩ := near x hx
    exact locality e ((sol i).2 x hi)

/-- On one fixed open restriction, every admissible intensity pattern
at the given events is achieved by an exact solution. The intensity
function is used only to choose constant coefficients for the pieces. -/
def Realizes (V : Spacetime) (s : Finset (Point V.1)) (W : Set (Point V.1)) : Prop :=
  ∀ r : Point V.1 → ℝ, (∀ x ∈ s, 0 ≤ r x) →
    ((∃ ψ, Solution (subpatch V W) ψ ∧ ∀ x ∈ s, intensity (ψ x) = r x) ↔
      ∀ x ∈ s, r x ≠ 0 → LiveAt V x)

theorem shrink (reg : Cartan.regular V.2) (s : Finset (Point V.1))
    (mem : ∀ x ∈ s, x ∈ V.2.U)
    {O : Set (Point V.1)} (op : IsOpen O) (inside : ∀ x ∈ s, x ∈ O) :
    ∃ W : Set (Point V.1), IsOpen W ∧ W ⊆ O ∧ W ⊆ V.2.U ∧
      (∀ x ∈ s, x ∈ W) ∧ Realizes V s W := by
  have h : ∀ i : ↥s, ∃ U : Set (Point V.1), IsOpen U ∧ i.val ∈ U ∧ U ⊆ V.2.U ∧
      ∃ ψ : Point V.1 → TwoSpin, Solution (subpatch V U) ψ ∧ (LiveAt V i.val → ψ i.val ≠ 0) := by
    intro i
    by_cases h : LiveAt V i.val
    · obtain ⟨U,o,x,b,f,sol,nz⟩ := h
      exact ⟨U,o,x,b,f,sol,fun _ => nz⟩
    exact ⟨V.2.U,reg.1,mem _ i.property,Set.Subset.rfl,0,zero_solution V,fun k => (h k).elim⟩
  choose B ob ib sub f sol nz using h
  obtain ⟨A,oa,disj⟩ := s.finite_toSet.t2_separation
  let U (i : ↥s) := O ∩ B i ∩ A i.val
  have center (i : ↥s) : i.val ∈ U i := ⟨⟨inside _ i.property,ib i⟩,(oa _).1⟩
  have opens (i : ↥s) : IsOpen (U i) := (op.inter (ob i)).inter (oa _).2
  have sep (i j : ↥s) (x : Point V.1) (hi : x ∈ U i) (hj : x ∈ U j) : i = j :=
    Subtype.ext (disj.elim i.property j.property (fun d => Set.disjoint_left.mp d hi.2 hj.2))
  refine ⟨⋃ i, U i,isOpen_iUnion opens,Set.iUnion_subset fun _ _ h => h.1.1,
    Set.iUnion_subset fun i _ h => sub i h.1.2,
    fun x hx => Set.mem_iUnion.mpr ⟨⟨x,hx⟩,center ⟨x,hx⟩⟩,?_⟩
  intro r pos
  constructor
  · rintro ⟨ψ,solved,values⟩ x hx nzr
    refine ⟨⋃ i, U i,isOpen_iUnion opens,Set.mem_iUnion.mpr ⟨⟨x,hx⟩,center ⟨x,hx⟩⟩,
      Set.iUnion_subset fun i _ h => sub i h.1.2,ψ,solved,?_⟩
    intro e
    apply nzr
    rw [← values x hx,e]
    simp [intensity]
  intro live
  let c (i : ↥s) := Real.sqrt (r i.val / intensity (f i i.val))
  have piece (i : ↥s) : Solution (subpatch V (U i)) (c i • f i) :=
    rescale (V := subpatch V (U i))
      ⟨fun x hx => (sol i).1 x hx.1.2,fun x hx => (sol i).2 x hx.1.2⟩ (c i)
  obtain ⟨ψ,solved,agree⟩ := glue (V := V) U opens sep (fun i => c i • f i) piece
  refine ⟨ψ,solved,fun x hx => ?_⟩
  let i : ↥s := ⟨x,hx⟩
  change intensity (ψ i.val) = r i.val
  rw [agree i (center i),Pi.smul_apply,HomogeneousWave.intensity_scale]
  unfold c
  by_cases e : r i.val = 0
  · simp [e]
  have p := HomogeneousWave.intensity_positive (nz i (live _ i.property e))
  rw [Real.sq_sqrt (div_nonneg (pos _ i.property) p.le),div_mul_cancel₀ _ p.ne']

/-- A single admitted domain works for the entire intensity class. A zero
assignment never requires local existence of a nonzero solution. -/
theorem exact_patterns {H : ℝ} (adm : Cartan.accepts H V) (s : Finset (Point V.1))
    (inside : ∀ x ∈ s, x ∈ V.2.U) :
    ∃ W : Set (Point V.1), IsOpen W ∧ W ⊆ V.2.U ∧ (∀ x ∈ s, x ∈ W) ∧
      Cartan.accepts H (subpatch V W) ∧ Realizes V s W := by
  obtain e | ⟨x,hx⟩ := s.eq_empty_or_nonempty
  · subst s
    refine ⟨V.2.U,adm.2.1.1,Set.Subset.rfl,by simp,?_,fun r _ => ?_⟩
    · exact accepts_open adm adm.2.1.1 adm.2.1.2.1 Set.Subset.rfl
    · exact ⟨by simp,fun _ => ⟨0,zero_solution V,by simp⟩⟩
  obtain ⟨W,o,_,b,i,k⟩ := shrink adm.2.1 s inside adm.2.1.1 inside
  exact ⟨W,o,b,i,accepts_open adm o ⟨_,i x hx⟩ b,k⟩

/-- One-point existence alone suffices for simultaneous binary patterns,
and is necessary already for the all-ones pattern. -/
theorem binary_iff {H : ℝ} (adm : Cartan.accepts H V) (s : Finset (Point V.1))
    (inside : ∀ x ∈ s, x ∈ V.2.U) :
    (∃ W : Set (Point V.1), IsOpen W ∧ W ⊆ V.2.U ∧ (∀ x ∈ s, x ∈ W) ∧
      Cartan.accepts H (subpatch V W) ∧ ∀ b : Point V.1 → Bool,
        ∃ ψ, Solution (subpatch V W) ψ ∧ ∀ x ∈ s, intensity (ψ x) = if b x then 1 else 0) ↔
      ∀ x ∈ s, LiveAt V x := by
  constructor
  · rintro ⟨W,o,sub,all,_,runs⟩ x hx
    obtain ⟨ψ,sol,values⟩ := runs (fun _ => true)
    refine ⟨W,o,all x hx,sub,ψ,sol,?_⟩
    intro e
    have k := values x hx
    simp [e,intensity] at k
  intro live
  obtain ⟨W,o,sub,all,a,k⟩ := exact_patterns adm s inside
  refine ⟨W,o,sub,all,a,fun b => ?_⟩
  exact (k (fun x => if b x then 1 else 0) (by intros; split <;> simp)).mpr
    fun x hx _ => live x hx

/-- Arbitrary fixed readout of the spinor, compared on one common
subpatch. The events are not passed to the readout. -/
def Separates {Y : Type*} (V : Spacetime) (H : ℝ) (read : TwoSpin → Y)
    (x y : Point V.1) : Prop :=
  ∃ W : Set (Point V.1), IsOpen W ∧ W ⊆ V.2.U ∧ x ∈ W ∧ y ∈ W ∧
    Cartan.accepts H (subpatch V W) ∧ ∃ ψ, Solution (subpatch V W) ψ ∧
      read (ψ x) ≠ read (ψ y)

variable {H : ℝ} {Y : Type*} {read : TwoSpin → Y} {x y : Point V.1}

theorem from_one (adm : Cartan.accepts H V)
    (ok : ∀ p q, intensity p = 1 → intensity q = 0 → read p ≠ read q)
    (hx : x ∈ V.2.U) (hy : y ∈ V.2.U) (ne : x ≠ y) (live : LiveAt V x) :
    Separates V H read x y := by
  classical
  let r : Point V.1 → ℝ := fun z => if z = x then 1 else 0
  obtain ⟨W,o,sub,all,a,k⟩ := exact_patterns adm {x,y} (by simp [hx,hy])
  have avail : ∀ z ∈ ({x,y} : Finset _), r z ≠ 0 → LiveAt V z := by
    intro z _ n
    by_cases e : z = x
    · exact e.symm ▸ live
    · exact (n (ite_eq_right e)).elim
  obtain ⟨ψ,sol,values⟩ := (k r (by intros; unfold r; split <;> simp)).mpr avail
  exact ⟨W,o,sub,all x (by simp),all y (by simp),a,ψ,sol,
    ok _ _ (by rw [values x (by simp)];simp [r])
      (by rw [values y (by simp)];simp [r,ne.symm])⟩

/-- One live event suffices. If neither is live, every local solution
is zero at both and even an unrestricted function of its value fails. -/
theorem pair_iff (adm : Cartan.accepts H V)
    (ok : ∀ p q, intensity p = 1 → intensity q = 0 → read p ≠ read q)
    (hx : x ∈ V.2.U) (hy : y ∈ V.2.U) :
    Separates V H read x y ↔ x ≠ y ∧ (LiveAt V x ∨ LiveAt V y) := by
  constructor
  · rintro ⟨W,o,sub,wx,wy,_,ψ,sol,d⟩
    refine ⟨fun e => d (congrArg (fun z : Point V.1 => read (ψ z)) e),?_⟩
    by_cases h : ψ x = 0
    · exact .inr ⟨W,o,wy,sub,ψ,sol,fun k => d (by rw [h,k])⟩
    exact .inl ⟨W,o,wx,sub,ψ,sol,h⟩
  · rintro ⟨ne,a|b⟩
    · exact from_one adm ok hx hy ne a
    obtain ⟨W,o,sub,wy,wx,h,ψ,k,d⟩ := from_one adm ok hy hx ne.symm b
    exact ⟨W,o,sub,wx,wy,h,ψ,k,d.symm⟩

/-- Sharp global criterion for separation by the full class of local
solutions with a fixed readout resolving unit and zero intensity. -/
theorem all_pairs_iff (adm : Cartan.accepts H V)
    (ok : ∀ p q, intensity p = 1 → intensity q = 0 → read p ≠ read q) :
    (∀ x ∈ V.2.U, ∀ y ∈ V.2.U, x ≠ y → Separates V H read x y) ↔
      {x ∈ V.2.U | ¬LiveAt V x}.Subsingleton := by
  constructor
  · intro all x hx y hy
    by_contra ne
    exact ((pair_iff adm ok hx.1 hy.1).mp (all x hx.1 y hy.1 ne)).2.elim hx.2 hy.2
  · intro sub x hx y hy ne
    apply (pair_iff adm ok hx hy).mpr
    refine ⟨ne,?_⟩
    by_contra! k
    exact ne (sub ⟨hx,k.1⟩ ⟨hy,k.2⟩)

theorem intensity_iff (adm : Cartan.accepts H V) :
    (∀ x ∈ V.2.U, ∀ y ∈ V.2.U, x ≠ y → Separates V H intensity x y) ↔
      {x ∈ V.2.U | ¬LiveAt V x}.Subsingleton :=
  all_pairs_iff adm (fun _ _ a b => by rw [a,b];norm_num)

end
end Physics.LocalGerms

namespace Physics.LocalGerms
open Palomar LocalInteraction LocalRuns PhysicalRecord BinaryReaders
noncomputable section
universe u v
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000

/-- All nonempty open restrictions used above belong to the same law. -/
theorem restrictions {L : Type u} {G : Type v} {S : Consequence L G}
    {z : Palomar.Candidate} (hz : z ∈ Palomar.physicalModels S)
    {h : Cal} {V : Spacetime} (hv : V ∈ (z.1 h).patches) :
    Cartan.accepts h.val V ∧ ∀ W : Set (Point V.1), IsOpen W → W.Nonempty →
      W ⊆ V.2.U → subpatch V W ∈ (z.1 h).patches := by
  obtain ⟨n,p,C,g,f,α,row⟩ := hz.1 h
  obtain ⟨hn,hp,hC,hc,ht,_,hr⟩ := ((hz.2 h n p C g f α).mp row).1
  let g' : Geometry := {g with patch := V}
  have cov : (z.1 h).covers n p C g' f := ⟨hn,hp,hC,hc,ht,hv,hr⟩
  have geom := (hz.2 h n p C g' f (z.2 h)).mpr ⟨cov,rfl⟩
  obtain ⟨⟨⟨d,x,y,a,q⟩,k⟩,t⟩ := geom
  refine ⟨a, fun W o ne sub => ?_⟩
  let g'' : Geometry := {g with patch := subpatch V W}
  have new := ((hz.2 h n p C g'' f (z.2 h)).mp
    ⟨⟨⟨d,x,y,accepts_open (v:=V) a o ne sub,q⟩,k⟩,t⟩).1
  exact new.2.2.2.2.2.1

/-- One public apparatus, fixed before the law, geometry, reader or delay.
As in LocalInteraction, the response to intensity is a specified coupling. -/
theorem public_records :
    ∃ M : Apparatus fieldAlgebra, ∀ (L : Type u) (G : Type v)
      (S : Consequence L G) (z : Palomar.Candidate), z ∈ Palomar.physicalModels S →
      ∀ h, ∀ V ∈ (z.1 h).patches, ∀ q : Reader, ∃ a : ℝ, q.bit a ≠ q.bit 0 ∧
      ∀ s t : ℝ, let R := report M (z.2 h).flow (z.1 h).report.2.1 intensity q a s t
      (∀ x ∈ V.2.U, ∀ y ∈ V.2.U, x ≠ y → Separates V h.val R x y) ↔
        {x ∈ V.2.U | ¬LiveAt V x}.Subsingleton := by
  obtain ⟨M,ready⟩ := PhysicalRecord.common.{u,v}
  refine ⟨M,fun L G S z hz h V hv q => ?_⟩
  obtain ⟨a,cal⟩ := q.calibration
  refine ⟨a,cal,fun s t => ?_⟩
  apply all_pairs_iff (restrictions hz (h:=h) hv).1
  intro p r u v
  have m := ready L G S z hz h
  have h1 : readout M (z.2 h).flow (z.1 h).report.2.1 1 s t = 1 :=
    readout_bit M _ _ m true s t
  have h0 : readout M (z.2 h).flow (z.1 h).report.2.1 0 s t = 0 :=
    readout_bit M _ _ m false s t
  simpa only [report,u,v,h1,h0,mul_one,mul_zero] using cal

end
end Physics.LocalGerms

/-!
# Exact histories of the public normal equation

One positive-frequency history works at every calibration. A smooth choice
of its amplitude over a patch produces a family of exact histories with
prescribed finite readings of the actual public report.

The independent variables play different roles. The public normal equation
differentiates in the clock variable t. It has no derivative in the event
parameter x indexing the family. This does not make the family a solution
of the spacetime Weyl equation on the patch. The physical availability of
an event-dependent preparation is a separate question.
-/

namespace Physics.NormalProfiles
noncomputable section
open Palomar LocalInteraction
open FieldTheory.Vacuum.WeylBasis FieldTheory.Vacuum.Evolution
open scoped ContDiff Topology
universe u v
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000

/-- A positive mode must exist because the affine singlet has a
nonvanishing vacuum reading. -/
theorem positive : ∃ k : Mode, 0 < omega k := by
  by_contra! neg
  have z : Affine.reading (Affine.spin 0 1) = 0 := by
    rw [Affine.reading, Observables.SignedOccupation.completed_reading]
    simp [fun k => not_lt.mpr (neg k)]
  have t := (Affine.facts.vacuum 0 1).mp z
  norm_num [Matrix.trace_fin_two] at t

def wave (k : Mode) : Palomar.Curve := fun t => phase (omega k) t • coreMode k

def scaled (u : Palomar.Curve) (r : ℝ) : Palomar.Curve := fun t => (r : ℂ) • u t

open FieldTheory.Vacuum.ConcreteWeyl in
theorem normal_wave (h : Palomar.Cal) (k : Mode) (r : ℝ) :
    Palomar.normal h.val (scaled (wave k) r) := by
  rw [Palomar.normal_eq, SignedSpin.normal_iff h.property.ne' h]
  change Dynamics.SolutionLaw.solution h (fun t => (r:ℂ) • phase (omega k) t • coreMode k)
  rw [Dynamics.SolutionLaw.transport]
  intro t
  have d := (mode_derivative (omega k) t.val 1).smul_const (coreMode k)
  simp only [mul_one] at d
  unfold Dynamics.SolutionLaw.weyl
  rw [map_smul, map_smul, coreMode_frequency]
  convert d.const_smul (r:ℂ) using 1
  simp only [smul_smul]
  congr 1
  ring

open FieldTheory.Vacuum.WeylOccupation FieldTheory.Vacuum.ConcreteWeyl in
private theorem weight (k : Mode) (hk : 0 < omega k) (r t : ℝ) :
    Equilibrium.answer.2.2 (Spin.embed (scaled (wave k) r t)) = ((r^2 : ℝ) : ℂ) := by
  let a := (r : ℂ) * phase (omega k) t
  have e : Spin.embed (scaled (wave k) r t) = a • completedBasis k := by
    rw [Spin.embed_eq]
    change embedIsometry ((r:ℂ) • phase (omega k) t • coreMode k) = _
    rw [map_smul,map_smul,smul_smul,completedBasis_apply]
    rfl
  rw [e]
  let f := a • completedBasis k
  have w := Observables.SignedOccupation.finite_superposition {k} (fun _ => a)
  simp only [Finset.sum_singleton, hk, ite_true] at w
  rw [Observables.SignedOccupation.completed_reading] at w
  change (∑' j, if 0 < omega j then ((‖completedBasis.repr f j‖ ^ 2 : ℝ) : ℂ) else 0) = _
  rw [show f = a • completedBasis k from rfl,w]
  simp [a,norm_phase,sq_abs]


def reading {A : Palomar.Algebra} (z : CandidateFor A) (h : Cal) (u : Palomar.Curve)
    (t : ℝ) : ℂ :=
  (z.1 h).report.2.2 (Spin.embed (u t))

private def simultaneous (u : Palomar.Curve) (d : Σ A : Palomar.Algebra, FullSpinor → ↥A) :=
  ∀ (L : Type u) (G : Type v) (S : Consequence L G) (z : CandidateFor d.1),
    z ∈ physicalModelsFor d.1 d.2 S → ∀ (h : Cal) (r t : ℝ),
    reading z h (scaled u r) t = ((r^2 : ℝ) : ℂ)

/-- The carrier history is chosen before the inference system, the scale,
the patch, the time and the amplitude. -/
theorem carrier :
    ∃ u : Palomar.Curve, (∀ (h : Cal) (r : ℝ), Palomar.normal h.val (scaled u r)) ∧
      ∀ (L : Type u) (G : Type v) (S : Consequence L G) (z : Palomar.Candidate),
        z ∈ Palomar.physicalModels S → ∀ (h : Cal) (r t : ℝ),
        reading z h (scaled u r) t = ((r^2 : ℝ) : ℂ) := by
  obtain ⟨k,hk⟩ := positive
  refine ⟨wave k,fun h => normal_wave h k,?_⟩
  change simultaneous.{u,v} (wave k) ⟨fieldAlgebra,field⟩
  rw [field_pair_eq]
  intro L G S z hz h r t
  obtain ⟨y,hy,rfl⟩ := (Palomar.models_iff S z).mp hz
  obtain ⟨_,rfl⟩ := (Physics.exact_answer S.stock y).mp hy
  exact weight k hk r t

variable {n : ℕ} {U : Set (Point n)}

/-- Smoothness and support refer to the parameter of the family. -/
theorem smooth (u : Palomar.Curve) {f : Point n → ℝ} (hf : Test U f) (t : ℝ) :
    Test U (fun x => scaled u (f x) t) := by
  have sub : tsupport (fun x => scaled u (f x) t) ⊆ tsupport f := by
    apply closure_mono
    intro x hx
    change f x ≠ 0
    exact fun e => hx (by simp only [scaled,e,Complex.ofReal_zero]; exact zero_smul ℂ (u t))
  refine ⟨?_,IsCompact.of_isClosed_subset hf.2.1 (isClosed_tsupport _) sub,
    sub.trans hf.2.2⟩
  change ContDiff ℝ ∞ (fun x => (f x : ℂ) • u t)
  exact (Complex.ofRealCLM.contDiff.comp hf.1).smul contDiff_const

/-- On each patch this is the class of smooth, compactly supported
families of exact normal histories. All amplitudes and waveforms are
permitted. No choice of instrument enters the definition. -/
def Family (h : Cal) (U : Set (Point n)) (F : Point n → Palomar.Curve) :=
  (∀ x, Palomar.normal h.val (F x)) ∧ ∀ t, Test U (fun x => F x t)


/-- One family gives all the prescribed nonnegative readings, at every
clock time, simultaneously in every public model and at every scale. -/
theorem public_patterns (s : Finset (Point n)) (op : IsOpen U) (inside : ∀ x ∈ s, x ∈ U)
    (b : Point n → ℝ) (pos : ∀ x ∈ s, 0 ≤ b x) :
    ∃ F : Point n → Palomar.Curve, (∀ h, Family h U F) ∧
      ∀ (L : Type u) (G : Type v) (S : Consequence L G) (z : Palomar.Candidate),
        z ∈ Palomar.physicalModels S → ∀ (h : Cal) (t : ℝ), ∀ x ∈ s,
          reading z h (F x) t = (b x : ℂ) := by
  obtain ⟨u,sol,measure⟩ := carrier.{u,v}
  obtain ⟨f,hf,inter⟩ := interpolate s (fun x => Real.sqrt (b x)) (fun _ => 0) op inside
  refine ⟨fun x => scaled u (f x), fun h => ⟨fun x => sol h _,smooth u hf⟩,
    fun L G S z hz h t x hx => ?_⟩
  rw [measure L G S z hz,(inter x hx).1,Real.sq_sqrt (pos x hx)]

variable {L : Type u} {G : Type v} {S : Consequence L G} {z : Palomar.Candidate}
  {h : Cal} {m : ℕ} {p : Mat × Mat} {C : Cov} {g : Geometry} {rep : ReportFor fieldAlgebra}

/-- Only report values occur in the decoder. The same exact family
works for every clock time of both readings. -/
theorem separates (hz : z ∈ Palomar.physicalModels S) (cov : (z.1 h).covers m p C g rep)
    {x y : Point g.patch.1} (hx : x ∈ g.patch.2.U) (hy : y ∈ g.patch.2.U) :
    x ≠ y ↔ ∃ F, Family h g.patch.2.U F ∧
      ∀ s t : ℝ, reading z h (F x) s = 1 ∧ reading z h (F y) t = 0 := by
  classical
  obtain ⟨_,_,_,accept,_⟩ := ((hz.2 h m p C g rep (z.2 h)).mpr ⟨cov,rfl⟩).1.1
  constructor
  · intro ne
    let b : Point g.patch.1 → ℝ := fun a => if x = a then 1 else 0
    have inside : ∀ a ∈ ({x,y} : Finset (Point g.patch.1)), a ∈ g.patch.2.U := by
      simp [hx,hy]
    obtain ⟨F,all,read⟩ := public_patterns.{u,v} _ accept.2.1.1 inside b
      (by intro a _; unfold b; split <;> norm_num)
    refine ⟨F,all h,fun s t => ?_⟩
    rw [read L G S z hz h s x (by simp),read L G S z hz h t y (by simp)]
    simp [b,ne]
  · rintro ⟨F,_,read⟩ rfl
    exact one_ne_zero ((read 0 0).1.symm.trans (read 0 0).2)


end
end Physics.NormalProfiles

/-!
# Joint occupation records of the public field

The same registers work before the choice of geometry, temperature, finite
list of questions, or outcomes. All the bits are read on a single joint
spectral projection of strictly positive weight. One fixed sequence of
generated gates copies the bits simultaneously. Its definition contains
no outcome parameter. Positive weight gives support. A particular trial
can yield a different outcome.
-/

namespace Physics.JointField
open Palomar RecordDynamics PhysicalRecord
noncomputable section
universe u v
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 160000

variable {A : Palomar.Algebra}

abbrev Bank (A : Palomar.Algebra) := ℕ → Apparatus A

def gate (B : Bank A) (i : ℕ) := (B i).first.gate (B i).second
def source (B : Bank A) (i : ℕ) := (B i).first.N
def target (B : Bank A) (i : ℕ) := (B i).second.N

/-- The order of gates is fixed before the outcomes are considered. -/
def circuit (B : Bank A) : List ℕ → ↥A
  | [] => 1
  | i :: is => gate B i * circuit B is

structure Isolated (B : Bank A) : Prop where
  left : ∀ i j, i ≠ j → Commute (gate B j) (source B i)
  right : ∀ i j, i ≠ j → Commute (gate B j) (target B i)
  simultaneous : ∀ i j, Commute (target B i) (target B j)

structure Branch (B : Bank A) (α : FlowFor A) (φ : StateFor A)
    (l : List ℕ) (a : ℕ → Bool) (Q : ↥A) : Prop where
  proj : IsStarProjection Q
  live : 0 < (φ Q).re
  stable : ∀ t, α t Q = Q
  bit : ∀ i ∈ l, Q * source B i = if a i then Q else 0
  empty : ∀ i ∈ l, Q * target B i = 0

structure Full (B : Bank A) (α : FlowFor A) (φ : StateFor A) : Prop where
  fixed : ∀ i t, α t (source B i) = source B i ∧ α t (target B i) = target B i
  support : ∀ l : List ℕ, l.Nodup → ∀ a : ℕ → Bool, ∃ Q, Branch B α φ l a Q

section Concrete

open Equilibrium.Heat FieldTheory.Vacuum FieldTheory.Vacuum.WeylBasis
open FieldTheory.Vacuum.WeylOccupation FieldTheory.Vacuum.FieldEvolution
open WeylRecorder

/-- The cascade supplies arbitrarily many distinct addresses by its
attained frequencies. No countability or multiplicity postulate. -/
theorem addresses : Nonempty (ℕ ↪ Mode) := by
  choose f hf using Frequency.attained
  refine ⟨f,fun i j e => ?_⟩
  have h := hf i
  rw [e,hf j] at h
  exact_mod_cast (show (i : ℝ) = (j : ℝ) by linarith)

def build (e : ℕ ↪ Mode) (i : ℕ) : Apparatus Palomar.stockAlgebra := by
  have ij := e.injective.ne (show 4*i ≠ 4*i+1 by omega)
  have kl := e.injective.ne (show 4*i+2 ≠ 4*i+3 by omega)
  have ik := e.injective.ne (show 4*i ≠ 4*i+2 by omega)
  have il := e.injective.ne (show 4*i ≠ 4*i+3 by omega)
  have jk := e.injective.ne (show 4*i+1 ≠ 4*i+2 by omega)
  exact ⟨memory ij,memory kl,separate ij kl ik il jk,write_generated ij,
    gate_generated ij kl ik il⟩

theorem gate_commutes (e : ℕ ↪ Mode) {i k : ℕ}
    (d : k ≠ 4*i) (p : k ≠ 4*i+2) (q : k ≠ 4*i+3) :
    Commute (gate (build e) i) (Equilibrium.Heat.number (e k)) := by
  have n : Commute (Equilibrium.Heat.number (e k)) (Equilibrium.Heat.number (e (4*i))) :=
    event_comm (number_proj (e k)) true (other (e.injective.ne d.symm) true)
  have c := (external (e.injective.ne p)).mul_right (external (e.injective.ne q))
  exact (((Commute.one_right _).sub_right n).add_right (n.mul_right c)).symm

theorem isolated (e : ℕ ↪ Mode) : Isolated (build e) := by
  constructor
  · intro i j h
    exact gate_commutes e (i := j) (k := 4*i) (by omega) (by omega) (by omega)
  · intro i j h
    exact gate_commutes e (i := j) (k := 4*i+2) (by omega) (by omega) (by omega)

  · intro i j
    by_cases h : i = j
    · subst j; exact Commute.refl _
    exact event_comm (number_proj (e (4*i+2))) true
      (other (e.injective.ne (show 4*j+2 ≠ 4*i+2 by omega)) true)

theorem fixed_number (i : Mode) (t : ℝ) :
    fieldEvolution t (Equilibrium.Heat.number i) = Equilibrium.Heat.number i := by
  simpa [Equilibrium.Heat.number,Evolution.phase] using spectral_mul
    (spectral_star (lower_spectrum i)) (lower_spectrum i) t

theorem fixed_event (e : ℕ ↪ Mode) (a : ℕ → Bool) (l : List ℕ) (t : ℝ) :
    fieldEvolution t (event e a l) = event e a l := by
  induction l with
  | nil => exact map_one _
  | cons i l ih =>
    rw [event,map_mul,ih]
    cases c : a i <;> simp [click,fixed_number]

theorem event_positive (e : ℕ ↪ Mode) (a : ℕ → Bool) {l : List ℕ}
    (nd : l.Nodup) (b : ℝ) : 0 < (state b (event e a l)).re := by
  rw [event_value e a b nd,Complex.ofReal_re]
  apply List.prod_pos
  intro r hr
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
  rw [chance_eq]
  exact div_pos (Real.exp_pos _) (add_pos one_pos (odds_pos b (e i)))

theorem full (e : ℕ ↪ Mode) (b : ℝ) :
    Full (build e) fieldEvolution (state b) := by
  refine ⟨fun i t => ⟨fixed_number (e (4*i)) t,fixed_number (e (4*i+2)) t⟩,
    fun l nd a => ?_⟩
  let J := l.map (fun i => 4*i) ++ l.map (fun i => 4*i+2)
  let bits (k : ℕ) := if k % 4 = 0 then a (k / 4) else false
  have nj : J.Nodup := by
    refine List.nodup_append.mpr ⟨nd.map (by intro i j d; dsimp at d; omega),
      nd.map (by intro i j d; dsimp at d; omega),?_⟩
    intro i hi j hj
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hi
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp hj
    dsimp
    omega
  refine ⟨event e bits J, event_proj e bits nj,event_positive e bits nj b,
    fixed_event e bits J,?_,?_⟩
  · intro i hi
    have mem : 4*i ∈ J := List.mem_append_left _ (List.mem_map.mpr ⟨i,hi,rfl⟩)
    have eq : bits (4*i) = a i := by
      unfold bits
      rw [ite_eq_left (by omega),show 4*i / 4 = i by omega]
    exact (spectral_event e bits nj mem).trans (by rw [eq])
  · intro i hi
    have mem : 4*i+2 ∈ J := List.mem_append_right _ (List.mem_map.mpr ⟨i,hi,rfl⟩)
    have eq : bits (4*i+2) = false := ite_eq_right (by omega)
    exact (spectral_event e bits nj mem).trans (by rw [eq]; rfl)

end Concrete

private def simultaneous
    (d : Σ A : Palomar.Algebra, FullSpinor → ↥A) : Prop :=
  ∃ B : Bank d.1, Isolated B ∧ ∀ (L : Type u) (G : Type v) (S : Consequence L G)
    (z : CandidateFor d.1), z ∈ physicalModelsFor d.1 d.2 S →
      ∀ h b, Full B (z.2 h).flow ((z.2 h).family b)

/-- A single countable family works in all the public models and for
every positive temperature parameter, before any choice of events. -/
theorem common :
    ∃ B : Bank Palomar.fieldAlgebra, Isolated B ∧
      ∀ (L : Type u) (G : Type v) (S : Consequence L G)
      (z : Palomar.Candidate), z ∈ Palomar.physicalModels S →
        ∀ h b, Full B (z.2 h).flow ((z.2 h).family b) := by
  change simultaneous.{u,v} ⟨Palomar.fieldAlgebra,Palomar.field⟩
  rw [Palomar.field_pair_eq]
  obtain ⟨e⟩ := addresses
  refine ⟨build e,isolated e,fun L G S z hz h b => ?_⟩
  obtain ⟨w,hw,rfl⟩ := (Palomar.models_iff S z).mp hz
  obtain ⟨_,rfl⟩ := (Physics.exact_answer S.stock w).mp hw
  exact full e b.val

end
end Physics.JointField

namespace Physics.JointField
open Palomar PhysicalRecord RecordDynamics
noncomputable section
universe u v
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 140000

variable {A : Palomar.Algebra} {B : Bank A} {l : List ℕ} {i : ℕ}
  {α : FlowFor A} {φ : StateFor A} {Q : ↥A} {a : ℕ → Bool}

theorem gate_unit (B : Bank A) (j : ℕ) :
    star (gate B j) * gate B j = 1 ∧ gate B j * star (gate B j) = 1 :=
  (B j).separate.unitary

theorem circuit_unit (B : Bank A) (l : List ℕ) :
    star (circuit B l) * circuit B l = 1 ∧ circuit B l * star (circuit B l) = 1 := by
  induction l with
  | nil => simp [circuit]
  | cons i l ih =>
    rw [circuit,star_mul]
    constructor
    · rw [mul_assoc,← mul_assoc (star (gate B i)),(gate_unit B i).1,one_mul,ih.1]
    · rw [mul_assoc,← mul_assoc (circuit B l),ih.2,one_mul,(gate_unit B i).2]

def copyValue (B : Bank A) (i : ℕ) :=
  (1 - source B i) * target B i + source B i * (1 - target B i)

theorem through (B : Bank A) (j : ℕ) {X : ↥A} (c : Commute (gate B j) X) :
    gate B j * X * star (gate B j) = X := by
  rw [c.eq,mul_assoc,(gate_unit B j).2,mul_one]

theorem copy (d : Isolated B) (nd : l.Nodup) (i : ℕ) :
    circuit B l * target B i * star (circuit B l) =
      if i ∈ l then copyValue B i else target B i := by
  induction l with
  | nil => simp [circuit]
  | cons j l ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    rw [circuit,star_mul,mul_assoc (gate B j) (circuit B l) (target B i),
      ← mul_assoc _ (star (circuit B l)) (star (gate B j)),
      mul_assoc (gate B j) _ (star (circuit B l)),ih tail]
    by_cases e : i = j
    · subst j
      rw [ite_eq_right fresh,ite_eq_left (List.mem_cons_self ..)]
      exact (B i).separate.target
    have h := d.left i j e
    have k := d.right i j e
    by_cases m : i ∈ l
    · rw [ite_eq_left m,ite_eq_left (List.mem_cons_of_mem _ m)]
      exact through B j ((((Commute.one_right _).sub_right h).mul_right k).add_right
        (h.mul_right ((Commute.one_right _).sub_right k)))
    · rw [ite_eq_right m,ite_eq_right (by simp [m,e])]
      exact through B j k

/-- Conditional prediction on a spectral record, with the normalization
in the public state. Its denominator is proved nonzero on every branch. -/
def conditional (φ : StateFor A) (Q X : ↥A) := φ (Q * X * Q) / φ Q

def reading (B : Bank A) (α : FlowFor A) (l : List ℕ) (t : ℝ) (i : ℕ) :=
  circuit B l * α t (target B i) * star (circuit B l)

theorem Branch.nonzero (p : Branch B α φ l a Q) : φ Q ≠ 0 := by
  intro e
  have h := p.live
  rw [e,Complex.zero_re] at h
  exact (lt_irrefl _) h

theorem Branch.copy_bit (p : Branch B α φ l a Q) (hi : i ∈ l) :
    Q * copyValue B i = if a i then Q else 0 := by
  rw [copyValue,mul_add,← mul_assoc,← mul_assoc,mul_sub,mul_one,p.bit i hi]
  cases a i <;> simp [mul_sub,p.empty i hi]

/-- A single circuit and a single joint record work for all the
destinations, including all later delays. The selected bit is retained
even when the measured operator is followed by an arbitrary observable. -/
theorem Branch.future (p : Branch B α φ l a Q) (iso : Isolated B) (f : Full B α φ)
    (nd : l.Nodup) (hi : i ∈ l) (t : ℝ) (X : ↥A) :
    conditional φ Q (reading B α l t i * X) =
      if a i then conditional φ Q X else 0 := by
  rw [reading,(f.fixed i t).2,copy iso nd,ite_eq_left hi,conditional,
    ← mul_assoc Q,p.copy_bit hi]
  cases a i <;> simp [conditional]

theorem Branch.actual (p : Branch B α φ l a Q) (iso : Isolated B) (f : Full B α φ)
    (nd : l.Nodup) (hi : i ∈ l) (t : ℝ) :
    conditional φ Q (reading B α l t i) = if a i then 1 else 0 := by
  have h := p.future iso f nd hi t 1
  rw [mul_one] at h
  have norm : conditional φ Q 1 = 1 := by
    rw [conditional,mul_one,p.proj.isIdempotentElem.eq,div_self p.nonzero]
  rwa [norm] at h

/-- The same circuit used for every pattern is built out of fixed
self-adjoint generators. The branch is the only changing argument. -/
theorem joint (iso : Isolated B) (f : Full B α φ) (nd : l.Nodup) :
    (∀ i ∈ l, WeylRecorder.Generated (gate B i)) ∧
    (star (circuit B l) * circuit B l = 1 ∧ circuit B l * star (circuit B l) = 1) ∧
    ∀ a : ℕ → Bool, ∃ Q, Branch B α φ l a Q ∧
      ∀ i ∈ l, ∀ t, conditional φ Q (reading B α l t i) = if a i then 1 else 0 := by
  refine ⟨fun i _ => (B i).transfer,circuit_unit B l,fun a => ?_⟩
  obtain ⟨Q,p⟩ := f.support l nd a
  exact ⟨Q,p,fun _ hi t => p.actual iso f nd hi t⟩

end
end Physics.JointField

namespace Physics.JointField
open Palomar LocalInteraction
open scoped ContDiff Topology
noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000
variable {n : ℕ} {U : Set (Point n)} {s : Finset (Point n)}

/-- The sites admit smooth local weights on the whole domain. Both
weights and addresses are chosen before any thermal outcomes. -/
structure Windows (U : Set (Point n)) (s : Finset (Point n)) where
  w : ↥s → Point n → ℝ
  smooth : ∀ i, Test U (w i)
  center : ∀ i, w i i.val = 1
  separate : ∀ i j, i ≠ j → Disjoint (tsupport (w i)) (tsupport (w j))

theorem windows (op : IsOpen U) (inside : ∀ x ∈ s, x ∈ U) :
    Nonempty (Windows U s) := by
  classical
  obtain ⟨A,oa,disj⟩ := s.finite_toSet.t2_separation
  have h (i : ↥s) : U ∩ A i.val ∈ 𝓝 i.val :=
    (op.inter (oa _).2).mem_nhds ⟨inside _ i.property,(oa _).1⟩
  choose w sub comp sm _ atOne using
    fun i => exists_contDiff_tsupport_subset (n := ⊤) (h i)
  refine ⟨⟨w,fun i => ⟨sm i,comp i,(sub i).trans Set.inter_subset_left⟩,
    atOne,fun i j ne => ?_⟩⟩
  exact (disj i.property j.property (fun e => ne (Subtype.ext e))).mono
    ((sub i).trans Set.inter_subset_right) ((sub j).trans Set.inter_subset_right)

namespace Windows

variable (W : Windows U s)

def mix (r : ↥s → ℝ) (x : Point n) := ∑ j : ↥s, r j * W.w j x

theorem local_value (r : ↥s → ℝ) (i : ↥s) : W.mix r i.val = r i := by
  have mem : i.val ∈ tsupport (W.w i) :=
    subset_closure (show W.w i i.val ≠ 0 from by rw [W.center]; exact one_ne_zero)
  rw [mix, Finset.sum_eq_single i, W.center, mul_one]
  · intro j _ ne
    have no : i.val ∉ tsupport (W.w j) :=
      Set.disjoint_left.mp (W.separate i j ne.symm) mem
    rw [image_eq_zero_of_notMem_tsupport no,mul_zero]
  · simp

theorem regular (r : ↥s → ℝ) : Test U (W.mix r) := by
  classical
  let f : ↥s → Point n → ℝ := fun i x => r i * W.w i x
  have term (i : ↥s) : Test U (f i) := by
    have h := W.smooth i
    refine ⟨contDiff_const.mul h.1,?_,?_⟩
    · exact HasCompactSupport.mul_left (f := fun _ => r i) h.2.1
    · exact tsupport_mul_subset_right.trans h.2.2
  have aux (l : Finset ↥s) : Test U (∑ i ∈ l, f i) := by
    induction l using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact ⟨contDiff_const,HasCompactSupport.zero,by simp⟩
    | @insert i l fresh ih =>
      rw [Finset.sum_insert fresh]
      have h := term i
      exact ⟨h.1.add ih.1,h.2.1.add ih.2.1,
        (tsupport_add _ _).trans (Set.union_subset h.2.2 ih.2.2)⟩
  have eq : W.mix r = ∑ i, f i := by
    funext x
    simp only [mix,Finset.sum_apply,f]
  rw [eq]
  exact aux _

end Windows

/-- An arbitrary injection is enough. No preferred event labelling is
part of the public law. -/
noncomputable def slot (s : Finset (Point n)) : ↥s ↪ ℕ :=
  (Fintype.equivFin ↥s).toEmbedding.trans Fin.valEmbedding

def wires (s : Finset (Point n)) := Finset.univ.toList.map (slot s)

theorem wires_nd (s : Finset (Point n)) : (wires s).Nodup :=
  (Finset.nodup_toList _).map (slot s).injective

theorem member (i : ↥s) : slot s i ∈ wires s :=
  List.mem_map.mpr ⟨i,by simp,rfl⟩

theorem assign (p : ↥s → Bool) : ∃ a : ℕ → Bool, ∀ i, a (slot s i) = p i := by
  classical
  exact ⟨Function.extend (slot s) p (fun _ => false),fun i =>
    (slot s).injective.extend_apply _ _ i⟩

end
end Physics.JointField

namespace Physics.JointField
open Palomar
noncomputable section
universe u v
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 180000

variable {n : ℕ} {U : Set (Point n)} {s : Finset (Point n)}
  {L : Type u} {G : Type v} {S : Consequence L G} {z : Palomar.Candidate}

abbrev PublicBank := Bank Palomar.fieldAlgebra
abbrev Operator := ↥Palomar.fieldAlgebra

/-- The record of one field branch, after a single circuit common to
every pattern. There is no assignment of bits in this formula. -/
def record (B : PublicBank) (z : Palomar.Candidate) (h : Cal) (b : Temp)
    (s : Finset (Point n)) (Q : Operator) (delay : ℝ) (i : ↥s) :=
  (conditional ((z.2 h).family b) Q
    (reading B (z.2 h).flow (wires s) delay (slot s i))).re

/-- This map transfers commuting records to the amplitudes of one
smooth family of clock histories. The supports are selected before
the outcome. The map is a constructed example of the interface. -/
def preparation (B : PublicBank) (u : Curve) (z : Palomar.Candidate) (h : Cal)
    (b : Temp) (W : Windows U s) (Q : Operator) (delay : ℝ) (x : Point n) :=
  NormalProfiles.scaled u (W.mix (record B z h b s Q delay) x)

def prediction (B : PublicBank) (u : Curve) (z : Palomar.Candidate) (h : Cal)
    (b : Temp) (W : Windows U s) (Q : Operator) (p : ↥s → Bool) : Prop :=
  0 < (((z.2 h).family b) Q).re ∧ IsStarProjection Q ∧
  (∀ r, (z.2 h).flow r Q = Q) ∧
  ∀ d t : ℝ, ∀ i : ↥s,
    NormalProfiles.reading z h (preparation B u z h b W Q d i.val) t =
      if p i then 1 else 0

theorem deterministic {B : PublicBank} {u : Curve} {h : Cal} {b : Temp}
    {W : Windows U s} {Q : Operator} {p q : ↥s → Bool}
    (hp : prediction B u z h b W Q p) (hq : prediction B u z h b W Q q) : p = q := by
  funext i
  have e := (hp.2.2.2 0 0 i).symm.trans (hq.2.2.2 0 0 i)
  cases a : p i <;> cases c : q i <;> simp [a,c] at e ⊢

/-- Every admitted inference system obeys the same public field and
flow equations. This theorem exhibits a single extension inside the full
class of consequence relations. Its extra context is the actual joint
projection, its extra sentence is the whole predicted pattern. -/
theorem full_class :
    ∃ (B : PublicBank) (u : Curve), Isolated B ∧
    ∀ (L : Type u) (G : Type v) (S : Consequence L G) (z : Palomar.Candidate),
    z ∈ Palomar.physicalModels S → ∀ h : Cal, ∀ b : Temp,
    ∀ V ∈ (z.1 h).patches, ∀ s : Finset (Point V.1), ∀ U ⊆ V.2.U,
    IsOpen U → (∀ x ∈ s, x ∈ U) →
    ∃ (W : Windows U s) (T : Consequence (L × (↥s → Bool)) (G × Operator)),
      Palomar.physicalModels T = {z} ∧
      (∀ g l Q p, T.CI ((g,Q),(l,p)) ↔ S.CI (g,l) ∧ prediction B u z h b W Q p) ∧
      (∀ Q d, NormalProfiles.Family h U (preparation B u z h b W Q d)) ∧
      (∀ i ∈ wires s, WeylRecorder.Generated (gate B i)) ∧
      (star (circuit B (wires s)) * circuit B (wires s) = 1 ∧
        circuit B (wires s) * star (circuit B (wires s)) = 1) ∧
      ∀ p : ↥s → Bool, ∃ Q,
        (∃ a, Branch B (z.2 h).flow ((z.2 h).family b) (wires s) a Q) ∧
        prediction B u z h b W Q p ∧
        (∀ g l q, T.CI ((g,Q),(l,q)) ↔ S.CI (g,l) ∧ q = p) := by
  obtain ⟨B,iso,bank⟩ := common.{u,v}
  obtain ⟨u,normal,measure⟩ := NormalProfiles.carrier.{u,v}
  refine ⟨B,u,iso,fun L G S z hz h b V _ s U _ op inside => ?_⟩
  obtain ⟨W⟩ := windows op inside
  obtain ⟨generated,unit,all⟩ := joint iso (bank L G S z hz h b) (wires_nd s)
  let R := prediction B u z h b W
  have realize (p : ↥s → Bool) : ∃ Q,
      (∃ a, Branch B (z.2 h).flow ((z.2 h).family b) (wires s) a Q) ∧ R Q p := by
    obtain ⟨a,match_p⟩ := assign p
    obtain ⟨Q,branch,values⟩ := all a
    refine ⟨Q,⟨a,branch⟩,branch.live,branch.proj,branch.stable,fun d t i => ?_⟩
    rw [preparation,measure L G S z hz h,W.local_value,record,values _ (member i),match_p i]
    cases p i <;> simp
  obtain ⟨Q,_,zero⟩ := realize (fun _ => false)
  obtain ⟨T,hT,ci,_⟩ := InferenceFreedom.any_relation hz R ⟨Q,_,zero⟩
  refine ⟨W,T,hT,ci,fun Q d => ⟨fun _ => normal h _,
    NormalProfiles.smooth u (W.regular (record B z h b s Q d))⟩,
    generated,unit,fun p => ?_⟩
  obtain ⟨P,ok,k⟩ := realize p
  refine ⟨P,ok,k,fun g l q => ?_⟩
  rw [ci]
  exact and_congr_right fun _ => ⟨fun r => deterministic r k,fun e => e.symm ▸ k⟩

/-- Event separation by the full inference class, with every witness
verified against a single public report, an exact normal history for
each parameter and the same nonzero joint projection at both sites.
No family of preparations, availability predicate or detector is a premise. -/
theorem separates :
    ∃ (B : PublicBank) (u : Curve), ∀ (L : Type u) (G : Type v)
    (S : Consequence L G) (z : Palomar.Candidate), z ∈ Palomar.physicalModels S →
    ∀ h : Cal, ∀ b : Temp, ∀ V ∈ (z.1 h).patches,
    ∀ x ∈ V.2.U, ∀ y ∈ V.2.U, x ≠ y →
      ∃ (s : Finset (Point V.1)) (W : Windows V.2.U s)
        (T : Consequence (L × (↥s → Bool)) (G × Operator)) (Q : Operator),
        Palomar.physicalModels T = {z} ∧
        (∃ a, Branch B (z.2 h).flow ((z.2 h).family b) (wires s) a Q) ∧
        (∃ g l p, T.CI ((g,Q),(l,p)) ∧
          ∀ q, T.CI ((g,Q),(l,q)) → q = p) ∧
        ∀ d : ℝ, let F := preparation B u z h b W Q d
          NormalProfiles.Family h V.2.U F ∧
          ∀ r t : ℝ, NormalProfiles.reading z h (F x) r = 1 ∧
            NormalProfiles.reading z h (F y) t = 0 := by
  classical
  obtain ⟨B,u,_,all⟩ := full_class.{u,v}
  refine ⟨B,u,fun L G S z hz h b V hv x hx y hy ne => ?_⟩
  let s : Finset (Point V.1) := {x,y}
  have inside : ∀ i ∈ s, i ∈ V.2.U := by simp [s,hx,hy]
  have op := (LocalGerms.restrictions hz (h := h) hv).1.2.1.1
  obtain ⟨W,T,models,_,fields,_,_,go⟩ :=
    all L G S z hz h b V hv s V.2.U Set.Subset.rfl op inside
  let p (i : ↥s) := decide (i.val = x)
  obtain ⟨Q,a,pred,answers⟩ := go p
  obtain ⟨_,law,_⟩ := Physics.oneLaw.{u,v}
  obtain ⟨g,l,c,d⟩ := ((law L G S z).mp hz).1
  refine ⟨s,W,T,Q,models,a,⟨g,l,p,(answers g l p).mpr ⟨⟨c,d⟩,rfl⟩,
    fun q hq => ((answers g l q).mp hq).2⟩,fun delay => ⟨fields Q delay,fun r t => ?_⟩⟩
  have left := pred.2.2.2 delay r ⟨x,by simp [s]⟩
  have right := pred.2.2.2 delay t ⟨y,by simp [s]⟩
  exact ⟨by simpa [p] using left,by simpa [p,ne.symm] using right⟩

end
end Physics.JointField

namespace Physics.JointField
open Palomar LocalInteraction
open scoped ComplexOrder ContDiff
noncomputable section
universe u v
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 150000
variable {A : Palomar.Algebra} {B : Bank A} {l : List ℕ} {α : FlowFor A}
  {φ : StateFor A} {n : ℕ} {U : Set (Point n)} {s : Finset (Point n)}

/-- A directly testable statistic in the unconditioned state. -/
def difference (φ : StateFor A) (X Y : ↥A) := (φ (star (X-Y) * (X-Y))).re

theorem lower_bound [StarOrderedRing ↥A] {Q D : ↥A} (q : IsStarProjection Q)
    (h : Q * D = Q) : (φ Q).re ≤ (φ (star D * D)).re := by
  have e : star D * Q = Q := by
    simpa only [star_mul,q.isSelfAdjoint.star_eq] using congrArg star h
  have t := star_mul_self_nonneg (D - Q)
  rw [star_sub,q.isSelfAdjoint.star_eq,sub_mul,mul_sub,mul_sub,h,e,
    q.isIdempotentElem.eq,sub_self,sub_zero] at t
  exact Complex.re_le_re (φ.monotone (sub_nonneg.mp t))

theorem different [StarOrderedRing ↥A] (iso : Isolated B) (f : Full B α φ)
    (nd : l.Nodup) {i j : ℕ} (hi : i ∈ l) (hj : j ∈ l) (ne : i ≠ j) (t r : ℝ) :
    0 < difference φ (reading B α l t i) (reading B α l r j) := by
  obtain ⟨Q,p⟩ := f.support l nd (fun k => decide (k = i))
  apply lt_of_lt_of_le p.live
  apply lower_bound p.proj
  rw [mul_sub,reading,reading,(f.fixed i t).2,(f.fixed j r).2,
    copy iso nd,copy iso nd,ite_eq_left hi,ite_eq_left hj,p.copy_bit hi,p.copy_bit hj]
  simp [ne.symm]

theorem reading_commutes (iso : Isolated B) (f : Full B α φ) (i j : ℕ) (t r : ℝ) :
    Commute (reading B α l t i) (reading B α l r j) := by
  have cg (X Y : ↥A) :
      circuit B l * X * star (circuit B l) * (circuit B l * Y * star (circuit B l)) =
        circuit B l * (X * Y) * star (circuit B l) := by
    simp only [mul_assoc]
    rw [← mul_assoc (star (circuit B l)) (circuit B l), (circuit_unit B l).1,one_mul]
  rw [reading,reading,(f.fixed i t).2,(f.fixed j r).2]
  exact (cg _ _).trans (by rw [(iso.simultaneous i j).eq,← cg])

/-- One smooth operator field on the original patch, independent of
outcome. At the sites these are copies of actual occupation projections. -/
def observable (B : Bank A) (α : FlowFor A) (W : Windows U s) (t : ℝ) (x : Point n) :=
  ∑ i : ↥s, W.w i x • reading B α (wires s) t (slot s i)

theorem at_site (W : Windows U s) (t : ℝ) (i : ↥s) :
    observable B α W t i.val = reading B α (wires s) t (slot s i) := by
  have mem : i.val ∈ tsupport (W.w i) :=
    subset_closure (show W.w i i.val ≠ 0 by rw [W.center]; exact one_ne_zero)
  rw [observable,Finset.sum_eq_single i,W.center,one_smul]
  · intro j _ ne
    have no : i.val ∉ tsupport (W.w j) :=
      Set.disjoint_left.mp (W.separate i j ne.symm) mem
    rw [image_eq_zero_of_notMem_tsupport no,zero_smul]
  · simp

theorem smooth_observable (B : Bank A) (α : FlowFor A) (W : Windows U s) (t : ℝ) :
    Test U (observable B α W t) := by
  classical
  let _ : IsBoundedSMul ℝ ↥A := IsBoundedSMul.of_norm_smul_le fun r x => (norm_smul r (x : Operators)).le
  let Y i := reading B α (wires s) t (slot s i)
  let f : ↥s → Point n → ↥A := fun i x => W.w i x • Y i
  have term (i : ↥s) : Test U (f i) := by
    have h := W.smooth i
    exact ⟨h.1.smul contDiff_const,h.2.1.smul_right (f' := fun _ => Y i),
      (tsupport_smul_subset_left _ _).trans h.2.2⟩
  have aux (l : Finset ↥s) : Test U (∑ i ∈ l, f i) := by
    induction l using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact ⟨contDiff_const,HasCompactSupport.zero,by simp⟩
    | @insert i l fresh ih =>
      rw [Finset.sum_insert fresh]
      have h := term i
      exact ⟨h.1.add ih.1,h.2.1.add ih.2.1,
        (tsupport_add _ _).trans (Set.union_subset h.2.2 ih.2.2)⟩
  have eq : observable B α W t = ∑ i, f i := by
    funext x
    simp only [observable,Finset.sum_apply,f,Y]
  rw [eq]
  exact aux _

theorem self_adjoint (f : Full B α φ) (W : Windows U s) (t : ℝ) (x : Point n) :
    star (observable B α W t x) = observable B α W t x := by
  unfold observable
  refine (star_sum Finset.univ (fun i : ↥s =>
    W.w i x • reading B α (wires s) t (slot s i))).trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  have sa := (B (slot s i)).second.proj.isSelfAdjoint.star_eq
  rw [star_smul,star_trivial,reading,(f.fixed _ _).2,star_mul,star_mul,star_star]
  rw [target,sa,mul_assoc]

theorem commuting (iso : Isolated B) (f : Full B α φ) (W : Windows U s)
    (t r : ℝ) (x y : Point n) :
    Commute (observable B α W t x) (observable B α W r y) := by
  unfold observable
  exact Commute.sum_left _ _ _ fun i _ =>
    Commute.sum_right _ _ _ fun j _ =>
      ((reading_commutes iso f _ _ t r).smul_left _).smul_right _

/-- No postselection in the statistic. A positive branch supplies a
strict lower bound for the unconditional mean square difference. One
field works for all pairs in an arbitrary finite sample simultaneously.
This quantifies over all windows with the stated locality properties. -/
theorem unconditioned :
    ∃ B : PublicBank, ∀ (L : Type u) (G : Type v)
      (S : Consequence L G) (z : Palomar.Candidate), z ∈ Palomar.physicalModels S →
      ∀ h : Cal, ∀ b : Temp, ∀ V ∈ (z.1 h).patches, ∀ s : Finset (Point V.1),
      (∀ x ∈ s, x ∈ V.2.U) →
        Nonempty (Windows V.2.U s) ∧ ∀ W : Windows V.2.U s,
        let R := observable B (z.2 h).flow W
        (∀ t, Test V.2.U (R t)) ∧
        (∀ t x, star (R t x) = R t x) ∧
        (∀ t r x y, Commute (R t x) (R r y)) ∧
        ∀ i j : ↥s, ∀ t r, i ≠ j ↔
          0 < difference ((z.2 h).family b) (R t i.val) (R r j.val) := by
  obtain ⟨B,iso,live⟩ := common.{u,v}
  refine ⟨B,fun L G S z hz h b V hv s inside => ?_⟩
  have f := live L G S z hz h b
  have op := (LocalGerms.restrictions hz (h := h) hv).1.2.1.1
  let _ : StarOrderedRing ↥Palomar.fieldAlgebra := by
    rw [Palomar.fieldAlgebra_eq]
    infer_instance
  refine ⟨windows op inside,fun W => ⟨smooth_observable B _ W,self_adjoint f W,
    commuting iso f W,fun i j t r => ?_⟩⟩
  rw [at_site,at_site]
  refine ⟨fun ne => different iso f (wires_nd s) (member i) (member j)
    ((slot s).injective.ne ne) t r,?_⟩
  rintro pos rfl
  simp [difference,reading,(f.fixed _ _).2] at pos

end
end Physics.JointField

namespace Physics.JointField
open Palomar LocalInteraction
noncomputable section
universe u v
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

/-- The sentence is about the public expectation of an operator.
The inference receives two operators, never spacetime coordinates,
region labels, the intended answer, or even the identity of the patch. -/
def comparison (φ : StateFor Palomar.fieldAlgebra) (p : Operator × Operator)
    (yes : Bool) : Prop := yes = true ↔ 0 < difference φ p.1 p.2

/-- One truthful consequence relation is fixed before the geometry and
events. Any smooth compactly supported commuting family can be tested.
No joint outcome or field preparation is supplied as a premise. -/
theorem all_inferences {L : Type u} {G : Type v} {S : Consequence L G}
    {z : Palomar.Candidate} (hz : z ∈ Palomar.physicalModels S) (h : Cal) (b : Temp) :
    ∃ T : Consequence (L × Bool) (G × (Operator × Operator)),
      Palomar.physicalModels T = {z} ∧
      (∀ g l X Y ans, T.CI ((g,X,Y),(l,ans)) ↔
        S.CI (g,l) ∧ comparison ((z.2 h).family b) (X,Y) ans) ∧
      (∀ V ∈ (z.1 h).patches, ∀ s : Finset (Point V.1), (∀ x ∈ s, x ∈ V.2.U) →
        ∃ R : Point V.1 → Operator, Test V.2.U R ∧
          (∀ x, star (R x) = R x) ∧ (∀ x y, Commute (R x) (R y)) ∧
          ∀ x ∈ s, ∀ y ∈ s, ∀ g l, S.CI (g,l) → ∀ ans,
            T.CI ((g,R x,R y),(l,ans)) ↔ (ans = true ↔ x ≠ y)) ∧
      ∀ V ∈ (z.1 h).patches, ∀ x ∈ V.2.U, ∀ y ∈ V.2.U,
        (x ≠ y ↔ ∃ R : Point V.1 → Operator, Test V.2.U R ∧
          (∀ i, star (R i) = R i) ∧ (∀ i j, Commute (R i) (R j)) ∧
          ∃ g l, T.CI ((g,R x,R y),(l,true))) := by
  classical
  let φ := (z.2 h).family b
  have eq : ∀ X, ¬ 0 < difference φ X X := by simp [difference]
  have available : ∃ p q, comparison φ p q :=
    ⟨(0,0),false,iff_of_false (by decide) (eq _)⟩
  obtain ⟨T,model,ci,_⟩ := InferenceFreedom.any_relation hz (comparison φ) available
  refine ⟨T,model,fun g l X Y ans => ci g l (X,Y) ans,?_⟩
  suffices finite : ∀ V ∈ (z.1 h).patches, ∀ s : Finset (Point V.1),
      (∀ x ∈ s, x ∈ V.2.U) → ∃ R : Point V.1 → Operator, Test V.2.U R ∧
        (∀ x, star (R x) = R x) ∧ (∀ x y, Commute (R x) (R y)) ∧
        ∀ x ∈ s, ∀ y ∈ s, ∀ g l, S.CI (g,l) → ∀ ans,
          T.CI ((g,R x,R y),(l,ans)) ↔ (ans = true ↔ x ≠ y) by
    refine ⟨finite,fun V hv x hx y hy => ⟨fun ne => ?_,?_⟩⟩
    · obtain ⟨R,test,sa,c,agree⟩ := finite V hv {x,y} (by simp [hx,hy])
      obtain ⟨_,law,_⟩ := Physics.oneLaw.{u,v}
      obtain ⟨g,l,hg,hl⟩ := ((law L G S z).mp hz).1
      exact ⟨R,test,sa,c,g,l,(agree x (by simp) y (by simp) g l ⟨hg,hl⟩ true).mpr
        (iff_of_true rfl ne)⟩
    · rintro ⟨R,_,_,_,g,l,yes⟩ rfl
      exact eq _ (((ci g l _ _).mp yes).2.mp rfl)
  intro V hv s inside
  obtain ⟨B,k⟩ := unconditioned.{u,v}
  obtain ⟨⟨W⟩,ok⟩ := k L G S z hz h b V hv s inside
  obtain ⟨smooth,sa,com,diff⟩ := ok W
  refine ⟨observable B (z.2 h).flow W 0,smooth 0,sa 0,com 0 0,?_⟩
  intro x hx y hy g l evidence ans
  have rel := diff ⟨x,hx⟩ ⟨y,hy⟩ 0 0
  rw [ci, and_iff_right evidence,comparison]
  exact iff_congr Iff.rfl (rel.symm.trans (not_congr Subtype.ext_iff))

end
end Physics.JointField
