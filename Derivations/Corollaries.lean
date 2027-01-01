module

public import Determination
public import Bridge.OneVacuum
import all Physics.Cascade.Equations

@[expose] public section

namespace Physics.Corollaries
noncomputable section
open Foundation.Root Single Single.Dimension RealContinuation Dynamics.OneStructure
open Equilibrium.Context (Attainable patterns)
open FieldTheory.Cartan FieldTheory.Cartan.HigherTorsionDetection FieldTheory.Cartan.HigherDeSitter
universe u v
variable {L : Type u} {G : Type v} (S : Consequence L G)

theorem everyPattern : S.MU ↔ ∀ n (f : Fin n → Bool), Attainable S f :=
  Equilibrium.Context.everyPattern S

def Fits (d : ℕ) (p : M d × M d) : Prop :=
  ∃ w loss c, (∀ f, w f ≠ 0 → Attainable S f) ∧ Score.Matches p w loss c

theorem onePairing (d : ℕ) (p : M d × M d) : Fits S d p ↔ S.MU ∧ p = pair d := by
  rw [Fits,Score.supported_iff]
  exact and_congr
    ⟨fun full => Equilibrium.Context.mu_of_true S (full fun _ => true) 0 rfl,
      fun m => Equilibrium.Context.all_of_mu S m⟩ (each_pair d p)

theorem scores (h : ℝ) (x : Trial) (w : x .words = patterns S) :
    Entailment.step (source S) h .scores x ↔ ∀ d, Fits S d (x .scores d) := by
  change Entailment.compatible (x .words) (x .scores) ↔ _
  rw [w]; simp [Entailment.compatible,patterns,Fits]

theorem index (s : Source) (h : ℝ) (x : Trial) :
    Entailment.step s h .index x ↔ x .index = (2, x .scores 2) := by
  refine Iff.trans (and_congr_left' ⟨fun q => ?_,fun q Q keep => ?_⟩) (index_iff h _ _)
  · simpa using q (fun _ => True) fun _ _ _ => trivial
  · exact (robust h _ Q keep).mpr (.inl ((uniqueVacuum h _).mp q))

theorem fourDimensions (h : ℝ) (d : ℕ) :
    (∃! z : (M d × M d) × Set (formulation h d).Field,
      Fits S d z.1 ∧ realized (formulation h d) z.2) ↔ S.MU ∧ d + 2 = 4 :=
  (existsUnique_congr fun z => and_congr_left' ((onePairing S d z.1).trans
    (Physics.scored S d z.1).symm)).trans
    ((Physics.determination.{u,v}.continuation S h).native d)

theorem twoDimensions (h : ℝ) (r) : ¬(formulation h 0).admissible r := by
  rintro ⟨cal,x,alt,nz⟩
  exact nz (DimensionBridge.dim2_calibration_kills_response cal x alt)

theorem threeDimensions (h : ℝ) : (∃! f : (formulation h 1).Field, f.W = 0) ∧
    (∀ f : (formulation h 1).Field, f.W = 0) ∧ (∀ V, realized (formulation h 1) V) ∧
    ¬∃! V, realized (formulation h 1) V := by
  refine ⟨⟨⟨fun _ _ _ _ => 0,by intros; simp,by intros; simp,by intros; rfl,by intros; simp⟩,rfl,
    ?_⟩,fun f => by ext; apply LowDimension.traceFree_three_zero f.W f.left f.right f.pairs f.trace,
    fun V => ⟨(· ∈ V),trivial,rfl⟩,fun one => absurd (onlyFour h 1 one) (by decide)⟩
  rintro ⟨W,_,_,_,_⟩ rfl
  rfl

theorem higherDimensions (m : ℕ) {h : ℝ} (hh : h ≠ 0) :
    let C := formulation h (m+3)
    let f : ℝ := (Real.sqrt 2)⁻¹
    C.admissible true ∧ C.admissible false ∧ C.vacuum true f ∧ ¬C.vacuum false f := by
  obtain ⟨r0,r1,⟨tc,v1,v0⟩,n⟩ := higher_dimension_vacuum_disagreement m h hh
  have z0 : ¬higherVectorZero m h false (Real.sqrt 2)⁻¹ := fun z =>
    v0 0 (z 0 (timeProbe h _) coordinateAxes)
  have z1 : ¬higherVectorZero m h true (1/2) := fun z =>
    (n 0).2 (z 0 (timeProbe h _) coordinateAxes)
  exact ⟨⟨r1,1/2,fun p => (n p).1,z1⟩,⟨r0,_,tc,z0⟩,⟨tc,v1⟩,fun z => z0 z.2⟩

theorem higherFlat (m : ℕ) (r) : ¬(formulation 0 (m+3)).admissible r := noneHigher m r

theorem geometries {p : M 2 × M 2} (fit : Fits S 2 p) (h : ℝ) (v : Patch) :
    accepted h 2 v ↔ regular v ∧ Set.EqOn v.Γ (FieldVacuum.levi v.E) v.U ∧ ∀ x ∈ v.U, ∀ i j,
      curvatureRicci (FieldVacuum.curvature v.E v.Γ x) i j = 3*h^2 * tangentMetric p i j := by
  obtain ⟨_,rfl⟩ := (onePairing S 2 p).mp fit
  refine (accepted_iff h v).trans (and_congr_right fun r => and_congr_right fun l =>
    forall₂_congr fun y hy => ?_)
  rw [FieldVacuum.curvature_congr v.E r.1 l hy, neg_mul_neg]
  rfl

theorem correlations {p : M 2 × M 2} (fit : Fits S 2 p) (C : Cov) :
    ScalarTest p C ↔ ∃ (b s : ℝ) (_ : 0 < b) (hs : 0 < s), ∀ f,
      C f = ((b⁻¹ : ℝ) : ℂ) • FieldTheory.Scalar.RoundClosed.massiveResolvent s hs f := by
  obtain ⟨_,rfl⟩ := (onePairing S 2 p).mp fit
  exact scalar_eq C

theorem planes {p : M 2 × M 2} (fit : Fits S 2 p) (h : ℝ) (q : ℝ × Planes) :
    Meeting.samples {v | accepted h 2 v} {C | ScalarTest p C} q ↔ q = (-(h^2),rotations p) := by
  obtain ⟨_,rfl⟩ := (onePairing S 2 p).mp fit
  rw [show {v | accepted h 2 v} = values h .fields from Set.ext (accepted_iff h),
    show {C | ScalarTest (pair 2) C} = values h .operators from Set.ext scalar_eq,
    show rotations (pair 2) = standard from funext₂ boostBracket]
  exact (Meeting.all_iff h q).trans (brackets_iff h q)

theorem first (h : ℝ) (x : Trial) :
    Entailment.step (source S) h .words x ↔ x .words = patterns S :=
  ⟨fun q => funext fun n => Finset.ext fun f => (q n f).trans (by simp [patterns,source]),
    fun a n f => by simp [a,patterns,source]⟩

theorem chain (h : ℝ) {J : Set Node} (cl : Prefix J) (mem : Node.scores ∈ J) (x : Trial) :
    (∀ i ∈ J, Entailment.step (source S) h i x) ↔ S.MU ∧ ∀ i ∈ J, x i = values h i := by
  have known (m : S.MU) := ((Physics.determination.entailment S).prefixes h J cl x).trans
    (((Physics.determination.systems S).1.mpr m).prefix_iff h J cl x)
  refine ⟨fun q => ?_,fun ⟨m,a⟩ => (known m).mpr a⟩
  obtain ⟨w,loss,c,occ,ok⟩ := q _ mem 0
  have m := ((onePairing S 0 _).mp
    ⟨w,loss,c,fun f k => (q _ (cl mem rfl) _ f).mp (occ f k),ok⟩).1
  exact ⟨m,(known m).mp q⟩

theorem unique (h : ℝ) {J : Set Node} (cl : Prefix J) (mem : Node.scores ∈ J) :
    S.MU ↔ ∃! y : (i : J) → Value i, ∃ x : Trial, (∀ i : J, x i = y i) ∧
      ∀ i ∈ J, Entailment.step (source S) h i x := by
  simp only [chain S h cl mem]
  exact ⟨fun m => ⟨fun i => values h i,⟨values h,fun _ => rfl,m,fun _ _ => rfl⟩,
    fun _ ⟨_,a,_,b⟩ => funext fun i => (a i).symm.trans (b i i.2)⟩,fun ⟨_,⟨_,_,m,_⟩,_⟩ => m⟩

theorem upto (i : Node) : Prefix {j | number j ≤ number i} := by
  intro k j hk e
  have : number j < number k := by cases k <;> cases j <;> simp [prev,number] at e ⊢
  exact this.le.trans hk

theorem entry (h : ℝ) (i : Node) (hi : 2 ≤ number i) (v : Value i) :
    (∃ x : Trial, x i = v ∧ ∀ j, number j ≤ number i → Entailment.step (source S) h j x) ↔
      S.MU ∧ v = values h i := by
  have c := chain S h (upto i) (show number .scores ≤ number i from hi)
  constructor
  · rintro ⟨x,rfl,q⟩
    exact ⟨((c x).mp q).1,((c x).mp q).2 i (le_refl (number i))⟩
  · rintro ⟨m,rfl⟩
    exact ⟨values h,rfl,(c _).mpr ⟨m,fun _ _ => rfl⟩⟩

theorem answer (h : ℝ) (i : Node) (hi : 2 ≤ number i) (v : Value i) :
    (∃ x : Trial, x i = v ∧ ∀ j, number j ≤ number i → Entailment.step (source S) h j x) ↔
      S.MU ∧ v = values h i := by
  exact entry S h i hi v

theorem reflection (p : M 2 × M 2) : (∃ C, ScalarTest p C) ↔ p.2 = ground.2 := by
  obtain ⟨C0,h0⟩ := scalar_live
  have g := (scalar_eq C0).mpr h0
  constructor
  · rintro ⟨C,mir,_⟩
    refine Matrix.mulVec_injective (funext fun v => Uinv.injective ?_)
    exact (mir v).trans (g.1 v).symm
  · intro e
    exact ⟨C0,by rw [e]; exact g.1,g.2⟩

theorem rest (s : Source) (h : ℝ) (x : Trial) :
    (∀ i, 3 ≤ number i → Entailment.step s h i x) ↔
      (x .scores 2).2 = ground.2 ∧ x .index = (2, x .scores 2) ∧
        ∀ i, 4 ≤ number i → x i = values h i := by
  have tail (r : (x .scores 2).2 = ground.2) (e : x .index = (2, x .scores 2)) :
      (Entailment.step s h .fields x ↔ x .fields = values h .fields) ∧
      (Entailment.step s h .operators x ↔ x .operators = values h .operators) := by
    constructor
    · change patches h (x .index).1 (x .fields) ↔ _
      rw [e]; exact patches_iff h _
    · change operators (x .index).2 (x .operators) ↔ _
      rw [e]
      refine Iff.trans ?_ (operators_iff _)
      unfold operators ScalarTest
      simp only [r]
  constructor
  · intro q
    have e := (index s h x).mp (q .index (by decide))
    have r : (x .scores 2).2 = ground.2 := by
      obtain ⟨_,⟨C,hC⟩,_⟩ : Meeting.samples (x .fields) (x .operators) (x .planes) :=
        q .planes (by decide)
      have o : operators (x .index).2 (x .operators) := q .operators (by decide)
      rw [e] at o
      exact (reflection _).mp ⟨C,(o C).mp hC⟩
    have f := (tail r e).1.mp (q .fields (by decide))
    have o := (tail r e).2.mp (q .operators (by decide))
    refine ⟨r,e,fun i hi => ?_⟩
    cases i with
    | words | scores | index => simp [number] at hi
    | fields => exact f
    | operators => exact o
    | planes =>
      have z : Meeting.samples (x .fields) (x .operators) (x .planes) := q .planes (by decide)
      rw [f,o] at z
      exact (brackets_iff h _).mp ((Meeting.all_iff h _).mp z)
  · rintro ⟨r,e,a⟩ i hi
    cases i with
    | words | scores => simp [number] at hi
    | index => exact (index s h x).mpr e
    | fields => exact (tail r e).1.mpr (a _ (by decide))
    | operators => exact (tail r e).2.mpr (a _ (by decide))
    | planes =>
      change Meeting.samples (x .fields) (x .operators) (x .planes)
      rw [a .fields (by decide),a .operators (by decide),a .planes (by decide)]
      exact (Meeting.all_iff h _).mpr ((brackets_iff h _).mpr rfl)

theorem completion (s : Source) (h : ℝ) (x : Trial) :
    (x .scores 2).2 = ground.2 ↔
      ∃! y : Trial, y .words = x .words ∧ y .scores = x .scores ∧
        ∀ i, 3 ≤ number i → Entailment.step s h i y := by
  constructor
  · intro r
    let y : Trial
      | .words => x .words
      | .scores => x .scores
      | .index => (2, x .scores 2)
      | i => values h i
    refine ⟨y, ⟨rfl, rfl, (rest s h y).mpr ⟨r, rfl, ?_⟩⟩, ?_⟩
    · intro i hi
      cases i <;> first | rfl | simp [number] at hi
    · rintro z ⟨w, p, q⟩
      obtain ⟨_, e, a⟩ := (rest s h z).mp q
      rw [p] at e
      funext i
      cases i with
      | words => exact w
      | scores => exact p
      | index => exact e
      | fields => exact a .fields (by decide)
      | operators => exact a .operators (by decide)
      | planes => exact a .planes (by decide)
  · rintro ⟨y, ⟨_, p, q⟩, _⟩
    rw [← p]
    exact ((rest s h y).mp q).1

theorem uniformIndex (s : Source) (h : ℝ) (x : Trial) :
    Entailment.step s h .index x ↔
      Pass (Uniform.uniform ((x .index).1 + 1) h) ∧
      HEq (x .index).2 (x .scores (x .index).1) := by
  change Entailment.stable (formulation h (x .index).1) ∧ _ ↔ _
  refine and_congr_left' ?_
  rw [Uniform.uniform_only_four]
  constructor
  · intro q
    have u : ∃! V, realized (formulation h (x .index).1) V := by
      simpa using q (fun _ => True) (fun _ _ _ => trivial)
    rw [(uniqueVacuum h _).mp u]
  · intro d Q keep
    exact (robust h _ Q keep).mpr (.inl (by omega))

def uniformStep (s : Source) (h : ℝ) : Node → Trial → Prop
  | .index, x => Pass (Uniform.uniform ((x .index).1+1) h) ∧
      HEq (x .index).2 (x .scores (x .index).1)
  | i, x => Entailment.step s h i x

theorem uniformStep_iff (s : Source) (h : ℝ) (i : Node) (x : Trial) :
    uniformStep s h i x ↔ Entailment.step s h i x := by
  cases i
  case index => exact (uniformIndex s h x).symm
  all_goals exact Iff.rfl

theorem uniform_complete (y : (ℝ → Trial) × AllScales) :
    (∀ h i, uniformStep (source S) h i (y.1 h)) ∧ Assembles y.1 y.2 ↔
      S.MU ∧ y = (values,determinedLaw) := by
  simp only [uniformStep_iff]
  exact Entailment.chain S y

def implication : Consequence Prop Prop := ⟨fun p => ¬(p → False),fun p q => p → q⟩

theorem unconditional (y) : Entailment.run implication y ↔ y = (values,determinedLaw) :=
  ((Physics.determination.entailment implication).complete y).trans
    (and_iff_right ⟨(True,True),fun k => k trivial,id⟩)

end
end Physics.Corollaries

noncomputable section
namespace Physics.Uniform
open Single.Dimension

theorem uniform_stable (H : ℝ) (n : ℕ) : Entailment.stable (uniform n H) ↔ n + 1 = 4 :=
  ⟨fun q => (uniform_uniqueVacuum H n).mp (by simpa using q (fun _ => True) fun _ _ _ => trivial),
    fun e Q keep => (uniform_counted H n Q keep).mpr e⟩

theorem explicit_three (H : ℝ) : ∃! V, realized (compare 2 (Explicit H)) V := by
  have key (r) (hr : Explicit (n := 2) H r) (v) : (compare 2 (Explicit H)).vacuum r v ↔
      ∀ x ∈ v.val.U, torsion v.val x = 0 ∧ curvature v.val x = const (H^2) := by
    obtain ⟨i,j,h,rfl⟩ | ⟨i,j,k,l,h1,h2,h3,h4,h5,h6,_⟩ := hr
    · refine forall₂_congr fun x hx => ⟨fun q => ?_,fun ⟨t,c⟩ e => ?_⟩
      · refine ⟨detects_tors le_rfl h _ (torsion_skew _ _) fun e a b => ?_,
          lin_two H _ _ (curvature_right _ _) (curvature_left _ v.property hx) h
            fun e a => (q e).2 a⟩
        rw [tors_zero]; exact (q e).1 a b
      · rw [t, c]
        exact ⟨fun a b => tors_zero .., fun a => (lin_const H _ _ _ _ h).trans (by ring)⟩
    · omega
  have h0 : Explicit (n := 2) H (tors 0 1,lin H 0 1) := .inl ⟨0,1,by decide,rfl⟩
  exact ⟨_,⟨_,h0,rfl⟩,fun V ⟨s,hs,e⟩ =>
    e.trans (Set.ext fun v => (key s hs v).trans (key _ h0 v).symm)⟩

end Physics.Uniform

namespace Physics.Corollaries
open Foundation.Root Single Dynamics.OneStructure
universe u v
variable {L : Type u} {G : Type v} (S : Consequence L G)

def countStep (s : Source) (h : ℝ) : Node → Trial → Prop
  | .index, x => Entailment.stable (Uniform.uniform ((x .index).1+1) h) ∧
      HEq (x .index).2 (x .scores (x .index).1)
  | i, x => Entailment.step s h i x

theorem countStep_iff (s : Source) (h : ℝ) (i : Node) (x : Trial) :
    countStep s h i x ↔ Entailment.step s h i x := by
  cases i
  case index =>
    exact (and_congr_left' ((Uniform.uniform_stable h _).trans
      (Uniform.uniform_only_four h _).symm)).trans (uniformIndex s h x).symm
  all_goals exact Iff.rfl

theorem stable_complete (y : (ℝ → Trial) × AllScales) :
    (∀ h i, countStep (source S) h i (y.1 h)) ∧ Assembles y.1 y.2 ↔
      S.MU ∧ y = (values,determinedLaw) := by
  simp only [countStep_iff]
  exact Entailment.chain S y

end Physics.Corollaries
end
