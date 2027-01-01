module

public import Determination
public import Derivations.FourDimensions
import all Physics.Cascade.Equations

@[expose] public section

/-! The six entries of `Entailment.step`. For every inference system S,
`first` characterizes the patterns in entry 1. For i from 2 to 6, `entry`
shows that the first i entries exist exactly when S has a consistent
inference and gives their unique values. The theorem `completion`
characterizes the first two entries that admit a completion. -/
namespace Physics.Corollaries
noncomputable section
open Foundation.Root Single Single.Dimension RealContinuation Dynamics.OneStructure
open Equilibrium.Context (Attainable patterns)
open FieldTheory.Cartan FieldTheory.Cartan.HigherTorsionDetection FieldTheory.Cartan.HigherDeSitter
universe u v
variable {L : Type u} {G : Type v} (S : Consequence L G)

/-! ## The six corollaries -/

/-- 1. S has a consistent inference exactly when every finite pattern of yes/no answers occurs. A
question may answer yes only at consistent inferences. -/
theorem everyPattern : S.MU ↔ ∀ n (f : Fin n → Bool), Attainable S f :=
  Equilibrium.Context.everyPattern S

/-- Read off a witness from the all-yes test of width one. -/
theorem everyPattern_direct : S.MU ↔ ∀ n (f : Fin n → Bool), Attainable S f := by
  refine ⟨fun m _ f => Equilibrium.Context.all_of_mu_direct S m f, fun all => ?_⟩
  obtain ⟨g,l,T,sound,bits⟩ := all 1 fun _ => true
  exact ⟨(g,l),sound 0 g l ((bits 0).mp rfl)⟩

/-- Entry 2 at width d + 3: the pairing and reflection p match the scores of some loss after some
shift, with weight only on patterns that occur in S. See `scores`. -/
def Fits (d : ℕ) (p : M d × M d) : Prop :=
  ∃ w loss c, (∀ f, w f ≠ 0 → Attainable S f) ∧ Score.Matches p w loss c

/-- 2. At every width from three, a pairing and a reflection fit exactly when S has a consistent
inference and they are the identity matrix and x ↦ x − 2·mean(x). -/
theorem onePairing (d : ℕ) (p : M d × M d) : Fits S d p ↔ S.MU ∧ p = pair d := by
  rw [Fits,Score.supported_iff]
  exact and_congr
    ⟨fun full => Equilibrium.Context.mu_of_true S (full fun _ => true) 0 rfl,
      fun m => Equilibrium.Context.all_of_mu S m⟩ (each_pair d p)

/-- Recover the pairing from the score clause of the determination theorem. -/
theorem onePairing_of_determination (d : ℕ) (p : M d × M d) : Fits S d p ↔ S.MU ∧ p = pair d := by
  have scores {w loss c} := Physics.determination.{0,0}.score p w loss c
  constructor
  · rintro ⟨w,loss,c,mem,ok⟩
    obtain ⟨hw,_,_,q⟩ := scores.mp ok
    obtain ⟨g,l,T,sound,bits⟩ := mem (fun _ => true) (by rw [hw]; positivity)
    exact ⟨⟨(g,l),sound 0 g l ((bits 0).mp rfl)⟩,(each_pair_of_readings d p).mp q⟩
  · rintro ⟨m,e⟩
    exact ⟨_,fun t => t^2,_,fun f _ => (everyPattern_direct S).mp m _ f,
      scores.mpr ⟨fun _ => rfl,fun t => by ring,rfl,(each_pair_of_readings d p).mpr e⟩⟩

/-- `Fits` is what entry 2 says when entry 1 holds the patterns of S. -/
theorem scores (h : ℝ) (x : Trial) (w : x .words = patterns S) :
    Entailment.step (source S) h .scores x ↔ ∀ d, Fits S d (x .scores d) := by
  change Entailment.compatible (x .words) (x .scores) ↔ _
  rw [w]; simp [Entailment.compatible,patterns,Fits]

/-- Entry 3 for any source of patterns and any table. It is dimension 2 + 2 with the pair of entry 2
at five labels. The vacuum comparison fixes the dimension. -/
theorem index (s : Source) (h : ℝ) (x : Trial) :
    Entailment.step s h .index x ↔ x .index = (2, x .scores 2) := by
  refine Iff.trans (and_congr_left' ⟨fun q => ?_,fun q Q keep => ?_⟩) (index_iff h _ _)
  · simpa using q (fun _ => True) fun _ _ _ => trivial
  · exact (robust h _ Q keep).mpr (.inl ((uniqueVacuum h _).mp q))

/-- 3. In dimension D = d + 2 a fitting pair and a set of vacuum fields exist together in exactly
one way precisely when S has a consistent inference and D = 4. -/
theorem fourDimensions (h : ℝ) (d : ℕ) :
    (∃! z : (M d × M d) × Set (formulation h d).Field,
      Fits S d z.1 ∧ realized (formulation h d) z.2) ↔ S.MU ∧ d + 2 = 4 :=
  (existsUnique_congr fun z => and_congr_left' ((onePairing S d z.1).trans
    (Physics.scored S d z.1).symm)).trans
    ((Physics.determination.{u,v}.continuation S h).native d)

/-- Combine the systems and continuation clauses of determination. -/
theorem fourDimensions_of_determination (h : ℝ) (d : ℕ) :
    (∃! z : (M d × M d) × Set (formulation h d).Field,
      Fits S d z.1 ∧ realized (formulation h d) z.2) ↔ S.MU ∧ d + 2 = 4 :=
  (existsUnique_congr fun z => and_congr_left' ((onePairing_of_determination S d z.1).trans
    ((Physics.determination.{u,v}.systems S).2.2 d z.1).symm)).trans
    ((Physics.determination.{u,v}.continuation S h).native d)

/-- Two dimensions allow no vacuum equation. -/
theorem twoDimensions (h : ℝ) (r) : ¬(formulation h 0).admissible r := by
  rintro ⟨cal,x,alt,nz⟩
  exact nz (DimensionBridge.dim2_calibration_kills_response cal x alt)

/-- In three dimensions there is exactly one field, zero. Every set of fields is a vacuum set, the
empty set and the full set among them, so the vacuum set is not unique. -/
theorem threeDimensions (h : ℝ) : (∃! f : (formulation h 1).Field, f.W = 0) ∧
    (∀ f : (formulation h 1).Field, f.W = 0) ∧ (∀ V, realized (formulation h 1) V) ∧
    ¬∃! V, realized (formulation h 1) V := by
  refine ⟨⟨⟨fun _ _ _ _ => 0,by intros; simp,by intros; simp,by intros; rfl,by intros; simp⟩,rfl,
    ?_⟩,fun f => by ext; apply LowDimension.traceFree_three_zero f.W f.left f.right f.pairs f.trace,
    fun V => ⟨(· ∈ V),trivial,rfl⟩,fun one => absurd (onlyFour h 1 one) (by decide)⟩
  rintro ⟨W,_,_,_,_⟩ rfl
  rfl

/-- In dimension m + 5 at h ≠ 0, two allowed vacuum equations disagree about one smooth field, the
de Sitter frame scaled by 1/√2. It solves the first and not the second. -/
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

/-- In dimension m + 5 at h = 0, neither equation is allowed. -/
theorem higherFlat (m : ℕ) (r) : ¬(formulation 0 (m+3)).admissible r := noneHigher m r

/-- 4. With the pairing p of S, the local vacuum geometries at scale h, which make up entry 4, are
exactly the regular fields with the Levi-Civita connection and Ricci tensor 3h² times the metric of
p. That metric is the Lorentz metric by `Continuation.tangent`. The left side does not mention p. -/
theorem geometries {p : M 2 × M 2} (fit : Fits S 2 p) (h : ℝ) (v : Patch) :
    accepted h 2 v ↔ regular v ∧ Set.EqOn v.Γ (FieldVacuum.levi v.E) v.U ∧ ∀ x ∈ v.U, ∀ i j,
      curvatureRicci (FieldVacuum.curvature v.E v.Γ x) i j = 3*h^2 * tangentMetric p i j := by
  obtain ⟨_,rfl⟩ := (onePairing S 2 p).mp fit
  refine (accepted_iff h v).trans (and_congr_right fun r => and_congr_right fun l =>
    forall₂_congr fun y hy => ?_)
  rw [FieldVacuum.curvature_congr v.E r.1 l hy, neg_mul_neg]
  rfl

/-- 5. Take correlations on the unit four-sphere with inverse a polynomial in −Δ, positive on every
mode. The ones nontrivially reflection positive for p are exactly b⁻¹(−Δ + s)⁻¹ with b, s > 0. -/
theorem correlations {p : M 2 × M 2} (fit : Fits S 2 p) (C : Cov) :
    ScalarTest p C ↔ ∃ (b s : ℝ) (_ : 0 < b) (hs : 0 < s), ∀ f,
      C f = ((b⁻¹ : ℝ) : ℂ) • FieldTheory.Scalar.RoundClosed.massiveResolvent s hs f := by
  obtain ⟨_,rfl⟩ := (onePairing S 2 p).mp fit
  exact scalar_eq C

/-- 6. All these geometries and correlations share exactly one coefficient, −h², and one table of
ordered planes, the commutators of the boosts of p. By `Meeting.exact_reading` one point of one
geometry with one correlation already gives both. -/
theorem planes {p : M 2 × M 2} (fit : Fits S 2 p) (h : ℝ) (q : ℝ × Planes) :
    Meeting.samples {v | accepted h 2 v} {C | ScalarTest p C} q ↔ q = (-(h^2),rotations p) := by
  obtain ⟨_,rfl⟩ := (onePairing S 2 p).mp fit
  rw [show {v | accepted h 2 v} = values h .fields from Set.ext (accepted_iff h),
    show {C | ScalarTest (pair 2) C} = values h .operators from Set.ext scalar_eq,
    show rotations (pair 2) = standard from funext₂ boostBracket]
  exact (Meeting.all_iff h q).trans (brackets_iff h q)

/-! ## The chain -/

/-- Entry 1 always exists and is unique. It holds the patterns that occur in S. -/
theorem first (h : ℝ) (x : Trial) :
    Entailment.step (source S) h .words x ↔ x .words = patterns S :=
  ⟨fun q => funext fun n => Finset.ext fun f => (q n f).trans (by simp [patterns,source]),
    fun a n f => by simp [a,patterns,source]⟩

/-- Let J contain entry 2 and every entry on which its members depend. `Entailment.step` holds at
every entry in J exactly when S has a consistent inference and the entries in J are the determined
ones. For all six at every scale, with the law assembled, this is
`Entailment.Facts.complete`. -/
theorem chain (h : ℝ) {J : Set Node} (cl : Prefix J) (mem : Node.scores ∈ J) (x : Trial) :
    (∀ i ∈ J, Entailment.step (source S) h i x) ↔ S.MU ∧ ∀ i ∈ J, x i = values h i := by
  have known (m : S.MU) := ((Physics.determination.entailment S).prefixes h J cl x).trans
    (((Physics.determination.systems S).1.mpr m).prefix_iff h J cl x)
  refine ⟨fun q => ?_,fun ⟨m,a⟩ => (known m).mpr a⟩
  obtain ⟨w,loss,c,occ,ok⟩ := q _ mem 0
  have m := ((onePairing S 0 _).mp
    ⟨w,loss,c,fun f k => (q _ (cl mem rfl) _ f).mp (occ f k),ok⟩).1
  exact ⟨m,(known m).mp q⟩

/-- Such a set of entries has exactly one joint value precisely when S has a consistent
inference. -/
theorem unique (h : ℝ) {J : Set Node} (cl : Prefix J) (mem : Node.scores ∈ J) :
    S.MU ↔ ∃! y : (i : J) → Value i, ∃ x : Trial, (∀ i : J, x i = y i) ∧
      ∀ i ∈ J, Entailment.step (source S) h i x := by
  simp only [chain S h cl mem]
  exact ⟨fun m => ⟨fun i => values h i,⟨values h,fun _ => rfl,m,fun _ _ => rfl⟩,
    fun _ ⟨_,a,_,b⟩ => funext fun i => (a i).symm.trans (b i i.2)⟩,fun ⟨_,⟨_,_,m,_⟩,_⟩ => m⟩

/-- The first i entries form a set of this kind. -/
theorem upto (i : Node) : Prefix {j | number j ≤ number i} := by
  intro k j hk e
  have : number j < number k := by cases k <;> cases j <;> simp [prev,number] at e ⊢
  exact this.le.trans hk

/-- Entry by entry: v can be entry i, together with the entries before it, exactly when S has a
consistent inference and v is the determined entry. -/
theorem entry (h : ℝ) (i : Node) (hi : 2 ≤ number i) (v : Value i) :
    (∃ x : Trial, x i = v ∧ ∀ j, number j ≤ number i → Entailment.step (source S) h j x) ↔
      S.MU ∧ v = values h i := by
  have c := chain S h (upto i) (show number .scores ≤ number i from hi)
  constructor
  · rintro ⟨x,rfl,q⟩
    exact ⟨((c x).mp q).1,((c x).mp q).2 i (le_refl (number i))⟩
  · rintro ⟨m,rfl⟩
    exact ⟨values h,rfl,(c _).mpr ⟨m,fun _ _ => rfl⟩⟩

/-- The answer at each prefix is its determined entry. -/
theorem answer (h : ℝ) (i : Node) (hi : 2 ≤ number i) (v : Value i) :
    (∃ x : Trial, x i = v ∧ ∀ j, number j ≤ number i → Entailment.step (source S) h j x) ↔
      S.MU ∧ v = values h i := by
  exact entry S h i hi v

/-- The scalar equations use the reflection. A correlation exists exactly when the reflection is
the determined one. -/
theorem reflection (p : M 2 × M 2) : (∃ C, ScalarTest p C) ↔ p.2 = ground.2 := by
  obtain ⟨C0,h0⟩ := scalar_live
  have g := (scalar_eq C0).mpr h0
  constructor
  · rintro ⟨C,mir,_⟩
    refine Matrix.mulVec_injective (funext fun v => Uinv.injective ?_)
    exact (mir v).trans (g.1 v).symm
  · intro e
    exact ⟨C0,by rw [e]; exact g.1,g.2⟩

/-- Entries 3 to 6 for any source of patterns and any entry 2. They exist exactly when the reflection
at five labels is the determined one. Entries 4, 5 and 6 then have their determined values.
Entry 3 carries forward the pair at five labels. -/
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

/-- Fix any entries 1 and 2. Entries 3 to 6 then have exactly one completion precisely when the
reflection at five labels is the determined one. -/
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

/-- At every index, entry 3 is equivalent to the uniform dimension comparison together with the
same requirement on the pair. -/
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

/-! ## Entry 3 in one form for every dimension -/

/-- `Entailment.step` with the dimension in entry 3 given by `Uniform`, written once for every
dimension. The pair in entry 3 and the other five entries are the same. -/
def uniformStep (s : Source) (h : ℝ) : Node → Trial → Prop
  | .index, x => Pass (Uniform.uniform ((x .index).1+1) h) ∧
      HEq (x .index).2 (x .scores (x .index).1)
  | i, x => Entailment.step s h i x

/-- For any source of patterns, both forms say the same at every step. -/
theorem uniformStep_iff (s : Source) (h : ℝ) (i : Node) (x : Trial) :
    uniformStep s h i x ↔ Entailment.step s h i x := by
  cases i
  case index => exact (uniformIndex s h x).symm
  all_goals exact Iff.rfl

/-- With one form for every dimension, the table and law are determined as in the main theorem. -/
theorem uniform_complete (y : (ℝ → Trial) × AllScales) :
    (∀ h i, uniformStep (source S) h i (y.1 h)) ∧ Assembles y.1 y.2 ↔
      S.MU ∧ y = (values,determinedLaw) := by
  simp only [uniformStep_iff]
  exact Entailment.chain S y

/-- Derive uniform completeness via the entailment clause of determination. -/
theorem uniform_complete_of_determination (y : (ℝ → Trial) × AllScales) :
    (∀ h i, uniformStep (source S) h i (y.1 h)) ∧ Assembles y.1 y.2 ↔
      S.MU ∧ y = (values,determinedLaw) := by
  simp only [uniformStep_iff]
  exact (Physics.determination.entailment S).complete y

/-! ## An instance in Lean -/

/-- Propositions under Lean's implication, as contexts and as sentences. Consistency of a context p
means ¬(p → False). -/
def implication : Consequence Prop Prop := ⟨fun p => ¬(p → False),fun p q => p → q⟩

/-- The inference “True, therefore True” determines the table and the law of this system. -/
theorem unconditional (y) : Entailment.run implication y ↔ y = (values,determinedLaw) :=
  ((Physics.determination.entailment implication).complete y).trans
    (and_iff_right ⟨(True,True),fun k => k trivial,id⟩)

end
end Physics.Corollaries
