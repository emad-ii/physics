module

public import Derivations.ComparisonCascade

/-!
# Universality in the comparison cascade

There are two quantifiers here. For a consequence system satisfying `MU`,
`Comparison.universalStep` identifies each entry as soon as its predecessors
are fixed. For a family of readers of the same input, `Comparison.Exact.universal`
identifies precisely the quantities recoverable from every permitted reader.

The domains in the three comparisons differ. Scores compare vectors, vacuum
readers compare regular patches, and radial readers compare shift indices.
A reader may distinguish more inputs than an exact reader does. The results
below specify when one also gets equality of the actual readings.
-/

@[expose] public section

namespace Physics.Comparison

universe u v w t
variable {R : Type u} {X : Type v} {Y : Type w} {Z : Type t}

/-- A reading `f` determines `g` by a unique function on its attained values.
Values outside the image of `f` cannot be determined by this requirement. -/
def Factors (f : X → Y) (g : X → Z) : Prop :=
  ∃! d : Set.range f → Z, ∀ x, d ⟨f x,x,rfl⟩ = g x

/-- Choosing any representative of a fibre gives the same result precisely
when equality of readings implies equality of the desired quantity. -/
theorem factors_iff {f : X → Y} {g : X → Z} :
    Factors f g ↔ ∀ x y, f x = f y → g x = g y := by
  constructor
  · rintro ⟨d,hd,_⟩ x y e
    exact (hd x).symm.trans ((congrArg d (Subtype.ext e)).trans (hd y))
  · intro h
    let d : Set.range f → Z := fun a => g a.property.choose
    have ok (x : X) : d ⟨f x,x,rfl⟩ = g x :=
      h _ x (Set.mem_range_self (f := f) x).choose_spec
    refine ⟨d,ok,?_⟩
    intro e he
    funext a
    obtain ⟨_,x,rfl⟩ := a
    exact (he x).trans (ok x).symm

variable {permits : R → Prop} {read : R → X → Y} {r s : R}

/-- Characterization in both directions. The candidate must itself be permitted. -/
theorem exact_iff_recover :
    Exact permits read r ↔ permits r ∧ ∀ s, permits s → Factors (read s) (read r) := by
  simp only [exact_iff,factors_iff]

/-- Each permitted reader determines the exact response. The decoder may
depend on the reader, and the assertion is purely set-theoretic. -/
theorem Exact.recover (h : Exact permits read r) (hs : permits s) :
    ∃! d : Set.range (read s) → Y, ∀ x, d ⟨read s x,x,rfl⟩ = read r x :=
  (exact_iff_recover.mp h).2 s hs

/-- The maximal common information property. A quantity with any codomain
can be decoded from every permitted reader iff it can be decoded from `r`. -/
theorem Exact.universal (h : Exact permits read r) (g : X → Z) :
    (∀ s, permits s → Factors (read s) g) ↔ Factors (read r) g := by
  refine ⟨fun all => all r h.1,fun one s hs => factors_iff.mpr ?_⟩
  exact fun x y e => factors_iff.mp one x y ((exact_iff.mp h).2 s hs x y e)

/-- Two exact readers induce the same partition, even when their numerical
values differ. -/
theorem Exact.samePartition (h : Exact permits read r) (k : Exact permits read s) (x y : X) :
    read r x = read r y ↔ read s x = read s y :=
  ⟨(exact_iff.mp k).2 r h.1 x y,(exact_iff.mp h).2 s k.1 x y⟩

/-- To preserve exactness under enlargement it suffices, and is necessary,
to test recovery from each newly admitted reader. -/
theorem Exact.enlarge {more : R → Prop} (h : Exact permits read r)
    (inc : ∀ s, permits s → more s) :
    Exact more read r ↔ ∀ s, more s → ¬permits s → Factors (read s) (read r) := by
  rw [exact_iff_recover]
  refine ⟨fun k s hs _ => k.2 s hs,fun k => ⟨inc _ h.1,?_⟩⟩
  intro s hs
  by_cases old : permits s
  · exact h.recover old
  · exact k s hs old

end Physics.Comparison

open Foundation.Root in
/-- One consistent inference gives the full support at every width.
The sound tests witnessing attainability may depend on the word. -/
theorem Foundation.Root.Consequence.MU.fullSupport {L : Type*} {G : Type*} {S : Consequence L G}
    (m : S.MU) : Equilibrium.Context.patterns S = Physics.cube := by
  classical
  funext n
  apply Finset.eq_univ_of_forall
  intro f
  exact (Finset.mem_filter_univ _).mpr (Equilibrium.Context.all_of_mu S m f)

namespace Physics.ScoreComparison
open BinaryComparison FieldTheory.Foundation Physics.Comparison
noncomputable section

variable {d : ℕ}
local notation "V" => (Fin (d+3) → ℝ)

/-- The same projection extracts all labelled quadratic scores from every
reversible unit lift, independently of exactness. -/
theorem universal (A : Lift (d+3)) (z : V) :
    (record A z).1 = score z := by
  rw [record_eq]

/-- For an exact lift the additional returns depend only on the score. -/
theorem record_iff_score {A : Lift (d+3)} (h : Exact (fun _ => True) record A) (x y : V) :
    record A x = record A y ↔ score x = score y := by
  rw [record_eq,record_eq,Prod.mk.injEq]
  exact and_iff_left_of_imp ((descends A).mpr ((exact_anti A).mp h) x y)

/-- An arbitrary vector observable is recoverable from every lift precisely
when it is recoverable from the labelled scores alone. -/
theorem common_iff {Z : Type*} (g : V → Z) :
    (∀ A : Lift (d+3), Factors (record A) g) ↔ Factors score g := by
  obtain ⟨A,h,_⟩ := attained d
  simpa only [forall_const,factors_iff,record_iff_score h] using h.universal g

/-- Centring at the barycentre puts the two points of each fibre at `x`
and its reflection. These coincide on the fixed hyperplane. -/
theorem exactPartition {A : Lift (d+3)} (h : Exact (fun _ => True) record A) (x y : V) :
    let c := 1 / ((d+3 : ℕ) : ℝ)
    shifted A c y = shifted A c x ↔ y = x ∨ y = theta x := by
  dsimp only [shifted]
  rw [record_iff_score h]
  exact (BinaryComparison.determination (d := d)).2.2.1 x y |>.trans
    (Compatibility.record_iff x y)

/-- For these records even the values of the exact readers coincide.
Each fourth return is the square of the common diagonal return. -/
theorem exactRecord {A B : Lift (d+3)}
    (ha : Exact (fun _ => True) record A) (hb : Exact (fun _ => True) record B) :
    record A = record B := by
  funext z
  rw [record_eq,record_eq]
  refine Prod.ext rfl (funext fun i => ?_)
  unfold repeats total
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [(sharp A _ _).mpr (noLeak A ((exact_anti A).mp ha) _ _),
      (sharp B _ _).mpr (noLeak B ((exact_anti B).mp hb) _ _)]

/-- An informative permitted lift can still distinguish more vectors.
The all-positive signing fails the face cancellation test. -/
theorem plain_not_exact (d : ℕ) :
    Informative (record (plain (d+3))) ∧ ¬ Exact (fun _ => True) record (plain (d+3)) := by
  obtain ⟨A,h,x,y,ne⟩ := attained d
  refine ⟨⟨x,y,(h.2 x y).mp ne _ trivial⟩,fun e => ?_⟩
  exact failure (d := d) 0 ((reflectionTest _ 0).mpr ((exact_anti _).mp e))

end
end Physics.ScoreComparison

namespace Physics.Uniform
open Physics.Comparison
noncomputable section

/-- The index step ranges over all candidate indices. At index `d` the
uniform comparison uses `d+1` spatial slots, hence dimension `d+2`.
This selection tests vacuum readers independently of the score table. -/
theorem universalDimension (H : ℝ) (d : ℕ) :
    Physics.Comparison.index H d ↔ d + 2 = 4 :=
  exactVacuum H (d+1)

/-- In four dimensions every admissible response gives the Einstein
predicate on each regular patch, with the indicated calibration. -/
theorem universalGravity (H : ℝ) (r : (uniform 3 H).Response)
    (hr : (uniform 3 H).admissible r) (v : (uniform 3 H).Field) :
    (uniform 3 H).vacuum r v ↔
      Single.einstein Single.ground (-(H^2)) (patchEquiv v.val) :=
  vacuumFour H (fun s => Admissible H s.1 s.2) r hr v

/-- Here admissibility already gives exactness and informativeness.
All the Boolean vacuum answers agree pointwise. -/
theorem everyReader (H : ℝ) (r : (uniform 3 H).Response) :
    let C := uniform 3 H
    C.admissible r ↔ Exact C.admissible C.vacuum r ∧ Informative (C.vacuum r) := by
  let C := uniform 3 H
  refine ⟨fun hr => ?_,fun h => h.1.1⟩
  have same (s) (hs : C.admissible s) : C.vacuum r = C.vacuum s :=
    funext fun v => propext ((universalGravity H r hr v).trans (universalGravity H s hs v).symm)
  obtain ⟨s,hs,live⟩ := (exactVacuum H 3).mpr rfl
  refine ⟨exact_iff.mpr ⟨hr,fun t ht x y e => ?_⟩,?_⟩
  · change C.vacuum r x = C.vacuum r y
    rw [same t ht]
    exact e
  · change Informative (C.vacuum r)
    rw [same s hs.1]
    exact live

end
end Physics.Uniform

namespace Physics.RadialComparison
open Physics.Comparison
noncomputable section

/-- The inputs being compared are shift indices. An exact reader has the
three fibres {0}, {1}, and all shifts at least two. -/
theorem threeClasses {m : Seq} (h : Exact good read m) (k l : ℕ) :
    read m k = read m l ↔ k = l ∨ 2 ≤ k ∧ 2 ≤ l := by
  constructor
  · intro e
    by_cases ne : k = l
    · exact .inl ne
    · exact .inr ⟨low h.1 e ne, low h.1 e.symm (Ne.symm ne)⟩
  · rintro (rfl|⟨hk,hl⟩)
    · rfl
    · have z := ((exact_short _).mp h).2
      exact (high z hk).trans (high z hl).symm

/-- This characterizes all quantities shared by the positive nonconstant
radial readers, with no restrictions on the codomain. -/
theorem common_iff {Z : Type*} (g : ℕ → Z) :
    (∀ m, good m → Factors (read m) g) ↔ ∀ k l, 2 ≤ k → 2 ≤ l → g k = g l := by
  have h : Exact good read (affine 1 1) :=
    (exact_short _).mpr ⟨good_affine _ _ one_pos one_pos,fun _ => rfl⟩
  rw [h.universal g,factors_iff]
  constructor
  · exact fun all k l hk hl => all k l ((threeClasses h k l).mpr (.inr ⟨hk,hl⟩))
  · intro tail k l e
    rcases (threeClasses h k l).mp e with rfl | ⟨hk,hl⟩
    · rfl
    · exact tail k l hk hl

/-- The common partition leaves the two positive parameters of an exact
spectrum free. The first two inverse mode readings fix both parameters. -/
theorem exactSpectrum_iff (m : Seq) :
    Exact good read m ↔
      0 < spectrum m 0 ∧ spectrum m 0 < spectrum m 1 ∧
      ∀ n, spectrum m n = spectrum m 0 + (spectrum m 1 - spectrum m 0) / 4 * L n := by
  have e := twoModes (spectrum m)
  rwa [show moments (spectrum m) = m from inject (inverse _)] at e

end
end Physics.RadialComparison

namespace Physics.ScalarRecovery
open Single
noncomputable section

/-- A nonempty operator entry requires precisely the chosen reflection.
Once this holds, the entry is the entire massive covariance family,
independently of the Gram matrix. -/
theorem universalOperators (p : Mat × Mat) (A : Set Cov) :
    Physics.Comparison.operators p A ∧ A.Nonempty ↔
      p.2 = ground.2 ∧ A = Observables.massiveCovariances 5 := by
  have atGround (C : Cov) : ScalarTest ground C ↔ C ∈ Observables.massiveCovariances 5 :=
    (ground_iff C).symm.trans (massive C)
  have test (e : p.2 = ground.2) (C : Cov) :
      accepts p C ↔ C ∈ Observables.massiveCovariances 5 := by
    rw [accepts_iff,← atGround]
    simp only [ScalarTest,e]
  constructor
  · rintro ⟨a,C,hC⟩
    have e := (Corollaries.reflection p).mp ⟨C,(accepts_iff p C).mp ((a C).mp hC)⟩
    exact ⟨e,Set.ext fun D => (a D).trans (test e D)⟩
  · rintro ⟨e,rfl⟩
    obtain ⟨C,hC⟩ := (Corollaries.reflection ground).mpr rfl
    exact ⟨fun D => (test e D).symm,C,(atGround C).mp hC⟩

end
end Physics.ScalarRecovery

namespace Physics.Meeting
open Single FieldTheory.Cartan
noncomputable section

/-- Any one accepted patch, point and covariance fixes the entire plane
entry. The sample fixes the square of the scale and leaves its sign free. -/
theorem universalSample {H : ℝ} {v : Patch} {x : FieldVacuum.Point} {C : Cov}
    (hv : v ∈ (determinedLaw.1 H).patches) (hx : x ∈ v.U)
    (hc : C ∈ (determinedLaw.1 H).scalars) (k : ℝ) (q : ℝ × Planes) :
    sample v x C k q ↔ k^2 = H^2 ∧ q = (-(H^2),standard) := by
  rw [exact_reading H v hv x hx C hc k q]
  apply and_congr_right'
  constructor
  · intro all
    obtain ⟨a,b⟩ := all C hc
    exact Prod.ext ((bracket_iff H C hc _).mp a) ((readPlanes_iff C hc _).mp b)
  · rintro rfl D hd
    exact ⟨(bracket_iff H D hd _).mpr rfl,(readPlanes_iff D hd _).mpr rfl⟩

/-- Every nonempty restriction of either family gives the same comparison.
The two nonemptiness clauses rule out agreement by vacuity. -/
theorem restrictedSamples {H : ℝ} {E : Set Patch} {A : Set Cov}
    (fields : E ⊆ (determinedLaw.1 H).patches) (operators : A ⊆ (determinedLaw.1 H).scalars)
    (q : ℝ × Planes) :
    PlaneComparison.samples E A q ↔ E.Nonempty ∧ A.Nonempty ∧ q = (-(H^2),standard) := by
  rw [PlaneComparison.samples_iff]
  constructor
  · rintro ⟨⟨v,hv,x,hx⟩,⟨C,hc⟩,all⟩
    obtain ⟨k,hk⟩ := all v hv x hx C hc
    exact ⟨⟨v,hv⟩,⟨C,hc⟩,((universalSample (fields hv) hx (operators hc) k q).mp hk).2⟩
  · rintro ⟨⟨v,hv⟩,live,rfl⟩
    refine ⟨⟨v,hv,(fields hv).1.2.1⟩,live,?_⟩
    intro w hw x hx C hc
    exact ⟨H,(universalSample (fields hw) hx (operators hc) H _).mpr ⟨rfl,rfl⟩⟩

end
end Physics.Meeting

namespace Physics.Comparison
open Foundation.Root
noncomputable section
universe u v
variable {L : Type u} {G : Type v} {S : Consequence L G}

/-- Local determination in the comparison formulation. Only the immediate
predecessors need their canonical values. In particular fields and operators
can be determined in either order. No completed run is assumed. -/
theorem universalStep (m : S.MU) (H : ℝ) (i : Node) (x : Trial)
    (pred : ∀ j, prev j i → x j = values H j) :
    step S H i x ↔ x i = values H i := by
  rw [step_iff]
  cases i with
  | words =>
    rw [Corollaries.first,m.fullSupport]
    rfl
  | scores =>
    have w : x .words = Equilibrium.Context.patterns S :=
      (pred .words rfl).trans m.fullSupport.symm
    rw [Corollaries.scores S H x w]
    simp only [Corollaries.onePairing,m,true_and]
    exact funext_iff.symm
  | index =>
    rw [Corollaries.index,pred .scores rfl]
    rfl
  | fields => exact local_iff H .fields x pred
  | operators => exact local_iff H .operators x pred
  | planes => exact local_iff H .planes x pred

/-- Any predecessor-closed part of a trial passes precisely when every
entry in that part has its forced value. -/
theorem universalPrefix (m : S.MU) (H : ℝ) {J : Set Node} (cl : Prefix J) (x : Trial) :
    (∀ i ∈ J, step S H i x) ↔ ∀ i ∈ J, x i = values H i := by
  constructor
  · intro ok i
    induction i using (measure number).wf.induction with
    | h i ih =>
      intro hi
      refine (universalStep m H i x ?_).mp (ok i hi)
      intro j e
      have lt : number j < number i := by cases i <;> cases j <;> simp [prev,number] at e ⊢
      exact ih j lt (cl hi e)
  · exact fun ok i hi => (universalStep m H i x fun j e => ok j (cl hi e)).mpr (ok i hi)

/-- The comparison test at a ready node has exactly one solution, even
when all later entries of the trial are arbitrary. -/
theorem uniqueNext (m : S.MU) (H : ℝ) {J : Set Node} (cl : Prefix J) {x : Trial}
    (ok : ∀ j ∈ J, step S H j x) {i : Node} (ready : ∀ j, prev j i → j ∈ J) :
    ∃! v, step S H i (Function.update x i v) := by
  have forced := (universalPrefix m H cl x).mp ok
  have test (v : Value i) : step S H i (Function.update x i v) ↔ v = values H i := by
    have pred (j : Node) (e : prev j i) : Function.update x i v j = values H j := by
      have ne : j ≠ i := by rintro rfl; cases j <;> simp [prev] at e
      exact (Function.update_of_ne ne _ _).trans (forced j (ready j e))
    rw [universalStep m H i _ pred,Function.update_self]
  exact ⟨_,(test _).mpr rfl,fun v hv => (test v).mp hv⟩

end
end Physics.Comparison
