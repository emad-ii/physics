module

public import Bridge.Laws
public import Derivations.ComparisonCascade

@[expose] public section

namespace Physics.Comparison

universe u v w t
variable {R : Type u} {X : Type v} {Y : Type w} {Z : Type t}

def Factors (f : X → Y) (g : X → Z) : Prop :=
  ∃! d : Set.range f → Z, ∀ x, d ⟨f x,x,rfl⟩ = g x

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

theorem exact_iff_recover :
    Exact permits read r ↔ permits r ∧ ∀ s, permits s → Factors (read s) (read r) := by
  simp only [exact_iff,factors_iff]

theorem Exact.recover (h : Exact permits read r) (hs : permits s) :
    ∃! d : Set.range (read s) → Y, ∀ x, d ⟨read s x,x,rfl⟩ = read r x :=
  (exact_iff_recover.mp h).2 s hs

theorem Exact.universal (h : Exact permits read r) (g : X → Z) :
    (∀ s, permits s → Factors (read s) g) ↔ Factors (read r) g := by
  refine ⟨fun all => all r h.1,fun one s hs => factors_iff.mpr ?_⟩
  exact fun x y e => factors_iff.mp one x y ((exact_iff.mp h).2 s hs x y e)

theorem Exact.samePartition (h : Exact permits read r) (k : Exact permits read s) (x y : X) :
    read r x = read r y ↔ read s x = read s y :=
  ⟨(exact_iff.mp k).2 r h.1 x y,(exact_iff.mp h).2 s k.1 x y⟩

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

theorem universal (A : Lift (d+3)) (z : V) :
    (record A z).1 = score z := by
  rw [record_eq]

theorem record_iff_score {A : Lift (d+3)} (h : Exact (fun _ => True) record A) (x y : V) :
    record A x = record A y ↔ score x = score y := by
  rw [record_eq,record_eq,Prod.mk.injEq]
  exact and_iff_left_of_imp ((descends A).mpr ((exact_anti A).mp h) x y)

theorem common_iff {Z : Type*} (g : V → Z) :
    (∀ A : Lift (d+3), Factors (record A) g) ↔ Factors score g := by
  obtain ⟨A,h,_⟩ := attained d
  simpa only [forall_const,factors_iff,record_iff_score h] using h.universal g

theorem exactPartition {A : Lift (d+3)} (h : Exact (fun _ => True) record A) (x y : V) :
    let c := 1 / ((d+3 : ℕ) : ℝ)
    shifted A c y = shifted A c x ↔ y = x ∨ y = theta x := by
  dsimp only [shifted]
  rw [record_iff_score h]
  exact (BinaryComparison.determination (d := d)).2.2.1 x y |>.trans
    (Compatibility.record_iff x y)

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

theorem universalDimension (H : ℝ) (d : ℕ) :
    Physics.Comparison.index H d ↔ d + 2 = 4 :=
  exactVacuum H (d+1)

theorem universalGravity (H : ℝ) (r : (uniform 3 H).Response)
    (hr : (uniform 3 H).admissible r) (v : (uniform 3 H).Field) :
    (uniform 3 H).vacuum r v ↔
      Single.einstein Single.ground (-(H^2)) (patchEquiv v.val) :=
  vacuumFour H (fun s => Admissible H s.1 s.2) r hr v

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

namespace Physics.SoundDistinction
open Single
open scoped Matrix
noncomputable section
universe a b c d u v
variable {W : Type a} (C : W → Prop)

section Questions
variable {R : Type b} {X : Type c} {Y : Type d} (P : R → Prop) (f : R → X → Y)

def Distinction : Prop :=
  ∃ (w : W) (p q : W → Prop), (∀ v, p v → C v) ∧ (∀ v, q v → C v) ∧ p w ∧ ¬q w

theorem distinction_iff : Distinction C ↔ ∃ w, C w :=
  ⟨fun ⟨w,_,_,ok,_,h,_⟩ => ⟨w,ok w h⟩,
   fun ⟨w,h⟩ => ⟨w,C,fun _ => False,fun _ => id,fun _ t => t.elim,h,id⟩⟩

def Sound (T : X → W → Prop) := ∀ x w, T x w → C w

def each (T : X → W → Prop) :=
  Sound C T ∧ ∀ r, P r → ∃ U : Y → W → Prop, Sound C U ∧
    ∀ x w, U (f r x) w ↔ T x w

def tied (x y : X) := ∀ T, each C P f T → ∀ w, T x w → T y w

inductive Linked : X → X → Prop where
  | refl (x) : Linked x x
  | step {r x y} : P r → f r x = f r y → Linked x y
  | trans {x y z} : Linked x y → Linked y z → Linked x z

theorem reverse {x y : X} (a : Linked P f x y) : Linked P f y x := by
  induction a with
  | refl => exact .refl _
  | step h e => exact .step h e.symm
  | trans _ _ u v => exact .trans v u

theorem propagate (x y : X) (h : Linked P f x y) : tied C P f x y := by
  intro T t w
  induction h with
  | refl => exact id
  | step hr e =>
    obtain ⟨U,_,k⟩ := t.2 _ hr
    exact fun a => (k _ w).mp (e ▸ (k _ w).mpr a)
  | trans _ _ u v => exact v ∘ u

def component (x z : X) (v : W) := C v ∧ Linked P f x z

theorem read_component (x : X) : each C P f (component C P f x) := by
  refine ⟨fun _ _ a => a.1,fun r hr =>
    ⟨fun z v => ∃ i, f r i = z ∧ component C P f x i v,?_,?_⟩⟩
  · exact fun _ _ ⟨_,_,a⟩ => a.1
  · exact fun j v => ⟨fun ⟨_,e,a⟩ => ⟨a.1,.trans a.2 (.step hr e)⟩,
      fun a => ⟨j,rfl,a⟩⟩

theorem recover (m : Distinction C) (x y : X) : tied C P f x y ↔ Linked P f x y := by
  obtain ⟨w,c⟩ := (distinction_iff C).mp m
  exact ⟨fun h => (h _ (read_component C P f x) w ⟨c,.refl x⟩).2,propagate C P f x y⟩

theorem single {g : X → Y} {x y : X}
    (a : Linked (fun _ : Unit => True) (fun _ => g) x y) : g x = g y := by
  induction a with
  | refl => rfl
  | step _ e => exact e
  | trans _ _ a b => exact a.trans b

def separatesAt (x y : X) := ∃ T w, each C P f T ∧ T x w ∧ ¬T y w

theorem accessible (m : Distinction C) (x y : X) :
    separatesAt C P f x y ↔ ¬Linked P f x y := by
  constructor
  · rintro ⟨T,w,t,u,v⟩ h
    exact v (propagate C P f x y h T t w u)
  · intro h
    obtain ⟨w,c⟩ := (distinction_iff C).mp m
    exact ⟨_,w,read_component C P f x,⟨c,.refl x⟩,fun t => h t.2⟩

theorem whole :
    Distinction C ↔ ∀ (R X Y : Type) (P : R → Prop) (f : R → X → Y), (∃ r, P r) →
      ∀ x y, separatesAt C P f x y ↔ ¬Linked P f x y := by
  constructor
  · exact fun m R X Y P f _ => accessible C P f m
  · intro h
    obtain ⟨_,w,t,a,_⟩ := (h Unit Bool Bool (fun _ => True) (fun _ => id) ⟨(),trivial⟩
      true false).mpr (fun u => Bool.noConfusion (single (g:=id) u))
    exact (distinction_iff C).mpr ⟨w,t.1 _ w a⟩

def signal :=
  (∃ r, P r) ∧ ∃ (T : X → W → Prop) (x y : X) (w : W), each C P f T ∧ T x w ∧ ¬T y w

theorem split (b : ∀ u v : Y, u ≠ v → ∀ z, z = u ∨ z = v) (h : signal C P f)
    {r : R} (hr : P r) {x y : X} (ne : f r x ≠ f r y) :
    ∀ s, P s → f s x ≠ f s y := by
  obtain ⟨_,T,i,j,w,q,u,v⟩ := h
  intro s hs e
  have all (z : X) : Linked P f z y := by
    rcases b _ _ ne (f r z) with d|d
    · exact .trans (.step hr d) (.step hs e)
    · exact .step hr d
  exact v (propagate C P f i j (.trans (all i) (reverse _ _ (all j))) T q w u)

end Questions

section Gravity
open Physics.Uniform

theorem linear_signal (H : ℝ) (n : ℕ) (hn : 2 ≤ n) :
    ∃ r, (uniform n H).admissible r ∧ (uniform n H).vacuum r (probe n H) ∧
      ¬(uniform n H).vacuum r (probe n (Real.sqrt (H^2+1))) := by
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have ne : i ≠ j := by simp [i,j]
  have test (k : ℝ) :
      (uniform n H).vacuum (tors i j,lin H i j) (probe n k) ↔ k^2 - H^2 = 0 :=
    on_curved fun _ _ => lin_const H _ _ _ _ ne
  refine ⟨_,explicit_admissible H _ (.inl ⟨i,j,ne,rfl⟩),
    (test H).mpr (sub_self _),fun h => ?_⟩
  have k := (test _).mp h
  rw [Real.sq_sqrt (by positivity)] at k
  linarith

theorem four (H : ℝ) (n : ℕ) :
    signal C (uniform n H).admissible (uniform n H).vacuum ↔ Distinction C ∧ n+1 = 4 := by
  constructor
  · intro h
    obtain ⟨s,hs⟩ := h.1
    obtain ⟨_,i,_,w,t,u,_⟩ := h.2
    have lo : ¬n ≤ 1 := fun e => none_low e hs
    obtain ⟨r,hr,y,z⟩ := linear_signal H n (by omega)
    have two : ∀ a b : Prop, a ≠ b → ∀ c, c = a ∨ c = b := by
      intro p q ne j
      by_cases a : p <;> by_cases b : q <;> by_cases c : j <;> simp_all only [eq_iff_iff]
        <;> tauto
    exact ⟨(distinction_iff C).mpr ⟨w,t.1 i w u⟩,(twoProbes H n).mp
      ⟨⟨s,hs⟩,SoundDistinction.split C _ _ two h hr (fun e => z (e.mp y))⟩⟩
  · rintro ⟨m,e⟩
    obtain rfl : n = 3 := by omega
    obtain ⟨r,hr,y,z⟩ := linear_signal H 3 (by decide)
    obtain ⟨w,c⟩ := (distinction_iff C).mp m
    refine ⟨⟨r,hr⟩,fun x v => C v ∧ (uniform 3 H).vacuum r x,_,_,w,
      ⟨fun _ _ a => a.1,?_⟩,⟨c,y⟩,fun a => z a.2⟩
    intro s hs
    exact ⟨fun p v => C v ∧ p,fun _ _ a => a.1,fun x _ =>
      and_congr_right' ((universalGravity H s hs x).trans (universalGravity H r hr x).symm)⟩

def patch (H : ℝ) (d : ℕ) (v : Single.Patch) :=
  let U := uniform (d+1) H
  ∃ w : U.Field, HEq w.val (patchEquiv.symm v) ∧ ∃ r, U.admissible r ∧ U.vacuum r w

theorem patch_iff (H : ℝ) (v : Single.Patch) : patch H 2 v ↔ einstein ground (-(H^2)) v := by
  constructor
  · rintro ⟨w,t,r,hr,y⟩
    have a : patchEquiv w.val = v := patchEquiv.eq_symm_apply.mp (eq_of_heq t)
    rw [← a]
    exact (universalGravity H r hr w).mp y
  · intro hv
    obtain ⟨r,hr,_⟩ := linear_signal H 3 (by decide)
    let w : (uniform 3 H).Field := ⟨patchEquiv.symm v,hv.1⟩
    exact ⟨w,HEq.rfl,r,hr,(universalGravity H r hr w).mpr hv⟩

end Gravity

section Shifts
open RadialComparison ScalarRecovery

abbrev StreamQ (W : Type a) := ℕ → W → Prop

def changes (q : StreamQ W) (i : ℕ) (w : W) := ¬(q i w ↔ q (i+1) w)

def varying (q : StreamQ W) := Sound C q ∧ ∃ i j w, q i w ∧ ¬q j w

theorem movement {q : StreamQ W} (v : varying C q) : ∃ i w, changes q i w := by
  obtain ⟨_,i,j,w,a,b⟩ := v
  by_contra h
  have fixed (n : ℕ) : q 0 w ↔ q n w := by
    induction n with
    | zero => exact Iff.rfl
    | succ n ih => exact ih.trans (Classical.byContradiction fun t => h ⟨n,w,t⟩)
  exact b ((fixed j).mp ((fixed i).mpr a))

def traceAt (q : StreamQ W) (k : ℕ) (i j : ℕ) (w : W) :=
  changes q i w ∧ (i = k+j ∨ i+1 = k+j)

def pulse (i : ℕ) (w : W) := i = 0 ∧ C w

theorem pulse_varying (m : Distinction C) : varying C (pulse C) := by
  obtain ⟨w,h⟩ := (distinction_iff C).mp m
  exact ⟨fun _ _ t => t.2,0,1,w,⟨rfl,h⟩,fun k => Nat.one_ne_zero k.1⟩

theorem exhausted {k : ℕ} (hk : 2 ≤ k) (i j : ℕ) (w : W) :
    ¬traceAt (pulse C) k i j w := by
  rintro ⟨a,b⟩
  have ne : i ≠ 0 := by omega
  exact a ⟨fun u => (ne u.1).elim,fun u => (Nat.succ_ne_zero _ u.1).elim⟩

theorem separates {q r : StreamQ W} (v : varying C q) {k l : ℕ}
    (h : k < l) (small : k ≤ 1) : traceAt q k ≠ traceAt r l := by
  obtain ⟨i,w,p⟩ := movement C v
  intro e
  let j := i+1-k
  have m : traceAt q k i j w := ⟨p,.inr (by unfold j; omega)⟩
  rw [e] at m
  have d := m.2
  unfold j at d
  omega

theorem collision {q r : StreamQ W} {k l : ℕ} (u : varying C q) (v : varying C r)
    (e : traceAt q k = traceAt r l) : k = l ∨ 2 ≤ k ∧ 2 ≤ l := by
  rcases lt_trichotomy k l with a|a|a
  · have h : ¬k ≤ 1 := fun g => separates C u a g e
    omega
  · exact .inl a
  · have h : ¬l ≤ 1 := fun g => separates C v a g e.symm
    omega

theorem time (m : Distinction C) (k l : ℕ) :
    tied C (varying C) traceAt k l ↔ k = l ∨ 2 ≤ k ∧ 2 ≤ l := by
  rw [recover _ _ _ m]
  constructor
  · intro h
    induction h with
    | refl => exact .inl rfl
    | step hr e => exact collision C hr hr e
    | trans _ _ a b => omega
  · rintro (rfl|⟨hk,hl⟩)
    · exact .refl _
    · exact .step (pulse_varying C m) (funext fun i => funext fun j => funext fun w =>
        propext (iff_of_false (exhausted C hk i j w) (exhausted C hl i j w)))

def addressable (k : ℕ) :=
  ∀ l, tied C (varying C) traceAt k l → k = l

def supports (s : RadialComparison.Seq) :=
  ∀ k, s k ≠ 0 → addressable C k

def operator (D : Cov) :=
  ∃ s, good s ∧ supports C s ∧ inverseOnModes D s

theorem marks (m : Distinction C) (k : ℕ) : addressable C k ↔ k < 2 := by
  unfold addressable
  simp only [time C m]
  constructor
  · intro h
    by_contra! a
    have := h (k+1) (.inr ⟨a,by omega⟩)
    omega
  · intro h j e
    omega

theorem support_iff (m : Distinction C) (s : RadialComparison.Seq) :
    supports C s ↔ short s := by
  constructor
  · intro h n
    by_contra ne
    have := (marks C m _).mp (h _ ne)
    omega
  · intro h k ne
    apply (marks C m _).mpr
    by_contra! a
    have z := h (k-2)
    rw [Nat.sub_add_cancel a] at z
    exact ne z

theorem operator_iff (m : Distinction C) (D : Cov) :
    operator C D ↔ D ∈ Observables.massiveCovariances 5 := by
  constructor
  · rintro ⟨s,g,a,h⟩
    obtain ⟨p,b,rfl⟩ := (short_iff s).mp ((support_iff C m s).mp a)
    obtain ⟨hp,hb⟩ := parameters p b g
    have fit (n) : spectrum (affine p b) n = b*(RadialComparison.L n+p/b) := by
      rw [affine_spectrum,mul_add,mul_div_cancel₀ _ hb.ne',add_comm]
    exact ⟨b,p/b,hb,div_pos hp hb,(resolve (div_pos hp hb) fit D).mp h⟩
  · rintro ⟨b,s,hb,hs,f⟩
    have fit (n) : spectrum (affine (b*s) b) n = b*(RadialComparison.L n+s) := by
      rw [affine_spectrum]
      ring
    exact ⟨_,good_affine _ _ (mul_pos hb hs) hb,(support_iff C m _).mpr (fun _ => rfl),
      (resolve hs fit D).mpr f⟩

end Shifts
end
end Physics.SoundDistinction

namespace Physics.PlaneWeights
open Single Equilibrium.Heat Dynamics.SolutionLaw FieldTheory.Vacuum.WeylBasis
open FieldTheory.RealForm FieldTheory.Foundation Filter
open scoped Matrix Topology
noncomputable section
universe u v

theorem force_planes {D : Cov} {R : Planes} (a : readPlanes ground D R) : R = standard := by
  funext i j
  obtain ⟨X,Y,hx,hy,hxy⟩ := a i j
  apply unwind
  rw [← hxy.1, ← boostBracket, rotations, wick_matrix_bracket]
  change X.val * Y.val - Y.val * X.val = _
  rw [hx.1,hy.1]

theorem modes (n : ℕ) : Nonempty (Fin n ↪ Mode) := by
  choose j hj using Frequency.attained
  refine ⟨fun k => j k.val,?_⟩
  intro a b e
  have q := congrArg omega e
  dsimp only at q
  rw [hj,hj] at q
  exact Fin.ext (by exact_mod_cast (show (a.val:ℝ) = b.val by linarith))

section
open Dynamics.Opening
variable {d : ℕ}
local notation "I" => Fin (d+3)
local notation "W" => (I → Bool)
local notation "V" => (I → ℝ)
local notation "M" => Matrix I I ℝ

def hotTable (z : Profile) (e : I ↪ Mode) (w : W → ℝ) :=
  ∀ f, Tendsto (fun b => table (z.family b) e f) atBot (𝓝 (w f))

theorem endpoint (e : I ↪ Mode) (w : W → ℝ) :
    hotTable resolved e w ↔ ∀ f, w f = 1 / (Fintype.card W : ℝ) := by
  have k (f : W) : Tendsto (fun b => table (resolved.family b) e f) atBot
      (𝓝 (1 / (Fintype.card W : ℝ))) := by
    have u : Tendsto (fun b => table (resolved.family b) e f) atBot
        (𝓝 (table (state 0) e f)) :=
      (tendsto_comp_coe_Ioi_atBot (a := (0:ℝ)) (f := fun b => table (state b) e f)).mpr
        ((Complex.continuous_re.tendsto _).comp (hot _))
    simpa [uniform] using u
  exact ⟨fun h f => tendsto_nhds_unique (h f) (k f),fun h f => by rw [h];exact k f⟩

def signed (f : W) (x : V) := ∑ j, x j * Dynamics.Opening.sign f j

def response (w : W → ℝ) (x : V) (i : I) :=
  ∑ f, w f * Dynamics.Opening.sign f i * signed f x

theorem uniform_response {w : W → ℝ} (hw : ∀ f, w f = 1 / (Fintype.card W : ℝ))
    (x : V) : response w x = x := by
  funext i
  calc
    _ = ∑ j, x j * Dynamics.Opening.reading i j := by
      simp only [response,signed,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Dynamics.Opening.reading,Finset.sum_div,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro f _
      rw [hw]
      ring
    _ = _ := by simp [Dynamics.Opening.reading_delta]

theorem covariance {e : I ↪ Mode} {w : W → ℝ} (u : hotTable resolved e w) (x : V) :
    response w x = x := uniform_response ((endpoint e w).mp u) x

theorem power {w : W → ℝ} (x : V) :
    x ⬝ᵥ response w x = ∑ f, w f * (signed f x)^2 := by
  simp only [dotProduct,response,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f _
  rw [pow_two]
  conv => rhs; rw [← mul_assoc, mul_comm, signed, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp only [signed]
  ring

end
end
end Physics.PlaneWeights

namespace Physics.ThermalClosure
open Single SoundDistinction PlaneWeights Equilibrium.Heat FieldTheory.Vacuum.WeylBasis
open Filter
open scoped Topology Matrix
noncomputable section
universe a u v

section Readout
variable {W : Type a} (C : W → Prop) {d : ℕ}
local notation "I" => Fin (d+3)
local notation "V" => (I → ℝ)
local notation "M" => Matrix I I ℝ

open FieldTheory.Foundation BinaryComparison
local notation "B" => (I → Bool)

def probePower (w : B → ℝ) (x : V) (i j : I) :=
  ∑ f, w f * (signed f (x + (label i - label j)))^2

def invisible (w : B → ℝ) (T : M) :=
  ∀ x, tied C (fun _ : Unit => True) (fun _ => probePower w) (T *ᵥ x) x

theorem twice (d : ℕ) :
    thetaMatrix (m:=d) * thetaMatrix = 1 ∧ thetaMatrix (m:=d) ≠ 1 := by
  constructor
  · apply Matrix.mulVec_injective
    funext x
    rw [← Matrix.mulVec_mulVec,thetaMatrix_action,thetaMatrix_action,
      theta_involutive x,Matrix.one_mulVec]
  · intro h
    have t := congrFun (congrFun h 0) 1
    have ne : (0 : Fin (d+3)) ≠ 1 := by simp
    have z : (2:ℝ) / ((d+3:ℕ) : ℝ) ≠ 0 := by positivity
    simp only [thetaMatrix,Matrix.one_apply,Matrix.of_apply,ite_eq_right ne,neg_eq_zero] at t
    exact z t

end Readout
end
end Physics.ThermalClosure

namespace Physics.Mutual
open Single PlaneWeights SoundDistinction ThermalClosure
open FieldTheory.Foundation FieldTheory.Vacuum.WeylBasis
open Equilibrium.Heat hiding response
open Equilibrium.ThermalTable Filter
open scoped Topology Matrix
noncomputable section
universe a u v
variable {W : Type a} (C : W → Prop)

section Finite
variable {n : ℕ}
local notation "I" => Fin (n+3)
local notation "V" => (I → ℝ)
local notation "B" => (I → Bool)
local notation "M" => Matrix I I ℝ

open Dynamics.Opening (sign)
open BinaryComparison (label)

theorem entry {G : M} {w : B → ℝ} (a : ∀ x, G *ᵥ x = response w x) (i j : I) :
    G i j = ∑ f, w f * sign f i * sign f j := by
  have h := congrFun (a (Pi.single j 1)) i
  simpa [response,signed,Matrix.mulVec_single_one,Matrix.col,Pi.single_apply] using h

theorem symmetric {G : M} {w : B → ℝ} (a : ∀ x, G *ᵥ x = response w x) : Gᵀ = G := by
  ext i j
  rw [Matrix.transpose_apply,entry a,entry a]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem diagonal {G : M} {w : B → ℝ} (a : ∀ x, G *ᵥ x = response w x) (u : Prob w) (i : I) :
    G i i = 1 := by
  rw [entry a,← u.2]
  apply Finset.sum_congr rfl
  intro f _
  unfold sign
  split <;> ring

theorem positive {G : M} {w : B → ℝ} (a : ∀ x, G *ᵥ x = response w x)
    (u : Prob w) (x : V) : 0 ≤ x ⬝ᵥ (G *ᵥ x) := by
  rw [a,PlaneWeights.power]
  exact Finset.sum_nonneg fun f _ => mul_nonneg (u.1 f) (sq_nonneg _)

theorem expand {G : M} {w : B → ℝ} (a : ∀ x, G *ᵥ x = response w x)
    (x : V) (i j : I) :
    probePower w x i j = x ⬝ᵥ (G *ᵥ x) + 2 * ((G *ᵥ x) i - (G *ᵥ x) j) +
      (label i - label j) ⬝ᵥ response w (label i - label j) := by
  have sh (f : B) : signed f (label i - label j) = sign f i - sign f j := by
    simp [signed,label,sub_mul,Finset.sum_sub_distrib]
  have plus (f : B) (y : V) : signed f (x+y) = signed f x + signed f y := by
    simp [signed,add_mul,Finset.sum_add_distrib]
  rw [a,PlaneWeights.power,PlaneWeights.power]
  simp only [probePower,response,plus,sh,← Finset.sum_sub_distrib,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

end Finite

section Boosts
open Palomar.Planar (skew boost sign)

private theorem signShape (p : Mat × Mat) (h : ∀ k, skew (boost p k)) :
    ∃ c : ℝ, ∀ i j, polarized p (axis i) (axis j) = sg i * (c * axis j i) := by
  change ∀ k, skew (boostMatrix p k) at h
  refine ⟨-polarized p (axis 0) (axis 0),?_⟩
  intro i j
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => simp [sg,mark,FieldTheory.RealForm.sign,axis]
    | succ k =>
      have a := h k k.succ k.succ
      simp [sign,boostMatrix,fromSeed,space,axis] at a
      simp [axis,a,Ne.symm (Fin.succ_ne_zero k)]
  | succ k =>
    have n := Ne.symm (Fin.succ_ne_zero k)
    induction j using Fin.cases with
    | zero =>
      have a := h k 0 0
      simp [sign,boostMatrix,fromSeed,space,axis,n] at a
      simp [axis,a]
    | succ l =>
      have a := h k 0 l.succ
      by_cases e : l = k
      · subst l
        simp [sign,boostMatrix,fromSeed,space,axis,n] at a
        simp [sg,mark,FieldTheory.RealForm.sign,axis]
        linarith
      · simp [sign,boostMatrix,fromSeed,space,axis,e,n] at a
        simp [axis,Ne.symm e,a]

private theorem row (M : Mat) (i j : Ix) : (M *ᵥ U (axis j)) i = U (M i) j := by
  change euclidean (m:=2) (M i) (U (axis j)) = _
  rw [← adj]
  simp [euclidean,axis,mul_ite]

theorem product (p : Mat × Mat) (symm : p.1ᵀ = p.1) (h : ∀ k, skew (boost p k)) :
    ∃ c : ℝ, p.1 * p.2 = c • thetaMatrix (m:=2) := by
  obtain ⟨c,hc⟩ := signShape p h
  have polar (x y : Vec) : polarized p x y = euclidean (m:=2) ((p.1 * p.2) *ᵥ U x) (U y) := by
    change (p.2 *ᵥ U x) ⬝ᵥ (p.1 *ᵥ U y) = ((p.1 * p.2) *ᵥ U x) ⬝ᵥ U y
    rw [Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,symm,Matrix.mulVec_mulVec]
  have each (i : Ix) : (p.1*p.2) *ᵥ U (axis i) = (c • thetaMatrix (m:=2)) *ᵥ U (axis i) := by
    apply Uinv.injective
    funext j
    have l : polarized p (axis i) (axis j) = c * polarized ground (axis i) (axis j) := by
      rw [hc,signed_chart,q_sym,q_axis]
      ring
    rw [polar] at l
    change _ = c * euclidean (m:=2) (thetaMatrix *ᵥ U (axis i)) ((1:Mat) *ᵥ U (axis j)) at l
    rw [Matrix.one_mulVec,← adj,← adj] at l
    rw [Matrix.smul_mulVec]
    have scalar (x : Vec) : U (c • x) = c • U x := by
      funext t
      simp [U,Single.d,Single.e,Single.S,← Finset.mul_sum]
      split_ifs <;> ring
    rw [scalar]
    simpa [euclidean,axis,mul_ite] using l
  refine ⟨c,?_⟩
  ext i j
  have t : U ((p.1*p.2) i) = U ((c • thetaMatrix (m:=2)) i) := by
    funext k
    rw [← row,← row,each]
  exact congrFun (Uinv.injective t) j

end Boosts
end
end Physics.Mutual

namespace Physics.SingleReading
open Single SoundDistinction PlaneWeights ThermalClosure FieldTheory.Foundation Equilibrium.ThermalTable
open Palomar.Planar (skew boost)
open scoped Matrix
noncomputable section
universe a
variable {W : Type a} (C : W → Prop)
local notation "B" => (Ix → Bool)
local notation "Θ" => thetaMatrix (m:=2)

def measured (w : B → ℝ) (u x : Vec) :=
  ∑ f, w f * (signed f (x+u))^2

def unseen (w : B → ℝ) (R : Mat) (u : Vec) :=
  ∀ x, tied C (fun _ : Unit => True) (fun _ => measured w u) (R *ᵥ x) x

def shifted (w : B → ℝ) (R : Mat) :=
  ∃ u, (∃ i j, u i ≠ u j) ∧ unseen C w R u

theorem parts {G : Mat} {w : B → ℝ} (a : ∀ x, G *ᵥ x = response w x)
    (u x : Vec) :
    measured w u x = x ⬝ᵥ (G *ᵥ x) + 2 * (G *ᵥ u ⬝ᵥ x) + u ⬝ᵥ (G *ᵥ u) := by
  change (∑ f, w f * (signed f (x+u))^2) = _
  rw [← PlaneWeights.power,← a]
  simp only [Matrix.mulVec_add,add_dotProduct,dotProduct_add]
  rw [MetricCore.swap (Mutual.symmetric a) u x,dotProduct_comm (G *ᵥ u) x]
  ring

theorem separated (m : Distinction C) {G R : Mat} {w : B → ℝ}
    (a : ∀ x, G *ᵥ x = response w x) (u : Vec) :
    unseen C w R u ↔
      (∀ x, (R *ᵥ x) ⬝ᵥ (G *ᵥ R *ᵥ x) = x ⬝ᵥ (G *ᵥ x)) ∧ Rᵀ *ᵥ G *ᵥ u = G *ᵥ u := by
  constructor
  · intro h
    have q (x : Vec) : measured w u (R *ᵥ x) = measured w u x :=
      single ((recover C _ _ m _ _).mp (h x))
    have both (x : Vec) :
        (R *ᵥ x) ⬝ᵥ (G *ᵥ R *ᵥ x) = x ⬝ᵥ (G *ᵥ x) ∧
        (G *ᵥ u) ⬝ᵥ (R *ᵥ x) = (G *ᵥ u) ⬝ᵥ x := by
      have t := q x
      have b := q (-x)
      rw [parts a,parts a] at t b
      simp only [Matrix.mulVec_neg,neg_dotProduct,dotProduct_neg,neg_neg] at b
      constructor <;> linarith
    refine ⟨fun x => (both x).1,?_⟩
    funext i
    have r := (both (Pi.single i 1)).2
    rwa [Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,dotProduct_single,dotProduct_single,
      mul_one,mul_one] at r
  · rintro ⟨e,f⟩ x
    apply propagate
    apply Linked.step (r:=()) trivial
    rw [parts a,parts a,e]
    rw [Matrix.dotProduct_mulVec (G *ᵥ u) R x,← Matrix.mulVec_transpose,f]

theorem possible (m : Distinction C) {p : Mat × Mat} {w : B → ℝ}
    (u : Prob w) (a : ∀ x, p.1 *ᵥ x = response w x) (b : ∀ k, skew (boost p k))
    {v : Vec} (h : unseen C w p.2 v) :
    p.1 = 1 ∧ (p.2 = Θ ∨ p.2 = -Θ) ∧ p.2 *ᵥ v = v := by
  obtain ⟨c,k⟩ := Mutual.product p (Mutual.symmetric a) b
  obtain ⟨n,t⟩ := (separated C m a v).mp h
  obtain ⟨g,s⟩ := MetricCore.upToSign (Mutual.symmetric a) (Mutual.diagonal a u)
    (Mutual.positive a u) k n
  rw [g,Matrix.one_mulVec] at t
  refine ⟨g,s,?_⟩
  rcases s with s|s
  · rwa [s,MetricCore.symmetric,← s] at t
  · rwa [s,Matrix.transpose_neg,MetricCore.symmetric,← s] at t

theorem rigid (m : Distinction C) {p : Mat × Mat} {w : B → ℝ}
    (u : Prob w) (a : ∀ x, p.1 *ᵥ x = response w x)
    (h : shifted C w p.2) (b : ∀ k, skew (boost p k)) : p = ground := by
  obtain ⟨v,⟨i,j,ne⟩,h⟩ := h
  obtain ⟨g,s,t⟩ := possible C m u a b h
  refine Prod.ext g (s.resolve_right fun bad => ne ?_)
  rw [bad,Matrix.neg_mulVec,thetaMatrix_action] at t
  have r := congrFun t i
  have k := congrFun t j
  simp only [Pi.neg_apply,theta] at r k
  linarith

theorem weaker {w : B → ℝ} {R : Mat} (h : invisible C w R) : shifted C w R := by
  let u : Vec := BinaryComparison.label (d:=2) 0 - BinaryComparison.label (d:=2) 1
  refine ⟨u,⟨0,1,by norm_num [u,BinaryComparison.label]⟩,?_⟩
  intro x T t w a
  obtain ⟨f,s,k⟩ := t.2 () trivial
  exact h x T ⟨t.1,fun _ _ => ⟨fun q => f (q 0 1),fun _ => s _,k⟩⟩ w a

theorem power_theta (x : Vec) :
    (Θ *ᵥ x) ⬝ᵥ ((1:Mat) *ᵥ Θ *ᵥ x) = x ⬝ᵥ ((1:Mat) *ᵥ x) := by
  rw [Matrix.one_mulVec,Matrix.one_mulVec,thetaMatrix_action]
  exact theta_isometry x x

theorem offsets (m : Distinction C) {p : Mat × Mat} {w : B → ℝ}
    (u : Prob w) (a : ∀ x, p.1 *ᵥ x = response w x) (b : ∀ k, skew (boost p k))
    (v : Vec) (ne : ∃ i j, v i ≠ v j) :
    unseen C w p.2 v ↔ p = ground ∧ ∑ i, v i = 0 := by
  constructor
  · intro h
    have t := rigid C m u a ⟨v,ne,h⟩ b
    have e := (possible C m u a b h).2.2
    subst p
    change Θ *ᵥ v = v at e
    rw [thetaMatrix_action] at e
    have k := congrFun e 0
    norm_num [theta,mean] at k
    exact ⟨rfl,by linarith⟩
  · rintro ⟨rfl,z⟩
    refine (separated C m a v).mpr ⟨power_theta,?_⟩
    change Θᵀ *ᵥ (1:Mat) *ᵥ v = (1:Mat) *ᵥ v
    rw [Matrix.one_mulVec,MetricCore.symmetric,thetaMatrix_action]
    funext i
    simp [theta,mean,z]

theorem zero_iff (m : Distinction C) {p : Mat × Mat} {w : B → ℝ}
    (u : Prob w) (a : ∀ x, p.1 *ᵥ x = response w x) (b : ∀ k, skew (boost p k)) :
    unseen C w p.2 0 ↔ p.1 = 1 ∧ (p.2 = Θ ∨ p.2 = -Θ) := by
  constructor
  · intro h
    obtain ⟨g,t,_⟩ := possible C m u a b h
    exact ⟨g,t⟩
  · rintro ⟨g,t⟩
    refine (separated C m a 0).mpr ⟨?_,by simp⟩
    rw [g]
    rcases t with h|h
    · rw [h]
      exact power_theta
    · intro x
      rw [h,Matrix.neg_mulVec,Matrix.mulVec_neg,neg_dotProduct,dotProduct_neg,neg_neg]
      exact power_theta x
end
end Physics.SingleReading

namespace Physics.Mutual
open Single PlaneWeights SoundDistinction ThermalClosure
open FieldTheory.Foundation Equilibrium.ThermalTable
open scoped Matrix
noncomputable section
universe a
variable {W : Type a} (C : W → Prop)

section Boosts
open Palomar.Planar (skew boost)

def candidate (p : Mat × Mat) :=
  ∃ w : (Ix → Bool) → ℝ, Prob w ∧ (∀ x, p.1 *ᵥ x = response w x) ∧
    SingleReading.shifted C w p.2 ∧ ∀ k, skew (boost p k)

theorem scaled (r : ℝ) : ∀ k, skew (boost (1,r • thetaMatrix (m:=2)) k) := by
  let p : Mat × Mat := (1,r • thetaMatrix (m:=2))
  have q' (x y : Vec) : polarized p x y = r * q x y := by
    rw [← signed_chart]
    unfold polarized p ground
    simp only [Matrix.smul_mulVec,euclidean,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]
  intro k i j
  change sg i * boostMatrix p k i j + sg j * boostMatrix p k j i = 0
  simp only [boostMatrix,fromSeed,q',q_axis,space,axis]
  ring

def uniform5 (_ : Ix → Bool) := 1 / (Fintype.card (Ix → Bool) : ℝ)

theorem base : Prob uniform5 ∧ ∀ x : Vec, (1 : Mat) *ᵥ x = response uniform5 x :=
  ⟨⟨fun _ => by unfold uniform5; positivity,by simp [uniform5]⟩,
    fun x => (Matrix.one_mulVec x).trans (uniform_response (w:=uniform5) (fun _ => rfl) x).symm⟩

theorem flip_table (w : (Ix → Bool) → ℝ)
    (a : ∀ x, (1:Mat) *ᵥ x = response w x) : invisible C w (thetaMatrix (m:=2)) := by
  intro x
  apply propagate
  apply Linked.step (r:=()) trivial
  funext i j
  simp only [expand a,Matrix.one_mulVec,thetaMatrix_action]
  have t : theta (m:=2) x ⬝ᵥ theta (m:=2) x = x ⬝ᵥ x := theta_isometry x x
  rw [t]
  simp only [theta]
  ring

theorem canonical : candidate C ground :=
  ⟨uniform5,base.1,base.2,SingleReading.weaker C (flip_table C _ base.2),
    by simpa only [one_smul,ground] using scaled 1⟩

theorem without (m : ¬Distinction C) (r : ℝ) :
    candidate C (1,r • thetaMatrix (m:=2)) := by
  refine ⟨uniform5,base.1,base.2,SingleReading.weaker C ?_,scaled r⟩
  intro _ T t w a
  exact (m ((distinction_iff C).mpr ⟨w,t.1 _ _ a⟩)).elim

theorem unique_candidate : (∃! p, candidate C p) ↔ Distinction C := by
  constructor
  · intro h
    by_contra bad
    have eq := congrArg Prod.snd (h.unique (without C bad 0) (without C bad 1))
    have e : (0:Mat) = thetaMatrix (m:=2) := by simpa only [zero_smul,one_smul] using eq
    have one := (twice 2).1
    rw [← e,zero_mul] at one
    exact zero_ne_one one
  · intro m
    refine ⟨ground,canonical C,fun p hp => ?_⟩
    obtain ⟨_,u,a,h,b⟩ := hp
    exact SingleReading.rigid C m u a h b

theorem inference {L : Type u} {G : Type v} (S : Foundation.Root.Consequence L G) :
    (∃! p, candidate S.CI p) ↔ S.MU := by
  rw [unique_candidate,distinction_iff]
  rfl

end Boosts
end
end Physics.Mutual

namespace Physics.Temperature
open PlaneWeights Mutual Single
open FieldTheory.Vacuum.WeylBasis Equilibrium.Heat Filter
open scoped Matrix Topology
noncomputable section

variable {n : ℕ}
local notation "I" => Fin (n+3)
local notation "B" => (I → Bool)
local notation "M" => Matrix I I ℝ

def bias (b : Temp) (i : Mode) := 1 - 2 * fermi b.val i

theorem positive (b : Temp) (i : Mode) : 0 < bias b i := by
  have g := Real.one_lt_exp_iff.mpr (mul_pos b.property (gap_pos i))
  unfold bias fermi
  rw [mul_one_div,sub_pos,div_lt_iff₀ (by positivity)]
  linarith

theorem monotone (i : Mode) : Monotone (fun b => bias b i) := by
  intro a b le
  have k := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (show a.val ≤ b.val from le) (gap_pos i).le)
  have j := one_div_le_one_div_of_le (show 0 < 1 + Real.exp (a.val*gap i) by positivity)
    (add_le_add_right k 1)
  unfold bias fermi
  linarith

def correlation (w : B → ℝ) (i j : I) :=
  ∑ f, w f * Dynamics.Opening.sign f i * Dynamics.Opening.sign f j

theorem factorized (b : Temp) (e : I ↪ Mode) {i j : I} (ne : i ≠ j) :
    correlation (table (resolved.family b) e) i j = bias b (e i) * bias b (e j) := by
  let δ : Bool → ℝ := fun t => if t then 1 else -1
  let p (k : I) (t : Bool) :=
    chance b.val (e k) t * (if k = i then δ t else 1) * (if k = j then δ t else 1)
  have row (k : I) : ∑ t, p k t =
      (if k = i then -bias b (e i) else 1) * (if k = j then -bias b (e j) else 1) := by
    by_cases a : k = i
    · subst k
      simp [p,ne,bias,δ,chance]
      ring
    by_cases z : k = j
    · subst k
      simp [p,a,bias,δ,chance]
      ring
    simp [p,a,z,chance]
  calc
    _ = ∑ f : B, ∏ k, p k (f k) := by
      refine Finset.sum_congr rfl fun f _ => ?_
      change table (state b.val) e f * _ * _ = _
      simp only [table,Equilibrium.Heat.factor,Complex.ofReal_re,p,Finset.prod_mul_distrib]
      simp [Dynamics.Opening.sign,δ]
    _ = ∏ k, ∑ t, p k t := (Fintype.prod_sum (κ := fun _ : I => Bool) p).symm
    _ = _ := by
      simp only [row,Finset.prod_mul_distrib]
      simp

def reads (z : Profile) (e : I ↪ Mode) (w : B → ℝ) (F : Filter Temp) :=
  Tendsto (fun b => table (z.family b) e) F (𝓝 w)

theorem forces {i j : I} (ne : i ≠ j) {e : I ↪ Mode} {w : B → ℝ} {F : Filter Temp}
    (l : reads resolved e w F) (z : correlation w i j = 0) : F ≤ atBot := by
  have c : Continuous (fun a : B → ℝ => correlation a i j) :=
    continuous_finsetSum _ fun f _ => ((continuous_apply f).mul continuous_const).mul continuous_const
  have t : Tendsto (fun b : Temp => bias b (e i) * bias b (e j)) F (𝓝 0) := by
    rw [← z]
    exact ((c.tendsto w).comp l).congr (fun b => factorized b e ne)
  refine tendsto_id'.mp (tendsto_atBot.mpr fun b => ?_)
  filter_upwards [t.eventually_lt_const (mul_pos (positive b (e i)) (positive b (e j)))] with d lt
  by_contra! h
  exact lt.not_ge (mul_le_mul (monotone _ h.le) (monotone _ h.le)
    (positive _ _).le (positive _ _).le)

theorem reading_iff {e : I ↪ Mode} {w : B → ℝ} {F : Filter Temp} [F.NeBot] (h : F ≤ atBot) :
    reads resolved e w F ↔ hotTable resolved e w := by
  constructor
  · intro l
    let U : B → ℝ := fun _ => 1 / (Fintype.card B : ℝ)
    have k : hotTable resolved e U := (endpoint e _).mpr fun _ => rfl
    have t : reads resolved e U atBot := tendsto_pi_nhds.mpr k
    exact (tendsto_nhds_unique (Tendsto.mono_left t h) l) ▸ k
  · intro k
    have t : reads resolved e w atBot := tendsto_pi_nhds.mpr k
    exact Tendsto.mono_left t h

theorem calibrated {e : I ↪ Mode} {w : B → ℝ} {F : Filter Temp} [F.NeBot]
    (l : reads resolved e w F) (id : ∀ x, (1 : M) *ᵥ x = response w x) :
    F ≤ atBot ∧ hotTable resolved e w := by
  have h : F ≤ atBot := forces (i:=0) (j:=1) (by simp) l (by
    rw [correlation,← Mutual.entry id]
    simp)
  exact ⟨h,(reading_iff h).mp l⟩
end
end Physics.Temperature

namespace Physics.OwnPlanes
open SoundDistinction PlaneWeights ThermalClosure Mutual Single
open FieldTheory.Foundation FieldTheory.Vacuum.WeylBasis Equilibrium.ThermalTable
open Equilibrium.Heat hiding response
open Filter
open scoped Topology Matrix
noncomputable section
universe a u v
variable {W : Type a} (C : W → Prop)

section Readings
variable {n : ℕ}
local notation "I" => Fin (n+3)
local notation "B" => (I → Bool)
local notation "M" => Matrix I I ℝ

def possible (z : Profile) (e : I ↪ Mode) (w : B → ℝ) :=
  w ∈ closure (Set.range fun b => table (z.family b) e)

theorem possible_iff (z : Profile) (e : I ↪ Mode) (w : B → ℝ) :
    possible z e w ↔ ∃ F : Filter Temp, F.NeBot ∧ Temperature.reads z e w F := by
  constructor
  · exact fun a => ⟨_,comap_neBot_iff_frequently.mpr (mem_closure_iff_frequently.mp a),tendsto_comap⟩
  · rintro ⟨F,nf,l⟩
    exact mem_closure_of_tendsto l (Eventually.of_forall fun b => Set.mem_range_self b)

theorem limit_prob {z : Profile} (norm : ∀ b, z.family b 1 = 1) {e : I ↪ Mode} {w : B → ℝ}
    (l : possible z e w) : Prob w := by
  have closed : IsClosed {u : B → ℝ | Prob u} :=
    (isClosed_le (f:=fun _ => (0:B → ℝ)) (g:=id) continuous_const continuous_id).inter
      (isClosed_eq (continuous_finsetSum _ fun f _ => continuous_apply f) continuous_const)
  have sub : Set.range (fun b => table (z.family b) e) ⊆ {u : B → ℝ | Prob u} := by
    rintro _ ⟨b,rfl⟩
    exact prob_any e _ (norm b)
  exact closure_minimal sub closed l

def along (z : Profile) (p : M × M) (F : Filter Temp) :=
  ∃ (e : I ↪ Mode) (w : B → ℝ), Temperature.reads z e w F ∧
    (∀ x, p.1 *ᵥ x = response w x) ∧ invisible C w p.2

theorem uniform_iff (e : I ↪ Mode) (w : B → ℝ) :
    (possible resolved e w ∧ ∀ x, (1:M) *ᵥ x = response w x) ↔
    ∀ f, w f = 1 / (Fintype.card B : ℝ) := by
  rw [← endpoint e w,possible_iff]
  constructor
  · rintro ⟨⟨F,nf,l⟩,a⟩
    exact (Temperature.calibrated l a).2
  · intro k
    exact ⟨⟨atBot,inferInstance,tendsto_pi_nhds.mpr k⟩,
      fun x => (Matrix.one_mulVec x).trans (covariance k x).symm⟩

end Readings

def responds (z : Profile) (p : Mat × Mat) :=
  ∃ (e : Ix ↪ Mode) (w : (Ix → Bool) → ℝ), possible z e w ∧
    (∀ x, p.1 *ᵥ x = response w x) ∧ SingleReading.shifted C w p.2

def observes (z : Profile) (p : Mat × Mat) (F : Filter Temp) :=
  ∃ (e : Ix ↪ Mode) (w : (Ix → Bool) → ℝ), Temperature.reads z e w F ∧
    (∀ x, p.1 *ᵥ x = response w x) ∧ SingleReading.shifted C w p.2

theorem observes_iff (z : Profile) (p : Mat × Mat) :
    responds C z p ↔ ∃ F : Filter Temp, F.NeBot ∧ observes C z p F := by
  constructor
  · rintro ⟨e,w,t,a,h⟩
    obtain ⟨F,nf,l⟩ := (possible_iff z e w).mp t
    exact ⟨F,nf,e,w,l,a,h⟩
  · rintro ⟨F,nf,e,w,l,a,h⟩
    exact ⟨e,w,(possible_iff z e w).mpr ⟨F,nf,l⟩,a,h⟩

theorem extract {z : Profile} {p : Mat × Mat} {F : Filter Temp}
    (t : along C z p F) : observes C z p F := by
  obtain ⟨e,w,l,a,h⟩ := t
  exact ⟨e,w,l,a,SingleReading.weaker C h⟩

theorem direction {F : Filter Temp} [F.NeBot] :
    observes C resolved ground F ↔ F ≤ atBot := by
  constructor
  · rintro ⟨e,w,l,a,_⟩
    exact (Temperature.calibrated l a).1
  · intro h
    obtain ⟨e⟩ := modes 5
    have u : hotTable resolved e uniform5 := (endpoint e _).mpr fun _ => rfl
    have a : ∀ x : Vec, (1:Mat) *ᵥ x = response uniform5 x :=
      fun x => (Matrix.one_mulVec x).trans (covariance u x).symm
    exact extract C ⟨e,uniform5,(Temperature.reading_iff h).mpr u,a,flip_table C _ a⟩

theorem standard_response : responds C resolved ground :=
  (observes_iff C _ _).mpr ⟨atBot,inferInstance,(direction C).mpr le_rfl⟩

theorem lock (m : Distinction C) {p : Mat × Mat} {D : Cov} {A : Planes} {z : Profile}
    (r : responds C z p) (norm : ∀ b, z.family b 1 = 1) (q : readPlanes p D A) :
    p = ground ∧ A = standard := by
  obtain ⟨e,w,l,a,h⟩ := r
  have eq : p = ground := SingleReading.rigid C m (limit_prob norm l) a h fun k =>
    (((Palomar.Planar.planes_stock p D A).mpr q).1 k).1
  exact ⟨eq,force_planes (D:=D) (eq ▸ q)⟩

open FieldTheory.Cartan

def meet (p : Mat × Mat) (E : Set Patch) (A : Set Cov) (q : ℝ × Planes) :=
  ∃ v ∈ E, ∃ x ∈ v.U, ∃ D ∈ A, ∃ k : ℝ,
    curvatureRicci (FieldVacuum.curvature v.E v.Γ x) 0 0 = -3*k^2 ∧
    measuredBracket k D q.1 ∧ readPlanes p D q.2
end
end Physics.OwnPlanes
