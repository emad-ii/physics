module

public import Derivations.PlaneComparison
public import Derivations.VacuumComparison

@[expose] public section

namespace Physics.Comparison
noncomputable section
open Foundation.Root Single Equilibrium.Heat
universe u v

def scores (A : Words) (P : Pairs) : Prop :=
  ∀ d, ScoreComparison.closedWords (A (d+3)) ∧
    ∃ B : ScoreComparison.Lift (d+3), Exact (fun _ => True) ScoreComparison.record B ∧
      ScoreComparison.presents B (P d)

theorem scores_iff (A : Words) (P : Pairs) : scores A P ↔ Entailment.compatible A P := by
  unfold scores Entailment.compatible
  apply forall_congr'
  intro d
  rw [ScoreComparison.closed_iff,ScoreComparison.first,Score.supported_iff]

def index (h : ℝ) (d : ℕ) : Prop :=
  let C := Uniform.uniform (d+1) h
  ∃ r, Exact C.admissible C.vacuum r ∧ Informative (C.vacuum r)

def accepts (h : ℝ) (d : ℕ) (v : Patch) : Prop :=
  let C := Uniform.uniform (d+1) h
  ∃ r, Exact C.admissible C.vacuum r ∧ Informative (C.vacuum r) ∧
    ∃ w : C.Field, HEq w.val (Uniform.patchEquiv.symm v) ∧ C.vacuum r w

theorem accepts_iff (h : ℝ) (d : ℕ) (v : Patch) : accepts h d v ↔ accepted h d v := by
  constructor
  · rintro ⟨r,hr,live,w,eq,vac⟩
    have dim := (Uniform.exactVacuum h (d+1)).mp ⟨r,hr,live⟩
    obtain rfl : d = 2 := by omega
    have e : Uniform.patchEquiv w.val = v :=
      Uniform.patchEquiv.eq_symm_apply.mp (eq_of_heq eq)
    rw [accepted_iff,← e]
    exact (Uniform.vacuumFour h (fun s => Uniform.Admissible h s.1 s.2) r hr.1 w).mp vac
  · intro hv
    have dim := (RealContinuation.uniqueVacuum h d).mp hv.choose
    subst d
    obtain ⟨r,hr,live⟩ := (Uniform.exactVacuum h 3).mpr rfl
    have e := (accepted_iff h v).mp hv
    let w : (Uniform.uniform 3 h).Field := ⟨Uniform.patchEquiv.symm v,e.1⟩
    exact ⟨r,hr,live,w,HEq.rfl,
      (Uniform.vacuumFour h (fun s => Uniform.Admissible h s.1 s.2) r hr.1 w).mpr e⟩

def fields (h : ℝ) (d : ℕ) (E : Set Patch) : Prop :=
  ∀ v, v ∈ E ↔ accepts h d v

def operators (p : Single.Mat × Single.Mat) (A : Set Cov) : Prop :=
  ∀ C, C ∈ A ↔ ScalarRecovery.accepts p C

variable {L : Type u} {G : Type v} (S : Consequence L G)

def step (h : ℝ) : Node → Trial → Prop
  | .words, x => ∀ n f, f ∈ (x .words : Words) n ↔ ∃ a, ∀ i, f i = true → S.CI a
  | .scores, x => scores (x .words) (x .scores)
  | .index, x => index h (x .index).1 ∧ HEq (x .index).2 (x .scores (x .index).1)
  | .fields, x => fields h (x .index).1 (x .fields)
  | .operators, x => operators (x .index).2 (x .operators)
  | .planes, x => PlaneComparison.samples (x .fields) (x .operators) (x .planes)

theorem step_iff (h : ℝ) (i : Node) (x : Trial) :
    step S h i x ↔ Entailment.step (source S) h i x := by
  cases i with
  | words => exact forall_congr' fun _ => forall_congr' fun f =>
      iff_congr Iff.rfl (Equilibrium.Context.attainable_iff S f).symm
  | scores => exact scores_iff _ _
  | index =>
    exact (and_congr_left' (Uniform.stable_iff_exact h ((x .index).1+1)).symm).trans
      (Corollaries.countStep_iff (source S) h .index x)
  | fields => exact forall_congr' fun v => iff_congr Iff.rfl (accepts_iff h _ v)
  | operators => exact forall_congr' fun C => iff_congr Iff.rfl (ScalarRecovery.accepts_iff _ C)
  | planes => exact PlaneComparison.samples_iff _ _ _

def run (y : (ℝ → Trial) × AllScales) : Prop :=
  (∀ h i, step S h i (y.1 h)) ∧ Assembles y.1 y.2

theorem run_iff (y : (ℝ → Trial) × AllScales) : run S y ↔ Entailment.run S y := by
  simp only [run,Entailment.run,step_iff]

theorem complete (y : (ℝ → Trial) × AllScales) :
    run S y ↔ S.MU ∧ y = (values,determinedLaw) :=
  (run_iff S y).trans (Entailment.chain S y)

def positive (z : AllScales) : Candidate := (fun h => z.1 h.val,fun h => z.2 h.val)

open Dynamics.OneStructure Dynamics.SolutionLaw

private theorem inference_of_geometric {H n p C g r a} (h : geometric S H n p C g r a) : S.MU := by
  obtain ⟨_,_,_,_,q,_⟩ := h.1.1
  exact ((Physics.scored S _ _).mp q).1

private theorem geometric_iff_raw (m : S.MU) (H : Cal) (n p C g r a) :
    geometric S H.val n p C g r a ↔ raw H.val n p C g r a := by
  have full : Equilibrium.Context.patterns S = cube := by
    funext k
    apply Finset.eq_univ_of_forall
    intro f
    simp only [Equilibrium.Context.patterns, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Equilibrium.Context.all_of_mu S m f
  rw [geometric,raw,Physics.comparison,full,SignedSpin.normal_iff H.property.ne' H,
    nearby_solution H.val H]

theorem presents_at {y} (hy : run S y) (H : Cal) (n p C g r a) :
    geometric S H.val n p C g r a ↔ (y.2.1 H.val).covers n p C g r ∧ a = y.2.2 H.val := by
  obtain ⟨m,rfl⟩ := (complete S y).mp hy
  exact (geometric_iff_raw S m H n p C g r a).trans (projected H.val ..)

theorem models_iff (z : Candidate) :
    z ∈ physicalModels S ↔ ∃! y, run S y ∧ z = positive y.2 := by
  constructor
  · rintro ⟨live,agree⟩
    obtain ⟨_,_,_,_,_,_,ok⟩ := live ⟨1,one_pos⟩
    have h := (complete S _).mpr ⟨inference_of_geometric S ok,rfl⟩
    have each (H : Cal) : (z.1 H,z.2 H) = (determinedLaw.1 H.val,determinedLaw.2 H.val) :=
      eq_of_coverage (geometric S) H.val _ _ (live H) (agree H) (presents_at S h H)
    exact ⟨_,⟨h,Prod.ext (funext fun H => congrArg Prod.fst (each H))
      (funext fun H => congrArg Prod.snd (each H))⟩,fun y t => ((complete S y).mp t.1).2⟩
  · rintro ⟨y,⟨hy,rfl⟩,_⟩
    refine ⟨fun H => ?_,presents_at S hy⟩
    obtain ⟨n,p,C,g,r,a,ok⟩ := has_row H.val
    exact ⟨n,p,C,g,r,a,(geometric_iff_raw S ((complete S y).mp hy).1 H ..).mpr ok⟩

theorem positive_iff (z : Candidate) :
    (∃! y, run S y ∧ z = positive y.2) ↔ S.MU ∧ z = positive determinedLaw := by
  constructor
  · rintro ⟨y,⟨r,h⟩,_⟩
    obtain ⟨m,rfl⟩ := (complete S y).mp r
    exact ⟨m,h⟩
  · rintro ⟨m,h⟩
    exact ⟨(values,determinedLaw),⟨(complete S _).mpr ⟨m,rfl⟩,h⟩,
      fun y hy => ((complete S y).mp hy.1).2⟩

end
end Physics.Comparison

namespace Physics.Entries
noncomputable section
open Foundation.Root Single Dynamics.OneStructure Equilibrium.Heat RealContinuation Entailment
open Equilibrium.Context (patterns)
open Observables (massiveCovariances)
universe u v
variable {L : Type u} {G : Type v} (S : Consequence L G)

abbrev Pair := (ℝ → Trial) × AllScales
def found : Pair := (values,determinedLaw)

theorem six (y : Pair) : run S y ↔ S.MU ∧ y = found :=
  Entailment.chain S y

def Holds (J : Set Node) (y : Pair) : Prop :=
  (∀ h, ∀ i ∈ J, step (source S) h i (y.1 h)) ∧ Assembles y.1 y.2

def unit : Cov := FieldTheory.Scalar.RoundClosed.massiveResolvent 1 one_pos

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
