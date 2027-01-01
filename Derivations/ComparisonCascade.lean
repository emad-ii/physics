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

theorem models_iff (z : Candidate) :
    z ∈ physicalModels S ↔ ∃! y, run S y ∧ z = positive y.2 := by
  rw [exact_answer]
  constructor
  · rintro ⟨m,rfl⟩
    exact ⟨(values,determinedLaw),⟨(complete S _).mpr ⟨m,rfl⟩,rfl⟩,
      fun y h => ((complete S y).mp h.1).2⟩
  · rintro ⟨y,⟨hy,rfl⟩,_⟩
    obtain ⟨m,rfl⟩ := (complete S y).mp hy
    exact ⟨m,rfl⟩

end
end Physics.Comparison
