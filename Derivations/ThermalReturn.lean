module

public import Derivations.Corollaries
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

@[expose] public section

namespace Physics.ThermalReturn
noncomputable section
open FieldTheory.Vacuum WeylBasis WeylOccupation FieldEvolution ConcreteWeyl ModeReadings
open Equilibrium.Heat Equilibrium.ThermalTable Foundation.Root Single Entailment RealContinuation
open Dynamics.OneStructure Dynamics.SolutionLaw Filter
open scoped ComplexOrder Topology
local notation "A" => FieldAlgebra
local notation "St" => State FieldAlgebra
local notation "occ" => Equilibrium.Heat.number
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000
universe u v
variable {L : Type u} {G : Type v} (S : Consequence L G)

private theorem swap (l k : Bool × Mode) : letter lower l * letter lower k =
    -(letter lower k * letter lower l) + if k = (!l.1,l.2) then 1 else 0 := by
  obtain ⟨_ | _,i⟩ := l <;> obtain ⟨v,j⟩ := k
  · have h := exchange i (v,j)
    cases v <;> simpa [letter,delta,@eq_comm _ i j] using h
  cases v
  · have h := exchange j (true,i)
    simp_all [letter,delta]
  · simpa [letter] using congrArg star (anticomm j i)

private theorem ends (l : Bool × Mode) (u : List (Bool × Mode)) (h : (!l.1,l.2) ∉ u) :
    letter lower l * (word lower u * letter lower l) = 0 := by
  induction u with
  | nil =>
    simp only [word,one_mul,letter]
    split
    exacts [by simpa using congrArg star (square l.2),square l.2]
  | cons k u ih =>
    rw [List.mem_cons,not_or] at h
    rw [word,mul_assoc,← mul_assoc,swap,ite_eq_right (Ne.symm h.1),add_zero,neg_mul,mul_assoc,
      ih h.2,mul_zero,neg_zero]

private theorem vanish (w : List (Bool × Mode)) (δ : A →ₗ[ℂ] ℂ) (c : ∀ i x, δ (occ i * x) = δ (x * occ i))
    (z : ∀ s : List Mode, δ (s.map occ).prod = 0) : δ (word lower w) = 0 := by
  induction hn : w.length using Nat.strong_induction_on generalizing w δ with
  | h n ih =>
    rcases w with _ | ⟨⟨t,i⟩,x⟩
    · exact z []
    have pair : letter lower (t,i) * letter lower (!t,i) = if t then occ i else 1 - occ i := by
      cases t
      exacts [eq_sub_of_add_eq (mixed i),rfl]
    by_cases m : (!t,i) ∈ x
    · obtain ⟨u,v,rfl⟩ := List.append_of_mem m
      have low a (h : a.length < u.length + v.length + 2) δ c z :=
        ih _ (by simp at hn; omega) a δ c z rfl
      clear hn ih m
      induction u using List.reverseRecOn generalizing v with
      | nil =>
        have k := low v (by simp) (δ ∘ₗ LinearMap.mulLeft ℂ (occ i)) (fun j x => by
          have e : Commute (occ i) (occ j) := by
            by_cases e : j = i
            exacts [e ▸ rfl,event_comm (number_proj i) true (other e true)]
          change δ (occ i * (occ j * x)) = δ (occ i * (x * occ j))
          rw [← mul_assoc,e.eq,mul_assoc,c,mul_assoc]) fun s => z (i::s)
        rw [List.nil_append,word,word,← mul_assoc,pair]
        cases t <;> simp_all [sub_mul,low v (by simp) δ c z]
      | append_singleton u k ihu =>
        have a := ihu (k::v) fun a h => low a (by simp at h ⊢; omega)
        have b := low ((t,i)::(u++v)) (by simp) δ c z
        simp only [word,word_append,mul_one,mul_assoc] at a b ⊢
        rw [← mul_assoc (letter lower k),swap,add_mul,neg_mul,mul_assoc]
        split <;> simp [mul_add,a,b]
    · let l := letter lower (t,i)
      have e : l * l = 0 := by simpa [word] using ends (t,i) [] (by simp)
      have g : l = l * letter lower (!t,i) * l := by
        rw [mul_assoc,swap (!t,i)]; simp [mul_add,← mul_assoc,l,e]
      have cc x : δ (l * letter lower (!t,i) * x) = δ (x * (l * letter lower (!t,i))) := by
        rw [pair]; cases t <;> simp [sub_mul,mul_sub,c]
      change δ (l * _) = 0
      rw [g,mul_assoc _ l,cc,← mul_assoc,mul_assoc l,ends _ x m,zero_mul,map_zero]

theorem free_energy (b : ℝ) (φ : St) : φ = state b ↔
    (∀ s : Finset Mode, Minimizes b (levels (.subtype (· ∈ s))) (table φ (.subtype (· ∈ s)))) ∧
      ∀ i x, φ (occ i * x) = φ (x * occ i) := by
  refine ⟨?_,fun ⟨m,c⟩ => ?_⟩
  · rintro rfl
    exact ⟨fun s => (unique_optimum _ b _).mpr rfl,fun i => ((spec b).2 i).central⟩
  have k (s : List Mode) : φ (s.map occ).prod = state b (s.map occ).prod := by
    let e : {i // i ∈ s.toFinset} ↪ Mode := .subtype _
    have k n (l : List Mode) (h : ∀ i ∈ l, i ∈ s.toFinset) :
        φ (block e n * (l.map occ).prod) = state b (block e n * (l.map occ).prod) := by
      induction l with
      | nil =>
        have r (χ : St) := (Complex.nonneg_iff.mp (map_nonneg χ (block_proj e n).nonneg)).2
        simpa using Complex.ext (congrFun ((unique_optimum e b _).mp (m _)) n)
          ((r φ).symm.trans (r _))
      | cons i l ih =>
        rw [List.map_cons,List.prod_cons,← mul_assoc,block,show occ i = occ (e ⟨i,h i (by simp)⟩)
          from rfl,spectral_event e n (Finset.nodup_toList _) (by simp)]
        split
        exacts [ih fun j hj => h j (by simp [hj]),by simp]
    rw [← one_mul (s.map occ).prod,← exhaustive e,Finset.sum_mul,map_sum,map_sum]
    exact Finset.sum_congr rfl fun n _ => k n s (by simp)
  have w ls := vanish ls (φ.toLinearMap - (state b).toLinearMap)
    (fun i x => congrArg₂ (· - ·) (c i x) (((spec b).2 i).central x)) fun s => sub_eq_zero.mpr (k s)
  have e : (⟨φ.toLinearMap,map_continuous φ⟩ : A →L[ℂ] ℂ) =
      ⟨(state b).toLinearMap,map_continuous (state b)⟩ :=
    ContinuousLinearMap.ext_on mode_words_dense (by
      rintro _ ⟨ls,rfl⟩
      have k := w (ls.map (relabel plus))
      rw [lower,unswitch] at k
      exact sub_eq_zero.mp k)
  exact DFunLike.ext _ _ (DFunLike.congr_fun e :)

private theorem balanced (φ : St) :
    (∃ r, Balanced fieldEvolution r φ) ↔ ∃ c : Temp, φ = state c :=
  ⟨fun ⟨_,h⟩ => have ⟨c,h,_⟩ := (classify _ _).mp h; ⟨⟨c,h.1⟩,h.2.2⟩,fun ⟨c,e⟩ =>
    ⟨_,(classify _ _).mpr ⟨c,⟨c.2,rfl,e⟩,fun _ h => many (h.2.2.symm.trans e)⟩⟩⟩

def Slope (i : Mode) (b : ℝ) (φ : St) : Prop :=
  HasDerivAt (fun E => entropy fun t : Bool => if t then E / gap i else 1 - E / gap i) b
    (gap i * (φ (occ i)).re)

theorem unit (i : Mode) (c b : ℝ) : c = b ↔ Slope i b (state c) := by
  have g := (gap_pos i).ne'
  have p := (fermi_pos c i).ne'
  have o : 1 - fermi c i = Real.exp (c * gap i) * fermi c i := by unfold fermi; field_simp; ring
  have d : Slope i c (state c) := by
    have x := (hasDerivAt_id (gap i * fermi c i)).div_const (gap i)
    have m := (((Real.hasDerivAt_mul_log (by simp [g,p])).comp _ x).add
      ((Real.hasDerivAt_mul_log (by simp [g,p,o])).comp _ (x.const_sub 1))).neg
    rw [Slope,occupation,Complex.ofReal_re]
    convert m using 1
    · funext E; simp [entropy]
    · simp [g,o,Real.log_mul (Real.exp_pos _).ne' p]; field_simp; ring
  exact ⟨fun e => e ▸ d,fun e => d.unique e⟩

def ExtendsBy (P : Flow → ℝ → St → Prop) (F : Velocity) (φ : St) (p : Profile) : Prop :=
  HeatFlow F p.flow ∧ (∀ b, P p.flow b.val (p.family b)) ∧
    ∀ x, Tendsto (fun b => p.family b x) atTop (𝓝 (φ x))

def runBy (P : Flow → ℝ → St → Prop) (y : (ℝ → Trial) × AllScales) : Prop :=
  (∀ h i, step (source S) h i (y.1 h)) ∧ ∀ h, let x := y.1 h; let r := (y.2.1 h).report
    y.2.1 h = ⟨(x .index).1 + 3,(x .index).2,x .operators,(x .planes).1,(x .planes).2,x .fields,r⟩ ∧
    r.1 = PlaneRead.read (x .planes).2 ∧ ExtendsBy P r.1 r.2.1 (y.2.2 h) ∧
    ∀ u, r.2.2 u = r.2.1 (field u * star (field u))

variable {P : Flow → ℝ → St → Prop} (ok : ∀ b, 0 < b → ∀ φ, P fieldEvolution b φ ↔ φ = state b)
include ok
private theorem same {h : Cal} {F : Velocity} (fit : fits (solution h) F) (φ : St) (p : Profile) :
    ExtendsBy P F φ p ↔ Extends F φ p := by
  rw [ExtendsBy,Extends,flow_iff fit]
  refine and_congr_right fun e => and_congr_left' (forall_congr' fun b => ?_)
  rw [e]
  exact (ok b b.2 _).trans (kms_iff b.2 _).symm

theorem run_of (y) : runBy S P y ↔ run S y := by
  refine and_congr_right fun q => forall_congr' fun h => and_congr_right fun _ =>
    and_congr_right fun vel => and_congr_left' (same ok (h := ⟨1,one_pos⟩) ?_ _ _)
  have e := ((Corollaries.chain S h (J := Set.univ) (fun {_ _} _ _ => trivial) trivial _).mp
    fun i _ => q h i).2 .planes trivial
  exact (determined _ _).mpr (vel.trans (e ▸ PlaneRead.read_standard))
omit ok

theorem returns (y) (i : Mode) : (runBy S SpectralBalance y ↔ run S y) ∧
    (runBy S (fun _ b φ => (∀ s : Finset Mode, Minimizes b (levels (.subtype (· ∈ s)))
      (table φ (.subtype (· ∈ s)))) ∧ ∀ i x, φ (occ i * x) = φ (x * occ i)) y ↔ run S y) ∧
    (runBy S (fun α b φ => (∃ w, Balanced α w φ) ∧ Slope i b φ) y ↔ run S y) := by
  refine ⟨run_of S (fun _ => equilibrium_iff) y,
    run_of S (fun b _ φ => (free_energy b φ).symm) y,run_of S (fun b hb φ => ?_) y⟩
  rw [balanced]
  exact ⟨fun ⟨⟨c,e⟩,s⟩ => by rw [e] at s ⊢; rw [(unit i c b).mpr s],
    fun e => ⟨⟨⟨b,hb⟩,e⟩,e ▸ (unit i b b).mp rfl⟩⟩

end
end Physics.ThermalReturn
