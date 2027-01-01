module

public import Physics.Inference.Context
public import Physics.Cascade.Consequences
public import Physics.Cascade.EightCurrent
public import Physics.Cascade.EightGeometry
public import Physics.Cascade.EightMaxwell
public import Physics.Cascade.EightPulse
public import Physics.Cascade.EightCircle
public import Physics.Cascade.EightBridge
public import Physics.Cascade.FreeFall
public import Physics.Cascade.Kernel
public import Physics.Cascade.Opening
public import Physics.Cascade.Transfer
public import Physics.Cascade.ResponseField
public import Physics.Cascade.SignedAction
public import Physics.Cascade.VacuumReading

@[expose] public section

namespace Physics
noncomputable section
open Single hiding Report
open Dynamics.OneStructure Dynamics.SolutionLaw Equilibrium.Heat

structure Determination (s : Source) (T : Rows) : Prop where
  step : ∀ h, Local s h
  prefix_iff : ∀ h J, Prefix J → ∀ x, Passes s h J x ↔ ∀ i ∈ J, x i = values h i
  next : ∀ h J, Prefix J → ∀ x, Passes s h J x →
    ∀ i, (∀ j, prev j i → j ∈ J) → ∃! v, test s h i (Function.update x i v)
  complete : ∀ (J : ℝ → Set Node) (x : ℝ → Trial),
    (∀ h, Prefix (J h)) → (∀ h, Passes s h (J h) (x h)) →
    ∃! y, solved s y ∧ ∀ h i, i ∈ J h → y h i = x h i
  earliest : ∀ h x, x ≠ values h → ∃ i, x i ≠ values h i ∧ ¬test s h i x ∧
    ∀ j, number j < number i → x j = values h j ∧ test s h j x
  full : ∀ h x, (∀ i, test s h i x) ↔ x = values h
  simultaneous : ∀ x, solved s x ↔ x = values
  attained : ∀ h, ∃ n p C g r a, T h n p C g r a
  reconstruction : ∀ h x, (∀ i, test s h i x) → ∃! y, builds x y
  row : ∀ h n p C g r a, T h n p C g r a ↔
    ∃! x, (∀ i, test s h i x) ∧ presents x n p C g r a
  law : ∀ z, z ∈ models T ↔ ∃! x, solved s x ∧ Assembles x z
  answer : ∀ z, z ∈ models T ↔ z = determinedLaw
  physics : ∀ z, z ∈ models T → Consequences z
  excludes : ∀ z : AllScales, z ≠ determinedLaw →
    ∃ h n p C g r a, ¬(T h n p C g r a ↔ (z.1 h).covers n p C g r ∧ a = z.2 h)

private theorem closed : Determination allWords raw where
  step := Physics.local_iff
  prefix_iff := fun h _ cl => Physics.prefix_iff h cl
  next := by
    intro h J cl x ok i ready
    have e := Physics.next_value h cl ok ready
    exact ⟨values h i, (e _).mpr rfl, fun v hv => (e v).mp hv⟩
  complete := by
    intro J x cl ok
    refine ⟨values, ⟨(Physics.sequence_iff _).mpr rfl, ?_⟩, fun y q => (Physics.sequence_iff y).mp q.1⟩
    exact fun h i e => ((Physics.prefix_iff h (cl h) _).mp (ok h) i e).symm
  earliest := Physics.obstruction
  full := Physics.full_iff
  simultaneous := Physics.sequence_iff
  attained := Physics.has_row
  reconstruction := by
    intro h x hx
    rw [(Physics.full_iff h x).mp hx]
    exact ⟨_, (Physics.builds_iff h _).mpr rfl, fun _ => (Physics.builds_iff h _).mp⟩
  row := Physics.projects_iff
  law := Physics.lifts
  answer := Physics.raw_answer
  physics := fun z hz => ((Physics.raw_answer z).mp hz).symm ▸ Physics.physical
  excludes := by
    intro z ne
    by_contra no
    apply ne
    refine (Physics.raw_answer z).mp ⟨Physics.has_row, fun h n p C g r a => ?_⟩
    exact Classical.byContradiction fun b => no ⟨h, n, p, C, g, r, a, b⟩


open Foundation.Root
universe u v

def source {L : Type u} {G : Type v} (S : Consequence L G) : Source :=
  fun _ f => Equilibrium.Context.Attainable S f

open Single.Dimension (Comparison reference)
variable {L : Type u} {G : Type v} (S : Consequence L G)

private theorem cube_eq (m : S.MU) : Equilibrium.Context.patterns S = cube := by
  funext n
  apply Finset.eq_univ_of_forall
  intro f
  simp only [Equilibrium.Context.patterns, Finset.mem_filter, Finset.mem_univ, true_and]
  exact Equilibrium.Context.all_of_mu S m f

private theorem scored (d : ℕ) (p : M d × M d) :
    InferenceOpening.matchesScores (Equilibrium.Context.patterns S (d+3)) p ↔ S.MU ∧ p = pair d := by
  constructor
  · intro q
    have m : S.MU := by
      rw [Equilibrium.Context.bridge_patterns] at q
      exact (Equilibrium.Context.bridge_mu S).mp (necessary (Equilibrium.Context.premise S) (Equilibrium.Context.step S) q.2)
    rw [cube_eq S m] at q
    exact ⟨m, (Physics.each_pair d p).mp q⟩
  · rintro ⟨m,rfl⟩
    rw [cube_eq S m]
    exact (Physics.each_pair d _).mpr rfl

def joint (d : ℕ) (C : Comparison) (z : (M d × M d) × Set C.Field) : Prop :=
  InferenceOpening.matchesScores (Equilibrium.Context.patterns S (d+3)) z.1 ∧ realized C z.2

private theorem factor (d : ℕ) (C : Comparison) :
    (∃! z, joint S d C z) ↔ S.MU ∧ ∃! V, realized C V := by
  constructor
  · rintro ⟨⟨p,V⟩,⟨hp,hV⟩,one⟩
    exact ⟨((scored S d p).mp hp).1,V,hV,fun W hw => congrArg Prod.snd (one (p,W) ⟨hp,hw⟩)⟩
  · rintro ⟨live,V,hV,one⟩
    exact ⟨(pair d,V),⟨(scored S d _).mpr ⟨live,rfl⟩,hV⟩,
      fun z hz => Prod.ext ((scored S d _).mp hz.1).2 (one z.2 hz.2)⟩

open RealContinuation

structure Cover (H : ℝ) (C : Comparison) where
  patch : C.Field ≃ (fourDimensional H).Field
  represented : ∀ r, C.admissible r → ∀ f, C.vacuum r f ↔
    einstein ground (-(H^2)) (patch f).val
  live : ∃ r, C.admissible r

def coverRef (H : ℝ) : Cover H (formulation H 2) :=
  ⟨Equiv.refl _,Physics.RealContinuation.fourEquation H,((Physics.RealContinuation.dimensionCriterion H 2).mpr rfl).1⟩

private theorem surviving {h : ℝ} {C : Comparison} (c : Cover h C)
    (V : Set C.Field) :
    realized C V ↔ V = {f | einstein ground (-(h^2)) (c.patch f).val} := by
  have eq (r : C.Response) (hr : C.admissible r) :
      {f | C.vacuum r f} = {f | einstein ground (-(h^2)) (c.patch f).val} :=
    Set.ext (c.represented r hr)
  constructor
  · rintro ⟨r,hr,e⟩
    exact e.trans (eq r hr)
  · intro e
    obtain ⟨r,hr⟩ := c.live
    exact ⟨r,hr,e.trans (eq r hr).symm⟩

structure Continuation (h : ℝ) : Prop where
  factorization : ∀ d C, (∃! z, joint S d C z) ↔ S.MU ∧ ∃! V, realized C V
  dimension : ∀ k d, ((∃! V, realized (formulation h d) V) ↔ d = 2) ∧
    ((∃! V, realized (formulation h d) V) ↔ ∃! V, realized (formulation k d) V)
  tangent : ∀ p, InferenceOpening.matchesScores (Equilibrium.Context.patterns S 5) p →
    ∀ i j, tangentMetric p i j = FieldTheory.Cartan.lorentzMetric i j
  native : ∀ d, (∃! z, joint S d (formulation h d) z) ↔ S.MU ∧ d + 2 = 4
  covered : ∀ d, (∀ C : ℕ → Comparison, Cover h (C 2) → ∃! z, joint S d (C d) z) ↔
    S.MU ∧ d + 2 = 4
  surviving : ∀ C : ℕ → Comparison, ∀ cov : Cover h (C 2), ∀ z,
    joint S 2 (C 2) z ↔ S.MU ∧ z.1 = pair 2 ∧
      z.2 = {f | einstein ground (-(h^2)) (cov.patch f).val}

private theorem continuation (h : ℝ) : Continuation S h := by
  have ref (d : ℕ) : (∃! z, joint S d (formulation h d) z) ↔ S.MU ∧ d + 2 = 4 := by
    rw [factor, Physics.RealContinuation.uniqueVacuum]
    exact and_congr_right fun _ => by omega
  refine ⟨factor S,fun k d => ⟨Physics.RealContinuation.uniqueVacuum h d,(Physics.RealContinuation.uniqueVacuum h d).trans (Physics.RealContinuation.uniqueVacuum k d).symm⟩,
    ?_,ref,fun d => ⟨fun a => (ref d).mp (a _ (coverRef h)),?_⟩,?_⟩
  · intro p hp i j
    rw [((scored S 2 p).mp hp).2]
    exact tangent_metric i j
  · rintro ⟨m,hd⟩ C cov
    obtain rfl : d = 2 := by omega
    rw [factor, and_iff_right m]
    simp_rw [surviving cov]
    exact existsUnique_eq
  · intro C cov z
    rw [joint, scored, surviving cov, and_assoc]

abbrev rows := comparison (Equilibrium.Context.patterns S)

private theorem live {H : ℝ} (row : ∃ n p C g r a, rows S H n p C g r a) : S.MU := by
  obtain ⟨_,_,_,_,_,_,⟨⟨_,_,_,_,q,_⟩,_⟩,_⟩ := row
  exact ((scored S _ _).mp q).1

private theorem original (h : Cal) (n p C g r a) :
    rows S h.val n p C g r a ↔ Equilibrium.Context.comparison S h n p C g r a := by
  rw [Equilibrium.Context.case_iff]
  by_cases m : S.MU
  · rw [rows, cube_eq S m, and_iff_right m]
    exact Physics.projected ..
  exact ⟨fun w => (m (live S ⟨_,_,_,_,_,_,w⟩)).elim,fun w => (m w.1).elim⟩

private theorem source_eq (m : S.MU) : source S = allWords := by
  funext n f
  exact propext ⟨fun _ => trivial, fun _ => Equilibrium.Context.all_of_mu S m f⟩

private theorem rows_answer (m : S.MU) (z : AllScales) :
    z ∈ models (rows S) ↔ z = determinedLaw := by
  rw [rows, cube_eq S m]
  exact Physics.raw_answer z

private theorem contextual : Determination (source S) (rows S) ↔ S.MU := by
  refine ⟨fun d => live S (d.attained 0),?_⟩
  intro m
  rw [source_eq S m, rows, cube_eq S m]
  exact closed

open FieldTheory.Foundation in
def separates {d : ℕ} (H : ℝ) (p : M d × M d) : Prop :=
  twoComponents (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d+3))) H⁻¹ ∩
    (fixed (euclideanAction (m := d) p.2) : Set (EuclideanSpace ℝ (Fin (d+3))))ᶜ)

private theorem separates_positive {d : ℕ} {H : ℝ} {p : M d × M d} :
    separates H p → 0 < H := by
  rintro ⟨a,b,_,eq⟩
  obtain ⟨x,⟨hx,out⟩,_⟩ := (Set.ext_iff.mp eq a).mpr (by simp)
  have nz : x ≠ 0 := by
    intro e
    subst x
    exact out (Submodule.zero_mem _)
  exact inv_pos.mp ((Metric.mem_sphere.mp hx) ▸ dist_pos.mpr nz)

private theorem pair_separates (H : ℝ) (d : ℕ) :
    separates H (pair d) ↔ 0 < H :=
  ⟨separates_positive,fun h => (FieldTheory.Foundation.thetaMatrix_realizes (m := d) (inv_pos.mpr h)).2⟩

section
open FieldTheory.Vacuum.ModeReadings FrameBoost.Transport
def conformal (H : ℝ) (t : strip) : ℝ := 1 / (H * Real.cos t.val)

def preserves (H : ℝ) (t : strip) (w : ℝ) : Prop :=
  ∃ ρ : ℝ, ρ ≠ 0 ∧ conformal H t ^ 3 * (w^2 * ρ) = ρ

private theorem oriented (H : ℝ) (t : strip) (w : ℝ) :
    preserves H t w ↔ 0 < H ∧ |w| = conformal H t ^ (-3/2 : ℝ) := by
  have c := Real.cos_pos_of_mem_Ioo t.property
  have norm (h : 0 < H) (ρ : ℝ) :
      conformal H t ^ 3 * ((conformal H t ^ (-3/2 : ℝ))^2 * ρ) = ρ := by
    have hp : 0 < conformal H t := by unfold conformal; positivity
    rw [← mul_assoc,← Real.rpow_mul_natCast hp.le,← Real.rpow_natCast (conformal H t) 3,
      ← Real.rpow_add hp]
    norm_num
  constructor
  · rintro ⟨ρ,hρ,e⟩
    have d : conformal H t ^ 3 * w^2 = 1 := by
      apply mul_right_cancel₀ hρ
      rw [mul_assoc, e, one_mul]
    have h : 0 < H := by
      by_contra! hn
      have m : conformal H t ≤ 0 :=
        div_nonpos_of_nonneg_of_nonpos zero_le_one (mul_nonpos_of_nonpos_of_nonneg hn c.le)
      have a : conformal H t ^ 3 ≤ 0 := by rw [pow_succ]; exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) m
      exact (ne_of_lt (lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg a (sq_nonneg w)) one_pos)) d
    have hp : 0 < conformal H t := by unfold conformal; positivity
    have eq := norm h 1
    rw [mul_one] at eq
    have sq := mul_left_cancel₀ (pow_ne_zero 3 hp.ne') (d.trans eq.symm)
    exact ⟨h,by rw [← Real.sqrt_sq_eq_abs, sq, Real.sqrt_sq (by positivity)]⟩
  · rintro ⟨h,e⟩
    refine ⟨1,one_ne_zero,?_⟩
    rw [← sq_abs w,e]
    exact norm h 1


structure Intrinsic (h : ℝ) : Prop where
  displacements : LinearIndependent ℝ (Adjoint.gen h) ↔ h ≠ 0
  score : ∀ a, Adjoint.represents h a → (7/3 < Tree.reading a ↔ h ≠ 0)
  killing : ∀ a, Adjoint.represents h a → (0 < (Adjoint.ad a ^ 2).trace ↔ h ≠ 0)
  lambda : 0 < FieldTheory.Projections.vacuumLambda h ↔ h ≠ 0
  fits_iff : ∀ F, fits (SignedSpin.normal h) F ↔ h ≠ 0 ∧ F = weyl
  evolution : (∃! F, fits (SignedSpin.normal h) F) ↔ h ≠ 0
  scale : ∀ H : Cal, (fixedLaw.1 H,fixedLaw.2 H) = (atScale h,resolved) ↔ H.val = |h|
  representative : (∃! H : Cal, (fixedLaw.1 H,fixedLaw.2 H) = (atScale h,resolved)) ↔ h ≠ 0

private theorem intrinsic (h : ℝ) : Intrinsic h := by
  have fit (F) : fits (SignedSpin.normal h) F ↔ h ≠ 0 ∧ F = weyl := by
    by_cases e : h = 0
    · subst h
      exact iff_of_false (Physics.SignedSpin.normal_zero F) (fun k => k.1 rfl)
    rw [Physics.SignedSpin.normal_iff e ⟨1,one_pos⟩,Dynamics.SolutionLaw.determined,and_iff_right e]
  have rep (H : Cal) : (fixedLaw.1 H,fixedLaw.2 H) = (atScale h,resolved) ↔ H.val = |h| := by
    change (atScale H.val,resolved) = (atScale h,resolved) ↔ _
    rw [← sq_eq_sq₀ H.property.le (abs_nonneg h),sq_abs]
    exact ⟨fun e => neg_injective (congrArg (fun p : Equilibrium.Law × Profile => p.1.coefficient) e),
      fun e => by simp only [atScale,e]⟩
  have t := Physics.Tree.facts h _ rfl
  have d := Physics.Adjoint.facts h _ rfl
  refine ⟨d.faithful,?_,?_,?_,fit,?_,rep,?_⟩
  · intro a u
    rw [(d.unique a).mp u,t.value]
    constructor
    · rintro x rfl
      norm_num at x
    intro e
    nlinarith [sq_pos_of_ne_zero e, sq_nonneg (h^2)]
  · intro a u
    rw [(d.unique a).mp u]
    exact d.positive
  · rw [FieldTheory.Projections.vacuumLambda,mul_pos_iff_of_pos_left (by norm_num),sq_pos_iff]
  · exact ⟨fun ⟨F,hF,_⟩ => ((fit F).mp hF).1, fun e =>
      ⟨weyl,(fit _).mpr ⟨e,rfl⟩,fun F u => ((fit F).mp u).2⟩⟩
  · constructor
    · rintro ⟨H,k,_⟩
      exact abs_pos.mp (by rw [← (rep H).mp k]; exact H.property)
    intro e
    exact ⟨⟨|h|,abs_pos.mpr e⟩,(rep _).mpr rfl,fun H k => Subtype.ext ((rep H).mp k)⟩

def geometric (S : Consequence L G) : Rows := fun H n p C g r a =>
  (starts (Equilibrium.Context.patterns S) H n p g.patch ∧ ScalarTest p C ∧
    measuredBracket H C g.coefficient ∧ readPlanes p C g.planes) ∧
  fits (SignedSpin.normal H) r.1 ∧ Extends r.1 r.2.1 a ∧
    ∀ u, r.2.2 u = r.2.1 (field u * star (field u))

def physicalModels (S : Consequence L G) : Set Candidate :=
  {z | (∀ h : Cal, ∃ n p C g r a, geometric S h.val n p C g r a) ∧
    ∀ (h : Cal) n p C g r a, geometric S h.val n p C g r a ↔
      (z.1 h).covers n p C g r ∧ a = z.2 h}

private theorem physical_iff (H n p C g r a) :
    geometric S H n p C g r a ↔ H ≠ 0 ∧ rows S H n p C g r a := by
  by_cases h : H = 0
  · subst H
    exact iff_of_false (fun e => Physics.SignedSpin.normal_zero _ e.2.1) (fun e => e.1 rfl)
  rw [and_iff_right h,geometric,Physics.SignedSpin.normal_iff h ⟨1,one_pos⟩,
    ← Physics.nearby_solution H ⟨1,one_pos⟩]
  rfl

private theorem admissible (H : ℝ) :
    (∃ n p C g r a, geometric S H n p C g r a) ↔ S.MU ∧ H ≠ 0 := by
  constructor
  · rintro ⟨n,p,C,g,r,a,u⟩
    have e := (physical_iff S H n p C g r a).mp u
    exact ⟨live S ⟨n,p,C,g,r,a,e.2⟩,e.1⟩
  · rintro ⟨m,h⟩
    obtain ⟨n,p,C,g,r,a,u⟩ := Physics.has_row H
    exact ⟨n,p,C,g,r,a,(physical_iff S H n p C g r a).mpr ⟨h,by rw [rows,cube_eq S m]; exact u⟩⟩

private theorem exact_answer (z : Candidate) :
    z ∈ physicalModels S ↔ S.MU ∧ z = fixedLaw := by
  have eq (h : Cal) (n p C g r a) : geometric S h.val n p C g r a ↔
      Equilibrium.Heat.comparison (Equilibrium.Context.premise S) (Equilibrium.Context.step S) h n p C g r a := by
    rw [physical_iff S,and_iff_right h.property.ne',original S,Equilibrium.Context.bridge_comparison]
  simp only [physicalModels, Set.mem_ofPred_eq, eq]
  exact (Equilibrium.Heat.exact_class (Equilibrium.Context.premise S) (Equilibrium.Context.step S) z).trans
    (and_congr_left fun _ => Equilibrium.Context.bridge_mu S)

open FieldTheory.Scalar.RoundClosed FieldTheory.Scalar.RoundBasis

def precision (C : Cov) (e x : ℝ) : Prop :=
  ∃ i : FieldTheory.Scalar.RoundBasis.Mode 5, eigenvalue i = e ∧ coeff (C (fullMode i)) i = ((x⁻¹ : ℝ) : ℂ)

def readings (T x y : ℝ) (u : ℝ × Cov) : Prop :=
  (∃ h, u.1 = |h| ∧ ∃ n p g r a, geometric S h n p u.2 g r a ∧
      InferenceOpening.profile (d:=0) (Equilibrium.Context.patterns S 3)
        ![g.coefficient, 1-g.coefficient, 0] 0 = T) ∧
    precision u.2 0 x ∧ precision u.2 4 y

private theorem readings_iff (T x y H : ℝ) (C : Cov) :
    readings S T x y (H,C) ↔ S.MU ∧ 0 < H ∧ 2*(1+H^2)^2+1/3 = T ∧
      ∃ p, Equilibrium.Round.presents C p ∧ Equilibrium.Round.line p 0 = x ∧ Equilibrium.Round.line p 4 = y := by
  have obs {p} (hp : Equilibrium.Round.presents C p) (e v : ℝ) (n : ℕ)
      (hn : FieldTheory.Scalar.RoundEigenvalues.lambda 5 n = e) :
      precision C e v ↔ Equilibrium.Round.line p e = v := by
    constructor
    · rintro ⟨i,hi,d⟩
      rw [Equilibrium.Round.readout hp,hi,Complex.ofReal_inj,inv_inj] at d
      exact d
    · rintro rfl
      obtain ⟨i,hi⟩ := FieldTheory.Scalar.RoundSpectrum.realized (d:=5) (by decide) n
      exact ⟨i,hi.trans hn,by rw [Equilibrium.Round.readout hp,hi,hn]⟩
  have score (H : ℝ) : Tree.reading (-(H^2)) = 2*(1+H^2)^2+1/3 := (Physics.Tree.facts H _ rfl).value
  constructor
  · rintro ⟨⟨k,hk,n,p,g,r,a,u,hT⟩,hx,hy⟩
    change H = |k| at hk
    subst H
    obtain ⟨m,h⟩ := (admissible S k).mp ⟨n,p,C,g,r,a,u⟩
    have z := (rows_answer S m _).mpr rfl
    obtain ⟨⟨_,_,hc,e,_⟩,_⟩ := (z.2 k n p C g r a).mp ((physical_iff S _ _ _ _ _ _ _).mp u).2
    obtain ⟨b,s,hb,hs,hr⟩ := hc
    let q : Cal × Cal := (⟨b,hb⟩,⟨s,hs⟩)
    have hp : Equilibrium.Round.presents C q := hr
    rw [cube_eq S m,e] at hT
    exact ⟨m,abs_pos.mpr h,by rw [sq_abs,← score k]; exact hT,q,hp,
      (obs hp _ _ 0 (by norm_num [FieldTheory.Scalar.RoundEigenvalues.lambda])).mp hx,
      (obs hp _ _ 1 (by norm_num [FieldTheory.Scalar.RoundEigenvalues.lambda])).mp hy⟩
  · rintro ⟨m,h,hT,q,hq,hx,hy⟩
    have z := (rows_answer S m _).mpr rfl
    obtain ⟨n,p,D,g,r,a,u⟩ := z.1 H
    obtain ⟨⟨hn,hp,_,e,rest⟩,ha⟩ := (z.2 H n p D g r a).mp u
    have hc : C ∈ Observables.massiveCovariances 5 := ⟨_,_,q.1.property,q.2.property,hq⟩
    exact ⟨⟨H,(abs_of_pos h).symm,n,p,g,r,a,(physical_iff S _ _ _ _ _ _ _).mpr
      ⟨h.ne',(z.2 H n p C g r a).mpr ⟨⟨hn,hp,hc,e,rest⟩,ha⟩⟩,by rw [cube_eq S m,e]; exact (score H).trans hT⟩,
      (obs hq _ _ 0 (by norm_num [FieldTheory.Scalar.RoundEigenvalues.lambda])).mpr hx,
      (obs hq _ _ 1 (by norm_num [FieldTheory.Scalar.RoundEigenvalues.lambda])).mpr hy⟩

private theorem three_readings (T x y : ℝ) :
    (∃! u : ℝ × Cov, readings S T x y u) ↔ S.MU ∧ 7/3 < T ∧ 0 < x ∧ x < y := by
  constructor
  · rintro ⟨⟨H,C⟩,r,_⟩
    obtain ⟨m,h,rfl,p,_,rfl,rfl⟩ := (readings_iff S T x y H C).mp r
    refine ⟨m,?_,?_,?_⟩
    · nlinarith [sq_pos_of_pos h,sq_nonneg (H^2)]
    · exact mul_pos p.1.property (by simpa using p.2.property)
    · exact mul_lt_mul_of_pos_left (by linarith : 0+p.2.val < 4+p.2.val) p.1.property
  · rintro ⟨m,t,h,e⟩
    let k := (T-1/3)/2
    have v : 1 < Real.sqrt k := Real.lt_sqrt_of_sq_lt (by unfold k; linarith)
    let H := Real.sqrt (Real.sqrt k - 1)
    have hH : 0 < H := Real.sqrt_pos.mpr (by linarith)
    have s : 2*(1+H^2)^2+1/3 = T := by
      rw [show H^2 = _ from Real.sq_sqrt (sub_nonneg.mpr v.le),add_sub_cancel,
        Real.sq_sqrt (show 0 ≤ k by unfold k; linarith)]
      unfold k; ring
    have d := sub_pos.mpr e
    let p : Cal × Cal := (⟨(y-x)/4,by positivity⟩,⟨4*x/(y-x),by positivity⟩)
    let C : Cov := ((p.1.val⁻¹ : ℝ) : ℂ) • massiveResolvent p.2.val p.2.property
    have hp : Equilibrium.Round.presents C p := fun _ => rfl
    have hx : Equilibrium.Round.line p 0 = x := by unfold Equilibrium.Round.line; dsimp [p]; field_simp; ring
    have hy : Equilibrium.Round.line p 4 = y := by unfold Equilibrium.Round.line; dsimp [p]; field_simp; ring
    refine ⟨(H,C),(readings_iff S T x y H C).mpr ⟨m,hH,s,p,hp,hx,hy⟩,?_⟩
    rintro ⟨K,D⟩ a
    obtain ⟨_,hK,u,q,hq,f,g⟩ := (readings_iff S T x y K D).mp a
    have eq : q = p := by
      unfold Equilibrium.Round.line at hx hy f g
      have b : q.1.val = p.1.val := by linarith
      rw [b] at f
      exact Prod.ext (Subtype.ext b) (Subtype.ext (mul_left_cancel₀ p.1.property.ne' (by linarith)))
    subst q
    refine Prod.ext ?_ (ContinuousLinearMap.ext fun x => (hq x).trans (hp x).symm)
    have a : 1+K^2 = 1+H^2 := (sq_eq_sq₀ (by positivity) (by positivity)).mp (by linarith)
    exact (sq_eq_sq₀ hK.le hH.le).mp (by linarith)

end

end
end Physics

namespace Physics.Entailment
noncomputable section
open Foundation.Root Single Single.Dimension RealContinuation Dynamics.OneStructure
universe u v
variable {L : Type u} {G : Type v} (S : Consequence L G)

def Fibre (a : G × L) {n : ℕ} (f : Fin n → Bool) :=
  {T : Fin n → G → L → Prop //
    (∀ i g l, T i g l → S.CI (g,l)) ∧ ∀ i, f i = true ↔ T i a.1 a.2}

def relabel (a : G × L) (ha : S.CI a) {n : ℕ} {f : Fin n → Bool}
    (g : Fin n → Bool) (T : Fibre S a f) : Fibre S a g :=
  ⟨fun i x y => ((x,y) = a ∧ g i = true) ∨ ((x,y) ≠ a ∧ T.val i x y),
   fun i x y h => h.elim (fun e => e.1.symm ▸ ha) (fun e => T.property.1 i x y e.2),
   fun i => by simp⟩

private theorem undo (a : G × L) (ha : S.CI a) {n : ℕ} (f g : Fin n → Bool)
    (T : Fibre S a f) : relabel S a ha f (relabel S a ha g T) = T := by
  apply Subtype.ext
  funext i x y
  by_cases e : (x,y) = a
  · subst a
    exact propext (((relabel S _ ha f (relabel S _ ha g T)).property.2 i).symm.trans (T.property.2 i))
  · simp [relabel, e]

def compatible (A : Words) (P : Pairs) : Prop :=
  ∀ d, ∃ w loss c, (∀ f, w f ≠ 0 → f ∈ A (d+3)) ∧ Score.Matches (P d) w loss c

def stable (C : Comparison) : Prop :=
  ∀ Q : Set C.Field → Prop, (∀ V : Set C.Field, V.Nonempty → Vᶜ.Nonempty → Q V) →
    ∃! V, realized C V ∧ Q V

def step (s : Source) (h : ℝ) : Node → Trial → Prop
  | .words, x => support s (x .words)
  | .scores, x => compatible (x .words) (x .scores)
  | .index, x => stable (formulation h (x .index).1) ∧ HEq (x .index).2 (x .scores (x .index).1)
  | .fields, x => patches h (x .index).1 (x .fields)
  | .operators, x => operators (x .index).2 (x .operators)
  | .planes, x => Meeting.samples (x .fields) (x .operators) (x .planes)

def run (y : (ℝ → Trial) × AllScales) : Prop :=
  (∀ h i, step (source S) h i (y.1 h)) ∧ Assembles y.1 y.2

private theorem compare (A : Words) (ha : support (source S) A) (P : Pairs) :
    compatible A P ↔ scoring A P := by
  have eq : A = Equilibrium.Context.patterns S := by
    funext n
    ext f
    simpa [Equilibrium.Context.patterns,source] using ha n f
  subst A
  constructor
  · intro h d
    obtain ⟨w,loss,c,mem,m⟩ := h d
    obtain ⟨hw,_,_,pair⟩ := (Physics.Score.facts _ _ _ _).mp m
    have full := Finset.eq_univ_of_forall fun f => mem f (by rw [hw]; positivity)
    rwa [full]
  · intro h d
    have live := ((scored S d _).mp (h d)).1
    have ok := h d
    rw [cube_eq S live] at ok ⊢
    refine ⟨fun _ => 1/(Fintype.card (Fin (d+3) → Bool) : ℝ), fun t => t^2,
      1/((d+3:ℕ):ℝ),fun f _ => Finset.mem_univ f, (Physics.Score.facts ..).mpr ?_⟩
    exact ⟨fun f => rfl,fun t => by ring,rfl,ok⟩

private theorem invariant (h : ℝ) (d : ℕ) :
    stable (formulation h d) ↔ ∃! V, realized (formulation h d) V := by
  constructor
  · intro q
    simpa using q (fun _ => True) (fun _ _ _ => trivial)
  · intro q Q keep
    exact (Physics.RealContinuation.robust h d Q keep).mpr (.inl ((Physics.RealContinuation.uniqueVacuum h d).mp q))

private theorem equations (h : ℝ) (J : Set Node) (cl : Prefix J) (x : Trial) :
    (∀ i ∈ J, step (source S) h i x) ↔ Passes (source S) h J x := by
  have same (i : Node) (hi : i ∈ J) (w : Node.words ∈ J → support (source S) (x .words)) :
      step (source S) h i x ↔ test (source S) h i x := by
    cases i with
    | scores => exact compare S _ (w (cl hi rfl)) _
    | index => exact and_congr (invariant h _) Iff.rfl
    | _ => rfl
  exact ⟨fun q i hi => (same i hi fun e => q .words e).mp (q i hi),
    fun q i hi => (same i hi fun e => q .words e).mpr (q i hi)⟩

private theorem chain (y : (ℝ → Trial) × AllScales) :
    run S y ↔ S.MU ∧ y = (values, determinedLaw) := by
  have eq : (∀ h i, step (source S) h i (y.1 h)) ↔ solved (source S) y.1 := by
    apply forall_congr'
    intro h
    simpa only [Set.mem_univ, forall_true_left, Passes] using
      equations S h Set.univ (fun {_ _} _ _ => Set.mem_univ _) (y.1 h)
  rw [run, eq]
  constructor
  · rintro ⟨q,a⟩
    have e : y.1 0 .words = Equilibrium.Context.patterns S := by
      funext n
      apply Finset.ext
      intro f
      simpa [Equilibrium.Context.patterns,source] using (q 0 .words : support _ _) n f
    have sc : scoring (y.1 0 .words) (y.1 0 .scores) := q 0 .scores
    rw [e] at sc
    have m := ((scored S 0 _).mp (sc 0)).1
    rw [source_eq S m, Physics.sequence_iff] at q
    rw [q] at a
    have law (h : ℝ) := (Physics.builds_iff h _).mp (a h)
    exact ⟨m,Prod.ext q (Prod.ext (funext fun h => congrArg Prod.fst (law h))
      (funext fun h => congrArg Prod.snd (law h)))⟩
  · rintro ⟨m,rfl⟩
    rw [source_eq S m]
    exact ⟨(Physics.sequence_iff _).mpr rfl,fun h => (Physics.builds_iff h _).mpr rfl⟩


def Independent (T : Rows) : Prop :=
  ∀ h n p C g r a n' p' C' g' r' a', T h n p C g r a → T h n' p' C' g' r' a' →
    T h n p C {g with patch := g'.patch} r a

private theorem splice : Independent (rows S) := by
  rintro h n p C g r a n' p' C' g' r' a'
    ⟨⟨⟨d,hn,v,q⟩,b⟩,t⟩ ⟨⟨⟨e,_,w,_⟩,_⟩,_⟩
  have de := ((Physics.RealContinuation.uniqueVacuum h d).mp v.choose).trans ((Physics.RealContinuation.uniqueVacuum h e).mp w.choose).symm
  subst e
  exact ⟨⟨⟨d,hn,w,q⟩,b⟩,t⟩

structure Facts : Prop where
  fibres : ∀ a, S.CI a → ∀ {n : ℕ} (f g : Fin n → Bool), Nonempty (Fibre S a f ≃ Fibre S a g)
  prefixes : ∀ h J, Prefix J → ∀ x,
    (∀ i ∈ J, step (source S) h i x) ↔ Passes (source S) h J x
  complete : ∀ y, run S y ↔ S.MU ∧ y = (values, determinedLaw)
  product : Independent (rows S)
  determined : S.MU ↔ ∃! y, run S y

private theorem facts : Facts S where
  fibres := fun a ha _ f g => ⟨⟨relabel S a ha g,relabel S a ha f,undo S a ha f g,undo S a ha g f⟩⟩
  prefixes := equations S
  complete := chain S
  product := splice S
  determined := ⟨fun m => ⟨_,(chain S _).mpr ⟨m,rfl⟩,fun y r => ((chain S y).mp r).2⟩,
    fun ⟨y,r,_⟩ => ((chain S y).mp r).1⟩

end
end Physics.Entailment

namespace Physics
noncomputable section
open Single hiding Report
open Dynamics.OneStructure Dynamics.SolutionLaw Equilibrium.Heat Foundation.Root
open Single.Dimension (Comparison reference)
open RealContinuation
universe u v

structure Result : Prop where
  direct : Determination allWords raw
  entailment : ∀ {L : Type u} {G : Type v} (S : Consequence L G), Entailment.Facts S
  score : Score.Facts
  counting : ∀ h d (Q : Set (formulation h d).Field → Prop),
    (∀ V, V.Nonempty → Vᶜ.Nonempty → Q V) →
    ((∃! V, realized (formulation h d) V ∧ Q V) ↔ d = 2 ∨ (d = 1 ∧ ¬(Q ∅ ↔ Q Set.univ)))
  informative : ∀ h d,
    (∃! V, realized (formulation h d) V ∧ V.Nonempty ∧ Vᶜ.Nonempty) ↔ d + 2 = 4
  vacuum : VacuumScalar.Facts
  rotation : Rotation.Facts
  lift : Rotation.Lift
  matchings : Rotation.Matchings
  representation : Closure.Realizes Affine.lower
  vacuumReading : Closure.RealizesVacuum Affine.lower
  gaugeLift : Closure.GaugeLift 3
  reversible : Connection.Reversible
  axes : Axes.Free
  calibration : Axes.Correspondence
  mixture : VacuumScalar.Mixture.{0}
  exchange : Pairing.ExchangeFacts
  graph : Pairing.GraphFacts
  pairedClock : Pairing.PairedClock
  alternation : Rotation.Alternates
  occupationSigns : OccupationSigns.Agreement
  signedContraction : Pairing.SignedContraction
  signedAction : SignedAction.Agreement
  kernel : Pairing.OrderedKernel
  cubic : Cubic.Facts
  cartan : Pairing.Anomaly
  pulse : Response.PulseFacts resolved
  prediction : ∀ z, z ∈ models raw → ∀ H, Response.Prediction (z.2 H)
  transfer : Transfer.Law
  freeFall : FreeFall.Facts
  maxwell : Maxwell.Facts
  current : MaxCurrent.Facts
  radiation : Radiation.Facts
  inverse : Radiation.Inverse.Facts
  sampling : Radiation.Sampling
  eightCurrent : EightCurrent.Facts
  events : EightEvent.Facts
  eightMaxwell : EightMaxwell.Facts
  transport : EightMaxwell.Transport
  tomography : EightPulse.Facts
  reconstruct : ∀ a Z Y, ∃! M, EightMaxwell.records M (EightMaxwell.decode a Z) ∧ EightPulse.read M = Y
  circle : EightCircle.Facts
  mixed : EightBridge.Facts
  systems : ∀ {L : Type u} {G : Type v} (S : Consequence L G),
    (Determination (source S) (rows S) ↔ S.MU) ∧
    (∀ (D : Cal → ℕ → Comparison) (cov : ∀ h, Equilibrium.Wide.Coverage h (D h)),
      Equilibrium.Wide.comparison S D cov = fun h => rows S h.val) ∧
    ∀ d (p : M d × M d),
      InferenceOpening.matchesScores (Equilibrium.Context.patterns S (d+3)) p ↔ S.MU ∧ p = pair d
  opening : ∀ {L : Type u} {G : Type v} (S : Consequence L G) H d (p : M d × M d),
    InferenceOpening.matchesScores (Equilibrium.Context.patterns S (d+3)) p ∧ separates H p ↔
      S.MU ∧ 0 < H ∧ p = pair d
  scale : ∀ {L : Type u} {G : Type v} (S : Consequence L G) (H : ℝ),
    (∃ n p C g r a, geometric S H n p C g r a ∧ separates (d:=2) H p) ↔ S.MU ∧ 0 < H
  intrinsic : ∀ h, Intrinsic h
  density : ∀ H t w, preserves H t w ↔ 0 < H ∧ |w| = conformal H t ^ (-3/2 : ℝ)
  geometric_iff : ∀ {L : Type u} {G : Type v} (S : Consequence L G) H n p C g r a,
    geometric S H n p C g r a ↔ H ≠ 0 ∧ rows S H n p C g r a
  domain : ∀ {L : Type u} {G : Type v} (S : Consequence L G) (H : ℝ),
    (∃ n p C g r a, geometric S H n p C g r a) ↔ S.MU ∧ H ≠ 0
  threeReadings : ∀ {L : Type u} {G : Type v} (S : Consequence L G) (T x y : ℝ),
    (∃! u : ℝ × Cov, readings S T x y u) ↔ S.MU ∧ 7/3 < T ∧ 0 < x ∧ x < y
  oneLaw : ∃! law : Candidate, ∀ (L : Type u) (G : Type v) (S : Consequence L G) (z : Candidate),
    z ∈ physicalModels S ↔ S.MU ∧ z = law
  continuedLaw : ∃! law : AllScales, ∀ (L : Type u) (G : Type v) (S : Consequence L G) (z : AllScales),
    z ∈ models (rows S) ↔ S.MU ∧ z = law
  restriction : ∀ {L : Type u} {G : Type v} (S : Consequence L G) (h : Cal) n p C g r a,
    rows S h.val n p C g r a ↔ Equilibrium.Context.comparison S h n p C g r a
  continuation : ∀ {L : Type u} {G : Type v} (S : Consequence L G) h, Continuation S h

private theorem clockTable : TwoClocks.Statement :=
  Physics.TwoClocks.proved Physics.Clock.facts Physics.Grade.facts

private theorem signedGraph : Pairing.GraphFacts :=
  Physics.Pairing.graphFacts clockTable

private theorem visibleLift : Closure.GaugeLift 3 :=
  Physics.Closure.gaugeLift (Physics.Closure.facts rfl)

private theorem rotationData : Rotation.Facts :=
  Physics.Rotation.facts clockTable Physics.Pairing.restriction Physics.Grade.facts

private theorem orderedMatchings : Rotation.Matchings :=
  Physics.Rotation.matchings clockTable Physics.Pairing.restriction Physics.Rotation.lift rotationData

private theorem cartanSigns : Pairing.SignedContraction :=
  Physics.Pairing.actual Physics.Rotation.alternates orderedMatchings signedGraph

private theorem currentData : MaxCurrent.Facts :=
  Physics.MaxCurrent.facts Physics.Affine.facts Physics.Gauge.facts Physics.Connection.facts visibleLift

private theorem radiationData : Radiation.Facts :=
  Physics.Radiation.facts Physics.Maxwell.facts currentData visibleLift

private theorem inverseData : Radiation.Inverse.Facts :=
  Physics.Radiation.Inverse.facts radiationData

private theorem eightData : EightCurrent.Facts :=
  Physics.EightCurrent.facts Physics.Affine.facts radiationData inverseData

private theorem transportData : EightMaxwell.Transport :=
  Physics.EightMaxwell.transport eightData.reduction Physics.Maxwell.facts radiationData inverseData

private theorem pulseData : EightPulse.Facts :=
  Physics.EightPulse.facts eightData.reduction

open EightCurrent in
private theorem reconstruction (a : ℂ) (Z : EightMaxwell.Vector) (Y : Three) :
    ∃! M, EightMaxwell.records M (EightMaxwell.decode a Z) ∧ EightPulse.read M = Y := by
  obtain ⟨f,e⟩ := transportData.coordinates
  let L := EightCurrent.normalize.prod Physics.EightPulse.readLinear
  have inj : Function.Injective L := by
    intro M N h
    have b : EightCurrent.normalize M = EightCurrent.normalize N := congrArg Prod.fst h
    have c : EightPulse.read M = EightPulse.read N := congrArg Prod.snd h
    have q := pulseData.joint M
    dsimp only at q
    rw [b,c] at q
    exact q.trans (pulseData.joint N).symm
  have sur : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp [Eight,Three,Blocks,Gauge.Five,Module.finrank_matrix,Module.finrank_prod])).mp inj
  obtain ⟨M,u⟩ := sur (f (a,Z),Y)
  refine ⟨M,⟨(e M (a,Z)).mpr (congrArg Prod.fst u),congrArg Prod.snd u⟩,?_⟩
  intro N p
  exact inj ((Prod.ext ((e N (a,Z)).mp p.1) p.2 : L N = (f (a,Z),Y)).trans u.symm)

theorem commonLaw : ∃! law : Candidate, ∀ (L : Type u) (G : Type v)
    (S : Consequence L G) (z : Candidate), z ∈ physicalModels S ↔ S.MU ∧ z = law := by
  refine ⟨fixedLaw,fun _ _ S => exact_answer S,?_⟩
  intro law ok
  let S : Consequence PUnit.{u+1} PUnit.{v+1} :=
    ⟨fun _ => True, fun _ _ => True⟩
  have m : S.MU := ⟨(PUnit.unit,PUnit.unit),trivial,trivial⟩
  exact ((exact_answer S law).mp ((ok _ _ S law).mpr ⟨m,rfl⟩)).2

theorem determination : Result.{u,v} where
  direct := closed
  entailment := fun S => Entailment.facts S
  score := Physics.Score.facts
  counting := Physics.RealContinuation.robust
  informative := fun h d => (Physics.RealContinuation.uniqueInformative h d).trans (by omega)
  vacuum := Physics.VacuumScalar.facts
  rotation := rotationData
  lift := Physics.Rotation.lift
  matchings := orderedMatchings
  representation := (Physics.Closure.eightVacuum Physics.Affine.facts).1
  vacuumReading := Physics.Closure.eightVacuum Physics.Affine.facts
  gaugeLift := visibleLift
  reversible := Physics.Connection.reversible Physics.Connection.facts
  axes := Physics.Axes.free
  calibration := Physics.Axes.correspondence
  mixture := Physics.VacuumScalar.mixture
  exchange := Physics.Pairing.exchanges
  graph := signedGraph
  pairedClock := Physics.Pairing.pairedClock
  alternation := Physics.Rotation.alternates
  occupationSigns := Physics.OccupationSigns.proved
  signedContraction := cartanSigns
  signedAction := Physics.SignedAction.proved
  kernel := Physics.Pairing.orderedKernel signedGraph cartanSigns
  cubic := Physics.Cubic.facts clockTable
  cartan := Physics.Pairing.anomaly Physics.Pairing.residual
  pulse := Physics.Response.pulseFacts Physics.Affine.facts Physics.Gauge.facts Physics.Connection.facts
  prediction := by
    intro z hz H
    obtain rfl := (Physics.raw_answer z).mp hz
    exact Physics.Response.prediction (Physics.Response.readout Physics.Affine.facts Physics.Gauge.facts)
      (Physics.Response.pulseFacts Physics.Affine.facts Physics.Gauge.facts Physics.Connection.facts)
  transfer := Physics.Transfer.proved
  freeFall := Physics.FreeFall.facts Physics.Zonal.facts
  maxwell := Physics.Maxwell.facts
  current := currentData
  radiation := radiationData
  inverse := inverseData
  sampling := Physics.Radiation.sampling radiationData
  eightCurrent := eightData
  events := Physics.EightEvent.facts eightData.reduction Physics.Zonal.facts
  eightMaxwell := Physics.EightMaxwell.facts radiationData inverseData
  transport := transportData
  tomography := pulseData
  reconstruct := reconstruction
  circle := Physics.EightCircle.facts
  mixed := Physics.EightBridge.facts cartanSigns
  systems := by
    intro L G S
    refine ⟨contextual S,?_,scored S⟩
    intro D cov
    funext h n p C g r a
    exact propext ((Equilibrium.Wide.cases_iff S D cov h n p C g r a).trans
      (original S h n p C g r a).symm)
  opening := by
    intro L G S H d p
    rw [scored S]
    exact ⟨fun ⟨⟨m,e⟩,k⟩ => ⟨m,separates_positive k,e⟩,
      by rintro ⟨m,h,rfl⟩; exact ⟨⟨m,rfl⟩,(pair_separates H d).mpr h⟩⟩
  scale := by
    intro L G S H
    constructor
    · rintro ⟨n,p,C,g,r,a,u,t⟩
      exact ⟨((admissible S H).mp ⟨n,p,C,g,r,a,u⟩).1,separates_positive t⟩
    rintro ⟨m,h⟩
    have z := (rows_answer S m _).mpr rfl
    obtain ⟨n,p,C,g,r,a,u⟩ := z.1 H
    have e : p = pair 2 := ((z.2 H n p C g r a).mp u).1.2.1
    exact ⟨n,p,C,g,r,a,(physical_iff S _ _ _ _ _ _ _).mpr ⟨h.ne',u⟩,
      e.symm ▸ (pair_separates H 2).mpr h⟩
  intrinsic := intrinsic
  density := oriented
  geometric_iff := fun S => physical_iff S
  domain := fun S => admissible S
  threeReadings := fun S => three_readings S
  oneLaw := commonLaw.{u,v}
  continuedLaw := by
    refine ⟨determinedLaw,?_,?_⟩
    · intro L G S z
      constructor
      · intro a
        have m := live S (a.1 0)
        exact ⟨m,(rows_answer S m z).mp a⟩
      · rintro ⟨m,rfl⟩
        exact (rows_answer S m _).mpr rfl
    · intro law ok
      let S : Consequence PUnit.{u+1} PUnit.{v+1} :=
        ⟨fun _ => True, fun _ _ => True⟩
      have m : S.MU := ⟨(PUnit.unit,PUnit.unit),trivial,trivial⟩
      exact (rows_answer S m law).mp ((ok _ _ S law).mpr ⟨m,rfl⟩)
  restriction := fun S => original S
  continuation := fun S h => continuation S h

#print axioms determination
end
end Physics
