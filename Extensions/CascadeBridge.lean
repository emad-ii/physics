/-
An inference-only bridge and the zero-scale limit
Run after building Cascade and Solution with
    lake env lean -DwarningAsError=true Extensions/CascadeBridge.lean

Reading guide
  1. RealizationBridge gives the general definition and completion theorem.
  2. InferenceBridge instantiates it using just the consequence relation.
     See agreement, commonLaw, fromInference, fixedTests_iff, lawReadout_iff,
     spinExcludesZero, forced, domain, oriented and nonzeroBridge.
     No spacetime is supplied as input.
     Arithmetic means use the same counting convention as Palomar.score.
  3. BracketDeformation works on a fixed space for either sign of k.
     See jacobi, score_nontrivial, scoreRemovable_iff and block_complete.
     The infinitesimal parameter is k, with k = -H^2 along this cascade.
  4. InferenceBridge.recoveredBracket, deformationCriterion and admissibility connect
     the actual score pair to this family and to the original equations.

The Lie calculation proves the cocycle and coboundary claims for this
specific direction directly. It does not assume a general rigidity theorem.
-/
import Cascade
import Solution

namespace CascadeBridge

namespace RealizationBridge
open Palomar
noncomputable section
universe u v w

/-- Native data can be stated before introducing the branch's model.
A test can be an entire experiment, including preparation and evolution.
An outcome can be a trajectory, a probability law, or a single number. -/
structure Systems where
  World : Type w
  allowed : World → Prop
  Sentence : World → Type u
  Context : World → Type v
  logic : (x : World) → Consequence (Sentence x) (Context x)
  Test : World → Type
  Outcome : (x : World) → Test x → Type
  observed : (x : World) → (q : Test x) → Outcome x q

/-- One simultaneous realization, at one positive calibration. -/
structure Row where
  h : Cal
  n : ℕ
  p : Mat × Mat
  C : Cov
  g : Geometry
  r : ReportFor fieldAlgebra
  a : ProfileFor fieldAlgebra

def Accepted {L : Type u} {G : Type v} (S : Consequence L G) (b : Row) : Prop :=
  geometricFor fieldAlgebra field S b.h.val b.n b.p b.C b.g b.r b.a

def Covered (law : Candidate) (b : Row) : Prop :=
  (law.1 b.h).covers b.n b.p b.C b.g b.r ∧ b.a = law.2 b.h

/-- Fix this dictionary independently. Its allowed maps must express
the intended physical identifications. Allowing arbitrary answers to
be copied into a map would make the interpretation vacuous. -/
structure Dictionary (X : Systems) where
  Map : X.World → Row → Type
  predict : (x : X.World) → (b : Row) → Map x b → (q : X.Test x) → X.Outcome x q

def Faithful (X : Systems) (D : Dictionary X) (x : X.World) (b : Row) : Prop :=
  ∃ i : D.Map x b, ∀ q, D.predict x b i q = X.observed x q

/-- The realization condition for a specified system family X and dictionary D.
One calibration, one row and one interpretation must work for all tests. -/
def Bridge (X : Systems) (D : Dictionary X) : Prop :=
  ∀ x, X.allowed x → (X.logic x).MU →
    ∃ b, Accepted (X.logic x) b ∧ Faithful X D x b

def Public (law : Candidate) : Prop :=
  ∀ (L : Type u) (G : Type v) (S : Consequence L G) (z : Candidate),
    z ∈ physicalModels S ↔
      (∃ context sentence, S.consistent context ∧ S.valid context sentence) ∧ z = law

def Explains (X : Systems) (D : Dictionary X) (law : Candidate) : Prop :=
  ∀ x, X.allowed x → (X.logic x).MU →
    ∃ b, Covered law b ∧ Faithful X D x b

theorem member {L : Type u} {G : Type v} {S : Consequence L G} (m : S.MU)
    {law : Candidate} (p : Public.{u,v} law) : law ∈ physicalModels S := by
  obtain ⟨⟨g,l⟩,ok⟩ := m
  exact (p L G S law).mpr ⟨⟨g,l,ok⟩,rfl⟩

theorem coverage {L : Type u} {G : Type v} {S : Consequence L G} {law : Candidate}
    (h : law ∈ physicalModels S) (b : Row) : Accepted S b ↔ Covered law b :=
  h.2 b.h b.n b.p b.C b.g b.r b.a

/-- Necessary and sufficient, using the actual public theorem. -/
theorem completion_iff (X : Systems.{u,v,w}) (D : Dictionary X) :
    (∃! law, Public.{u,v} law ∧ Explains X D law) ↔ Bridge X D := by
  constructor
  · rintro ⟨law,⟨p,expl⟩,_⟩ x hx m
    obtain ⟨b,hb,fit⟩ := expl x hx m
    exact ⟨b,(coverage (member m p) b).mpr hb,fit⟩
  · intro bridge
    obtain ⟨law,p,uniq⟩ := Physics.oneLaw.{u,v}
    refine ⟨law,⟨p,?_⟩,fun y hy => uniq y hy.1⟩
    intro x hx m
    obtain ⟨b,hb,fit⟩ := bridge x hx m
    exact ⟨b,(coverage (member m p) b).mp hb,fit⟩

end
end RealizationBridge

namespace InferenceBridge
open Palomar RealizationBridge
open Equilibrium.Heat FieldTheory.Vacuum.WeylBasis Filter
open scoped Topology
noncomputable section
universe u v
variable {L : Type u} {G : Type v}

abbrev Word (n : ℕ) := Fin n → Bool
abbrev Test := Σ n : ℕ, Word n → ℝ

/-- The outcomes are the attainable values and the singleton containing
the arithmetic average over distinct attainable words. -/
def native (S : Consequence L G) (t : Test) : Set ℝ × Set ℝ :=
  let A := patterns S t.1
  (t.2 '' (A : Set (Word t.1)), {(∑ f ∈ A, t.2 f) / (A.card : ℝ)})

/-- All consequence systems, with no further restriction. -/
def systems (L : Type u) (G : Type v) : Systems where
  World := Consequence L G
  allowed _ := True
  Sentence _ := L
  Context _ := G
  logic S := S
  Test _ := Test
  Outcome _ _ := Set ℝ × Set ℝ
  observed := native

abbrev Channels := ℕ ↪ Mode

theorem channelsExist : Nonempty Channels := by
  choose m hm using Physics.Frequency.attained
  refine ⟨m,?_⟩
  intro i j e
  have eq := congrArg omega e
  rw [hm,hm] at eq
  exact_mod_cast (show (i : ℝ) = j by linarith)

/-- The physical channels are fixed once for all systems, tests and widths. -/
def first (E : Channels) (n : ℕ) : Fin n ↪ Mode :=
  ⟨fun i => E i.val,fun _ _ e => Fin.ext (E.injective e)⟩

def mean (p : Profile) (E : Channels) (t : Test) (b : Equilibrium.Heat.Temp) : ℝ :=
  ∑ f, table (p.family b) (first E t.1) f * t.2 f

/-- No inference system is used to compute the prediction. The first
component uses the support at a positive inverse temperature. The second
uses the set of limits of expectations as inverse temperature goes to zero. -/
def physical (p : Profile) (E : Channels) (b : Equilibrium.Heat.Temp) (t : Test) :
    Set ℝ × Set ℝ :=
  (t.2 '' {f | 0 < table (p.family b) (first E t.1) f},
   {r | Tendsto (mean p E t) atBot (𝓝 r)})

theorem allWords {S : Consequence L G} (m : S.MU) (n : ℕ) :
    patterns S n = Finset.univ :=
  Finset.eq_univ_of_forall ((Physics.patternsComplete S).mp m n)

theorem mass {n : ℕ} (e : Fin n ↪ Mode) (f : Word n) :
    Tendsto (fun b => table (resolved.family b) e f) atBot
      (𝓝 (1 / (Fintype.card (Word n) : ℝ))) := by
  have u : Tendsto (fun b => table (resolved.family b) e f) atBot
      (𝓝 (table (state 0) e f)) :=
    (tendsto_comp_coe_Ioi_atBot (a := (0:ℝ)) (f := fun b => table (state b) e f)).mpr
      ((Complex.continuous_re.tendsto _).comp (hot _))
  simpa [uniform,Word] using u

/-- Every numerical observable, not only a sign, quadratic, or correlation. -/
theorem average (E : Channels) (t : Test) :
    Tendsto (mean resolved E t) atBot
      (𝓝 ((∑ f, t.2 f) / (Fintype.card (Word t.1) : ℝ))) := by
  have h := tendsto_finsetSum (f := fun f b =>
      table (resolved.family b) (first E t.1) f * t.2 f)
    (a := fun f => (1 / (Fintype.card (Word t.1) : ℝ)) * t.2 f)
    Finset.univ (fun f _ => (mass (first E t.1) f).mul_const (t.2 f))
  rw [← Finset.mul_sum, one_div, inv_mul_eq_div] at h
  exact h

theorem agreement {S : Consequence L G} (m : S.MU) (E : Channels)
    (b : Equilibrium.Heat.Temp) (t : Test) :
    physical resolved E b t = native S t := by
  unfold native
  rw [allWords m]
  apply Prod.ext
  · have full : {f | 0 < table (resolved.family b) (first E t.1) f} = Set.univ :=
      Set.eq_univ_of_forall (Physics.ThermalClosure.everyReading _ b)
    simp [physical,full]
  · change {r | Tendsto (mean resolved E t) atBot (𝓝 r)} =
      {(∑ f, t.2 f) / ((Finset.univ : Finset (Word t.1)).card : ℝ)}
    rw [Finset.card_univ]
    ext r
    exact ⟨fun h => tendsto_nhds_unique h (average E t),
      fun h => (show r = _ from h).symm ▸ average E t⟩

/-- Transport the actual profile of the public row along the branch's
proved identification of the field algebras. -/
def decode {A : Algebra} (e : A = stockAlgebra) (p : ProfileFor A) : Profile :=
  profileEquiv (e ▸ p)

private theorem readProfile {S : Consequence L G}
    (d : Σ A : Algebra, FullSpinor → ↥A) (eq : d = ⟨stockAlgebra,stockField⟩)
    (h : Cal) (n p C g r a)
    (ok : geometricFor d.1 d.2 S h.val n p C g r a) :
    decode (congrArg Sigma.fst eq) a = resolved := by
  subst d
  have row := (geometric_iff S h.val n p C g r a).mp ok
  exact ((Physics.Direct.row_iff S.stock h ..).mp row).2.2

theorem actualProfile {S : Consequence L G} {b : Row} (a : Accepted S b) :
    decode fieldAlgebra_eq b.a = resolved :=
  readProfile (S:=S) _ field_pair_eq b.h b.n b.p b.C b.g b.r b.a a

/-- No system-specific or row-specific choice of interpretation. -/
def dictionary (L : Type u) (G : Type v) (E : Channels) (b : Equilibrium.Heat.Temp) :
    Dictionary (systems L G) where
  Map _ _ := Unit
  predict _ row _ := physical (decode fieldAlgebra_eq row.a) E b

theorem faithfulRow {S : Consequence L G} (m : S.MU) {row : Row}
    (a : Accepted S row) (E : Channels) (b : Equilibrium.Heat.Temp) :
    Faithful (systems L G) (dictionary L G E b) S row := by
  refine ⟨(),fun t => ?_⟩
  change physical (decode fieldAlgebra_eq row.a) E b t = native S t
  rw [actualProfile a]
  exact agreement m E b t

/-- The very same row works for all observables and all lists of channels. -/
theorem simultaneous {S : Consequence L G} (m : S.MU) (h : Cal) :
    ∃ row, Accepted S row ∧ row.h = h ∧
      ∀ E b, Faithful (systems L G) (dictionary L G E b) S row := by
  obtain ⟨law,p,_⟩ := Physics.oneLaw.{u,v}
  obtain ⟨n,M,C,g,r,a,ok⟩ := (member m p).1 h
  let row : Row := ⟨h,n,M,C,g,r,a⟩
  have y : Accepted S row := ok
  exact ⟨row,y,rfl,faithfulRow m y⟩

theorem bridge (L : Type u) (G : Type v) (E : Channels) (b : Equilibrium.Heat.Temp) :
    Bridge (systems L G) (dictionary L G E b) := by
  intro S _ m
  obtain ⟨r,a,_,h⟩ := simultaneous (S:=S) m ⟨1,one_pos⟩
  exact ⟨r,a,h E b⟩

theorem commonLaw (L : Type u) (G : Type v) (E : Channels) (b : Equilibrium.Heat.Temp) :
    ∃! law, Public.{u,v} law ∧ Explains (systems L G) (dictionary L G E b) law :=
  (completion_iff _ _).mpr (bridge L G E b)

/-- The coefficient here belongs to the cascade output. No background
metric or scale is supplied by the inference system. -/
def Kinematics (S : Consequence L G) (z : Physics.AllScales) : Prop :=
  (∀ H, (z.1 H).labels = 5 ∧
      matchesScores (patterns S (2+3)) (z.1 H).pair ∧
      (∀ x y, Single.polarized (z.1 H).pair x y = Single.q x y) ∧
      (z.1 H).coefficient = -(H^2) ∧
      (∀ n u v, Single.polarized (z.1 H).pair n n = 1 →
        Single.polarized (z.1 H).pair n u = 0 →
        Single.polarized (z.1 H).pair n v = 0 →
        let J := Single.fromSeed (z.1 H).pair
        J H u n * J H v n - J H v n * J H u n = J (z.1 H).coefficient u v) ∧
      (Physics.RealContinuation.minkowski ∈ (z.1 H).patches ↔ H = 0)) ∧
    Physics.Adjoint.ad (z.1 0).coefficient ≠ 0 ∧
    Physics.Adjoint.ad (z.1 0).coefficient ^ 2 = 0

theorem kinematics {S : Consequence L G} (m : S.MU)
    (d : Physics.Derived Physics.determinedLaw) : Kinematics S Physics.determinedLaw := by
  have zero := d.base.contraction.1
  have c := (d.base.finite 0).2.contracted rfl
  refine ⟨fun H => ⟨rfl,?_,Single.signed_chart,rfl,?_,?_⟩,c⟩
  · exact (matchesScores_stock S 2 _).mpr
      ((Equilibrium.Context.scored S.stock 2 _).mpr ⟨(mu_stock S).mp m,rfl⟩)
  · intro n u v hn hu hv
    change Single.polarized Single.ground n n = 1 at hn
    change Single.polarized Single.ground n u = 0 at hu
    change Single.polarized Single.ground n v = 0 at hv
    rw [Single.signed_chart] at hn hu hv
    change Single.fromSeed Single.ground H u n * Single.fromSeed Single.ground H v n -
      Single.fromSeed Single.ground H v n * Single.fromSeed Single.ground H u n =
        Single.fromSeed Single.ground (-(H^2)) u v
    simp only [Single.from_ground]
    exact Single.bracketL H n u v hn hu hv
  · constructor
    · intro memberH
      have x := (d.base.geometry.shared H 0).mp ⟨_,memberH,zero⟩
      simpa using x
    · rintro rfl
      exact zero

/-- Direct formulation on all scales, including the zero-scale continuation.
The antecedent contains only one valid inference in a consistent context. -/
theorem fromInference (S : Consequence L G) :
    S.MU ↔ ∃! y : Physics.Entries.Pair,
      Physics.Recovery.run S.stock y ∧ Physics.Derived y.2 ∧ Kinematics S y.2 ∧
        ∀ H E b t, physical (y.2.2 H) E b t = native S t := by
  constructor
  · intro m
    obtain ⟨y,⟨r,d⟩,_⟩ := (Physics.equationsFromInference S.stock).mp ((mu_stock S).mp m)
    have run := (Physics.Comparison.run_iff S.stock y).mpr r
    have eq := ((Physics.Comparison.complete S.stock y).mp run).2
    refine ⟨y,⟨(Physics.Recovery.original S.stock _).mpr run,d,?_,?_⟩,?_⟩
    · rw [eq] at d ⊢
      exact kinematics m d
    · rw [eq]
      exact fun _ => agreement m
    · intro w hw
      exact ((Physics.Recovery.complete S.stock w).mp hw.1).2.trans eq.symm
  · rintro ⟨y,⟨r,_⟩,_⟩
    exact (mu_stock S).mpr ((Physics.Comparison.complete S.stock _).mp
      ((Physics.Recovery.original S.stock y).mp r)).1

/-- A stronger requirement keeps one sequence of native predicates fixed.
It has a sharp, different premise. No spacetime appears on either side. -/
theorem fixedTests_iff (S : Consequence L G) (E : Channels) (b : Equilibrium.Heat.Temp) :
    (∃ T : ℕ → G → L → Prop, (∀ i g l, T i g l → S.CI (g,l)) ∧
      ∀ n (f : Word n), (∃ g l, ∀ i : Fin n, f i = true ↔ T i.val g l) ↔
        0 < table (resolved.family b) (first E n) f) ↔ Infinite {x // S.CI x} := by
  simp only [Physics.ThermalClosure.everyReading,iff_true]
  exact Physics.Scope.fixedPredicates_iff S

/-- Precisely what an invariant of the recovered law alone can encode.
There is no system-dependent decoder, auxiliary input or row selection. -/
theorem lawReadout_iff {A : Type*} (F : Consequence L G → A) :
    (∃ read : Physics.AllScales → A, ∀ S : Consequence L G, ∀ y,
      Physics.Recovery.run S.stock y → read y.2 = F S) ↔
    (∀ S T, S.MU → T.MU → F S = F T) := by
  have run (S : Consequence L G) (m : S.MU) :
      Physics.Recovery.run S.stock (Physics.values, Physics.determinedLaw) :=
    (Physics.Recovery.original S.stock _).mpr
      ((Physics.Comparison.complete S.stock _).mpr ⟨(mu_stock S).mp m,rfl⟩)
  constructor
  · rintro ⟨read,h⟩ S T liveS liveT
    exact (h S _ (run S liveS)).symm.trans (h T _ (run T liveT))
  · intro equal
    by_cases has : ∃ S : Consequence L G, S.MU
    · obtain ⟨T,m⟩ := has
      refine ⟨fun _ => F T,fun S y r => equal T S m ?_⟩
      exact (mu_stock S).mpr ((Physics.Comparison.complete S.stock _).mp
        ((Physics.Recovery.original S.stock y).mp r)).1
    · refine ⟨fun _ => F ⟨fun _ => False,fun _ _ => False⟩,fun S y r => ?_⟩
      exact (has ⟨S,(mu_stock S).mpr ((Physics.Comparison.complete S.stock _).mp
        ((Physics.Recovery.original S.stock y).mp r)).1⟩).elim

/-- A single velocity fitting all original solution curves already
excludes zero, before any test of the metric or its coefficient. -/
theorem spinExcludesZero {H : ℝ} {v : Velocity} (ok : fits (normal H) v) : H ≠ 0 := by
  rintro rfl
  exact Physics.SignedSpin.normal_zero v ((fits_iff 0 v).mp ok)

private theorem forcedAt (S : Consequence L G) (H : ℝ)
    (d : Σ A : Algebra, FullSpinor → ↥A) (eq : d = ⟨stockAlgebra,stockField⟩)
    (n p C g r a) (ok : geometricFor d.1 d.2 S H n p C g r a) :
    S.MU ∧ H ≠ 0 ∧ g.coefficient = -(H^2) ∧ g.coefficient < 0 ∧
    ∀ E b t, physical (decode (congrArg Sigma.fst eq) a) E b t = native S t := by
  have nz := spinExcludesZero ok.2.1
  subst d
  have sol := (geometric_iff S H ..).mp ok
  have live := (Physics.determination.domain S.stock H).mp ⟨_,_,_,_,_,_,sol⟩
  have m := (mu_stock S).mpr live.1
  have row := ((Physics.determination.geometric_iff S.stock H ..).mp sol).2
  have full : Equilibrium.Context.patterns S.stock = Physics.cube := by
    funext i
    rw [←patterns_stock,allWords m]
    rfl
  rw [Physics.rows,full] at row
  obtain ⟨cov,prof⟩ := (Physics.projected H n p C (geometryEquiv g) r (profileEquiv a)).mp row
  have co : g.coefficient = -(H^2) := cov.2.2.2.1
  refine ⟨m,nz,co,?_,?_⟩
  · rw [co]
    exact neg_neg_of_pos (sq_pos_of_ne_zero nz)
  · change ∀ E b t, physical (profileEquiv a) E b t = native S t
    rw [prof]
    exact agreement m

/-- Every original solution has these consequences. The hypothesis
contains neither a sign condition nor an observational identification. -/
theorem forced {S : Consequence L G} {H : ℝ} {n p C g r a}
    (ok : geometricFor fieldAlgebra field S H n p C g r a) :
    S.MU ∧ H ≠ 0 ∧ g.coefficient = -(H^2) ∧ g.coefficient < 0 ∧
    ∀ E b t, physical (decode fieldAlgebra_eq a) E b t = native S t :=
  forcedAt S H _ field_pair_eq n p C g r a ok

/-- Unrestricted real H. The system supplies no calibration. The
predicate P lets us test the additional separation condition. -/
def RealizedAt (S : Consequence L G) (H : ℝ) (P : Mat × Mat → Prop) : Prop :=
  ∃ n p C g r a, geometricFor fieldAlgebra field S H n p C g r a ∧
    P p ∧ ∀ E b t, physical (decode fieldAlgebra_eq a) E b t = native S t

private theorem transportAt (S : Consequence L G) (H : ℝ) (P : Mat × Mat → Prop)
    (d : Σ A : Algebra, FullSpinor → ↥A) (eq : d = ⟨stockAlgebra,stockField⟩) :
    (∃ n p C g r a, geometricFor d.1 d.2 S H n p C g r a ∧
      P p ∧ ∀ E b t, physical (decode (congrArg Sigma.fst eq) a) E b t = native S t) ↔
    (∃ n p C g r a, Physics.geometric S.stock H n p C g r a ∧ P p) := by
  subst d
  constructor
  · rintro ⟨n,p,C,g,r,a,ok,h,_⟩
    exact ⟨n,p,C,geometryEquiv g,r,profileEquiv a,(geometric_iff S H ..).mp ok,h⟩
  · rintro ⟨n,p,C,g,r,a,ok,h⟩
    have sol : geometricFor stockAlgebra stockField S H n p C
        (geometryEquiv.symm g) r (profileEquiv.symm a) := by
      apply (geometric_iff S H ..).mpr
      rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
      exact ok
    exact ⟨_,_,_,_,_,_,sol,h,(forcedAt S H ⟨stockAlgebra,stockField⟩ rfl _ _ _ _ _ _ sol).2.2.2.2⟩

theorem domain (S : Consequence L G) (H : ℝ) :
    RealizedAt S H (fun _ => True) ↔ S.MU ∧ H ≠ 0 := by
  unfold RealizedAt
  rw [transportAt S H _ _ field_pair_eq]
  simp only [and_true]
  exact (Physics.determination.domain S.stock H).trans (and_congr (mu_stock S).symm Iff.rfl)

theorem oriented (S : Consequence L G) (H : ℝ) :
    RealizedAt S H (Physics.separates (d:=2) H) ↔ S.MU ∧ 0 < H := by
  unfold RealizedAt
  rw [transportAt S H _ _ field_pair_eq]
  exact (Physics.determination.scale S.stock H).trans (and_congr (mu_stock S).symm Iff.rfl)

/-- No premise on H, and no premise on a background spacetime. -/
theorem nonzeroBridge (S : Consequence L G) :
    S.MU ↔ (∃ H : ℝ, RealizedAt S H (fun _ => True)) ∧
      ¬RealizedAt S 0 (fun _ => True) ∧
      ∀ H, RealizedAt S H (Physics.separates (d:=2) H) ↔ 0 < H := by
  constructor
  · intro m
    exact ⟨⟨1,(domain S 1).mpr ⟨m,one_ne_zero⟩⟩,
      fun h => ((domain S 0).mp h).2 rfl,fun H => (oriented S H).trans (and_iff_right m)⟩
  · rintro ⟨⟨H,h⟩,_⟩
    exact ((domain S H).mp h).1

end
end InferenceBridge

namespace BracketDeformation
noncomputable section
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

abbrev Form (V : Type*) [AddCommGroup V] [Module ℝ V] := V →ₗ[ℝ] V →ₗ[ℝ] ℝ

variable (q : Form V)

def skew : Submodule ℝ (V →ₗ[ℝ] V) where
  carrier := { A | ∀ x y, q (A x) y = -q x (A y) }
  zero_mem' := by intros x y; simp
  add_mem' := by
    intro A B a b x y
    simp only [LinearMap.add_apply,map_add,a x y,b x y]
    ring
  smul_mem' := by
    intro t A a x y
    simp only [LinearMap.smul_apply,map_smul,smul_eq_mul,a x y]
    ring

abbrev Carrier := ↥(skew q) × V

def J (u v : V) : V →ₗ[ℝ] V := (q v).smulRight u - (q u).smulRight v

theorem J_apply (u v x : V) : J q u v x = q v x • u - q u x • v := rfl

variable (symm : ∀ x y, q x y = q y x)

include symm in
theorem J_skew (u v : V) : J q u v ∈ skew q := by
  intro x y
  simp only [J_apply,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
  rw [symm x u,symm x v]
  ring

variable {q}

theorem skew_apply (A : skew q) (x y : V) : q (A.val x) y = -q x (A.val y) :=
  A.property x y

theorem comm_skew (A B : skew q) :
    A.val.comp B.val - B.val.comp A.val ∈ skew q := by
  intro x y
  simp only [LinearMap.sub_apply,LinearMap.comp_apply,map_sub,
    A.property (B.val x), B.property (A.val x), A.property x, B.property x]
  ring

def bracket (h : ∀ x y, q x y = q y x) (k : ℝ) (X Y : Carrier q) : Carrier q :=
  (⟨X.1.val.comp Y.1.val - Y.1.val.comp X.1.val + k • J q X.2 Y.2,
    (skew q).add_mem (comm_skew _ _) ((skew q).smul_mem k (J_skew q h _ _))⟩,
   X.1.val Y.2 - Y.1.val X.2)

variable (h : ∀ x y, q x y = q y x)

theorem act (k : ℝ) (X Y : Carrier q) (w : V) :
    (bracket h k X Y).1.val w = X.1.val (Y.1.val w) - Y.1.val (X.1.val w) +
      k • (q Y.2 w • X.2 - q X.2 w • Y.2) := rfl

theorem shift (k : ℝ) (X Y : Carrier q) :
    (bracket h k X Y).2 = X.1.val Y.2 - Y.1.val X.2 := rfl

theorem jacobi (k : ℝ) (X Y Z : Carrier q) :
    bracket h k X (bracket h k Y Z) + bracket h k Y (bracket h k Z X) +
      bracket h k Z (bracket h k X Y) = 0 := by
  apply Prod.ext
  · apply Subtype.ext
    apply LinearMap.ext
    intro w
    simp only [Prod.fst_add,Prod.fst_zero,Submodule.coe_add,Submodule.coe_zero,
      LinearMap.add_apply,LinearMap.zero_apply,act,shift,map_sub,LinearMap.sub_apply,
      map_add,map_smul,skew_apply]
    module
  · simp only [Prod.snd_add,Prod.snd_zero,act,shift,map_sub,h X.2 Y.2,h Y.2 Z.2,h Z.2 X.2]
    module

theorem alternating (k : ℝ) (X : Carrier q) : bracket h k X X = 0 := by
  apply Prod.ext
  · apply Subtype.ext
    apply LinearMap.ext
    intro w
    simp [act]
  · simp [shift]

theorem swap (k : ℝ) (X Y : Carrier q) : bracket h k X Y = -bracket h k Y X := by
  apply Prod.ext
  · apply Subtype.ext
    apply LinearMap.ext
    intro w
    simp [act]
    module
  · simp [shift]

theorem add_left (k : ℝ) (X Y Z : Carrier q) :
    bracket h k (X+Y) Z = bracket h k X Z + bracket h k Y Z := by
  apply Prod.ext
  · apply Subtype.ext
    apply LinearMap.ext
    intro w
    simp [act]
    module
  · simp [shift]
    module

theorem smul_left (k r : ℝ) (X Y : Carrier q) :
    bracket h k (r • X) Y = r • bracket h k X Y := by
  apply Prod.ext
  · apply Subtype.ext
    apply LinearMap.ext
    intro w
    simp [act]
    module
  · simp [shift]
    module

theorem add_right (k : ℝ) (X Y Z : Carrier q) :
    bracket h k X (Y+Z) = bracket h k X Y + bracket h k X Z := by
  rw [swap h k X (Y+Z), add_left,swap h k X Y,swap h k X Z,neg_add]

theorem smul_right (k r : ℝ) (X Y : Carrier q) :
    bracket h k X (r • Y) = r • bracket h k X Y := by
  rw [swap h k X (r • Y),smul_left,swap h k X Y,smul_neg]

def translation (q : Form V) (u : V) : Carrier q := (0,u)

def tangent (h : ∀ x y, q x y = q y x) (X Y : Carrier q) : Carrier q :=
  (⟨J q X.2 Y.2,J_skew q h _ _⟩,0)

theorem linear_family (k : ℝ) (X Y : Carrier q) :
    bracket h k X Y = bracket h 0 X Y + k • tangent h X Y := by
  apply Prod.ext
  · apply Subtype.ext
    simp [bracket,tangent]
  · simp [bracket,tangent]

theorem shift_pair (k : ℝ) (u v : V) :
    bracket h k (translation q u) (translation q v) =
      (⟨k • J q u v,(skew q).smul_mem k (J_skew q h u v)⟩,0) := by
  apply Prod.ext
  · apply Subtype.ext
    simp [bracket,translation]
  · simp [bracket,translation]

/-- Infinitesimal effect of a change of basis I + tD on the flat bracket. -/
def coboundary (h : ∀ x y, q x y = q y x) (D : Carrier q →ₗ[ℝ] Carrier q)
    (X Y : Carrier q) : Carrier q :=
  bracket h 0 (D X) Y + bracket h 0 X (D Y) - D (bracket h 0 X Y)

theorem flat_commute (u v : V) : bracket h 0 (translation q u) (translation q v) = 0 := by
  rw [shift_pair]
  apply Prod.ext
  · apply Subtype.ext
    simp
  · rfl

theorem not_coboundary (u v : V) (ne : J q u v ≠ 0) :
    ¬ ∃ D : Carrier q →ₗ[ℝ] Carrier q, ∀ X Y, tangent h X Y = coboundary h D X Y := by
  rintro ⟨D,e⟩
  have a := congrArg (fun Z : Carrier q => Z.1.val) (e (translation q u) (translation q v))
  rw [coboundary,flat_commute,map_zero] at a
  apply ne
  simpa [tangent,bracket,translation] using a

/-- Tangent of the Jacobi identity, written without any cohomology API. -/
def linearTerm (h : ∀ x y, q x y = q y x) (X Y Z : Carrier q) : Carrier q :=
  bracket h 0 X (tangent h Y Z) + tangent h X (bracket h 0 Y Z)

theorem cocycle (X Y Z : Carrier q) :
    linearTerm h X Y Z + linearTerm h Y Z X + linearTerm h Z X Y = 0 := by
  have expand (A B C : Carrier q) :
      bracket h 1 A (bracket h 1 B C) =
        bracket h 0 A (bracket h 0 B C) + linearTerm h A B C := by
    have eq : tangent h A (bracket h 1 B C) = tangent h A (bracket h 0 B C) := rfl
    rw [linear_family h 1 A,one_smul,eq,linear_family h 1 B,one_smul,add_right,
      add_assoc,linearTerm]
  have assoc :
      (bracket h 0 X (bracket h 0 Y Z) + bracket h 0 Y (bracket h 0 Z X) +
        bracket h 0 Z (bracket h 0 X Y)) +
      (linearTerm h X Y Z + linearTerm h Y Z X + linearTerm h Z X Y) = 0 := by
    rw [← jacobi h 1 X Y Z, expand X, expand Y, expand Z]
    abel
  rwa [jacobi h 0,zero_add] at assoc

/-- Reversing the sign or changing a nonzero coefficient's magnitude
cannot make the first-order class a change of basis. -/
theorem scaled_nontrivial (u v : V) (ne : J q u v ≠ 0) (s : ℝ) (hs : s ≠ 0) :
    ¬ ∃ D : Carrier q →ₗ[ℝ] Carrier q, ∀ X Y, s • tangent h X Y = coboundary h D X Y := by
  rintro ⟨D,e⟩
  have a := congrArg (fun Z : Carrier q => Z.1.val) (e (translation q u) (translation q v))
  rw [coboundary,flat_commute,map_zero] at a
  have z : s • J q u v = 0 := by simpa [tangent,bracket,translation] using a
  exact ne ((smul_eq_zero.mp z).resolve_left hs)

/-- A faithful matrix description at every k. The final coordinate is
a homogeneous coordinate when k = 0. In that case the translations
remain nonzero even though they have become abelian. -/
def block (k : ℝ) (X : Carrier q) : V × ℝ →ₗ[ℝ] V × ℝ where
  toFun p := (X.1.val p.1 + p.2 • X.2, k * q X.2 p.1)
  map_add' x y := by
    apply Prod.ext
    · simp [add_smul]
      module
    · simp [mul_add]
  map_smul' a x := by
    apply Prod.ext
    · simp [smul_add,smul_smul]
    · simp
      ring

theorem block_faithful (k : ℝ) : Function.Injective (block (q := q) k) := by
  intro X Y e
  apply Prod.ext
  · apply Subtype.ext
    apply LinearMap.ext
    intro w
    simpa [block] using congrArg (fun A : V × ℝ →ₗ[ℝ] V × ℝ => (A (w,0)).1) e
  · simpa [block] using congrArg (fun A : V × ℝ →ₗ[ℝ] V × ℝ => (A (0,1)).1) e

theorem block_bracket (k : ℝ) (X Y : Carrier q) :
    block k (bracket h k X Y) =
      (block k X).comp (block k Y) - (block k Y).comp (block k X) := by
  apply LinearMap.ext
  intro w
  apply Prod.ext
  · simp [block,act,shift]
    module
  · simp [block,shift,skew_apply,h X.2 Y.2]
    ring

def extended (q : Form V) (k : ℝ) (x y : V × ℝ) : ℝ :=
  (-k) * q x.1 y.1 + x.2 * y.2

include h in
theorem block_skew (k : ℝ) (X : Carrier q) (x y : V × ℝ) :
    extended q k (block k X x) y + extended q k x (block k X y) = 0 := by
  simp [extended,block,skew_apply,h x.1 X.2]
  ring

include h in
/-- For a nonzero parameter these blocks exhaust the skew algebra for
the extended form. The two signs add opposite metric signatures. -/
theorem block_complete (k : ℝ) (hk : k ≠ 0) (T : V × ℝ →ₗ[ℝ] V × ℝ) :
    (∀ x y, extended q k (T x) y + extended q k x (T y) = 0) ↔
      ∃! X : Carrier q, block k X = T := by
  constructor
  · intro skewT
    let A : V →ₗ[ℝ] V := (LinearMap.fst ℝ V ℝ).comp (T.comp (LinearMap.inl ℝ V ℝ))
    have sk : A ∈ skew q := by
      intro x y
      apply mul_left_cancel₀ hk
      change k * q (T (x,0)).1 y = k * -q x (T (y,0)).1
      have e := skewT (x,0) (y,0)
      simp [extended] at e
      linarith
    let X : Carrier q := (⟨A,sk⟩,(T (0,1)).1)
    have bottom : (T (0,1)).2 = 0 := by
      have e := skewT (0,1) (0,1)
      simp [extended] at e
      linarith
    have eq : block k X = T := by
      apply LinearMap.ext
      rintro ⟨w,t⟩
      have expand : T (w,t) = T (w,0) + t • T (0,1) := by
        rw [← map_smul,← map_add]
        simp
      rw [expand]
      apply Prod.ext
      · rfl
      · have e := skewT (0,1) (w,0)
        simp [extended] at e
        change k * q (T (0,1)).1 w = (T (w,0)).2 + t * (T (0,1)).2
        rw [bottom]
        linarith
    exact ⟨X,eq,fun Y ey => block_faithful k (ey.trans eq.symm)⟩
  · rintro ⟨X,rfl,_⟩
    exact block_skew h k X

/-- The infinitesimal change of basis is allowed at any base k. -/
def delta (h : ∀ x y, q x y = q y x) (k : ℝ) (D : Carrier q →ₗ[ℝ] Carrier q)
    (X Y : Carrier q) : Carrier q :=
  bracket h k (D X) Y + bracket h k X (D Y) - D (bracket h k X Y)

def Removable (h : ∀ x y, q x y = q y x) (k : ℝ) : Prop :=
  ∃ D : Carrier q →ₗ[ℝ] Carrier q, ∀ X Y, tangent h X Y = delta h k D X Y

def dilate (q : Form V) (s : ℝ) : Carrier q →ₗ[ℝ] Carrier q where
  toFun X := (0,s • X.2)
  map_add' X Y := by simp [smul_add]
  map_smul' a X := by simp [smul_comm s a]

/-- Infinitesimal translation rescaling produces exactly 2 k s times
the tangent with respect to the signed bracket parameter k. -/
theorem delta_dilate (k s : ℝ) (X Y : Carrier q) :
    delta h k (dilate q s) X Y = (2*k*s) • tangent h X Y := by
  apply Prod.ext
  · apply Subtype.ext
    apply LinearMap.ext
    intro w
    simp [delta,dilate,bracket,tangent,J,LinearMap.smulRight_apply]
    module
  · simp [delta,dilate,bracket,tangent]
    module

/-- The displayed deformation direction is a coboundary exactly away
from the flat bracket. This checks one direction, not all of H². -/
theorem removable_iff (u v : V) (ne : J q u v ≠ 0) (k : ℝ) :
    Removable h k ↔ k ≠ 0 := by
  constructor
  · rintro a rfl
    exact not_coboundary h u v ne a
  · intro hk
    refine ⟨dilate q (2*k)⁻¹,fun X Y => ?_⟩
    rw [delta_dilate,mul_inv_cancel₀ (mul_ne_zero two_ne_zero hk),one_smul]

section ScoreChart
open Single FieldTheory.Cartan

/-- Orthogonal complement of the positive fifth direction in the
branch's five-dimensional score chart, independent of H. -/
def tangentSpace : Submodule ℝ Vec := LinearMap.ker (Single.q (axis 4))

def induced : Form ↥tangentSpace where
  toFun u := (Single.q u.val).comp tangentSpace.subtype
  map_add' u v := by ext w; simp
  map_smul' a u := by ext w; simp

theorem induced_symm (x y : tangentSpace) : induced x y = induced y x :=
  q_sym x.val y.val

def first : tangentSpace := ⟨axis 0, by
  change Single.q (axis 4) (axis 0) = 0
  norm_num [q_axis,axis]⟩

def second : tangentSpace := ⟨axis 1, by
  change Single.q (axis 4) (axis 1) = 0
  norm_num [q_axis,axis]⟩

theorem nonzero : J induced first second ≠ 0 := by
  intro bad
  have a := DFunLike.congr_fun bad second
  rw [J_apply] at a
  have unit : induced second second = 1 := by
    change Single.q (axis 1) (axis 1) = 1
    norm_num [q_axis,axis,sg,mark,FieldTheory.RealForm.sign]
  have orth : induced first second = 0 := by
    change Single.q (axis 0) (axis 1) = 0
    norm_num [q_axis,axis]
  rw [unit,orth,one_smul,zero_smul,sub_zero,LinearMap.zero_apply] at a
  have impossible := congrArg (fun x : tangentSpace => x.val 0) a
  norm_num [first,axis] at impossible

theorem score_nontrivial :
    ¬ ∃ D : Carrier induced →ₗ[ℝ] Carrier induced,
      ∀ X Y, tangent induced_symm X Y = coboundary induced_symm D X Y :=
  not_coboundary induced_symm first second nonzero

/-- The translation-translation component on the fixed carrier agrees
exactly with the branch's displacement commutator, including H = 0. -/
theorem score_bracket (H : ℝ) (u v w : tangentSpace) :
    ((bracket induced_symm (-(H^2)) (translation induced u) (translation induced v)).1.val w).val =
    displacement Single.q H (axis 4) u.val (displacement Single.q H (axis 4) v.val w.val) -
    displacement Single.q H (axis 4) v.val (displacement Single.q H (axis 4) u.val w.val) := by
  have unit : Single.q (axis 4) (axis 4) = 1 := by
    norm_num [q_axis,axis,sg,mark,FieldTheory.RealForm.sign]
  rw [shift_pair]
  exact (displacement_bracket Single.q q_sym H (axis 4) u.val v.val unit u.property
    v.property w.val).symm

theorem scoreSkew_iff (H k : ℝ) :
    (∀ (X : Carrier induced) x y, extended induced (-(H^2)) (block k X x) y +
      extended induced (-(H^2)) x (block k X y) = 0) ↔ k = -(H^2) := by
  constructor
  · intro a
    have e := a (translation induced second) (0,1) (second,0)
    have unit : induced second second = 1 := by
      change Single.q (axis 1) (axis 1) = 1
      norm_num [q_axis,axis,sg,mark,FieldTheory.RealForm.sign]
    simp [block,translation,extended,unit] at e
    linarith
  · rintro rfl
    exact block_skew induced_symm _

theorem induced_nondegenerate (x : tangentSpace) (hx : ∀ y, induced x y = 0) : x = 0 := by
  apply Subtype.ext
  funext i
  have eq : Single.q x.val (axis i) = 0 := by
    by_cases e : i = 4
    · rw [e,q_sym]
      exact x.property
    · have orth : Single.q (axis 4) (axis i) = 0 := by simp [q_axis,axis,e]
      exact hx ⟨axis i,orth⟩
  rw [q_axis] at eq
  have nz : sg i ≠ 0 := by
    unfold sg FieldTheory.RealForm.sign
    split <;> norm_num
  exact (mul_eq_zero.mp eq).resolve_left nz

theorem scoreNondegenerate_iff (H : ℝ) :
    (∀ x, (∀ y, extended induced (-(H^2)) x y = 0) → x = 0) ↔ H ≠ 0 := by
  constructor
  · intro n e
    subst H
    have impossible := congrArg Prod.fst (n (second,0) (by simp [extended]))
    have bad := congrArg (fun x : tangentSpace => x.val 1) impossible
    norm_num [second,axis] at bad
  · intro nz x hx
    apply Prod.ext
    · apply induced_nondegenerate
      intro y
      have e := hx (y,0)
      simpa [extended,nz] using e
    · simpa [extended] using hx (0,1)

theorem scoreRemovable_iff (H : ℝ) :
    Removable induced_symm (-(H^2)) ↔ H ≠ 0 := by
  rw [removable_iff induced_symm first second nonzero]
  simp

end ScoreChart
end

#print axioms BracketDeformation.scoreRemovable_iff
#print axioms BracketDeformation.block_bracket
#print axioms BracketDeformation.block_complete
#print axioms BracketDeformation.scoreSkew_iff
#print axioms BracketDeformation.scoreNondegenerate_iff
#print axioms BracketDeformation.jacobi
#print axioms BracketDeformation.cocycle
#print axioms BracketDeformation.score_nontrivial
#print axioms BracketDeformation.score_bracket

end BracketDeformation

namespace InferenceBridge
open Palomar
noncomputable section
universe u v
variable {L : Type u} {G : Type v}

section RecoveredBracket
open BracketDeformation

/-- Coordinates in the actual five-label score chart. At zero the first
four directions collapse. This map never uses a curvature coefficient. -/
def embed (H : ℝ) (x : tangentSpace × ℝ) : Single.Vec :=
  H • x.1.val + x.2 • Single.axis 4

def lifted (p : Single.Mat × Single.Mat) (H : ℝ) (x y : tangentSpace × ℝ) : ℝ :=
  Single.polarized p (embed H x) (embed H y)

theorem pulledBack (H : ℝ) (x y : tangentSpace × ℝ) :
    lifted Single.ground H x y = extended induced (-(H^2)) x y := by
  have hx : Single.q x.1.val (Single.axis 4) = 0 :=
    (Single.q_sym _ _).trans x.1.property
  have hy : Single.q (Single.axis 4) y.1.val = 0 := y.1.property
  have nn : Single.q (Single.axis 4) (Single.axis 4) = 1 := by
    norm_num [Single.q_axis,Single.axis,Single.sg,Single.mark,FieldTheory.RealForm.sign]
  unfold lifted extended embed
  rw [Single.signed_chart]
  change _ = -(-(H^2)) * Single.q x.1.val y.1.val + x.2 * y.2
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,hx,hy,nn]
  ring

/-- Within the fixed block family, skewness for the recovered score alone
fixes the same signed coefficient as the cascade. The test varies k
freely and uses the score pair and H on its left hand side. -/
theorem recoveredBracket {S : Consequence L G} {run : Physics.Entries.Pair}
    (a : Physics.Recovery.run S.stock run) (H k : ℝ) :
    let Q := lifted (run.2.1 H).pair H
    (∀ (X : Carrier induced) x y, Q (block k X x) y + Q x (block k X y) = 0) ↔
      k = (run.2.1 H).coefficient := by
  obtain eq := ((Physics.Recovery.complete S.stock run).mp a).2
  rw [eq]
  change (∀ (X : Carrier induced) x y, lifted Single.ground H (block k X x) y +
    lifted Single.ground H x (block k X y) = 0) ↔ k = -(H^2)
  simp only [pulledBack]
  exact scoreSkew_iff H k

end RecoveredBracket

/-- On the score chart, the original equation, the nondegenerate extended
form, the nonzero scale and removability of the k-direction agree.
Each is checked separately. No Whitehead lemma is assumed. -/
theorem deformationCriterion {S : Consequence L G} (m : S.MU) (H : ℝ) :
    let q := BracketDeformation.induced
    let Q := BracketDeformation.extended q (-(H^2))
    (RealizedAt S H (fun _ => True) ↔ H ≠ 0) ∧
    (RealizedAt S H (fun _ => True) ↔ ∀ x, (∀ y, Q x y = 0) → x = 0) ∧
    (RealizedAt S H (fun _ => True) ↔
      BracketDeformation.Removable BracketDeformation.induced_symm (-(H^2))) ∧
    (∀ k, (∀ (X : BracketDeformation.Carrier q) x y,
        Q (BracketDeformation.block k X x) y + Q x (BracketDeformation.block k X y) = 0) ↔
      k = -(H^2)) := by
  have d := (domain S H).trans (and_iff_right m)
  exact ⟨d,d.trans (BracketDeformation.scoreNondegenerate_iff H).symm,
    d.trans (BracketDeformation.scoreRemovable_iff H).symm,
    BracketDeformation.scoreSkew_iff H⟩

/-- With a live system the same domain can be read from the original
velocity test alone, from the sign of the vacuum term, or from the
specific infinitesimal deformation of the score algebra. -/
theorem admissibility {S : Consequence L G} (m : S.MU) (H : ℝ) :
    (RealizedAt S H (fun _ => True) ↔ ∃! v, fits (normal H) v) ∧
    (RealizedAt S H (fun _ => True) ↔ 0 < FieldTheory.Projections.vacuumLambda H) ∧
    ((∃! v, fits (normal H) v) ↔
       BracketDeformation.Removable BracketDeformation.induced_symm (-(H^2))) := by
  have ev : (∃! v, fits (normal H) v) ↔ H ≠ 0 := by
    simp only [fits_iff]
    exact (Physics.determination.{0,0}.intrinsic H).evolution
  have d := (domain S H).trans (and_iff_right m)
  exact ⟨d.trans ev.symm, d.trans (Physics.determination.{0,0}.intrinsic H).lambda.symm,
    ev.trans (BracketDeformation.scoreRemovable_iff H).symm⟩

#print axioms InferenceBridge.spinExcludesZero
#print axioms InferenceBridge.forced
#print axioms InferenceBridge.admissibility
#print axioms InferenceBridge.recoveredBracket
#print axioms InferenceBridge.deformationCriterion
#print axioms InferenceBridge.domain
#print axioms InferenceBridge.oriented
#print axioms InferenceBridge.nonzeroBridge
#print axioms InferenceBridge.commonLaw
#print axioms InferenceBridge.simultaneous
#print axioms InferenceBridge.fromInference
#print axioms InferenceBridge.fixedTests_iff
#print axioms InferenceBridge.lawReadout_iff

end
end InferenceBridge

end CascadeBridge
