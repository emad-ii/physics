module

public import Physics.Cascade.PlaneRead
public import Physics.Thermal.Equilibrium
public import Physics.Scalar.HeatFlow

@[expose] public section

/-! ## From the displacement bracket to the curvature response -/
namespace Physics.Axes
noncomputable section
open FieldTheory.Cartan FieldTheory.Cartan.Contractions FieldTheory.Cartan.CoefficientExtraction
open FieldTheory.Cartan.RawRestrictions FieldTheory.Cartan.ProperEquivariance FieldTheory.Cartan.Naturality
open FieldTheory.Cartan.VectorContraction FieldTheory.Cartan.Continue FieldTheory.Cartan.RealCoefficients
set_option maxHeartbeats 900000

def bare (V : RawVec) : Curvature :=
  fun i j a k => V a (combined (axis ∘ ![i,j,k]) 0 0)

private theorem intercept (V : RawVec) (n : ∀ a, NaturalAlt (V a))
    (hB : ∀ b, b ≠ 0 → ∀ s : ℝ, 0 < s → VectorEqAt (realBoost b s) V)
    (hS : ∀ a b, a ≠ b → a ≠ 0 → b ≠ 0 → VectorEqAt (realTurn a b) V) :
    bare V = fun i j a k => bare V 0 1 2 3 * epsilon i j a k := by
  let e : Idx ≃ Option (Fin 3) := finSuccEquiv 3
  let d : Input (Option (Fin 3)) Internal (Idx ⊕ (Idx × Idx) → ℝ) := ⟨axis ∘ e.symm,0⟩
  let b (i : Idx) : Carrier (Fin 3) := Pi.single (e i) 1
  choose A ha using fun a => n a d (fun _ => rfl) (fun _ _ => by simp [d])
  have ev (x : Fin 3 → Idx) (a) : V a (combined (axis ∘ x) 0 0) = A a (b ∘ x) := by
    rw [← ha]
    congr 1
    simp [combined,b,d,pullback,Pi.single_apply,ite_smul,show Sum.elim (0:Internal) (0:InternalTwo) = 0
      by funext z; cases z <;> rfl]
    rfl
  have skew : SkewLeft (bare V) := by
    intro i j a k
    rw [bare,bare,ev,ev,← (A a).map_swap (b ∘ ![j,i,k]) (show (0:Fin 3) ≠ 1 by decide)]
    congr 1
    funext r
    fin_cases r <;> rfl
  have z : bare V 0 1 0 1 = 0 := by
    rw [bare,ev]
    exact (A 0).map_eq_zero_of_eq _ (show (b ∘ ![0,1,1]) 1 = (b ∘ ![0,1,1]) 2 from rfl)
      (by decide)
  suffices step : ∀ M, VectorEqAt M V → ∀ i j a k, transform M (bare V) i j a k = bare V i j a k by
    simpa only [z,neg_zero,zero_mul,zero_add] using invariant_real_tensor _ skew
      (boostTest_of_real _ fun b hb s hs => step _ (hB b hb s hs))
      (spatialTest_of_real _ fun a b hab ha hb => step _ (hS a b hab ha hb))
  intro M hm i j a k
  let x := ![i,j,k]
  have act (c : Idx) : V c (mapData (actOne M) (actJoint M) (combined (axis ∘ x) 0 0)) =
      (A c).toMultilinearMap (fun r => ∑ l, M l (x r) • b l) := by
    rw [AlternatingMap.coe_multilinearMap,← ha]
    congr 1
    have base : Sum.elim (0:Internal) (0:InternalTwo) = 0 := by funext z; cases z <;> rfl
    simp only [combined,base,d,mapData,pullback,Pi.zero_apply,map_zero,smul_zero,Finset.sum_const_zero]
    congr 1
    funext r
    rw [Function.comp_apply,Function.comp_apply,CanonicalResponse.axis_expand]
    apply Fintype.sum_equiv e
    intro p
    simp [b,Pi.single_apply,mul_ite]
  have eq := hm (combined (axis ∘ x) 0 0) a
  simp_rw [act,MultilinearMap.map_sum,MultilinearMap.map_smul_univ,smul_eq_mul,Finset.mul_sum] at eq
  refine Eq.trans ?_ eq
  rw [Finset.sum_comm]
  let t : (Fin 3 → Idx) ≃ Idx × Idx × Idx :=
    ⟨fun f => (f 0,f 1,f 2), fun p => ![p.1,p.2.1,p.2.2],
      fun f => by funext r; fin_cases r <;> rfl,fun _ => rfl⟩
  rw [← Equiv.sum_comp t.symm]
  simp only [Fintype.sum_prod_type,transform]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun c _ => ?_
  rw [bare,ev,Fin.prod_univ_three]
  change _ = M c a * (M u i * M v j * M w k * A c (b ∘ ![u,v,w]))
  ring

private theorem wedge (c : ℝ) (i j : Idx) :
    raised (constantCurvature c) i j = c • wedgeAxis i j := by
  have e (a b : Idx) : sign a * lorentzMetric a b = if a=b then 1 else 0 := by
    change sign a * (if a=b then sign a else 0) = _
    unfold sign
    split_ifs <;> norm_num
  funext ⟨a,b⟩
  calc
    _ = c * ((sign a * lorentzMetric a i)*(sign b * lorentzMetric b j) -
      (sign a * lorentzMetric a j)*(sign b * lorentzMetric b i)) := by
        unfold raised constantCurvature; ring
    _ = _ := by simp [e,wedgeAxis,Pi.single_apply,ite_and]; split_ifs <;> simp

private theorem cycle (i j a k : Idx) : epsilon i j a k = epsilon j k a i := by
  rw [← CanonicalResponse.vol_axis,← CanonicalResponse.vol_axis]
  let d := ![axis i,axis j,axis a,axis k]
  have h := (Matrix.detRowAlternating (n:=Idx) (R:=ℝ)).map_swap d (show (0:Idx) ≠ 1 by decide)
  have l := (Matrix.detRowAlternating (n:=Idx) (R:=ℝ)).map_swap
    (d ∘ Equiv.swap 0 1) (show (1:Idx) ≠ 3 by decide)
  rw [h,neg_neg] at l
  rw [show (d ∘ Equiv.swap 0 1) ∘ Equiv.swap 1 3 = ![axis j,axis k,axis a,axis i] by
    funext t;fin_cases t <;> rfl] at l
  exact l.symm

def response (V : RawVec) (c : ℝ) (a : Idx) (x : Fin 3 → Idx) :=
  V a (combined (axis ∘ x) 0 (fun p q => raised (constantCurvature c) (x p) (x q)))

def Free : Prop := ∀ V : RawVec, (∀ a, NaturalAlt (V a)) →
    (∀ b, b ≠ 0 → ∀ s : ℝ, 0 < s → VectorEqAt (realBoost b s) V) →
    (∀ a b, a ≠ b → a ≠ 0 → b ≠ 0 → VectorEqAt (realTurn a b) V) →
    (∃ K : Curvature, SkewLeft K ∧ SkewRight K ∧ (∀ a i j d, bianchiRow K a i j d = 0) ∧
      ∃ s a, rawVolume (restrictVec V) K s a ≠ 0) →
    let z := bare V 0 1 2 3
    let t := tensor (restrictVec V) 0 1 2 3
    t ≠ 0 ∧
    (∀ c a x, response V c a x = (z+3*t*c) * epsilon (x 0) (x 1) a (x 2)) ∧
    (∃! c : ℝ, ∀ a x, response V c a x = 0) ∧
    (∀ H : ℝ, CalibratedAxes V H ↔ H^2 = -z/(3*t))

theorem free : Free := by
  intro V n hB hS nz
  have m := natural_restrictVec V n
  obtain ⟨l,r⟩ := tests_of_raw_equivariance V n hB hS
  let T := tensor (restrictVec V)
  let z := bare V 0 1 2 3
  let t := T 0 1 2 3
  have nt : t ≠ 0 := RawVacuum.volume_coefficient_ne_zero _ m l r nz
  have fit := invariant_real_tensor T (tensor_skew _ m) l r
  have norm (c : ℝ) (a : Idx) (x : Fin 3 → Idx) :
      response V c a x = (z+3*t*c) * epsilon (x 0) (x 1) a (x 2) := by
    let i := x 0
    let j := x 1
    let k := x 2
    let v := fun p q => c • wedgeAxis (x p) (x q)
    have hd p : v p p = 0 := by simp [v,wedgeAxis]
    have hs p q : v p q = -v q p := by simp [v,wedgeAxis,neg_sub,← smul_neg]
    have b := centered_eq_cyclic _ (m a) (axis ∘ x) v hd hs
    have unit (p q s : Fin 3) :
        coefficient (restrictVec V a) (axis (x p)) (v q s) = c * T (x q) (x s) a (x p) :=
      map_smul (coefficientBilinear _ (m a) (axis (x p))) c (wedgeAxis (x q) (x s))
    simp only [Function.comp_apply,unit] at b
    have e : response V c a x - bare V i j a k =
        c*T j k a i + c*T k i a j + c*T i j a k := by
      unfold response bare
      simp only [wedge,show ![i,j,k] = x by funext p;fin_cases p <;> rfl]
      exact b
    have base : bare V i j a k = z * epsilon i j a k := by rw [intercept V n hB hS]
    have sym (a b : Idx) : lorentzMetric a b = lorentzMetric b a := by
      by_cases e : a=b
      · rw [e]
      · simp [lorentzMetric,e,Ne.symm e]
    rw [base,fit] at e
    dsimp only at e
    rw [← cycle i j a k,← cycle j k a i,← cycle i j a k] at e
    simp only [constantCurvature,sym k i,sym j i,sym k j] at e
    change _ = (z + 3 * T 0 1 2 3 * c) * epsilon i j a k
    linear_combination e
  have eq (c : ℝ) : (∀ a x, response V c a x = 0) ↔ c = -z/(3*t) := by
    refine ⟨fun e => ?_, ?_⟩
    swap
    · rintro rfl a x
      rw [norm,mul_div_cancel₀ _ (mul_ne_zero (by norm_num) nt),add_neg_cancel,zero_mul]
    have q := e 2 ![0,1,3]
    rw [norm] at q
    change (z+3*t*c)*epsilon 0 1 2 3 = 0 at q
    have ep : epsilon 0 1 2 3 = 1 := by change (-1:ℝ)^0 = 1; simp
    rw [ep,mul_one] at q
    apply (eq_div_iff (mul_ne_zero (by norm_num) nt)).mpr
    linarith
  exact ⟨nt,norm,⟨_,(eq _).mpr rfl,fun c => (eq c).mp⟩,fun H => eq (H^2)⟩

open FieldTheory.Cartan.FourDimensions

/-- No curvature parameter occurs in the response class. -/
structure Bare (B : RawBiv) (V : RawVec) : Prop where
  bivector_natural : ∀ a b, NaturalAlt (B a b)
  vector_natural : ∀ a, NaturalAlt (V a)
  bivector_proper : ∀ M, Proper M → OutputEqAt 2 M (fun i => B (i 0) (i 1))
  vector_proper : ∀ M, Proper M → VectorEqAt M V
  detects : ∀ T : Torsion, (∀ a i j, T a i j = -T a j i) →
    (∀ s a b, RawVacuum.bivectorVolume (restrictBiv B) T s a b = 0) → T = 0
  nonzero : ∃ K : Curvature, SkewLeft K ∧ SkewRight K ∧
    (∀ a i j d, bianchiRow K a i j d = 0) ∧
    ∃ s a, rawVolume (restrictVec V) K s a ≠ 0

attribute [local instance] LieRing.ofAssociativeRing
open FieldTheory.Scalar.ReflectedFixedPoints FieldTheory.Scalar.ReflectedLieAction Single

/-- Any nonzero plane normal to a unit spacelike vector, in any scalar representation. -/
structure Probe where
  k : Ix
  n : Vec
  u : Vec
  v : Vec
  unit : q n n = 1
  left : q n u = 0
  right : q n v = 0
  plane : L 1 u v ≠ 0

def reading (p : Probe) (H s : ℝ) (hs : 0 < s) (a : ℝ) : Prop :=
  let ρ := representation p.k s hs
  ⁅ρ (Z H p.u p.n), ρ (Z H p.v p.n)⁆ = ρ (Z a p.u p.v)

theorem reading_iff (p : Probe) (H s : ℝ) (hs : 0 < s) (a : ℝ) :
    reading p H s hs a ↔ a = -(H^2) := by
  unfold reading
  dsimp only
  rw [← LieHom.map_lie, bracketZ H p.n p.u p.v p.unit p.left p.right]
  refine ⟨fun e => ?_,fun eq => by rw [eq]⟩
  have h : L (-(H^2)) p.u p.v = L a p.u p.v :=
    unwind (congrArg Subtype.val (faithful p.k s hs e))
  by_contra ne
  apply p.plane
  ext i j
  have eq := congrFun (congrFun h i) j
  simp only [L] at eq
  simp only [L,Matrix.zero_apply,one_mul]
  exact (mul_eq_zero.mp ((sub_mul _ _ _).trans (sub_eq_zero.mpr eq))).resolve_left
    (sub_ne_zero.mpr (fun e => ne e.symm))

def coordinate : Probe :=
  ⟨0,Single.axis 4,Single.axis 1,Single.axis 2,
   by norm_num [q_axis,Single.axis,sg,mark,FieldTheory.RealForm.sign],
   by norm_num [q_axis,Single.axis], by norm_num [q_axis,Single.axis],
   fun h => by
     have e := congrFun (congrFun h 1) 2
     norm_num [L,sg,mark,FieldTheory.RealForm.sign,Single.axis] at e⟩

def displacement := reading coordinate

/-- One displacement commutator and one nondegenerate axis suffice.
The curvature variable ranges over all real numbers. -/
def Matched (H : ℝ) (B : RawBiv) (V : RawVec) : Prop :=
  Bare B V ∧ ∃ (p : Probe) (s : ℝ) (hs : 0 < s) (c : ℝ) (i : Idx) (x : Fin 3 → Idx),
    reading p H s hs (-c) ∧ epsilon (x 0) (x 1) i (x 2) ≠ 0 ∧ response V c i x = 0

private theorem single {B : RawBiv} {V : RawVec} (h : Bare B V)
    (c : ℝ) (i : Idx) (x : Fin 3 → Idx) (hx : epsilon (x 0) (x 1) i (x 2) ≠ 0) :
    response V c i x = 0 ↔ ∀ j y, response V c j y = 0 := by
  obtain ⟨_,eq,_⟩ := free V h.vector_natural
    (fun b hb s hs => h.vector_proper _ (realBoostProper b hb s hs))
    (fun a b hab ha hb => h.vector_proper _ (realTurnProper a b hab ha hb)) h.nonzero
  refine ⟨fun e j y => ?_, fun e => e i x⟩
  rw [eq] at e ⊢
  rw [(mul_eq_zero.mp e).resolve_right hx,zero_mul]

theorem matched (H : ℝ) (B : RawBiv) (V : RawVec) :
    Matched H B V ↔ Admissible H B V := by
  constructor
  · rintro ⟨h,p,s,hs,c,i,x,m,n,v⟩
    have eq := neg_inj.mp ((reading_iff p H s hs (-c)).mp m)
    subst c
    exact ⟨h.bivector_natural,h.vector_natural,h.bivector_proper,h.vector_proper,
      h.detects,h.nonzero,(single h _ i x n).mp v⟩
  · intro h
    refine ⟨⟨h.bivector_natural,h.vector_natural,h.bivector_proper,h.vector_proper,
      h.detects,h.nonzero⟩,coordinate,1,one_pos,H^2,2,![0,1,3],
      (reading_iff _ _ _ _ _).mpr rfl,?_,h.calibrated _ _⟩
    change (-1:ℝ)^0 ≠ 0
    simp

end
end Physics.Axes


/-! ## The six steps of the cascade -/
namespace Physics
noncomputable section
open Single hiding Report
open Dynamics.OneStructure Dynamics.SolutionLaw Equilibrium.Heat
open FieldTheory.Vacuum.ConcreteWeyl FieldTheory.Vacuum.ModeReadings

abbrev Words := ∀ n : ℕ, Finset (Fin n → Bool)
abbrev Source := ∀ n : ℕ, (Fin n → Bool) → Prop
abbrev Pairs := ∀ d : ℕ, M d × M d
abbrev Chosen := ℕ × (Mat × Mat)

/-- The six steps. At one consistent inference, `words` gives every finite pattern of yes/no
answers. At each width from three, `scores` gives one pairing and one reflection. Then `index` gives
the dimension as an excess over two and the pair at that index. `fields` gives the local solutions
of Einstein’s vacuum equations and `operators` the scalar field correlations. Finally `planes` gives
the coefficient fixing the curvature scale and the ordered planes. -/
inductive Node where
  | words | scores | index | fields | operators | planes
  deriving DecidableEq

def Value : Node → Type
  | .words => Words
  | .scores => Pairs
  | .index => Chosen
  | .fields => Set Patch
  | .operators => Set Cov
  | .planes => ℝ × Planes

abbrev Trial := (i : Node) → Value i

/-- The steps on which each step of the cascade directly depends. -/
def prev (j : Node) : Node → Prop
  | .words => False
  | .scores => j = .words
  | .index => j = .scores
  | .fields | .operators => j = .index
  | .planes => j = .fields ∨ j = .operators

def number : Node → ℕ
  | .words => 1
  | .scores => 2
  | .index => 3
  | .fields => 4
  | .operators => 5
  | .planes => 6

private theorem ordered ⦃j i : Node⦄ (e : prev j i) : number j < number i := by
  cases i <;> simp only [prev] at e <;> first
    | subst j; decide
    | rcases e with rfl | rfl <;> decide

def allWords : Source := fun _ _ => True

def support (s : Source) (A : Words) : Prop :=
  ∀ n f, f ∈ A n ↔ s n f

def scoring (A : Words) (P : Pairs) : Prop :=
  ∀ d, InferenceOpening.matchesScores (A (d + 3)) (P d)

open Single.Dimension (Comparison)

/-- V is the complete vacuum set of some admissible response. V may be empty, and responses with
equal vacuum sets give the same V. -/
def realized (C : Comparison) (V : Set C.Field) : Prop :=
  ∃ r, C.admissible r ∧ V = {f | C.vacuum r f}

end

/-! ## Unique continuation in the native dimension -/
namespace RealContinuation
noncomputable section
open Single Single.Dimension Physics FieldTheory.Cartan
open FieldTheory.Cartan.HigherTorsionDetection FieldTheory.Cartan.HigherDimensionWitness FieldTheory.Cartan.HigherDeSitter
open FieldTheory.Cartan.RawRestrictions FieldTheory.Cartan.FourDimensions FieldTheory.Cartan.Contractions

private theorem higherZero (m : ℕ) (b : Bool) (c : ℝ) : higherVacuum m 0 b c := by
  refine ⟨rescaled_torsion_free 0 c, ?_⟩
  intro p probe axes
  let X := testRows 0 c p probe axes
  have eq : (fun i j => curvatureEval 0 p (axes i) (axes j)) = coframeWedge X X := by
    funext i j
    ext a d
    change curvatureEval 0 p (axes i) (axes j) a d =
      wedge (coframeEval 0 c p (axes i)) (coframeEval 0 c p (axes j)) a d
    simp [curvatureEval,raised_curvature,wedge,coframeEval,solder]
  rw [eq]
  exact ((candidates_in_class m b).calibration X 0).2

private theorem noneHigher (m : ℕ) (b : Bool) : ¬higherAdmissible m 0 b := by
  rintro ⟨_,c,_,hne⟩
  exact hne (higherZero m b c).2

def higherDimensional (m : ℕ) (H : ℝ) : Comparison where
  Response := Bool
  Field := ℝ
  admissible := higherAdmissible m H
  vacuum := higherVacuum m H
  curved := fun _ => True

def fourDimensional (H : ℝ) : Comparison where
  Response := RawBiv × RawVec
  Field := {v : Patch // regular v}
  admissible := fun r => Axes.Matched H r.1 r.2
  vacuum := fun r v => ∀ x ∈ v.val.U, originalVolumes r.1 r.2
    (FieldVacuum.torsion v.val.E v.val.Γ x) (FieldVacuum.curvature v.val.E v.val.Γ x) = 0
  curved := fun v => ∃ x ∈ v.val.U, ∀ c, FieldVacuum.curvature v.val.E
    (FieldVacuum.levi v.val.E) x ≠ constantCurvature c

def formulation (H : ℝ) : ℕ → Comparison
  | 0 => atTwo
  | 1 => atThree
  | 2 => fourDimensional H
  | m+3 => higherDimensional m H

theorem canonicalMatched (H : ℝ) :
    (fourDimensional H).admissible (CanonicalResponse.bivector, CanonicalVector.vector H) :=
  (Axes.matched H _ _).mpr (FourDimensions.canonical H)

theorem fourEquation (H : ℝ) (r : (fourDimensional H).Response) (hr : (fourDimensional H).admissible r)
    (v : (fourDimensional H).Field) :
    (fourDimensional H).vacuum r v ↔ einstein ground (-(H ^ 2)) v.val := by
  obtain ⟨ho,_,hl,hf,hd⟩ := v.property
  have hr := (Axes.matched H r.1 r.2).mp hr
  change _ ↔ regular v.val ∧ _
  simp only [tangent_metric, neg_mul_neg]
  exact (common_einstein H r.1 r.2 hr v.val.E v.val.Γ ho hl hf hd).trans
    ⟨fun hv => ⟨v.property, hv⟩, And.right⟩

theorem onlyFour (H : ℝ) (d : ℕ) :
    (∃! V, realized (formulation H d) V) → d = 2 := by
  match d with
  | 0 =>
    rintro ⟨_,⟨r,⟨cal,x,alt,nz⟩,_⟩,_⟩
    exact (nz (DimensionBridge.dim2_calibration_kills_response cal x alt)).elim
  | 1 =>
    intro one
    let o : WeylThree :=
      ⟨fun _ _ _ _ => 0, by intros; simp, by intros; simp, by intros; rfl, by intros; simp⟩
    have eq : (Set.univ : Set (formulation H 1).Field) = ∅ :=
      one.unique ⟨fun _ => True,trivial,rfl⟩ ⟨fun _ => False,trivial,rfl⟩
    exact False.elim (Set.notMem_empty o (eq ▸ Set.mem_univ o))
  | 2 => exact fun _ => rfl
  | m+3 =>
    intro one
    by_cases h : H = 0
    · subst H
      obtain ⟨_,⟨b,hb,_⟩,_⟩ := one
      exact False.elim (noneHigher m b hb)
    let c : ℝ := (Real.sqrt 2)⁻¹
    obtain ⟨r0,r1,⟨tc,v1,v0⟩,nonzero1⟩ :=
      higher_dimension_vacuum_disagreement m H h
    have z0 : ¬ higherVectorZero m H false c := fun zero =>
      v0 0 (zero 0 (timeProbe H c) coordinateAxes)
    have z1 : ¬ higherVectorZero m H true (1/2) := fun zero =>
      (nonzero1 0).2 (zero 0 (timeProbe H (1/2)) coordinateAxes)
    have eq : {x | higherVacuum m H true x} = {x | higherVacuum m H false x} :=
      one.unique ⟨true,⟨r1,1/2,fun p => (nonzero1 p).1,z1⟩,rfl⟩ ⟨false,⟨r0,c,tc,z0⟩,rfl⟩
    exact (z0 ((Set.ext_iff.mp eq c).mp ⟨tc,v1⟩).2).elim

theorem uniqueVacuum (H : ℝ) (d : ℕ) :
    (∃! V, realized (formulation H d) V) ↔ d = 2 := by
  refine ⟨onlyFour H d, ?_⟩
  rintro rfl
  change ∃! V, realized (fourDimensional H) V
  refine ⟨{v | einstein ground (-(H ^ 2)) v.val},
    ⟨(CanonicalResponse.bivector,CanonicalVector.vector H),canonicalMatched H,?_⟩,?_⟩
  · exact (Set.ext (fourEquation H (CanonicalResponse.bivector,CanonicalVector.vector H) (canonicalMatched H))).symm
  · rintro V ⟨r,hr,e⟩
    exact e.trans (Set.ext (fourEquation H r hr))

end
end RealContinuation

namespace RealContinuation
noncomputable section
open Single FieldTheory.Cartan FieldTheory.Cartan.FieldVacuum
def minkowski : Patch := ⟨fun _ => ContinuousLinearEquiv.refl ℝ Point,0,Set.univ⟩

theorem flat : einstein ground 0 minkowski := by
  have z : levi minkowski.E = 0 := by
    funext p i j k
    have ax (i : Contractions.Idx) : FieldVacuum.axis minkowski.E i = fun _ => Pi.single i 1 := rfl
    simp [levi,FieldTheory.Projections.contorsion,bracket,ax]
  have l := levi_lorentz minkowski.E minkowski.U
  rw [z] at l
  refine ⟨⟨isOpen_univ,Set.univ_nonempty,l,?_,?_⟩,?_,?_⟩
  · intro x _ i
    exact contDiffAt_const
  · intro x _
    exact differentiableAt_const (ContinuousLinearEquiv.refl ℝ Point).symm.toContinuousLinearMap
  · rw [z]
    exact fun _ _ => rfl
  · intro x _ i j
    rw [z]
    simp [curvatureRicci,curvature,along]

private theorem patchesExist (H : ℝ) : ∃ v, einstein ground (-(H^2)) v := by
  by_cases z : H = 0
  · exact ⟨minkowski,by simpa [z] using flat⟩
  · obtain ⟨v,hv,_⟩ := Single.curved ⟨|H|,abs_pos.mpr z⟩
    exact ⟨v,by simpa [sq_abs] using hv⟩

open Single.Dimension

open FieldTheory.Cartan.HigherTorsionDetection FieldTheory.Cartan.HigherDeSitter

/-- Change the connection by an alternating constant while keeping the frame and domain
fixed. Regularity survives but the two connections cannot both be Levi-Civita. -/
private theorem fourInformative (H : ℝ) {V} (hV : realized (fourDimensional H) V) :
    V.Nonempty ∧ Vᶜ.Nonempty := by
  obtain ⟨v,hv⟩ : V.Nonempty := by
    obtain ⟨b,hb,rfl⟩ := hV
    obtain ⟨v,hv⟩ := patchesExist H
    exact ⟨⟨v,hv.1⟩,(fourEquation H b hb ⟨v,hv.1⟩).mpr hv⟩
  refine ⟨⟨v,hv⟩,?_⟩
  obtain ⟨b,adm,rfl⟩ := hV
  obtain ⟨ho,hn,hl,ha,hb⟩ := v.property
  let A := fun i j : Contractions.Idx => if i = 0 ∧ j = 1 then (1:ℝ) else 0
  let Γ : FieldVacuum.Connection := fun x i j k => v.val.Γ x i j k + A j k - A k j
  have skew : LorentzOn v.val.U Γ := by
    intro x hx i j k
    simp only [Γ,hl x hx i j k]
    ring
  let w : (fourDimensional H).Field := ⟨{v.val with Γ := Γ},ho,hn,skew,ha,hb⟩
  refine ⟨w,fun hw => ?_⟩
  obtain ⟨x,hx⟩ := hn
  have e := ((fourEquation H b adm w).mp hw).2.1 hx
  have f := ((fourEquation H b adm v).mp hv).2.1 hx
  have c := congrFun (congrFun (congrFun (e.trans f.symm) 0) 0) 1
  norm_num [w,Γ,A] at c

private theorem threeSmall (V : Set atThree.Field) : V.Subsingleton := by
  intro x _ y _
  have eq (u : WeylThree) : u.W = (fun _ _ _ _ => 0) := by
    funext a b c d
    exact LowDimension.traceFree_three_zero u.W u.left u.right u.pairs u.trace a b c d
  have h := (eq x).trans (eq y).symm
  cases x
  cases y
  simp only at h
  cases h
  rfl

/-- Uniqueness depends on the empty or the universal set only in dimension three. -/
theorem robust (H : ℝ) (d : ℕ) (Q : Set (formulation H d).Field → Prop)
    (keep : ∀ V, V.Nonempty → Vᶜ.Nonempty → Q V) :
    (∃! V, realized (formulation H d) V ∧ Q V) ↔ d = 2 ∨ (d = 1 ∧ ¬(Q ∅ ↔ Q Set.univ)) := by
  by_cases e : d = 1
  · subst d
    simp only [show (1:ℕ) ≠ 2 by decide, false_or, true_and, eq_self]
    have o : atThree.Field :=
      ⟨fun _ _ _ _ => 0, by intros; simp, by intros; simp, by intros; rfl, by intros; simp⟩
    have all (V : Set atThree.Field) : V = ∅ ∨ V = Set.univ := by
      rcases V.eq_empty_or_nonempty with emp|⟨x,hx⟩
      · exact Or.inl emp
      · exact Or.inr (Set.eq_univ_of_forall fun y =>
          (threeSmall Set.univ (Set.mem_univ x) (Set.mem_univ y)) ▸ hx)
    have z : realized atThree ∅ := ⟨fun _ => False,trivial,rfl⟩
    have u : realized atThree Set.univ := ⟨fun _ => True,trivial,rfl⟩
    constructor
    · rintro ⟨V,⟨_,h⟩,one⟩ b
      have a : Q ∅ := by rcases all V with rfl|rfl; exact h; exact b.mpr h
      exact Set.notMem_empty o ((one _ ⟨u,b.mp a⟩).trans (one _ ⟨z,a⟩).symm ▸ Set.mem_univ o)
    · intro b
      by_cases a : Q ∅
      · refine ⟨∅,⟨z,a⟩,?_⟩
        rintro V ⟨_,h⟩
        rcases all V with rfl|rfl
        · rfl
        · exact (b ⟨fun _ => h,fun _ => a⟩).elim
      · have l : Q Set.univ := by by_contra n; exact b (iff_of_false a n)
        refine ⟨_,⟨u,l⟩,?_⟩
        rintro V ⟨_,h⟩
        exact (all V).resolve_left (fun eq => a (eq ▸ h))
  have both (V : Set (formulation H d).Field) (hV : realized (formulation H d) V) :
      V.Nonempty ∧ Vᶜ.Nonempty := by
    match d with
    | 0 =>
      obtain ⟨_,⟨cal,x,alt,nz⟩,_⟩ := hV
      exact (nz (DimensionBridge.dim2_calibration_kills_response cal x alt)).elim
    | 1 => exact (e rfl).elim
    | 2 => exact fourInformative H hV
    | m+3 =>
      obtain ⟨b,⟨_,c,_,bad⟩,rfl⟩ := hV
      refine ⟨⟨(1:ℝ),rescaled_torsion_free H 1,?_⟩,c,fun good => bad good.2⟩
      intro p probe axes
      obtain ⟨u,v⟩ := HigherDeSitter.actual_channel_values m H 1 0 (by norm_num) p probe axes
      simp only [zero_mul,zero_pow (by decide : 2 ≠ 0)] at u v
      cases b
      · exact u
      · exact sub_eq_zero.mpr (u.trans v.symm)
  simpa [e] using (existsUnique_congr (fun V => and_iff_left_of_imp
    (fun hv => (both V hv).elim (keep V)))).trans (uniqueVacuum H d)

/-- Count vacuum sets that distinguish a solution from a nonsolution. -/
theorem uniqueInformative (H : ℝ) (d : ℕ) :
    (∃! V, realized (formulation H d) V ∧ V.Nonempty ∧ Vᶜ.Nonempty) ↔ d = 2 := by
  rw [robust H d (fun V => V.Nonempty ∧ Vᶜ.Nonempty) (fun _ => And.intro)]
  simp

theorem samePatch (H K : ℝ) :
    (∃ v, einstein ground (-(H^2)) v ∧ einstein ground (-(K^2)) v) ↔ H = K ∨ H = -K := by
  constructor
  · rintro ⟨v,hv,kv⟩
    obtain ⟨x,hx⟩ := hv.1.2.1
    have eq := (hv.2.2 x hx 0 0).symm.trans (kv.2.2 x hx 0 0)
    rw [tangent_metric] at eq
    change -3 * -(H^2) * (-1) = -3 * -(K^2) * (-1) at eq
    exact sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith)
  · intro h
    obtain ⟨v,hv⟩ := patchesExist H
    exact ⟨v,hv,by rwa [← sq_eq_sq_iff_eq_or_eq_neg.mpr h]⟩
end
end RealContinuation

/-! ## A curved Ricci-flat patch
For x = p 1 and y = p 2 the frame is
  E₀ = ∂₀ + 2x ∂₂,     E₁ = ∂₁ + y (∂₀ − ∂₃),
  E₂ = ∂₂ − x (∂₀ − ∂₃), E₃ = ∂₃ + 2x ∂₂.
The Ricci tensor vanishes everywhere and the curvature tensor is everywhere nonzero.
`curvedWitness` uses this patch at H = 0, and `dimensionCriterion` uses `curvedWitness`.
-/
namespace RealContinuation.Wave
noncomputable section
open Single FieldTheory.Cartan FieldTheory.Cartan.FieldVacuum FieldTheory.Cartan.Contractions FieldTheory.Projections
set_option maxHeartbeats 3800000
set_option maxRecDepth 4000

def c (i : Idx) : Point →L[ℝ] ℝ := ContinuousLinearMap.proj i
def N : Point := ![1,0,0,-1]
def Z : Point := ![0,0,1,0]

def J (p : Point) : Point →L[ℝ] Point :=
  p 2 • (c 1).smulRight N - p 1 • (c 2).smulRight N +
    (2 * p 1) • (c 0 + c 3).smulRight Z

private theorem jv (p v : Point) : J p v = ![p 2 * v 1 - p 1 * v 2,0,
    2 * p 1 * (v 0 + v 3), -(p 2 * v 1 - p 1 * v 2)] := by
  funext i
  fin_cases i <;> simp [J,c,N,Z]; ring

def A (p : Point) := ContinuousLinearMap.id ℝ Point + J p
def B (p : Point) := ContinuousLinearMap.id ℝ Point - J p + (J p).comp (J p)
theorem ab (p v : Point) : A p (B p v) = v ∧ B p (A p v) = v := by
  constructor <;> funext i <;> fin_cases i <;> simp [A,B,jv,Matrix.vecHead,Matrix.vecTail] <;> ring

def E : Frame := fun p =>
  { toFun := A p
    invFun := B p
    left_inv := fun v => (ab p v).2
    right_inv := fun v => (ab p v).1
    map_add' := (A p).map_add
    map_smul' := (A p).map_smul
    continuous_toFun := (A p).continuous
    continuous_invFun := (B p).continuous }

def W (v : Point) : Point →L[ℝ] Point :=
  (v 1 • c 2 - v 2 • c 1).smulRight N +
  ((2 * (v 0 + v 3)) • c 1).smulRight Z

private theorem wv (p v : Point) : W v p = J p v := by
  funext i
  fin_cases i <;> simp [W,c,N,Z,jv] <;> ring

private theorem axis_eq (i : Idx) : FieldVacuum.axis E i =
    fun p => Pi.single i 1 + W (Pi.single i 1) p := by
  funext p
  rw [wv]
  rfl

private theorem axis_deriv (p v : Point) (i : Idx) :
    fderiv ℝ (FieldVacuum.axis E i) p v = J v (Pi.single i 1) := by
  rw [axis_eq, ← wv]
  exact DFunLike.congr_fun ((((W (Pi.single i 1)).hasFDerivAt (x := p)).const_add
    (Pi.single i 1)).fderiv) v

private theorem regularE : regular ⟨E,levi E,Set.univ⟩ := by
  refine ⟨isOpen_univ,Set.univ_nonempty,levi_lorentz E _,?_,?_⟩
  · intro p _ i
    rw [axis_eq]
    exact contDiffAt_const.add (W (Pi.single i 1)).contDiff.contDiffAt
  · intro p _
    change DifferentiableAt ℝ B p
    unfold B J
    fun_prop

def frameCommutator (u v : Point) : Point :=
  ![2 * (u 2 * v 1 - u 1 * v 2),0,2 * (u 1 * (v 0 + v 3) - v 1 * (u 0 + u 3)),
    -(2 * (u 2 * v 1 - u 1 * v 2))]
private theorem lie (p u v : Point) : B p (J (A p u) v - J (A p v) u) = frameCommutator u v := by
  funext i
  fin_cases i <;> simp [A,B,jv,frameCommutator,Matrix.vecHead,Matrix.vecTail] <;> ring

def coefficients (i j a : Idx) := sign a * frameCommutator (Pi.single i 1) (Pi.single j 1) a
private theorem frame_bracket (p : Point) : bracket E p = coefficients := by
  funext i j a
  unfold bracket
  rw [axis_deriv,axis_deriv]
  change sign a * B p (J (A p (Pi.single i 1)) (Pi.single j 1) -
    J (A p (Pi.single j 1)) (Pi.single i 1)) a = _
  rw [lie]
  rfl

private theorem connection : levi E = fun _ => contorsion coefficients := by
  funext p
  rw [levi,frame_bracket]

set_option maxHeartbeats 6500000
set_option maxRecDepth 6000

def wave : Patch := ⟨E,levi E,Set.univ⟩

def bracketTable (i j k : Idx) : ℝ :=
  if (i = 0 ∨ i = 3) ∧ j = 1 ∧ k = 2 then -2
  else if i = 1 ∧ (j = 0 ∨ j = 3) ∧ k = 2 then 2
  else if i = 1 ∧ j = 2 ∧ (k = 0 ∨ k = 3) then 2
  else if i = 2 ∧ j = 1 ∧ (k = 0 ∨ k = 3) then -2
  else 0

def connectionTable (i j k : Idx) : ℝ :=
  if (i = 0 ∨ i = 3) ∧ j = 1 ∧ k = 2 then -2
  else if (i = 0 ∨ i = 3) ∧ j = 2 ∧ k = 1 then 2
  else if i = 2 ∧ (j = 0 ∨ j = 3) ∧ k = 1 then 2
  else if i = 2 ∧ j = 1 ∧ (k = 0 ∨ k = 3) then -2
  else 0

private theorem bracket_entries : coefficients = bracketTable := by
  funext i j a
  fin_cases i <;> fin_cases j <;> fin_cases a <;> norm_num [bracketTable,coefficients,frameCommutator,sign,Pi.single_apply]

private theorem connection_entries : contorsion coefficients = connectionTable := by
  funext i j a
  rw [bracket_entries]
  fin_cases i <;> fin_cases j <;> fin_cases a <;> norm_num [connectionTable,bracketTable,contorsion]

private theorem ric (p : Point) (a b : Idx) :
    curvatureRicci (curvature E (levi E) p) a b = 0 := by
  change ∑ i : Idx, sign i * curvature E (levi E) p i a i b = 0
  rw [connection,connection_entries]
  fin_cases a <;> fin_cases b <;>
    norm_num [curvature,along,frame_bracket,bracket_entries,Fin.sum_univ_four,sign,bracketTable,connectionTable]

private theorem nonzero (p : Point) : curvature E (levi E) p ≠ constantCurvature 0 := by
  intro h
  have e := congrFun (congrFun (congrFun (congrFun h 1) 0) 1) 0
  rw [connection,connection_entries] at e
  norm_num [curvature,along,frame_bracket,bracket_entries,Fin.sum_univ_four,sign,bracketTable,connectionTable,
    constantCurvature] at e

private theorem witness : einstein ground 0 wave ∧
    ∀ x ∈ wave.U, curvature wave.E (levi wave.E) x ≠ constantCurvature 0 := by
  refine ⟨⟨regularE,fun _ _ => rfl,?_⟩,fun x _ => nonzero x⟩
  intro x _ a b
  simpa [wave] using ric x a b
end
end RealContinuation.Wave

namespace RealContinuation
noncomputable section
open Single Single.Dimension Physics FieldTheory.Cartan FieldTheory.Cartan.FieldVacuum FieldTheory.Cartan.Contractions
theorem curvedWitness (H : ℝ) : ∃ v, einstein ground (-(H^2)) v ∧
    ∀ x ∈ v.U, curvature v.E (levi v.E) x ≠ constantCurvature (H^2) := by
  by_cases z : H = 0
  · exact ⟨Wave.wave,by simpa [z] using Wave.witness⟩
  · simpa [sq_abs] using Single.curved ⟨|H|,abs_pos.mpr z⟩

theorem dimensionCriterion (H : ℝ) (d : ℕ) : Pass (formulation H d) ↔ d + 2 = 4 := by
  constructor
  · intro ok
    obtain ⟨r,hr⟩ := ok.1
    have u : ∃! V, realized (formulation H d) V := by
      refine ⟨_,⟨r,hr,rfl⟩,?_⟩
      rintro V ⟨s,hs,e⟩
      exact e.trans (Set.ext (ok.2.1 s r hs hr))
    rw [(uniqueVacuum H d).mp u]
  · intro eq
    obtain rfl : d = 2 := by omega
    change Pass (fourDimensional H)
    refine ⟨⟨(CanonicalResponse.bivector, CanonicalVector.vector H),
      canonicalMatched H⟩,?_,?_⟩
    · intro r s hr hs v
      exact (fourEquation H r hr v).trans (fourEquation H s hs v).symm
    · obtain ⟨v,hv,hc⟩ := curvedWitness H
      obtain ⟨x,hx⟩ := hv.1.2.1
      refine ⟨⟨v,hv.1⟩,⟨x,hx,fun c e => hc x hx ?_⟩,
        fun r hr => (fourEquation H r hr ⟨v,hv.1⟩).mpr hv⟩
      have q := hv.2.2 x hx 1 1
      rw [e,constantRicci,tangent_metric] at q
      change 3 * c * 1 = -3 * -(H ^ 2) * 1 at q
      rwa [show H^2 = c by linarith]
end
end RealContinuation

/-! ## The common factor in the Cauchy equation -/
namespace SignedSpin
noncomputable section
open Dynamics.SolutionLaw Single
open FrameBoost FrameBoost.Transport
open FieldTheory.Vacuum.WeylBridge FieldTheory.Vacuum.ConcreteWeyl
open FieldTheory.Vacuum.WeylBasis FieldTheory.Vacuum
open Filter Topology

def normal (H : ℝ) (u : Curve) : Prop :=
  let w := fun t => (1 / (1 * Real.cos t)) ^ (-3/2 : ℝ)
  ∀ t : strip, ∃ du dv : Spinor,
    HasDerivAt u du t.val ∧ HasDerivAt (fun s => w s • u s) dv t.val ∧
    geometricCauchy (H * Real.cos t.val : ℝ) (H * Real.sin t.val : ℝ)
      (w t.val • u t.val) dv = 0

private theorem factor (H η : ℝ) (ψ Ψ : Spinor) :
    geometricCauchy (H * Real.cos η : ℝ) (H * Real.sin η : ℝ) ψ Ψ =
    (H:ℂ) • geometricCauchy (1 * Real.cos η : ℝ) (1 * Real.sin η : ℝ) ψ Ψ := by
  rw [geometricCauchy_normal, geometricCauchy_normal]
  push_cast
  module

theorem normal_iff {H : ℝ} (h : H ≠ 0) (a : Cal) : normal H = solution a := by
  have un : normal H = solution ⟨1, one_pos⟩ := by
    funext u
    change normal H u = normal 1 u
    have e (t : ℝ) (ψ Ψ : Spinor) :
        geometricCauchy (H * Real.cos t : ℝ) (H * Real.sin t : ℝ) ψ Ψ = 0 ↔
        geometricCauchy (1 * Real.cos t : ℝ) (1 * Real.sin t : ℝ) ψ Ψ = 0 := by
      rw [factor]
      exact smul_eq_zero_iff_right (m := geometricCauchy (1 * Real.cos t : ℝ) (1 * Real.sin t : ℝ) ψ Ψ) (show (H:ℂ) ≠ 0 by exact_mod_cast h)
    simp only [normal, e]
  rw [un]
  funext u
  exact propext ((Dynamics.SolutionLaw.transport _ u).trans (Dynamics.SolutionLaw.transport _ u).symm)

theorem normal_zero (F : Velocity) : ¬ fits (normal 0) F := by
  intro ok
  let t : strip := ⟨0, ⟨neg_lt_zero.mpr (by positivity),by positivity⟩⟩
  have slopes (a : Spinor) : F t 0 = a := by
    have d (s : ℝ) : HasDerivAt (fun r : ℝ => r • a) a s := by
      simpa using (hasDerivAt_id' s).smul_const a
    have sol : normal 0 (fun r => r • a) := by
      intro s
      obtain ⟨z,dz,_⟩ := deSitter_cauchy_equivalence one_pos
        (Real.cos_pos_of_mem_Ioo s.property) (d s.val)
      refine ⟨a,z,d s.val,dz,?_⟩
      rw [factor]
      rw [Complex.ofReal_zero]
      exact zero_smul ℂ (show Spinor from _)
    have same := (ok _ sol t).unique (d t.val)
    change F t ((0:ℝ) • a) = a at same
    rwa [show (0:ℝ) • a = 0 from zero_smul ℝ a] at same
  obtain ⟨k⟩ := Rival.has_mode
  exact orthonormal_coreMode.ne_zero k ((slopes _).symm.trans (slopes 0))

end
end SignedSpin

noncomputable section
open Single hiding Report
open Dynamics.OneStructure Dynamics.SolutionLaw Equilibrium.Heat
open FieldTheory.Vacuum.ConcreteWeyl FieldTheory.Vacuum.ModeReadings
open RealContinuation SignedSpin

abbrev AllScales := (ℝ → Equilibrium.Law) × (ℝ → Profile)

def atScale (H : ℝ) : Equilibrium.Law :=
  ⟨5, ground, Observables.massiveCovariances 5, -(H^2), standard,
    {v | einstein ground (-(H^2)) v}, Equilibrium.answer⟩

def determinedLaw : AllScales := (atScale, fun _ => resolved)

/-- The curve stays fixed while the scale varies. -/
def nearby (H : ℝ) (u : Curve) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, K ≠ H ∧ |K-H| < ε ∧ normal K u

theorem nearby_solution (H : ℝ) (cal : Cal) : nearby H = solution cal := by
  funext u
  apply propext
  constructor
  · intro cont
    obtain ⟨K,hK,_,ok⟩ := cont 1 one_pos
    by_cases hn : K = 0
    · subst K
      have pos := abs_pos.mpr (Ne.symm hK)
      obtain ⟨J,_,bound,ok'⟩ := cont _ pos
      have j : J ≠ 0 := by
        intro e
        rw [e,zero_sub,abs_neg] at bound
        exact (lt_irrefl _ bound)
      rwa [normal_iff j cal] at ok'
    rwa [normal_iff hn cal] at ok
  · intro ok ε e
    rcases le_total 0 H with h|h
    · have n : 0 < H + ε/2 := by linarith
      exact ⟨H+ε/2,by linarith,by rw [abs_lt]; constructor <;> linarith,
        by rwa [normal_iff n.ne' cal]⟩
    · have n : H - ε/2 < 0 := by linarith
      exact ⟨H-ε/2,by linarith,by rw [abs_lt]; constructor <;> linarith,
        by rwa [normal_iff n.ne cal]⟩

section
open FieldTheory.Scalar.ReflectedLieAction FieldTheory.Scalar.RoundClosed FieldTheory.RealForm
attribute [local instance] LieRing.ofAssociativeRing

def measuredBracket (H : ℝ) (C : Cov) (a : ℝ) : Prop :=
  ∀ (b t : ℝ) (_ : 0 < b) (ht : 0 < t),
    (∀ f, C f = ((b⁻¹ : ℝ) : ℂ) • massiveResolvent t ht f) →
    Axes.displacement H t ht a

theorem bracket_iff (H : ℝ) (C : Cov) (hc : C ∈ Observables.massiveCovariances 5) (a : ℝ) :
    measuredBracket H C a ↔ a = -(H^2) := by
  obtain ⟨b,t,hb,ht,law⟩ := hc
  exact ⟨fun k => (coefficient_iff t ht H a).mp (k b t hb ht law),
    fun eq _ s _ hs _ => (coefficient_iff s hs H a).mpr eq⟩

end

/-- The previous step gives P at every width from three. This step holds exactly at an index with a
unique complete vacuum set, together with the pair P has at that index. -/
def choose (h : ℝ) (P : Pairs) (z : Chosen) : Prop :=
  (∃! V, realized (formulation h z.1) V) ∧ HEq z.2 (P z.1)

def accepted (h : ℝ) (d : ℕ) (v : Patch) : Prop :=
  ∃ (e : ∃! V, realized (formulation h d) V) (f : (formulation h d).Field),
    (Equiv.cast (congrArg (fun k => (formulation h k).Field) (onlyFour h d e)) f).val = v ∧
    ∃ b : (formulation h d).Response, (formulation h d).admissible b ∧ (formulation h d).vacuum b f

def patches (h : ℝ) (d : ℕ) (E : Set Patch) : Prop :=
  ∀ v, v ∈ E ↔ accepted h d v

def operators (p : Mat × Mat) (A : Set Cov) : Prop :=
  ∀ C, C ∈ A ↔ ScalarTest p C

/-- The coefficient and planes in q fit every scalar field correlation in A. -/
def brackets (h : ℝ) (p : Mat × Mat) (A : Set Cov) (q : ℝ × Planes) : Prop :=
  ∀ C ∈ A, measuredBracket h C q.1 ∧ readPlanes p C q.2

namespace Meeting
open FieldTheory.Cartan FieldTheory.RealForm FieldTheory.Scalar.ReflectedLieAction FieldTheory.Scalar.ReflectedAdjoint
attribute [local instance] LieRing.ofAssociativeRing

def lift (C : Cov) (i : J) (X : Alg 5) : Prop :=
  ((∀ k, X.val k 0 = wickEntry (mark k) (mark 0) (-space i k)) ∧
    ∀ k l, k ≠ 0 → l ≠ 0 → X.val k l = 0) ∧
  ∀ f g : NorthTest, measured C (action X.val f) g = -measured C f (action X.val g)

theorem lift_iff (C : Cov) (i : J) (X : Alg 5) :
    lift C i X ↔ realizes C (boostMatrix ground i) X := by
  rw [lift, realizes, boostMatrix, from_ground]
  apply and_congr_left
  intro _
  let Y := Z 1 (space i) (axis 0)
  have col (k : Ix) : Y.val k 0 = wickEntry (mark k) (mark 0) (-space i k) := by
    change wickEntry (mark k) (mark 0) (L 1 (space i) (axis 0) k 0) = _
    simp [L, space, axis, sg, mark, FieldTheory.RealForm.sign, Ne.symm (Fin.succ_ne_zero i)]
    split <;> simp
  have odd (k l : Ix) (hk : k ≠ 0) (hl : l ≠ 0) : Y.val k l = 0 := by
    change wickEntry (mark k) (mark l) (L 1 (space i) (axis 0) k l) = _
    simp [L, axis, hk, hl, wickEntry, mark]
  change _ ↔ X.val = Y.val
  constructor
  · rintro ⟨c,o⟩
    have skew (W : Alg 5) (k l : Ix) : W.val k l = -W.val l k :=
      congrFun (congrFun ((LieAlgebra.Orthogonal.mem_so Ix ℂ _).mp W.property) l) k
    ext k l
    by_cases hl : l = 0
    · subst l; rw [c, col]
    by_cases hk : k = 0
    · subst k; rw [skew X, skew Y, c, col]
    rw [o k l hk hl, odd k l hk hl]
  · intro e
    rw [e]
    exact ⟨col,odd⟩

def sample (v : Patch) (x : FieldVacuum.Point) (C : Cov) (k : ℝ) (q : ℝ × Planes) : Prop :=
  curvatureRicci (FieldVacuum.curvature v.E v.Γ x) 0 0 = -3*k^2 ∧
  measuredBracket k C q.1 ∧
  ∀ i j, ∃ X Y : Alg 5, lift C i X ∧ lift C j Y ∧ realizes C (q.2 i j) ⁅X,Y⁆

/-- The coefficient and planes in q fit every sample, and there is a sample.
The real parameter is an unknown local to the sample. -/
def samples (E : Set Patch) (A : Set Cov) (q : ℝ × Planes) : Prop :=
  (∃ v ∈ E, v.U.Nonempty) ∧ A.Nonempty ∧
  ∀ v ∈ E, ∀ x ∈ v.U, ∀ C ∈ A, ∃ k : ℝ, sample v x C k q

end Meeting

def test (s : Source) (h : ℝ) : Node → Trial → Prop
  | .words, x => support s (x .words)
  | .scores, x => scoring (x .words) (x .scores)
  | .index, x => choose h (x .scores) (x .index)
  | .fields, x => patches h (x .index).1 (x .fields)
  | .operators, x => operators (x .index).2 (x .operators)
  | .planes, x => Meeting.samples (x .fields) (x .operators) (x .planes)

def solved (s : Source) (x : ℝ → Trial) : Prop :=
  ∀ h i, test s h i (x h)

/- The values of the six steps. The theorems below prove that each step has its value and no other
once the steps before it have theirs. -/
open FieldTheory.Foundation (thetaMatrix)

def cube : Words := fun _ => Finset.univ
def pair : Pairs := fun d => (1, thetaMatrix (m := d))

def values (h : ℝ) : Trial
  | .words => cube
  | .scores => pair
  | .index => (2, ground)
  | .fields => {v | einstein ground (-(h ^ 2)) v}
  | .operators => Observables.massiveCovariances 5
  | .planes => (-(h ^ 2), standard)

private theorem support_iff (A : Words) : support allWords A ↔ A = cube := by
  constructor
  · intro q
    funext n
    exact Finset.eq_univ_of_forall fun f => (q n f).mpr trivial
  · rintro rfl n f
    exact ⟨fun _ => trivial, fun _ => Finset.mem_univ _⟩

theorem each_pair (d : ℕ) (p : M d × M d) :
    InferenceOpening.matchesScores (cube (d + 3)) p ↔ p = pair d :=
  ((BinaryComparison.determination (d := d)).2.2.2 p).trans
    (Compatibility.first_iff p)

/-- An independent route through the readings at unit scale. -/
theorem each_pair_of_readings (d : ℕ) (p : M d × M d) :
    InferenceOpening.matchesScores (cube (d + 3)) p ↔ p = pair d :=
  ((BinaryComparison.determination (d := d)).2.2.2 p).trans
    ((Compatibility.same_start_of_gram ⟨1,one_pos⟩ p).trans (readings_iff ⟨1,one_pos⟩ d p))

private theorem scoring_iff (P : Pairs) : scoring cube P ↔ P = pair :=
  ⟨fun q => funext fun d => (each_pair d _).mp (q d),
   fun q d => (each_pair d _).mpr (congrFun q d)⟩

/-- The index step holds for z = (2, P 2) and for no other z. It determines the index and the pair
that P has at that index. -/
private theorem index_iff (h : ℝ) (P : Pairs) (z : Chosen) :
    choose h P z ↔ z = (2, P 2) := by
  obtain ⟨d, p⟩ := z
  constructor
  · rintro ⟨hd, hp⟩
    have eq := (uniqueVacuum h d).mp hd
    subst d
    exact Prod.ext rfl (eq_of_heq hp)
  · rintro e
    cases e
    exact ⟨(uniqueVacuum h 2).mpr rfl, HEq.rfl⟩

theorem accepted_iff (h : ℝ) (v : Patch) :
    accepted h 2 v ↔ einstein ground (-(h ^ 2)) v := by
  constructor
  · rintro ⟨_, f, rfl, b, hb, hv⟩
    exact (fourEquation h b hb f).mp hv
  intro hv
  obtain ⟨b, hb⟩ := ((dimensionCriterion h 2).mpr rfl).1
  let f : (fourDimensional h).Field := ⟨v, hv.1⟩
  exact ⟨(uniqueVacuum h 2).mpr rfl, f, rfl, b, hb, (fourEquation h b hb f).mpr hv⟩

private theorem patches_iff (h : ℝ) (E : Set Patch) :
    patches h 2 E ↔ E = {v | einstein ground (-(h ^ 2)) v} := by
  rw [Set.ext_iff]
  exact forall_congr' fun v => iff_congr Iff.rfl (accepted_iff h v)

private theorem scalar_eq (C : Cov) : ScalarTest ground C ↔ C ∈ Observables.massiveCovariances 5 :=
  (scalar_iff ⟨1,one_pos⟩ C).trans (family_iff ⟨1,one_pos⟩ C)

private theorem operators_iff (A : Set Cov) :
    operators ground A ↔ A = Observables.massiveCovariances 5 := by
  rw [Set.ext_iff]
  exact forall_congr' fun C =>
    iff_congr Iff.rfl (scalar_eq C)

private theorem scalar_live : (Observables.massiveCovariances 5).Nonempty := by
  let C : Cov := FieldTheory.Scalar.RoundClosed.massiveResolvent 1 one_pos
  exact ⟨C, 1, 1, one_pos, one_pos, fun f => by simp [C]⟩

private theorem brackets_iff (h : ℝ) (q : ℝ × Planes) :
    brackets h ground (Observables.massiveCovariances 5) q ↔ q = (-(h ^ 2), standard) := by
  constructor
  · intro e
    obtain ⟨C, hC⟩ := scalar_live
    obtain ⟨a, b⟩ := e C hC
    exact Prod.ext ((bracket_iff h C hC _).mp a) ((readPlanes_iff C hC _).mp b)
  rintro rfl C hC
  exact ⟨(bracket_iff h C hC _).mpr rfl, (readPlanes_iff C hC _).mpr rfl⟩

namespace Meeting
open FieldTheory.Cartan

/-- At scale h take any point of a local solution in z and any scalar field correlation in z. One
sample holds with parameter k exactly when k² = h² and `brackets` holds on the whole scalar family. -/
def Exact (z : AllScales) : Prop :=
  ∀ h, ∀ v ∈ (z.1 h).patches, ∀ x ∈ v.U, ∀ C ∈ (z.1 h).scalars, ∀ k q,
    sample v x C k q ↔ k^2 = h^2 ∧ brackets h (z.1 h).pair (z.1 h).scalars q

theorem exact_reading : Exact determinedLaw := by
  intro h v hv x hx C hC k q
  have scale : curvatureRicci (FieldVacuum.curvature v.E v.Γ x) 0 0 = -3*k^2 ↔ k^2 = h^2 := by
    rw [FieldVacuum.curvature_congr v.E hv.1.1 hv.2.1 hx, hv.2.2 x hx, tangent_metric,
      show lorentzMetric 0 0 = -1 from rfl]
    constructor <;> intro e <;> linarith
  change _ ↔ k^2 = h^2 ∧ brackets h ground (Observables.massiveCovariances 5) q
  simp only [sample, scale, lift_iff, brackets_iff]
  apply and_congr_right
  intro kh
  change measuredBracket k C q.1 ∧ readPlanes ground C q.2 ↔ _
  rw [bracket_iff k C hC, readPlanes_iff C hC, kh, Prod.ext_iff]

private theorem all_iff (h : ℝ) (q : ℝ × Planes) :
    samples ((values h) .fields) ((values h) .operators) q ↔
      brackets h ground (Observables.massiveCovariances 5) q := by
  constructor
  · intro ok
    obtain ⟨⟨v,hv,x,hx⟩,⟨C,hC⟩,read⟩ := ok
    obtain ⟨k,e⟩ := read v hv x hx C hC
    exact ((exact_reading h v hv x hx C hC k q).mp e).2
  · intro b
    obtain ⟨v,hv,_⟩ := curvedWitness h
    refine ⟨⟨v,hv,hv.1.2.1⟩,scalar_live,?_⟩
    intro w hw x hx C hC
    exact ⟨h,(exact_reading h w hw x hx C hC h q).mpr ⟨rfl,b⟩⟩

end Meeting

def Local (s : Source) (h : ℝ) : Prop :=
  ∀ i x, (∀ j, prev j i → x j = values h j) → (test s h i x ↔ x i = values h i)

theorem local_iff (h : ℝ) : Local allWords h := by
  intro i x pred
  cases i with
  | words => exact support_iff _
  | scores =>
    rw [test, pred .words rfl]
    exact scoring_iff _
  | index =>
    rw [test, pred .scores rfl]
    exact index_iff h _ _
  | fields =>
    rw [test, pred .index rfl]
    exact patches_iff h _
  | operators =>
    rw [test, pred .index rfl]
    exact operators_iff _
  | planes =>
    rw [test, pred .fields (Or.inl rfl), pred .operators (Or.inr rfl)]
    exact (Meeting.all_iff h _).trans (brackets_iff h _)

def Prefix (J : Set Node) : Prop :=
  ∀ ⦃i j⦄, i ∈ J → prev j i → j ∈ J

def Passes (s : Source) (h : ℝ) (J : Set Node) (x : Trial) : Prop :=
  ∀ i ∈ J, test s h i x

theorem prefix_iff (h : ℝ) {J : Set Node} (cl : Prefix J) (x : Trial) :
    Passes allWords h J x ↔ ∀ i ∈ J, x i = values h i := by
  constructor
  · intro ok i
    induction i using (measure number).wf.induction with
    | h i ih =>
      intro hi
      exact (local_iff h i x fun j e => ih j (ordered e) (cl hi e)).mp (ok i hi)
  · exact fun ok i hi => (local_iff h i x fun j e => ok j (cl hi e)).mpr (ok i hi)

/-- Let J contain every step on which its own steps or i depend. When the steps in J hold, step i
holds for `values h i` and for no other value. No step outside J is used. -/
theorem next_value (h : ℝ) {J : Set Node} (cl : Prefix J) {x : Trial}
    (ok : Passes allWords h J x) {i : Node} (ready : ∀ j, prev j i → j ∈ J) (v : Value i) :
    test allWords h i (Function.update x i v) ↔ v = values h i := by
  have pred (j : Node) (e : prev j i) : Function.update x i v j = values h j := by
    have ne : j ≠ i := fun eq => (ordered e).ne (congrArg number eq)
    exact (Function.update_of_ne ne _ _).trans ((prefix_iff h cl x).mp ok j (ready j e))
  rw [local_iff h i _ pred, Function.update_self]

theorem full_iff (h : ℝ) (x : Trial) :
    (∀ i, test allWords h i x) ↔ x = values h := by
  have cl : Prefix Set.univ := fun {_ _} _ _ => Set.mem_univ _
  exact ⟨fun q => funext fun i => (prefix_iff h cl x).mp (fun j _ => q j) i (Set.mem_univ _),
    fun eq i => (prefix_iff h cl x).mpr (fun j _ => congrFun eq j) i (Set.mem_univ _)⟩

theorem sequence_iff (x : ℝ → Trial) : solved allWords x ↔ x = values :=
  ⟨fun q => funext fun h => (full_iff h _).mp (q h),
   by rintro rfl h; exact (full_iff h _).mpr rfl⟩

theorem obstruction (h : ℝ) (x : Trial) (ne : x ≠ values h) :
    ∃ i, x i ≠ values h i ∧ ¬test allWords h i x ∧
      ∀ j, number j < number i → x j = values h j ∧ test allWords h j x := by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ne
  induction i using (measure number).wf.induction with
  | h i ih =>
    by_cases m : ∃ j, number j < number i ∧ x j ≠ values h j
    · obtain ⟨j, d, e⟩ := m
      exact ih j d e
    have lt (j : Node) (hj : number j < number i) : x j = values h j :=
      Classical.byContradiction fun e => m ⟨j, hj, e⟩
    refine ⟨i, hi, fun e => hi ((local_iff h i x fun j p => lt j (ordered p)).mp e), ?_⟩
    intro j hj
    exact ⟨lt j hj, (local_iff h j x fun a p => lt a (Nat.lt_trans (ordered p) hj)).mpr (lt j hj)⟩


/-! ## Exact coverage of configurations -/
open Single.Dimension

abbrev Rows := ℝ → ℕ → Mat × Mat → Cov → Geometry → Report → Profile → Prop

def starts (A : Words) (h : ℝ) (n : ℕ) (p : Mat × Mat) (v : Patch) : Prop :=
  ∃ d, n = d + 3 ∧ accepted h d v ∧ ∃ q : M d × M d,
    InferenceOpening.matchesScores (A (d + 3)) q ∧ HEq q p

def comparison (A : Words) : Rows := fun h n p C g r a =>
  (starts A h n p g.patch ∧ ScalarTest p C ∧ measuredBracket h C g.coefficient ∧
    readPlanes p C g.planes) ∧
  fits (nearby h) r.1 ∧ Extends r.1 r.2.1 a ∧
    ∀ u, r.2.2 u = r.2.1 (field u * star (field u))

def raw := comparison cube

def models (T : Rows) : Set AllScales :=
  {z | (∀ h, ∃ n p C g r a, T h n p C g r a) ∧
    (∀ h n p C g r a, T h n p C g r a ↔ (z.1 h).covers n p C g r ∧ a = z.2 h)}

private theorem start_iff (h n p v) :
    starts cube h n p v ↔ n = 5 ∧ p = ground ∧ einstein ground (-(h^2)) v := by
  constructor
  · rintro ⟨d,hn,hv,q,hq,hp⟩
    have eq : d = 2 := (uniqueVacuum h d).mp hv.choose
    subst d
    exact ⟨hn,(eq_of_heq hp).symm.trans ((each_pair 2 q).mp hq),(accepted_iff h v).mp hv⟩
  · rintro ⟨rfl,rfl,hv⟩
    exact ⟨2,rfl,(accepted_iff h v).mpr hv,ground,(each_pair 2 _).mpr rfl,HEq.rfl⟩

theorem projected (H n p C g r a) :
    raw H n p C g r a ↔ (atScale H).covers n p C g r ∧ a = resolved := by
  let h : Cal := ⟨1,one_pos⟩
  rw [raw,comparison,start_iff,nearby_solution H h]
  constructor
  · rintro ⟨⟨⟨hn,hp,hv⟩,hc,bc,planes⟩,fit,ext,obs⟩
    subst p
    have cm := (scalar_eq C).mp hc
    obtain ⟨vac,prof⟩ := (extends_iff fit _ _).mp ext
    exact ⟨⟨hn,rfl,cm,(bracket_iff H C cm _).mp bc,(readPlanes_iff C cm _).mp planes,
      hv,(Equilibrium.complete h r).mp ⟨fit,vac,obs⟩⟩,prof⟩
  · rintro ⟨⟨hn,hp,hc,bc,planes,hv,hr⟩,rfl⟩
    change p = ground at hp
    subst p
    have t := (Equilibrium.complete h r).mpr hr
    exact ⟨⟨⟨hn,rfl,hv⟩,(scalar_eq C).mpr hc,(bracket_iff H C hc _).mpr bc,
      (readPlanes_iff C hc _).mpr planes⟩,
      t.1,(extends_iff t.1 _ _).mpr ⟨t.2.1,rfl⟩,t.2.2⟩

theorem has_row (H : ℝ) : ∃ n p C g r a, raw H n p C g r a := by
  obtain ⟨v,hv⟩ := patchesExist H
  obtain ⟨C,hc⟩ := scalar_live
  exact ⟨5,ground,C,⟨-(H^2),standard,v⟩,Equilibrium.answer,resolved,
    (projected ..).mpr ⟨⟨rfl,rfl,hc,rfl,rfl,hv,rfl⟩,rfl⟩⟩

theorem eq_of_coverage (T : Rows) (H : ℝ)
    (u v : Equilibrium.Law × Profile)
    (live : ∃ n p C g r a, T H n p C g r a)
    (left : ∀ n p C g r a, T H n p C g r a ↔ u.1.covers n p C g r ∧ a = u.2)
    (right : ∀ n p C g r a, T H n p C g r a ↔ v.1.covers n p C g r ∧ a = v.2) :
    u = v := by
  obtain ⟨n,p,C,⟨a,R,w⟩,r,t,ok⟩ := live
  obtain ⟨⟨hn,hp,hc,ha,hR,hv,hr⟩,ht⟩ := (right ..).mp ok
  obtain ⟨⟨hn',hp',hc',ha',hR',hv',hr'⟩,ht'⟩ := (left ..).mp ok
  refine Prod.ext (Equilibrium.Law.ext (hn'.symm.trans hn) (hp'.symm.trans hp) ?_
    (ha'.symm.trans ha) (hR'.symm.trans hR) ?_ (hr'.symm.trans hr)) (ht'.symm.trans ht)
  · ext D
    have e := (left n p D ⟨a,R,w⟩ r t).symm.trans (right ..)
    exact ⟨fun d => (e.mp ⟨⟨hn',hp',d,ha',hR',hv',hr'⟩,ht'⟩).1.2.2.1,
      fun d => (e.mpr ⟨⟨hn,hp,d,ha,hR,hv,hr⟩,ht⟩).1.2.2.1⟩
  · ext b
    have e := (left n p C ⟨a,R,b⟩ r t).symm.trans (right ..)
    exact ⟨fun z => (e.mp ⟨⟨hn',hp',hc',ha',hR',z,hr'⟩,ht'⟩).1.2.2.2.2.2.1,
      fun z => (e.mpr ⟨⟨hn,hp,hc,ha,hR,z,hr⟩,ht⟩).1.2.2.2.2.2.1⟩

/-- The determined law, and no other, has exactly the rows of `raw`. One row per scale
gives the single entries, all rows both solution families. -/
theorem raw_answer (z : AllScales) : z ∈ models raw ↔ z = determinedLaw := by
  constructor
  · rintro ⟨live, precise⟩
    have eq (H : ℝ) : (z.1 H,z.2 H) = (atScale H,resolved) :=
      eq_of_coverage raw H _ _ (live H) (precise H) (projected H)
    exact Prod.ext (funext fun h => congrArg Prod.fst (eq h))
      (funext fun h => congrArg Prod.snd (eq h))
  rintro rfl
  exact ⟨has_row, projected⟩

/-- Recover the components by varying a row directly, without the general coverage lemma. -/
theorem raw_answer_direct (z : AllScales) : z ∈ models raw ↔ z = determinedLaw := by
  constructor
  · rintro ⟨live, precise⟩
    have eq (H : ℝ) : (z.1 H,z.2 H) = (atScale H,resolved) := by
      obtain ⟨n,p,C,⟨a,R,v⟩,r,t,ok⟩ := live H
      obtain ⟨⟨hn,hp,hc,ha,hR,hv,hr⟩,ht⟩ := (projected H ..).mp ok
      obtain ⟨⟨hn',hp',hc',ha',hR',hv',hr'⟩,ht'⟩ := (precise H ..).mp ok
      refine Prod.ext (Equilibrium.Law.ext (hn'.symm.trans hn) (hp'.symm.trans hp) ?_
        (ha'.symm.trans ha) (hR'.symm.trans hR) ?_ (hr'.symm.trans hr)) (ht'.symm.trans ht)
      · ext D
        have e := (precise H n p D ⟨a,R,v⟩ r t).symm.trans (projected H ..)
        exact ⟨fun d => (e.mp ⟨⟨hn',hp',d,ha',hR',hv',hr'⟩,ht'⟩).1.2.2.1,
          fun d => (e.mpr ⟨⟨hn,hp,d,ha,hR,hv,hr⟩,ht⟩).1.2.2.1⟩
      · ext w
        have e := (precise H n p C ⟨a,R,w⟩ r t).symm.trans (projected H ..)
        exact ⟨fun z => (e.mp ⟨⟨hn',hp',hc',ha',hR',z,hr'⟩,ht'⟩).1.2.2.2.2.2.1,
          fun z => (e.mpr ⟨⟨hn,hp,hc,ha,hR,z,hr⟩,ht⟩).1.2.2.2.2.2.1⟩
    exact Prod.ext (funext fun h => congrArg Prod.fst (eq h))
      (funext fun h => congrArg Prod.snd (eq h))
  rintro rfl
  exact ⟨has_row, projected⟩


/-! ## Recovering the field theory from the planes -/

/-- The law y at one scale is built from the six entries x. The generator
is read from the signed planes, and the state is the cold limit of the
equilibrium family for that motion. -/
def builds (x : Trial) (y : Equilibrium.Law × Profile) : Prop :=
  let r := y.1.report
  y.1 = ⟨(x .index).1 + 3, (x .index).2, x .operators, (x .planes).1,
    (x .planes).2, x .fields, r⟩ ∧
  r.1 = PlaneRead.read (x .planes).2 ∧ Extends r.1 r.2.1 y.2 ∧
  ∀ u, r.2.2 u = r.2.1 (field u * star (field u))

def Assembles (x : ℝ → Trial) (z : AllScales) : Prop :=
  ∀ h, builds (x h) (z.1 h, z.2 h)

def presents (x : Trial) (n : ℕ) (p : Mat × Mat) (C : Cov) (g : Geometry)
    (r : Report) (a : Profile) : Prop :=
  ∃ y, builds x y ∧ y.1.covers n p C g r ∧ a = y.2

theorem builds_iff (h : ℝ) (y : Equilibrium.Law × Profile) :
    builds (values h) y ↔ y = (atScale h, resolved) := by
  have read : PlaneRead.read ((values h) .planes).2 = weyl := Physics.PlaneRead.read_standard
  constructor
  · rintro ⟨shape, vel, ext, obs⟩
    have fit := (determined ⟨1,one_pos⟩ _).mpr (vel.trans read)
    obtain ⟨vac, prof⟩ := (extends_iff fit _ _).mp ext
    have eq := (Equilibrium.complete ⟨1,one_pos⟩ _).mp ⟨fit, vac, obs⟩
    rw [eq] at shape
    exact Prod.ext shape prof
  · rintro rfl
    obtain ⟨fit, state, obs⟩ := (Equilibrium.complete ⟨1,one_pos⟩ Equilibrium.answer).mpr rfl
    exact ⟨rfl, ((determined ⟨1,one_pos⟩ _).mp fit).trans read.symm,
      (extends_iff fit _ _).mpr ⟨state, rfl⟩, obs⟩

theorem projects_iff (h n p C g r a) :
    raw h n p C g r a ↔
      ∃! x, (∀ i, test allWords h i x) ∧ presents x n p C g r a := by
  rw [projected]
  constructor
  · intro q
    exact ⟨values h, ⟨(full_iff h _).mpr rfl, _, (builds_iff h _).mpr rfl, q⟩,
      fun x w => (full_iff h x).mp w.1⟩
  rintro ⟨x, ⟨v, y, b, q⟩, _⟩
  rw [(full_iff h x).mp v] at b
  rwa [(builds_iff h y).mp b] at q

theorem lifts (z : AllScales) :
    z ∈ models raw ↔ ∃! x, solved allWords x ∧ Assembles x z := by
  rw [raw_answer]
  constructor
  · rintro rfl
    exact ⟨values, ⟨(sequence_iff _).mpr rfl, fun h => (builds_iff h _).mpr rfl⟩,
      fun x h => (sequence_iff x).mp h.1⟩
  rintro ⟨x, ⟨q, b⟩, _⟩
  rw [(sequence_iff x).mp q] at b
  have e (h : ℝ) := (builds_iff h _).mp (b h)
  exact Prod.ext (funext fun h => congrArg Prod.fst (e h))
    (funext fun h => congrArg Prod.snd (e h))

end
end Physics
