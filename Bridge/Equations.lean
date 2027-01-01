module

public import Bridge.Carriers
public import Bridge.Systems
public import Determination

@[expose] public section

/-! Exact transport of native response sets, measurements of scalar field correlations on smooth
functions and reflected actions. -/

noncomputable section
namespace Palomar

namespace Cartan
open FieldTheory.Cartan FieldTheory.Cartan.RawRestrictions
open FieldTheory.Cartan.ProperEquivariance

/-- Identity on coordinates, including nonalternating data. -/
def inputs {I U V : Type} : Input I U V ≃ Naturality.Input I U V where
  toFun d := ⟨d.one,d.two⟩
  invFun d := ⟨d.one,d.two⟩
  left_inv _ := rfl
  right_inv _ := rfl

def responses : Biv × VecRow ≃ RawBiv × RawVec where
  toFun r := (fun a b d => r.1 a b (inputs.symm d), fun a d => r.2 a (inputs.symm d))
  invFun r := (fun a b d => r.1 a b (inputs d), fun a d => r.2 a (inputs d))
  left_inv _ := rfl
  right_inv _ := rfl

theorem natural_stock (F : Data → ℝ) :
    natural F ↔ FieldTheory.Cartan.CoefficientExtraction.NaturalAlt (fun d : RawData => F (inputs.symm d)) := by
  constructor
  · intro e d
    exact e (inputs.symm d)
  · intro e d
    exact e (inputs d)

theorem proper_stock (M : Matrix4) (B : Biv) :
    covariant M B ↔ OutputEqAt 2 M (fun i d => B (i 0) (i 1) (inputs.symm d)) := by
  constructor
  · intro e d
    exact e (inputs.symm d)
  · intro e d
    exact e (inputs d)

theorem volume_stock (r : Biv × VecRow) (T : Torsion) (K : Tensor) :
    volumes r.1 r.2 T K = originalVolumes (responses r).1 (responses r).2 T K := rfl

end Cartan

namespace Higher
open FieldTheory.Cartan.HigherTorsionDetection

theorem class_stock (m : ℕ) (b : Bool) : Class m b ↔ HigherClass m b := by
  constructor
  · intro h
    exact ⟨h.carrier,h.internal,h.skew,h.calibration,h.detects⟩
  · intro h
    exact ⟨h.carrier,h.internal,h.bivector_skew,h.calibration,h.detects⟩

theorem torsion_stock (m : ℕ) (H c : ℝ) : torsionFree m H c ↔
    ∀ p : FieldTheory.Cartan.HigherDeSitter.Point (CarrierOrd m), ∀ a i j,
      FieldTheory.Cartan.HigherDeSitter.solderTorsion H c p a i j = 0 := Iff.rfl

theorem zero_stock (m : ℕ) (H : ℝ) (b : Bool) (c : ℝ) : vanishes m H b c ↔
    ∀ p probe : FieldTheory.Cartan.HigherDeSitter.Point (CarrierOrd m),
      ∀ axes : CarrierOrd m → FieldTheory.Cartan.HigherDeSitter.Point (CarrierOrd m),
      vectorRow m b (FieldTheory.Cartan.HigherDeSitter.testRows H c p probe axes)
        (fun i j => FieldTheory.Cartan.HigherDeSitter.curvatureEval H p (axes i) (axes j)) = 0 :=
  Iff.rfl

end Higher
end Palomar
end

namespace Palomar.Cartan
open FieldTheory.Cartan.FourDimensions

theorem response_stock (H : ℝ) (r : Biv × VecRow) :
    Response H r.1 r.2 ↔ Admissible H (responses r).1 (responses r).2 := by
  constructor
  · intro e
    exact ⟨fun a b => (natural_stock _).mp (e.bivector a b),
      fun a => (natural_stock _).mp (e.vector a),
      fun M h => (proper_stock _ _).mp (e.properB M h),
      fun M h d => e.properV M h (inputs.symm d), e.detects,e.nonzero,e.calibrated⟩
  · intro e
    exact ⟨fun a b => (natural_stock _).mpr (e.bivector_natural a b),
      fun a => (natural_stock _).mpr (e.vector_natural a),
      fun M h => (proper_stock _ _).mpr (e.bivector_proper M h),
      fun M h d => e.vector_proper M h (inputs d),e.detects,e.nonzero,e.calibrated⟩

end Palomar.Cartan

namespace Palomar.Native
noncomputable section
open Physics.RealContinuation
open Single.Dimension (WeylThree)

def weylEquiv : Weyl ≃ WeylThree where
  toFun t := ⟨t.W,t.left,t.right,t.pairs,t.trace⟩
  invFun t := ⟨t.W,t.left,t.right,t.pairs,t.trace⟩
  left_inv _ := rfl
  right_inv _ := rfl

def fields (H : ℝ) : ∀ d, (problem H d).field ≃ (formulation H d).Field
  | 0 => ⟨fun w => ⟨Cartan.inputs w.val,w.property⟩,
          fun w => ⟨Cartan.inputs.symm w.val,w.property⟩,fun _ => rfl,fun _ => rfl⟩
  | 1 => weylEquiv
  | 2 => ⟨fun w => ⟨patchEquiv w.val,w.property⟩,
          fun w => ⟨patchEquiv.symm w.val,w.property⟩,fun _ => rfl,fun _ => rfl⟩
  | _+3 => Equiv.refl ℝ

def responses (H : ℝ) : ∀ d, (problem H d).response ≃ (formulation H d).Response
  | 0 => ⟨fun r d => r (Cartan.inputs.symm d),fun r d => r (Cartan.inputs d),
          fun _ => rfl,fun _ => rfl⟩
  | 1 => ⟨fun r d => r (weylEquiv.symm d),fun r d => r (weylEquiv d),
          fun _ => rfl,fun _ => rfl⟩
  | 2 => Cartan.responses
  | _+3 => Equiv.refl Bool

theorem permits_stock (H : ℝ) (d : ℕ) (r : (problem H d).response) :
    (problem H d).permits r ↔ (formulation H d).admissible (responses H d r) := by
  match d with
  | 0 =>
    constructor
    · rintro ⟨a,x,h,n⟩
      exact ⟨a,Cartan.inputs x,h,n⟩
    · rintro ⟨a,x,h,n⟩
      exact ⟨a,Cartan.inputs.symm x,h,n⟩
  | 1 => exact Iff.rfl
  | 2 => exact (Cartan.response_stock H r).trans (Physics.Axes.matched H _ _).symm
  | m+3 => exact and_congr (Higher.class_stock m r) Iff.rfl

theorem vacuum_stock (H : ℝ) (d : ℕ) (r : (problem H d).response) (f : (problem H d).field) :
    (problem H d).vacuum r f ↔
      (formulation H d).vacuum (responses H d r) (fields H d f) := by
  match d with
  | 0 | 1 | 2 | _+3 => exact Iff.rfl

/-- The two definitions agree on every set of fields, including the empty set. -/
theorem realized_stock (H : ℝ) (d : ℕ) (V : Set (problem H d).field) :
    realized (problem H d) V ↔
      Physics.realized (formulation H d) ((fields H d).setCongr V) := by
  apply (responses H d).exists_congr
  intro r
  refine and_congr (permits_stock H d r) ?_
  rw [Set.ext_iff,Set.ext_iff]
  apply (fields H d).forall_congr
  intro f
  simp only [Equiv.setCongr_apply, Equiv.image_eq_preimage_symm, Set.mem_preimage,
    Equiv.symm_apply_apply, Set.mem_ofPred_eq, vacuum_stock]

theorem unique_stock (H : ℝ) (d : ℕ) :
    (∃! V, realized (problem H d) V) ↔ (∃! V, Physics.realized (formulation H d) V) :=
  (fields H d).setCongr.existsUnique_congr (realized_stock H d)

theorem accepts_stock (H : ℝ) (d : ℕ) (v : Patch) :
    accepts H d v ↔ Physics.accepted H d v.stock := by
  constructor
  · rintro ⟨u,f,hv,e,r,hr,z⟩
    have one := (unique_stock H d).mp u
    have hd := onlyFour H d one
    subst d
    have eq : f = (⟨v,hv⟩ : {w : Patch // Cartan.regular w}) := eq_of_heq e
    subst f
    exact ⟨one,fields H 2 ⟨v,hv⟩,rfl,responses H 2 r,
      (permits_stock H 2 _).mp hr,(vacuum_stock H 2 _ _).mp z⟩
  · rintro ⟨one,f,e,r,hr,z⟩
    have hd := onlyFour H d one
    subst d
    let w := (fields H 2).symm f
    have hv : w.val = v := patchEquiv.injective e
    rw [← hv]
    obtain ⟨s,rfl⟩ := (responses H 2).surjective r
    exact ⟨(unique_stock H 2).mpr one,w,w.property,HEq.rfl,s,
      (permits_stock H 2 _).mpr hr,(vacuum_stock H 2 s w).mpr z⟩

end
end Palomar.Native

namespace Palomar.Scalar
open MeasureTheory
open FieldTheory.Scalar.RoundParity FieldTheory.Scalar.RoundCollar
open FieldTheory.Vacuum.PolynomialSymmetry
open scoped InnerProductSpace ContDiff

theorem reflected_stock (u v : Field) :
    reflected u v ↔ v = pull (0 : Ix) u := by
  let F := sphereAction (mirror (0 : Ix))
  have point (x : Palomar.Scalar.Sphere) (i : Ix) :
      (F x).val i = flip (fun j => x.val j) i := mirrorLin_coord _ x.val i
  constructor
  · intro e
    apply Lp.ext
    filter_upwards [e, pull_ae (0 : Ix) u] with x h k
    exact (h (F x) (point x)).trans k.symm
  · rintro rfl
    filter_upwards [pull_ae (0 : Ix) u] with x k
    intro y hy
    have ey : y = F x := by
      apply Subtype.ext
      apply (EuclideanSpace.equiv Ix ℝ).injective
      funext i
      exact (hy i).trans (point x i).symm
    exact k.trans (congrArg (fun z => u z) ey.symm)

theorem north_stock (u : Field) : north u ↔ supported (0 : Ix) u := Iff.rfl

end Palomar.Scalar

namespace Palomar.Scalar
open FieldTheory.Scalar.RoundSmoothFlow FieldTheory.Scalar.SmoothPolynomialGraph
open FieldTheory.Scalar.RoundParity FieldTheory.Scalar.RoundCollar
open FieldTheory.Scalar.RoundPositivity FieldTheory.Scalar.SmoothSelection
open scoped ContDiff

theorem positive_stock (C : Cov) : positive C ↔ FieldTheory.Scalar.SmoothSelection.accepts (0 : Ix) C := by
  constructor
  · rintro ⟨pos,u,v,h,n,ne⟩
    rw [(reflected_stock u v).mp n] at ne
    exact ⟨fun u hu => pos u _ hu ((reflected_stock u _).mpr rfl), u,h,ne⟩
  · rintro ⟨pos,u,h,ne⟩
    refine ⟨?_,u,_,h,(reflected_stock u _).mpr rfl,ne⟩
    intro f g hf hg
    rw [(reflected_stock f g).mp hg]
    exact pos f hf

theorem iterate_stock (f : Space → ℂ) (j : ℕ) : iterate f j = iter f j := by
  induction j with
  | zero => rfl
  | succ j h => rw [iterate,iter,h]; rfl

/-- Equality already holds on the smooth graph, before closure or inversion. -/
theorem graph_stock {n} (c : Fin n → ℝ) : graph c = smoothGraph (d := 5) c := by
  ext q
  constructor
  · rintro ⟨f,g,hf,hg,rfl⟩
    have eq (j : ℕ) : asField (g j) = iterLp f hf j := by
      have e : g j = restrictSmooth (iter f j) (iter_smooth f hf j) := by
        apply ContinuousMap.ext
        intro x
        exact (hg j x).trans (congrFun (iterate_stock f j) x.val)
      rw [e]
      rfl
    refine ⟨f,hf,?_⟩
    simp only [eq]
    rfl
  · rintro ⟨f,hf,rfl⟩
    refine ⟨f,fun j => restrictSmooth (iter f j) (iter_smooth f hf j),hf,?_,rfl⟩
    exact fun j x => congrFun (iterate_stock f j).symm x.val

theorem accepts_stock (C : Cov) :
    accepts C ↔ C ∈ Observables.acceptedCovariances (0 : Ix) := by
  simp only [accepts,positive_stock,graph_stock]
  exact Iff.rfl

theorem unitGraph : closure (graph ![0,1]) = closure (FieldTheory.Scalar.RoundClosed.coreGraph (d := 5)) := by
  erw [graph_stock,closure_smoothGraph (d := 5),FieldTheory.Scalar.RoundClosed.graph_closure_exact]
  have h (x : ℝ) : FieldTheory.Scalar.PolynomialGraph.symbol ![0,1] x = x := by
    simp [FieldTheory.Scalar.PolynomialGraph.symbol, Fin.sum_univ_two]
  simp only [h]
  rfl

theorem resolution_stock (C : Cov) (b t : ℝ) (hb : 0 < b) (ht : 0 < t) :
    resolution C b t ↔
      ∀ f, C f = ((b⁻¹ : ℝ) : ℂ) • FieldTheory.Scalar.RoundClosed.massiveResolvent t ht f := by
  have ne : (b:ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  unfold resolution
  rw [unitGraph]
  refine forall_congr' fun f => ?_
  dsimp only
  erw [FieldTheory.Scalar.RoundClosed.massiveResolvent_iff t ht]
  erw [Complex.ofReal_inv,eq_inv_smul_iff₀ ne]
  exact Iff.rfl

end Palomar.Scalar

namespace Palomar.Planar
open FieldTheory.RealForm FieldTheory.Vacuum.PolynomialSymmetry
open FieldTheory.Scalar.ReflectedLieAction FieldTheory.Scalar.ReflectedFixedPoints
open FieldTheory.Scalar.ReflectedCasimir FieldTheory.Scalar.ReflectedAdjoint
open FieldTheory.Scalar.RoundClosed
open Single (Z mark readPlanes)
open scoped InnerProductSpace
attribute [local instance] LieRing.ofAssociativeRing
noncomputable section

def lift (A : Mat) (s : skew A) : Alg 5 :=
  ⟨wickMatrix mark A, (LieAlgebra.Orthogonal.mem_so Ix ℂ _).mpr (by
    ext i j
    change wickEntry (mark j) (mark i) (A j i) = -wickEntry (mark i) (mark j) (A i j)
    exact eq_neg_of_add_eq_zero_left
      ((wick_skew_iff (mark j) (mark i) (A j i) (A i j)).mpr (s j i)))⟩

theorem signed {A : Mat} {X : Alg 5} (e : X.val = wickMatrix mark A) : skew A := by
  intro i j
  have h := congrFun (congrFun ((LieAlgebra.Orthogonal.mem_so Ix ℂ X.val).mp X.property) j) i
  change X.val i j = -X.val j i at h
  rw [e] at h
  exact (wick_skew_iff (mark i) (mark j) (A i j) (A j i)).mp
    (eq_neg_iff_add_eq_zero.mp h)

open FieldTheory.Scalar.NorthDensity FieldTheory.Scalar.RoundParity

def probeLinear : Single.NorthTest →ₗ[ℂ] Single.Field where
  toFun := embed
  map_add' f g := by
    unfold embed restrictLp
    rw [← map_add]
    congr 1
  map_smul' c f := by
    unfold embed restrictLp
    rw [← map_smul]
    congr 1

theorem act_stock {A : Mat} {X : Alg 5} (e : X.val = wickMatrix mark A) (f : Probe) :
    act A f = embed (action X.val f) := by
  rw [e]
  change act A f = probeLinear (action (wickMatrix mark A) f)
  simp only [action,map_sum,map_smul]
  rfl

theorem realizes_stock (C : Cov) {A : Mat} {X : Alg 5} (e : X.val = wickMatrix mark A) :
    realizes C A ↔ Single.realizes C A X := by
  constructor
  · rintro ⟨_,q⟩
    refine ⟨e,?_⟩
    intro f g
    have h := q f g _ _ ((Scalar.reflected_stock _ _).mpr rfl)
      ((Scalar.reflected_stock _ _).mpr rfl)
    rw [act_stock e f,act_stock e g] at h
    exact h
  · intro h
    refine ⟨signed e,?_⟩
    intro f g u v a b
    rw [(Scalar.reflected_stock _ _).mp a,(Scalar.reflected_stock _ _).mp b,act_stock e,act_stock e]
    exact h.2 f g

theorem commute {A B : Mat} {X Y : Alg 5}
    (e : X.val = wickMatrix mark A) (f : Y.val = wickMatrix mark B) :
    (⁅X,Y⁆ : Alg 5).val = wickMatrix mark (commutator A B) := by
  change X.val * Y.val - Y.val * X.val = _
  rw [e,f,commutator,wick_matrix_bracket]

/-- The two agree for all p, C and R, with no hypothesis on scores, positivity or closure. -/
theorem planes_stock (p : Mat × Mat) (C : Cov) (R : Planes) :
    planes p C R ↔ readPlanes p C R := by
  constructor
  · rintro ⟨s,e⟩ i j
    let X (k : Fin 4) := lift (boost p k) (s k).1
    have m (k) : (X k).val = wickMatrix mark (boost p k) := rfl
    have a (k) := (realizes_stock C (m k)).mp (s k)
    have h := commute (m i) (m j)
    rw [(e i j).1] at h
    exact ⟨X i,X j,a i,a j,(realizes_stock C h).mp (e i j).2⟩
  · intro g
    constructor
    · intro i
      obtain ⟨X,_,u,_⟩ := g i i
      exact (realizes_stock C u.1).mpr u
    · intro i j
      obtain ⟨X,Y,u,v,w⟩ := g i j
      exact ⟨Single.unwind ((commute u.1 v.1).symm.trans w.1),(realizes_stock C w.1).mpr w⟩

theorem agrees_stock (C : Cov) {A D : Mat} {X Y : Alg 5}
    (x : X.val = wickMatrix mark A) (y : Y.val = wickMatrix mark D) :
    agrees C A D ↔ ∀ f g : Single.NorthTest,
      Single.measured C f (action X.val g) = Single.measured C f (action Y.val g) := by
  constructor
  · intro a f g
    have q := a f g _ ((Scalar.reflected_stock _ _).mpr rfl)
    rw [act_stock x g,act_stock y g] at q
    exact q
  · intro e f g u h
    rw [(Scalar.reflected_stock _ _).mp h,act_stock x,act_stock y]
    exact e f g

end
end Palomar.Planar

namespace Palomar.Planar
open FieldTheory.RealForm FieldTheory.Scalar.ReflectedLieAction
open FieldTheory.Scalar.ReflectedCasimir FieldTheory.Scalar.ReflectedAdjoint
open FieldTheory.Scalar.RoundClosed
open Single (Z mark)
open scoped InnerProductSpace
attribute [local instance] LieRing.ofAssociativeRing

/-- Matrix elements separate maps on the reflected quotient. -/
theorem quotient_iff (X Y : Alg 5) (t : ℝ) (ht : 0 < t) :
    representation 0 t ht X = representation 0 t ht Y ↔
    ∀ f g : Single.NorthTest, B t ht f (action X.val g) = B t ht f (action Y.val g) := by
  let N := radical (0 : Ix) t ht
  let ρ := representation (0 : Ix) t ht
  have eq (g : Single.NorthTest) : ρ X (N.mkQ g) = ρ Y (N.mkQ g) ↔
      ∀ f : Single.NorthTest, B t ht f (action X.val g) = B t ht f (action Y.val g) := by
    change -(quotientAction 0 X.val t ht ((radical 0 t ht).mkQ g)) =
      -(quotientAction 0 Y.val t ht ((radical 0 t ht).mkQ g)) ↔ _
    rw [neg_inj,quotientAction_apply,quotientAction_apply,Submodule.mkQ_apply,
      Submodule.mkQ_apply,Submodule.Quotient.eq]
    change (∀ f : Single.NorthTest, B t ht f (action X.val g - action Y.val g) = 0) ↔ _
    have sub (x y : Single.NorthTest) : embed (x-y) = embed x - embed y := map_sub probeLinear _ _
    simp only [B,sub,map_sub,inner_sub_right,sub_eq_zero]
  constructor
  · intro h f g
    exact (eq g).mp (congrArg (fun T => T (N.mkQ g)) h) f
  · intro h
    apply LinearMap.ext
    intro q
    obtain ⟨g,rfl⟩ := N.mkQ_surjective q
    exact (eq g).mpr fun f => h f g

theorem agrees_iff {C : Cov} {b t : ℝ} (hb : 0 < b) (ht : 0 < t)
    (c : ∀ f, C f = ((b⁻¹ : ℝ) : ℂ) • massiveResolvent t ht f)
    {A D : Mat} {X Y : Alg 5} (x : X.val = wickMatrix mark A) (y : Y.val = wickMatrix mark D) :
    agrees C A D ↔ representation 0 t ht X = representation 0 t ht Y := by
  have ne : ((b⁻¹ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast inv_ne_zero hb.ne'
  have m (f g : Single.NorthTest) : Single.measured C f g = ((b⁻¹ : ℝ) : ℂ) * B t ht f g := by
    unfold Single.measured B
    erw [c (embed g),inner_smul_right]
  rw [agrees_stock C x y,quotient_iff]
  simp only [m,mul_right_inj' ne]

theorem bracket_at (H a : ℝ) {C : Cov} {b t : ℝ} (hb : 0 < b) (ht : 0 < t)
    (c : ∀ f, C f = ((b⁻¹ : ℝ) : ℂ) • massiveResolvent t ht f) :
    let ρ := representation (0 : Ix) t ht
    ⁅ρ (Z H (axis 1) (axis 4)),ρ (Z H (axis 2) (axis 4))⁆ =
      ρ (Z a (axis 1) (axis 2)) ↔ bracket H C a := by
  let ρ := representation (0 : Ix) t ht
  let X := Z H (axis 1) (axis 4)
  let Y := Z H (axis 2) (axis 4)
  let W := Z a (axis 1) (axis 2)
  have lie : ρ ⁅X,Y⁆ = ⁅ρ X,ρ Y⁆ := ρ.map_lie'
  change ⁅ρ X,ρ Y⁆ = ρ W ↔ _
  rw [← lie]
  exact (agrees_iff hb ht c (X := ⁅X,Y⁆) (Y := W)
    (A := commutator (plane H (axis 1) (axis 4)) (plane H (axis 2) (axis 4)))
    (D := plane a (axis 1) (axis 2)) (commute (X := X) (Y := Y) rfl rfl) rfl).symm

end Palomar.Planar

namespace Palomar
universe u v
variable {L : Type u} {G : Type v}

/-- The hypothesis carries over for every amplitude, shift and scalar field correlation. -/
theorem bracket_stock (H : ℝ) (C : Cov) (a : ℝ) :
    Planar.measured H C a ↔ Physics.measuredBracket H C a := by
  constructor
  · intro k b t hb ht c
    exact (Planar.bracket_at H a hb ht c).mpr
      (k b t hb ht ((Scalar.resolution_stock C b t hb ht).mpr c))
  · intro q b t hb ht h
    have c := (Scalar.resolution_stock C b t hb ht).mp h
    exact (Planar.bracket_at H a hb ht c).mp (q b t hb ht c)

theorem starts_stock (S : Consequence L G) (H : ℝ) (n : ℕ) (p : Mat × Mat) (v : Patch) :
    starts S H n p v ↔ Physics.starts (Equilibrium.Context.patterns S.stock) H n p v.stock := by
  simp only [starts,Physics.starts,Native.accepts_stock,matchesScores_stock]

theorem relations_stock (S : Consequence L G) (H : ℝ) (n : ℕ) (p : Mat × Mat) (C : Cov) (g : Geometry) :
    relations S H n p C g ↔
      Physics.starts (Equilibrium.Context.patterns S.stock) H n p g.patch.stock ∧
      Single.ScalarTest p C ∧ Physics.measuredBracket H C g.coefficient ∧ Single.readPlanes p C g.planes := by
  refine and_congr (starts_stock S H n p g.patch) ?_
  have mirror : Planar.mirror p ∧ Scalar.accepts C ↔ Single.ScalarTest p C :=
    and_congr Iff.rfl (Scalar.accepts_stock C)
  exact and_congr mirror
    (and_congr (bracket_stock H C g.coefficient) (Planar.planes_stock p C g.planes))

end Palomar
