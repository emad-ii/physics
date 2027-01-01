module

public import Derivations.ObserverResponse
public import Derivations.StepSixAlgebra
import Batteries.Tactic.OpenPrivate
import all Physics.Cascade.Equations

@[expose] public section

/-!
In `Meeting.sample` the coefficient, local scale quantifier
and ordered lifts stay fixed. The correction to the timelike
Ricci measurement may depend on the observer’s measured energy.

At one event, relative measurements leave an additive
constant free. On the moving frame, a uniform limit
at zero energy fixes the correction for all observers.
-/
open private Physics.brackets_iff Physics.scalar_live from Physics.Cascade.Equations

namespace Physics.StepSix
noncomputable section
open Foundation.Root EightCurrent TraceResponse
open FieldTheory.Vacuum.WeylBasis (Mode)
open FieldTheory.Cartan FieldTheory.Cartan.Contractions FieldTheory.Cartan.FieldVacuum
open GravityFlow (Adjacent probability rate)
open scoped Matrix
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 180000
universe u v
variable {L : Type u} {G : Type v} {S : Consequence L G}
    {y : (ℝ → Trial) × AllScales} {i j : Mode}

section Sample
open FieldTheory.Scalar.ReflectedLieAction
attribute [local instance] LieRing.ofAssociativeRing

/-- The operator clauses are unchanged. The timelike reading is x,
and c is the quantity subtracted from it. The coefficient and plane
table are those of the law at k. The sample scale l remains local. -/
def Sample (z : AllScales) (k x c : ℝ) : Prop :=
  ∀ C ∈ (z.1 k).scalars, ∃ l : ℝ, x - c = -3*l^2 ∧
    measuredBracket l C (z.1 k).coefficient ∧
    ∀ a b, ∃ X Y : Alg 5, Meeting.lift C a X ∧ Meeting.lift C b Y ∧
      Single.realizes C ((z.1 k).planes a b) ⁅X,Y⁆

/-- One scalar field correlation in the table fixes the square of the local
parameter. Conversely, the original comparison supplies every required lift. -/
theorem sample_iff (r : Entailment.run S y) (k x c : ℝ) :
    Sample y.2 k x c ↔ c = x + 3*k^2 := by
  have law := ((determination.entailment S).complete y |>.mp r).2
  constructor
  · intro ok
    obtain ⟨C,hC⟩ := Physics.scalar_live
    have mem : C ∈ (y.2.1 k).scalars := by rw [law]; exact hC
    obtain ⟨l,eq,br,_⟩ := ok C mem
    have e := (bracket_iff l C hC _).mp br
    rw [law] at e
    change -(k^2) = -(l^2) at e
    linarith
  intro eq C hC
  have facts : Consequences y.2 := by
    rw [law]
    exact determination.{0,0}.direct.physics _ ((determination.{0,0}.direct.answer _).mpr rfl)
  obtain ⟨v,hv,_⟩ := facts.geometry.curved k
  obtain ⟨reg,_,_⟩ := (MatterDuality.retained r k v).mp hv
  obtain ⟨p,hp⟩ := reg.2.1
  let q := ((y.2.1 k).coefficient,(y.2.1 k).planes)
  have br : brackets k (y.2.1 k).pair (y.2.1 k).scalars q := by
    unfold q
    rw [law]
    exact (Physics.brackets_iff k _).mpr rfl
  exact ⟨k,by linarith,((facts.meeting k v hv p hp C hC k q).mpr ⟨rfl,br⟩).2⟩

end Sample

/-- For any given field block and any proposed subtraction, there is
an algebraic curvature realizing the corrected rest sample. Even all
nine relative observer measurements agree at every nonzero rapidity.
The construction is pointwise. -/
theorem arbitrary (r : Entailment.run S y) (k c : ℝ) {M : Eight} {T : Tensor}
    (field : Physics.Stress.Reads M T) :
    ∃ R : Curvature, Algebraic R ∧ MatterDuality.recover R = M ∧
      (∀ s : ℝ, s ≠ 0 → ObserverInverse.changes (curvatureRicci R) s =
        ObserverInverse.changes T s) ∧
      Sample y.2 k (curvatureRicci R 0 0) c ∧
      tr (response k R) = 4*(c-T 0 0) := by
  obtain ⟨a,m,_⟩ := HiddenResponse.section_of k field
  obtain ⟨R,alg,e,t⟩ := TraceReading.arbitrary k a (4*(c-T 0 0))
  have same := e.trans m
  refine ⟨R,alg,same,fun _ hs => (ObserverResponse.agreement field alg hs).mpr same,?_,t⟩
  have en : TraceReading.energy (MatterDuality.data R) = T 0 0 := by
    rw [← TraceReading.block,same,field.2.1,Complex.ofReal_re]
  rw [TraceReading.response_trace,TraceReading.scalar,en] at t
  rw [sample_iff r]
  linarith

/-- With matched relative measurements the energy correction is
equivalent to the full trace-free sourced equation. Requiring a zero
response trace would insert precisely the missing scalar condition. -/
theorem exact_cost (r : Entailment.run S y) (k : ℝ) {M : Eight} {T : Tensor}
    (field : Physics.Stress.Reads M T) {R : Curvature} (alg : Algebraic R)
    (same : MatterDuality.recover R = M) :
    Sample y.2 k (curvatureRicci R 0 0) (T 0 0) ↔ response k R = T := by
  have d := determination.{0,0}.eightCurrent
  have data : MatterDuality.data R = NullData.read M := by
    rw [← same]
    exact (MatterDuality.inverse d alg).2.2.1.symm
  have en : TraceReading.energy (MatterDuality.data R) = T 0 0 := by
    rw [← TraceReading.block,same,field.2.1,Complex.ofReal_re]
  rw [sample_iff r,MatterDuality.einstein d k alg field,
    MatterDuality.source d alg field,TraceReading.scalar,en,and_iff_left data]
  constructor <;> intro h <;> linarith

/-- The comparison made on the Ricci tensor. At probability z
the rest density is D z and the pressure is (b−1) times that density.
All observers use the same arbitrary function f. -/
def Reports (z : AllScales) (v : Single.Patch) (q : ℝ → ℝ) (k b : ℝ) (D f : ℝ → ℝ) :=
  ∀ (p : Point) (n : NullData.Space), n ⬝ᵥ n = 1 → ∀ s : ℝ,
    Sample z k (ObserverData.read (curvatureRicci (curvature v.E v.Γ p)) n s)
      (f (D (q (p 0)) * (1 + b * Real.sinh s ^ 2)))

/-- The energy read by a boosted observer of the three fields.
The components come from GravityFlow.reading and GravityFlow.total. -/
theorem magnetic (q : ℝ → ℝ) (p : Point) (n : NullData.Space)
    (unit : n ⬝ᵥ n = 1) (s : ℝ) :
    ObserverData.read (GravityFlow.covariant (GravityFlow.stress q p)) n s =
      density (q (p 0)) * (1 + 4/3 * Real.sinh s ^ 2) := by
  have e : GravityFlow.covariant (GravityFlow.stress q p) = fun a b =>
      if a = b then (if a = 0 then 3 else 1)*q (p 0)^2/2 else 0 := by
    funext a b
    rw [GravityFlow.covariant,GravityFlow.stress,StaticCylinder.total,
      SpinOrbit.isotropic (StaticCylinder.unit p),Cylinder.components]
    split_ifs <;> ring
  let T := GravityFlow.covariant (GravityFlow.stress q p)
  have odd : ObserverData.oddPart T n = 0 := by
    unfold T
    norm_num [ObserverData.oddPart,Fin.sum_univ_succ,e]
  have even : ObserverData.evenPart T n = 2*q (p 0)^2 := by
    unfold T
    norm_num [ObserverData.evenPart,Fin.sum_univ_succ,e]
    simp [dotProduct,Fin.sum_univ_three] at unit
    linear_combination (q (p 0)^2/2)*unit
  rw [ObserverData.shape,odd,even,e,density]
  norm_num
  ring

private theorem range (r : Entailment.run S y) (h : ℝ) (d : Adjacent i j)
    {H : ℝ} (moving : H ≠ 0) (x : ℝ) (lo : 0 < x) (hi : x < 1) :
    ∃ t, probability y.2 h i j H t = x := by
  have n : rate i j H ≠ 0 := by rcases d with e|e <;> simp [rate,e,moving]
  have good : 0 < x⁻¹ - 1 := sub_pos.mpr (one_lt_inv₀ lo |>.mpr hi)
  refine ⟨Real.log (x⁻¹ - 1) / rate i j H,?_⟩
  rw [GravityFlow.measured r h d,ExpandingCylinder.u,inv_pow,ExpandingCylinder.radius_sq,
    mul_div_cancel₀ _ n,Real.exp_log good,add_sub_cancel,inv_inv]

/-- The kinematic operator lift fixes the frame without a gravitational equation. -/
private theorem patch_eq (r : Entailment.run S y) (h : ℝ) (d : Adjacent i j)
    {H : ℝ} {v : Single.Patch}
    (lift : GravityFlow.Lift y.2 h i j (Settling.angle H) v) :
    v = ExpandingCylinder.patch (rate i j H) := by
  have pos := fun t => (GravityFlow.logistic r h d H t).1
  have carries := (GravityFlow.lift_iff r h d.ne H v).mp lift
  exact GravityFlow.unique ((GravityFlow.carries_iff pos v).mp carries)
    (GravityFlow.frame r h d H)

/-- Transport to the exact algebraic comparison in both directions.
Every 0 < z < 1 and every u ≥ 0 is attained. -/
theorem reports_iff (r : Entailment.run S y) (h : ℝ) (d : Adjacent i j)
    {H : ℝ} (moving : H ≠ 0) {v : Single.Patch}
    (lift : GravityFlow.Lift y.2 h i j (Settling.angle H) v)
    (k b : ℝ) (D f : ℝ → ℝ) :
    Reports y.2 v (probability y.2 h i j H) k b D f ↔ Fits H k b D f := by
  rw [patch_eq r h d lift]
  have reading (p : Point) (n : NullData.Space) (unit : n ⬝ᵥ n = 1) (s : ℝ) :
      ObserverData.read (ObserverResponse.raw (rate i j H) p) n s + 3*k^2 =
        gap H k (probability y.2 h i j H (p 0)) (Real.sinh s ^ 2) := by
    rw [ObserverResponse.moving r h d H k p n unit s]
    unfold gap FrameTrace.W FrameTrace.τ
    ring
  constructor
  · intro tests z lo hi u hu
    obtain ⟨t,ht⟩ := range r h d moving z lo hi
    let p : Point := fun _ => t
    have hz : probability y.2 h i j H (p 0) = z := ht
    have eq := (sample_iff r k _ _).mp
      (tests p (NullData.direction 0) (NullData.unit 0) (Real.arsinh (Real.sqrt u)))
    rw [show curvatureRicci (curvature (ExpandingCylinder.patch (rate i j H)).E
        (ExpandingCylinder.patch (rate i j H)).Γ p) = ObserverResponse.raw (rate i j H) p
        from rfl,reading p _ (NullData.unit 0),hz,Real.sinh_arsinh,Real.sq_sqrt hu] at eq
    exact eq
  intro fit p n unit s
  apply (sample_iff r k _ _).mpr
  obtain ⟨lo,hi,_⟩ := GravityFlow.logistic r h d H (p 0)
  exact (fit _ lo hi _ (sq_nonneg _)).trans (reading p n unit s).symm

/-- Even with an unknown positive rest density, any single rule applied
to a constant pressure-ratio fluid forces radiation, the calibrated clock
and the quadratic profile. The overall gain is still free. -/
theorem unknown_fluid (r : Entailment.run S y) (h : ℝ) (d : Adjacent i j)
    {H : ℝ} (moving : H ≠ 0) {v : Single.Patch}
    (lift : GravityFlow.Lift y.2 h i j (Settling.angle H) v)
    (k b : ℝ) (D f : ℝ → ℝ) (hb : 0 < b) (pos : ∀ z, 0 < z → z < 1 → 0 < D z) :
    Reports y.2 v (probability y.2 h i j H) k b D f ↔
      H^2 = 1/2 ∧ b = 4/3 ∧
      ∃ a : ℝ, 0 < a ∧ (∀ z, 0 < z → z < 1 → a*D z = density z) ∧
        ∀ x, 0 < x → f x = a*x + 3*(k^2-H^2) :=
  (reports_iff r h d moving lift k b D f).trans (classify hb pos)

/-- Every observer applies the same function f to the measured energy. -/
def Observed (z : AllScales) (v : Single.Patch) (q : ℝ → ℝ) (k : ℝ) (f : ℝ → ℝ) :=
  ∀ (p : Point) (n : NullData.Space), n ⬝ᵥ n = 1 → ∀ s : ℝ,
    Sample z k (ObserverData.read (curvatureRicci (curvature v.E v.Γ p)) n s)
      (f (ObserverData.read (GravityFlow.covariant (GravityFlow.stress q p)) n s))

theorem observed_iff (r : Entailment.run S y) (h : ℝ) (d : Adjacent i j)
    {H : ℝ} (moving : H ≠ 0) {v : Single.Patch}
    (lift : GravityFlow.Lift y.2 h i j (Settling.angle H) v) (k : ℝ) (f : ℝ → ℝ) :
    Observed y.2 v (probability y.2 h i j H) k f ↔ Fits H k (4/3) density f := by
  rw [← reports_iff r h d moving lift]
  constructor
  · intro a p n unit s
    rw [← magnetic _ p n unit s]
    exact a p n unit s
  intro a p n unit s
  rw [magnetic _ p n unit s]
  exact a p n unit s

/-- For an energy-only rule the full ambiguity is an additive constant. -/
theorem affine (r : Entailment.run S y) (h : ℝ) (d : Adjacent i j)
    {H : ℝ} (moving : H ≠ 0) {v : Single.Patch}
    (lift : GravityFlow.Lift y.2 h i j (Settling.angle H) v) (k : ℝ) (f : ℝ → ℝ) :
    Observed y.2 v (probability y.2 h i j H) k f ↔
      H^2 = 1/2 ∧ ∀ x, 0 < x → f x = x + 3*(k^2-H^2) :=
  (observed_iff r h d moving lift k f).trans (measured H k f)

/-- A common correction continuous at zero and vanishing there must equal
the measured energy on the entire nonnegative axis. -/
theorem unique (r : Entailment.run S y) (h : ℝ) (d : Adjacent i j)
    {H : ℝ} (moving : H ≠ 0) {v : Single.Patch}
    (lift : GravityFlow.Lift y.2 h i j (Settling.angle H) v)
    (k : ℝ) (f : ℝ → ℝ) (cont : ContinuousAt f 0) (silent : f 0 = 0) :
    Observed y.2 v (probability y.2 h i j H) k f ↔
      H^2 = 1/2 ∧ k^2 = H^2 ∧ ∀ x, 0 ≤ x → f x = x :=
  (observed_iff r h d moving lift k f).trans (vacuum cont silent)

/-- The required subtraction tends to zero with the measured energy,
uniformly over events and observers. This compares values directly. -/
def Stable (z : AllScales) (v : Single.Patch) (q : ℝ → ℝ) (k : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (p : Point) (n : NullData.Space), n ⬝ᵥ n = 1 → ∀ s c : ℝ,
      Sample z k (ObserverData.read (curvatureRicci (curvature v.E v.Γ p)) n s) c →
      ObserverData.read (GravityFlow.covariant (GravityFlow.stress q p)) n s < δ →
      |c| < ε

/-- Only a uniform limit is postulated. The converse uses equality of
the subtraction and the field energy, which is then valid at all energies. -/
theorem stable_iff (r : Entailment.run S y) (h : ℝ) (d : Adjacent i j)
    {H : ℝ} (moving : H ≠ 0) {v : Single.Patch}
    (lift : GravityFlow.Lift y.2 h i j (Settling.angle H) v) (k : ℝ) :
    Stable y.2 v (probability y.2 h i j H) k ↔ H^2 = 1/2 ∧ k^2 = H^2 := by
  constructor
  · intro stable
    apply (small_iff H k).mp
    intro ε hε
    obtain ⟨δ,hδ,bound⟩ := stable ε hε
    refine ⟨δ,hδ,?_⟩
    intro z lo hi u hu low
    obtain ⟨t,ht⟩ := range r h d moving z lo hi
    let p : Point := fun _ => t
    let s := Real.arsinh (Real.sqrt u)
    let n := NullData.direction 0
    have unit : n ⬝ᵥ n = 1 := NullData.unit 0
    have hz : probability y.2 h i j H (p 0) = z := ht
    have hs : Real.sinh s ^ 2 = u := by unfold s; rw [Real.sinh_arsinh,Real.sq_sqrt hu]
    apply bound p n unit s (gap H k z u)
    · rw [sample_iff r,patch_eq r h d lift]
      change gap H k z u = ObserverData.read (ObserverResponse.raw (rate i j H) p) n s + 3*k^2
      rw [ObserverResponse.moving r h d H k p n unit s,hz,hs]
      unfold gap FrameTrace.W FrameTrace.τ
      ring
    rw [magnetic _ p n unit s,hz,hs]
    exact low
  rintro ⟨cal,scale⟩ ε hε
  have eq := (unique r h d moving lift k id continuousAt_id rfl).mpr
    ⟨cal,scale,fun _ _ => rfl⟩
  refine ⟨ε,hε,?_⟩
  intro p n unit s c test low
  have a := (sample_iff r k _ _).mp test
  have b := (sample_iff r k _ _).mp (eq p n unit s)
  rw [a,← b,id_eq,magnetic _ p n unit s]
  rw [magnetic _ p n unit s] at low
  rw [abs_of_nonneg (by unfold density; positivity)]
  exact low

/-- The limit selects the exact correction at every event and rapidity.
The conclusion is the all-observer comparison using the identity map. -/
theorem stability_forces_energy (r : Entailment.run S y) (h : ℝ) (d : Adjacent i j)
    {H : ℝ} (moving : H ≠ 0) {v : Single.Patch}
    (lift : GravityFlow.Lift y.2 h i j (Settling.angle H) v) (k : ℝ) :
    Stable y.2 v (probability y.2 h i j H) k ↔
      Observed y.2 v (probability y.2 h i j H) k id := by
  rw [stable_iff r h d moving lift,unique r h d moving lift k id continuousAt_id rfl]
  exact ⟨fun x => ⟨x.1,x.2,fun _ _ => rfl⟩,fun x => ⟨x.1,x.2.1⟩⟩

/-- In this moving family, uniform stability of the corrected samples is equivalent
to the sourced equation with unit coupling. Both characterize the same two scales. -/
theorem sourced_iff (r : Entailment.run S y) (h : ℝ) (d : Adjacent i j)
    {H : ℝ} (moving : H ≠ 0) {v : Single.Patch}
    (lift : GravityFlow.Lift y.2 h i j (Settling.angle H) v) (k : ℝ) :
    Stable y.2 v (probability y.2 h i j H) k ↔
      ∀ p a b, Gravity.einsteinTensor v k p a b =
        GravityFlow.stress (probability y.2 h i j H) p a b := by
  have proj := GravityFlow.frame r h d H
  rw [← patch_eq r h d lift] at proj
  have eq := GravityFlow.compatible r h d moving proj k 1
  simp only [one_mul, and_true] at eq
  rw [stable_iff r h d moving lift,eq]
  exact ⟨fun x => ⟨x.1,x.2.trans x.1⟩,fun x => ⟨x.1,x.2.trans x.1.symm⟩⟩

/-- The forward implication for every component of the sourced equation. -/
theorem consequence (r : Entailment.run S y) (h : ℝ) (d : Adjacent i j)
    {H : ℝ} (moving : H ≠ 0) {v : Single.Patch}
    (lift : GravityFlow.Lift y.2 h i j (Settling.angle H) v)
    (k : ℝ) (ok : Stable y.2 v (probability y.2 h i j H) k) :
    ∀ p a b, Gravity.einsteinTensor v k p a b =
      GravityFlow.stress (probability y.2 h i j H) p a b :=
  (sourced_iff r h d moving lift k).mp ok

/-- The law also supplies lifts failing the uniform boundary condition,
even when every fixed boost passes its own small-signal limit. -/
theorem unstable (r : Entailment.run S y) (h : ℝ) (d : Adjacent i j)
    {H : ℝ} (moving : H ≠ 0) (wrong : H^2 ≠ 1/2) :
    ∃ v : Single.Patch, Single.regular v ∧
      GravityFlow.Lift y.2 h i j (Settling.angle H) v ∧
      ¬ Stable y.2 v (probability y.2 h i j H) H := by
  let v := ExpandingCylinder.patch (rate i j H)
  have pos := fun t => (GravityFlow.logistic r h d H t).1
  have lift : GravityFlow.Lift y.2 h i j (Settling.angle H) v :=
    (GravityFlow.lift_iff r h d.ne H v).mpr
      ((GravityFlow.carries_iff pos v).mpr (GravityFlow.frame r h d H))
  exact ⟨v,ExpandingCylinder.regular _,lift,
    fun stable => wrong ((stable_iff r h d moving lift H).mp stable).1⟩

/-- A calibrated lift and the identity rule exist in every run.
The spectral condition is obtained from the same transition. -/
theorem fromRun (r : Entailment.run S y) (h : ℝ) :
    ∃ (C : Single.Cov) (i j : Mode) (v : Single.Patch),
      C ∈ (y.2.1 h).scalars ∧ BeatMass.Records y.2 h C ∧ Adjacent i j ∧
      (∀ l, SignedMass.Match C l (rate i j GravityFlow.calibration)) ∧
      Single.regular v ∧ GravityFlow.Lift y.2 h i j (Settling.angle GravityFlow.calibration) v ∧
      Observed y.2 v (probability y.2 h i j GravityFlow.calibration)
        GravityFlow.calibration id := by
  obtain ⟨C,⟨mem,records,matchMass⟩,_⟩ := BeatMass.fromRun r h
  have existsBeat := records
  obtain ⟨i,j,_,gap₀,_⟩ := existsBeat
  have d : Adjacent i j := Or.inl (gap₀.trans BeatMass.visible_eq)
  let H := GravityFlow.calibration
  let v := ExpandingCylinder.patch (rate i j H)
  have n : H ≠ 0 := by unfold H GravityFlow.calibration; positivity
  have pos := fun t => (GravityFlow.logistic r h d H t).1
  have lift : GravityFlow.Lift y.2 h i j (Settling.angle H) v :=
    (GravityFlow.lift_iff r h d.ne H v).mpr
      ((GravityFlow.carries_iff pos v).mpr (GravityFlow.frame r h d H))
  refine ⟨C,i,j,v,mem,records,d,fun l => (matchMass l _).mpr
    ((GravityFlow.calibrate d _).mpr GravityFlow.calibrated),
    ExpandingCylinder.regular _,lift,?_⟩
  exact (unique r h d n lift H id continuousAt_id rfl).mpr
    ⟨GravityFlow.calibrated,rfl,fun _ _ => rfl⟩

/-- Rest observations alone have a larger ambiguity. Synchronize k to
the clock H, but put no restriction on its magnitude. -/
theorem rest (r : Entailment.run S y) (h : ℝ) (d : Adjacent i j) (H : ℝ)
    (p : Point) (c : ℝ) :
    Sample y.2 H (ObserverResponse.raw (rate i j H) p 0 0) c ↔
      c = 3*H^2 * probability y.2 h i j H (p 0)^2 := by
  rw [sample_iff r]
  have e := (MetricTime.residual_eq r h d H H p).1
  change ObserverResponse.raw (rate i j H) p 0 0 + 3*H^2 = _ at e
  rw [e]
  have eq : 3*(H^2-H^2*(1-probability y.2 h i j H (p 0)^2)) =
      3*H^2*probability y.2 h i j H (p 0)^2 := by ring
  rw [eq]

/-- A separate calibration by the scalar spectrum. At a synchronized
comparison scale k = H, even one corrected rest sample is equivalent
to matching the transition rate to the distinguished scalar spectrum. -/
theorem spectrum (r : Entailment.run S y) (h : ℝ) :
    ∃ C : Single.Cov, C ∈ (y.2.1 h).scalars ∧ BeatMass.Records y.2 h C ∧
      ∀ i j : Mode, Adjacent i j → ∀ (H : ℝ) (p : Point) (l : Mode),
        Sample y.2 H (ObserverResponse.raw (rate i j H) p 0 0)
          (density (probability y.2 h i j H (p 0))) ↔ SignedMass.Match C l (rate i j H) := by
  obtain ⟨C,⟨mem,records,matchMass⟩,_⟩ := BeatMass.fromRun r h
  refine ⟨C,mem,records,?_⟩
  intro i j d H p l
  rw [rest r h d,matchMass,GravityFlow.calibrate d,density]
  have pos := (GravityFlow.logistic r h d H (p 0)).1
  constructor
  · intro e
    have zero : (H^2-1/2) * probability y.2 h i j H (p 0)^2 = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_right (pow_ne_zero 2 pos.ne'))
  intro e
  rw [e]
  ring

/-- At t=0 the probability is 1/2 for all clocks. Two nonzero clocks
therefore rule out a single rest correction depending only on q. -/
theorem no_rest_rule (r : Entailment.run S y) (h : ℝ) (d : Adjacent i j) :
    ¬ ∃ F : ℝ → ℝ, ∀ H : ℝ, H ≠ 0 → ∀ p : Point,
      Sample y.2 H (ObserverResponse.raw (rate i j H) p 0 0)
        (F (probability y.2 h i j H (p 0))) := by
  rintro ⟨F,ok⟩
  have all (H : ℝ) (n : H ≠ 0) : F (1/2) = 3*H^2/4 := by
    have a := (rest r h d H (fun _ => 0) _).mp (ok H n _)
    have q : probability y.2 h i j H 0 = 1/2 := by
      rw [GravityFlow.measured r h d,ExpandingCylinder.u,inv_pow,ExpandingCylinder.radius_sq]
      norm_num
    rw [q] at a
    linarith
  have a := all 1 one_ne_zero
  have b := all 2 (by norm_num)
  linarith

/-- Admitting the first time derivative resolves this ambiguity on all
realized observations, including stopped clocks. -/
theorem rest_rate (r : Entailment.run S y) (h : ℝ) (d : Adjacent i j)
    (H : ℝ) (p : Point) (c : ℝ) :
    let q := probability y.2 h i j H
    Sample y.2 H (ObserverResponse.raw (rate i j H) p 0 0) c ↔
      c = 3*(deriv q (p 0))^2/(4*(1-q (p 0))^2) := by
  dsimp only
  obtain ⟨_,hi,dq⟩ := GravityFlow.logistic r h d H (p 0)
  rw [rest r h d,dq.deriv]
  have pos := sub_pos.mpr hi
  apply iff_of_eq
  apply congrArg (fun x => c = x)
  field_simp
  rcases d with e|e <;> rw [rate,e] <;> ring

end
end Physics.StepSix
