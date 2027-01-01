module

public import Derivations.Settling
public import Derivations.RotatedTransport
public import Derivations.RotatedPair
public import Derivations.ScaleRigidity
public import Mathlib.Analysis.SpecialFunctions.Arsinh
import Batteries.Tactic.OpenPrivate
import all Derivations.ExpandingCylinder
import all Derivations.StaticCylinder

@[expose] public section

/-! The transition from the positive part of a two-mode contrast to
its quadrature is computed in the CAR algebra. Use this transition
weight as squared spatial frame scale. No evolution equation for the
metric or for that weight is prescribed in the construction. -/
open private Physics.ExpandingCylinder.axis_eq from Derivations.ExpandingCylinder
open private Physics.StaticCylinder.axis_eq from Derivations.StaticCylinder

namespace Physics.GravityFlow
noncomputable section
open Foundation.Root RotatedTransport Equilibrium.Heat
open FieldTheory.Vacuum FieldTheory.Vacuum.WeylBasis FieldTheory.Vacuum.WeylOccupation
open Complex (I)
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
local notation "𝒜" => FieldAlgebra
universe u v
variable {L : Type u} {G : Type v} {S : Consequence L G}
    {y : (ℝ → Trial) × AllScales} {i j : Mode}

/-- Quadrature of the hopping contrast. -/
def turn (i j : Mode) : 𝒜 := I • (hop i j - hop j i)
def support (i j : Mode) := contrast i j * contrast i j
def positive (x : 𝒜) := (1/2:ℂ) • (x*x+x)
def signal (i j : Mode) := positive (contrast i j)
def probe (i j : Mode) := positive (turn i j)

private theorem nil (ne : i ≠ j) : hop i j * hop i j = 0 := by
  rw [hop,mul_assoc,← mul_assoc (lower j),anticomm' ne.symm,neg_mul,
    mul_assoc (star (lower i)) (lower j),square,mul_zero,neg_zero,mul_zero]

private theorem triple (ne : i ≠ j) : hop i j * hop j i * hop i j = hop i j := by
  have q : Commute (lower j) (1-Equilibrium.Heat.number i) := other ne.symm false
  have d : hop j i * hop i j = Equilibrium.Heat.number j * (1-Equilibrium.Heat.number i) := by
    rw [hop,hop,mul_assoc,← mul_assoc (lower i),eq_sub_of_add_eq (mixed i),
      ← q.eq,← mul_assoc]
    rfl
  have a : lower j * Equilibrium.Heat.number j = lower j := by
    rw [Equilibrium.Heat.number,← mul_assoc,eq_sub_of_add_eq (mixed j),sub_mul,one_mul,
      Equilibrium.Heat.number,mul_assoc,square,mul_zero,sub_zero]
  rw [mul_assoc,d,← mul_assoc,hop,mul_assoc _ _ (Equilibrium.Heat.number j),a,mul_assoc,q.eq,← mul_assoc,mul_sub,mul_one]
  have z : star (lower i) * star (lower i) = 0 := by
    simpa only [star_mul,star_zero] using congrArg star (square i)
  rw [Equilibrium.Heat.number,← mul_assoc,z,zero_mul,sub_zero]

private theorem left (ne : i ≠ j) : support i j * hop i j = hop i j := by
  simp only [support,contrast,add_mul,mul_add,nil ne,nil ne.symm,add_zero,zero_add,triple ne]
  rw [mul_assoc,nil ne,mul_zero,zero_add]

private theorem reverse (i j : Mode) : support j i = support i j := by
  rw [support,support,contrast,contrast,add_comm]

private theorem squares (ne : i ≠ j) : turn i j * turn i j = support i j := by
  rw [turn,smul_mul_assoc,mul_smul_comm,smul_smul,Complex.I_mul_I,neg_smul,one_smul]
  simp only [support,contrast,add_mul,mul_add,sub_mul,mul_sub,nil ne,nil ne.symm]
  abel

private theorem anti (ne : i ≠ j) :
    turn i j * contrast i j = -(contrast i j * turn i j) := by
  simp only [turn,contrast,smul_mul_assoc,mul_smul_comm,add_mul,mul_add,sub_mul,mul_sub,
    nil ne,nil ne.symm]
  module

private theorem acts (ne : i ≠ j) : support i j * contrast i j = contrast i j ∧
    support i j * turn i j = turn i j := by
  have b := left ne.symm
  rw [reverse] at b
  simp only [contrast,turn,mul_add,mul_smul_comm,mul_sub,left ne,b,and_self]

private theorem proj {x : 𝒜} (h : x*x*x = x) (s : star x = x) :
    IsStarProjection (positive x) := by
  rw [isStarProjection_iff']
  constructor
  · rw [positive,smul_mul_assoc,mul_smul_comm,add_mul,mul_add,mul_add,← mul_assoc,h,
      ← mul_assoc,h]
    module
  simp [positive,s]

theorem projections (ne : i ≠ j) : IsStarProjection (signal i j) ∧
    IsStarProjection (probe i j) ∧ IsStarProjection (support i j) := by
  have x : star (contrast i j) = contrast i j := by simp [contrast,hop,add_comm]
  have z : star (turn i j) = turn i j := by
    simp [turn,hop,star_smul]
    module
  refine ⟨proj (acts ne).1 x,proj (by rw [squares ne,(acts ne).2]) z,?_⟩
  rw [isStarProjection_iff']
  constructor
  · change support i j * (contrast i j * contrast i j) = _
    rw [← mul_assoc,(acts ne).1]
    rfl
  simp [support,x]

theorem detected (ne : i ≠ j) : probe i j ≠ 0 := by
  have e : probe i j * contrast i j + contrast i j * probe i j = contrast i j := by
    have right : contrast i j * support i j = contrast i j := by
      rw [support,← mul_assoc]; exact (acts ne).1
    rw [probe,positive,squares ne,smul_mul_assoc,add_mul,mul_smul_comm,mul_add,
      (acts ne).1,right,anti ne]
    module
  intro z
  rw [z,zero_mul,mul_zero,add_zero] at e
  exact distinct ne e.symm

private theorem compress (ne : i ≠ j) :
    probe i j * contrast i j * probe i j = 0 ∧
    probe i j * turn i j * probe i j = probe i j ∧
    probe i j * support i j * probe i j = probe i j := by
  have l : probe i j * turn i j = probe i j := by
    rw [probe,positive,smul_mul_assoc,add_mul,squares ne,(acts ne).2,add_comm]
  have r : turn i j * probe i j = probe i j := by
    rw [probe,positive,mul_smul_comm,mul_add,← mul_assoc,squares ne,(acts ne).2,add_comm]
  have p := (isStarProjection_iff'.mp (projections ne).2.1).1
  refine ⟨?_,by rw [l,p],by rw [← squares ne,← mul_assoc,l,l,p]⟩
  have k := congrArg (fun x => probe i j * x * probe i j) (anti ne)
  rw [← mul_assoc (probe i j),l,mul_neg,neg_mul,← mul_assoc (probe i j),mul_assoc _ (turn i j),r] at k
  exact (smul_eq_zero.mp (show (2:ℂ) • (probe i j * contrast i j * probe i j) = 0 by
    rw [two_smul,← neg_eq_iff_add_eq_zero]; exact k.symm)).resolve_left two_ne_zero

theorem orbit (r : Entailment.run S y) (h t : ℝ) (i j : Mode) :
    (y.2.2 h).flow t (contrast i j) =
      (Real.cos (delta i j*t):ℂ) • contrast i j - (Real.sin (delta i j*t):ℂ) • turn i j := by
  rw [coherent r]
  simp only [contrast,turn,Evolution.phase,Complex.exp_ofReal_mul_I,Real.cos_neg,Real.sin_neg,
    mul_neg,neg_neg,mul_comm t (delta i j)]
  simp only [Complex.ofReal_neg]
  module

theorem fixed (r : Entailment.run S y) (h t : ℝ) (ne : i ≠ j) :
    (y.2.2 h).flow t (support i j) = support i j := by
  change (y.2.2 h).flow t (contrast i j * contrast i j) = _
  rw [map_mul,orbit r,sub_mul,mul_sub,mul_sub]
  simp only [smul_mul_assoc,mul_smul_comm,smul_smul,anti ne,squares ne,show contrast i j * contrast i j = support i j from rfl]
  have e := congrArg Complex.ofReal (Real.sin_sq_add_cos_sq (delta i j*t))
  push_cast at e
  conv => rhs; rw [← one_smul ℂ (support i j),← e]
  module

/-- The weight is defined entirely by the two operators and the given
automorphism, independently of the clock, geometry and any state. -/
def read (z : AllScales) (h : ℝ) (i j : Mode) (B : 𝒜) (θ : ℝ) :=
  ‖probe i j * (z.2 h).flow θ B * probe i j‖ / ‖probe i j‖

theorem sandwich (r : Entailment.run S y) (h θ : ℝ) (ne : i ≠ j) :
    probe i j * (y.2.2 h).flow θ (signal i j) * probe i j =
      (((1 - Real.sin (delta i j*θ))/2:ℝ):ℂ) • probe i j := by
  obtain ⟨a,b,c⟩ := compress ne
  change probe i j * (y.2.2 h).flow θ ((1/2:ℂ) • (support i j + contrast i j)) * probe i j = _
  rw [map_smul,map_add,fixed r h θ ne,orbit r,mul_smul_comm,smul_mul_assoc,mul_add,add_mul,c,
    mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,a,mul_smul_comm,smul_mul_assoc,b,smul_zero]
  push_cast
  module

theorem weight (r : Entailment.run S y) (h θ : ℝ) (ne : i ≠ j) :
    read y.2 h i j (signal i j) θ = (1 - Real.sin (delta i j*θ))/2 := by
  have p : 0 ≤ (1-Real.sin (delta i j*θ))/2 := by linarith [Real.sin_le_one (delta i j*θ)]
  rw [read,sandwich r h θ ne,norm_smul,Complex.norm_real,Real.norm_of_nonneg p,
    mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr (detected ne))]

theorem static (r : Entailment.run S y) (h θ : ℝ) (ne : i ≠ j) :
    read y.2 h i j (support i j) θ = 1 := by
  rw [read,fixed r h θ ne,(compress ne).2.2,div_self (norm_ne_zero_iff.mpr (detected ne))]

/-- At a unit beat the quadrature is the initial velocity up to orientation. -/
theorem velocity (r : Entailment.run S y) (h : ℝ) (i j : Mode) :
    HasDerivAt (fun t => (y.2.2 h).flow t (contrast i j))
      ((-delta i j) • turn i j) 0 := by
  simp only [orbit r,Complex.coe_smul]
  have d := (hasDerivAt_id' (0:ℝ)).const_mul (delta i j)
  simpa [Pi.sub_def] using! (d.cos.smul_const (contrast i j)).sub (d.sin.smul_const (turn i j))

def Adjacent (i j : Mode) := delta i j = 1 ∨ delta i j = -1
def rate (i j : Mode) (H : ℝ) := 2*(delta i j*H)
def probability (z : AllScales) (h : ℝ) (i j : Mode) (H t : ℝ) :=
  read z h i j (signal i j) (Settling.angle H t)

theorem Adjacent.ne (d : Adjacent i j) : i ≠ j := by
  intro e
  simp [Adjacent,e,RotatedTransport.delta] at d

theorem calibrate (d : Adjacent i j) (H : ℝ) : rate i j H ^ 2 = 2 ↔ H^2 = 1/2 := by
  rcases d with e | e <;> rw [rate,e] <;> constructor <;> intro c <;> linarith

private theorem odds (x : ℝ) :
    (1-Real.sinh x * (Real.cosh x)⁻¹)/2 = (1+Real.exp (2*x))⁻¹ := by
  rw [Real.sinh_eq,Real.cosh_eq,two_mul,Real.exp_add,Real.exp_neg]
  have p := Real.exp_pos x
  field_simp
  ring

theorem measured (r : Entailment.run S y) (h : ℝ) (d : Adjacent i j) (H t : ℝ) :
    probability y.2 h i j H t = ExpandingCylinder.u (rate i j H) t ^ 2 := by
  rw [probability,weight r h _ d.ne,ExpandingCylinder.u,inv_pow,ExpandingCylinder.radius_sq,
    rate,mul_assoc 2,← odds]
  rcases d with e | e <;> simp [e,(Settling.clock H t).2]

theorem logistic (r : Entailment.run S y) (h : ℝ) (d : Adjacent i j) (H t : ℝ) :
    let q := probability y.2 h i j H
    0 < q t ∧ q t < 1 ∧ HasDerivAt q (-rate i j H * q t * (1-q t)) t := by
  have f : probability y.2 h i j H = (ExpandingCylinder.u (rate i j H)) ^ 2 :=
    funext (measured r h d H)
  dsimp only
  rw [f]
  simp only [Pi.pow_apply]
  refine ⟨pow_pos (ExpandingCylinder.upos _ _) _,sub_pos.mp (ExpandingCylinder.gap _ _),?_⟩
  convert (ExpandingCylinder.du (rate i j H) t).pow 2 using 1
  unfold ExpandingCylinder.h
  ring

theorem opposite (r : Entailment.run S y) (h : ℝ) (ne : i ≠ j) (H t : ℝ) :
    probability y.2 h i j H t + probability y.2 h j i H t = 1 := by
  have e : delta j i = -delta i j := by unfold RotatedTransport.delta; ring
  rw [probability,probability,weight r h _ ne,weight r h _ ne.symm,e,neg_mul,Real.sin_neg]
  ring

/-- The norm definition agrees with conditioning against every linear
state for which the denominator is nonzero. -/
theorem conditional (r : Entailment.run S y) (h θ : ℝ) (ne : i ≠ j)
    (f : 𝒜 →ₗ[ℂ] ℂ) (n : f (probe i j) ≠ 0) :
    f (probe i j * (y.2.2 h).flow θ (signal i j) * probe i j) / f (probe i j) =
      read y.2 h i j (signal i j) θ := by
  rw [sandwich r h θ ne,map_smul,smul_eq_mul,mul_div_cancel_right₀ _ n,weight r h θ ne]

theorem intrinsic (r : Entailment.run S y) (h : ℝ) (d : Adjacent i j) :
    probe i j = positive ((-delta i j) •
      deriv (fun t => (y.2.2 h).flow t (contrast i j)) 0) := by
  rw [(velocity r h i j).deriv,smul_smul]
  rcases d with e|e <;> simp [e,probe]

open FieldTheory.Cartan FieldTheory.Cartan.Contractions FieldTheory.Cartan.FieldVacuum

/-- The conditional weight is the spatial cometric ratio. The temporal
axis remains the proper-time axis and each spatial direction is preserved. -/
def Projects (q : ℝ → ℝ) (v : Single.Patch) : Prop :=
  v.U = Set.univ ∧ v.Γ = levi v.E ∧ ∀ p k,
    axis v.E k p = (if k = 0 then (1:ℝ) else Real.sqrt (q (p 0))) •
      axis StaticCylinder.E k p

theorem unique {q : ℝ → ℝ} {v w : Single.Patch} (a : Projects q v) (b : Projects q w) :
    v = w := by
  have E : v.E = w.E := by
    funext p
    apply ContinuousLinearEquiv.ext
    funext x
    have e : x = ∑ k, x k • (Pi.single k 1 : Point) := by
      funext i
      simp [Finset.sum_apply,Pi.single_apply]
    have eq (k : Idx) : v.E p (Pi.single k 1) = w.E p (Pi.single k 1) :=
      (a.2.2 p k).trans (b.2.2 p k).symm
    rw [e,map_sum,map_sum]
    simp only [map_smul,eq]
  have G := a.2.1.trans ((congrArg levi E).trans b.2.1.symm)
  have U := a.1.trans b.1.symm
  cases v; cases w; congr

theorem frame (r : Entailment.run S y) (h : ℝ) (d : Adjacent i j) (H : ℝ) :
    Projects (probability y.2 h i j H) (ExpandingCylinder.patch (rate i j H)) := by
  refine ⟨rfl,rfl,fun p k => ?_⟩
  simp only [ExpandingCylinder.patch,Physics.ExpandingCylinder.axis_eq,Physics.StaticCylinder.axis_eq,
    measured r h d,Real.sqrt_sq (ExpandingCylinder.upos _ _).le,ExpandingCylinder.scale,
    StaticCylinder.scale,ExpandingCylinder.w,smul_smul]
  split <;> simp

def stress (q : ℝ → ℝ) (p : Point) (a b : Idx) :=
  q (p 0)^2 * StaticCylinder.total p a b

theorem source (r : Entailment.run S y) (h : ℝ) (d : Adjacent i j) (H : ℝ) :
    stress (probability y.2 h i j H) = ExpandingCylinder.total (rate i j H) := by
  funext p a b
  rw [stress,measured r h d,ExpandingCylinder.scale_stress,← pow_mul]

/-- Vary the proper-clock parameter, cosmological coefficient and source
normalization independently, starting from the projected frame alone. -/
theorem compatible (r : Entailment.run S y) (h : ℝ) (d : Adjacent i j)
    {H : ℝ} (moving : H ≠ 0) {v : Single.Patch} (lift : Projects (probability y.2 h i j H) v)
    (Λ κ : ℝ) :
    (∀ p a b, Gravity.einsteinTensor v Λ p a b = κ * stress (probability y.2 h i j H) p a b) ↔
      H^2 = 1/2 ∧ Λ^2 = 1/2 ∧ κ = 1 := by
  have n : rate i j H ≠ 0 := by rcases d with e|e <;> simp [rate,e,moving]
  rw [unique lift (frame r h d H),source r h d H,ExpandingCylinder.rigidity _ _ _ n,calibrate d]

theorem settled (r : Entailment.run S y) (h : ℝ) (ne : i ≠ j) (H Λ κ : ℝ) :
    let q := fun t => read y.2 h i j (support i j) (Settling.angle H t)
    Projects q StaticCylinder.patch ∧
      ((∀ p a b, Gravity.einsteinTensor StaticCylinder.patch Λ p a b =
        κ * stress q p a b) ↔ Λ^2 = 1/2 ∧ κ = 1) := by
  dsimp only
  constructor
  · refine ⟨rfl,rfl,fun p k => ?_⟩
    simp [static r h _ ne,StaticCylinder.patch]
  simp only [stress,static r h _ ne,one_pow,one_mul]
  exact ⟨fun f => (StaticCylinder.compatible 0 Λ κ).mp (f 0),
    fun e p => (StaticCylinder.compatible p Λ κ).mpr e⟩

private theorem base (r : Entailment.run S y) : Consequences y.2 := by
  rw [((determination.entailment S).complete y |>.mp r).2]
  exact determination.{0,0}.direct.physics _ ((determination.{0,0}.direct.answer _).mpr rfl)

/-- At each time the coefficient is hidden from the currents. It is a scaled sum of the same two
complementary embeddings of the five modes. -/
def hidden (q : ℝ → ℝ) (p : Point) :=
  EightCurrent.K ((-(q (p 0):ℂ)^2/4) • (1:EightCurrent.Three))

theorem generators (r : Entailment.run S y) {v : Gauge.Pair} (hv : Gauge.unitPoint v)
    (q : ℝ → ℝ) (p : Point) :
    hidden q p = ((q (p 0):ℂ)^2/8) • (SpinOrbit.generator v + SpinOrbit.generator (Affine.mate v)) := by
  rw [SpinOrbit.opposite (base r).gauge hv]
  change EightCurrent.invisibleMap _ = _ • EightCurrent.invisibleMap _
  rw [← map_smul,smul_smul]
  congr 2
  ring

def covariant (T : Stress.Form) : Stress.Form := fun a b => if a = 0 then -T a b else T a b

theorem invisible (r : Entailment.run S y) (q : ℝ → ℝ) (p : Point) (θ : ℝ) (x : FrameBoost.S) :
    EventMoments.ReadsAt (hidden q p) θ x (covariant (stress q p)) := by
  have d := determination.{u,v}.eightCurrent
  have b : covariant (stress q p) = fun i j =>
      if i = j then (if i = 0 then 3 else 1)*q (p 0)^2/2 else 0 := by
    funext i j
    rw [covariant,stress,StaticCylinder.total,SpinOrbit.isotropic (StaticCylinder.unit p),
      Cylinder.components]
    split_ifs <;> ring
  rw [EventMoments.reads_iff (base r).affine d,b]
  let T : Stress.Form := fun i j =>
    if i = j then (if i = 0 then 3 else 1)*q (p 0)^2/2 else 0
  have k : hidden q p = EightCurrent.K (Stress.encode T) := by
    unfold hidden
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Stress.encode,T,Stress.spatial,Stress.flow,Stress.cross,Matrix.one_apply] <;> ring
  rw [k]
  apply Stress.decode d T
  · intro i j
    simp only [T]
    by_cases e : i = j
    · rw [e]
    simp [e,Ne.symm e]
  norm_num [T]
  ring

open scoped Matrix
abbrev Spatial := Matrix (Fin 3) (Fin 3) ℝ

/-- The columns are the three magnetic two-forms, written in the dual
basis of oriented spatial planes. A frame with columns F acts on each
of those columns by adj(F), the transpose of its cofactor matrix. -/
def triad (p : Point) : Spatial := (SpinOrbit.B (StaticCylinder.spinor p) : Spatial)ᵀ

theorem recover {q : ℝ} (pos : 0 < q) (p : Point) (F : Spatial) :
    0 < F.det ∧ F.adjugate * triad p = q • triad p ↔ F = Real.sqrt q • (1:Spatial) := by
  constructor
  · rintro ⟨orient,carry⟩
    have unit : triad p * (triad p)ᵀ = 1 := by
      ext i j
      rw [Matrix.one_apply]
      exact SpinOrbit.complete (StaticCylinder.unit p) i j
    have e : F.adjugate = q • (1:Spatial) := by
      have a := congrArg (fun M : Spatial => M * (triad p)ᵀ) carry
      change F.adjugate * triad p * (triad p)ᵀ = (q • triad p) * (triad p)ᵀ at a
      rwa [Matrix.mul_assoc,unit,Matrix.mul_one,Matrix.smul_mul,unit] at a
    let s := q⁻¹ * F.det
    have h : F = s • (1:Spatial) := by
      have k := F.mul_adjugate
      rw [e,Matrix.mul_smul,Matrix.mul_one] at k
      unfold s
      rw [mul_smul,← k,inv_smul_smul₀ pos.ne']
    have a : s^2 = q := by
      rw [h,Matrix.adjugate_smul,Matrix.adjugate_one] at e
      exact (smul_left_inj (one_ne_zero : (1:Spatial) ≠ 0)).mp e
    rw [← a,Real.sqrt_sq (mul_pos (inv_pos.mpr pos) orient).le]
    exact h
  rintro rfl
  rw [Matrix.det_smul,Matrix.det_one,Matrix.adjugate_smul,Matrix.adjugate_one,
    Matrix.smul_mul,Matrix.one_mul]
  norm_num [Real.sq_sqrt pos.le]
  positivity

/-- Time is held fixed. The spatial lift is initially an arbitrary
oriented frame at each event. Only its effect on two-forms is specified. -/
def Carries (q : ℝ → ℝ) (v : Single.Patch) : Prop :=
  v.U = Set.univ ∧ v.Γ = levi v.E ∧ ∀ p, axis v.E 0 p = axis StaticCylinder.E 0 p ∧
    ∃ F : Spatial, 0 < F.det ∧ F.adjugate * triad p = q (p 0) • triad p ∧
      ∀ i : Fin 3, axis v.E i.succ p =
        ∑ j : Fin 3, F j i • axis StaticCylinder.E j.succ p

theorem carries_iff {q : ℝ → ℝ} (pos : ∀ t, 0 < q t) (v : Single.Patch) :
    Carries q v ↔ Projects q v := by
  constructor
  · rintro ⟨u,g,h⟩
    refine ⟨u,g,fun p k => ?_⟩
    obtain ⟨a,F,s,b,f⟩ := h p
    have e := (recover (pos _) p F).mp ⟨s,b⟩
    cases k using Fin.cases with
    | zero => simpa using a
    | succ i => simp [f,e,Matrix.one_apply]
  rintro ⟨u,g,h⟩
  refine ⟨u,g,fun p => ⟨by simpa using h p 0,?_⟩⟩
  let F := Real.sqrt (q (p 0)) • (1:Spatial)
  obtain ⟨s,b⟩ := (recover (pos (p 0)) p F).mpr rfl
  exact ⟨F,s,b,fun i => by simp [h,F,Matrix.one_apply]⟩

private theorem large (r : Entailment.run S y) (n : delta i j ≠ 0) (d : ¬ Adjacent i j) :
    1 < |delta i j| := by
  obtain ⟨a,ha,_⟩ := (base r).spectrum i
  obtain ⟨b,hb,_⟩ := (base r).spectrum j
  have e : delta i j = (b:ℝ)-a := by
    rw [RotatedTransport.delta,gap,gap,hb,ha]; ring
  have ne : b ≠ a := by intro k; apply n; rw [e,k,sub_self]
  have f : b ≠ a+1 := by
    intro k
    apply d
    left
    rw [e,k]
    push_cast
    ring
  have g : a ≠ b+1 := by
    intro k
    apply d
    right
    rw [e,k]
    push_cast
    ring
  rw [e,lt_abs]
  rcases (show a+1 < b ∨ b+1 < a by omega) with h|h
  · left; linarith [show (a:ℝ)+1 < b by exact_mod_cast h]
  right; linarith [show (b:ℝ)+1 < a by exact_mod_cast h]

/-- A larger beat reaches a zero of the transition at a finite proper time. -/
theorem selects (r : Entailment.run S y) (h : ℝ) {H : ℝ} (hn : H ≠ 0)
    (n : delta i j ≠ 0) : (∀ t, 0 < probability y.2 h i j H t) ↔ Adjacent i j := by
  refine ⟨fun ok => ?_,fun d t => (logistic r h d H t).1⟩
  by_contra d
  have e := large r n d
  let θ := (Real.pi/2)/delta i j
  have s : |θ| < Real.pi/2 := by
    unfold θ
    rw [abs_div,abs_of_pos (by positivity : (0:ℝ) < Real.pi/2)]
    exact div_lt_self (by positivity) e
  let t := Real.arsinh (Real.tan θ)/H
  have a : Settling.angle H t = θ := by
    rw [Settling.angle,show H*t = _ from mul_div_cancel₀ _ hn,Real.sinh_arsinh]
    exact Real.arctan_tan (abs_lt.mp s).1 (abs_lt.mp s).2
  have ne : i ≠ j := by intro k; apply n; rw [k,RotatedTransport.delta,sub_self]
  have k := ok t
  rw [probability,weight r h _ ne,a,show delta i j * θ = _ from mul_div_cancel₀ _ n,
    Real.sin_pi_div_two] at k
  norm_num at k

/-- The same lifted fields whose numerical components compress the
CAR operators generate the full stress. -/
def field (q : ℝ → ℝ) (p : Point) (a : Fin 3) := q (p 0) • SpinOrbit.B (StaticCylinder.spinor p) a

theorem reading (r : Entailment.run S y) (h : ℝ) (ne : i ≠ j) (H : ℝ) (p : Point) (a k : Fin 3) :
    probe i j * (y.2.2 h).flow (Settling.angle H (p 0))
      ((triad p k a : ℂ) • signal i j) * probe i j =
      (field (probability y.2 h i j H) p a k : ℂ) • probe i j := by
  rw [map_smul,mul_smul_comm,smul_mul_assoc,sandwich r h _ ne,smul_smul,
    field,probability,weight r h _ ne,Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,mul_comm]
  rfl

theorem total (q : ℝ → ℝ) (p : Point) (a b : Idx) :
    ∑ k, SpinOrbit.stress (field q p k) a b = stress q p a b := by
  simp only [field,ExpandingCylinder.dilate,stress,StaticCylinder.total,Finset.mul_sum]

theorem Carries.positive {z : AllScales} {h H : ℝ} {v : Single.Patch}
    (c : Carries (probability z h i j H) v) (t : ℝ) :
    0 < probability z h i j H t := by
  have nq : 0 ≤ probability z h i j H t := div_nonneg (norm_nonneg _) (norm_nonneg _)
  rcases nq.eq_or_lt with a|a
  · obtain ⟨F,o,e,_⟩ := (c.2.2 (fun _ => t)).2
    have k : triad (fun _ => t) * (triad (fun _ => t))ᵀ = 1 := by
      ext i j
      rw [Matrix.one_apply]
      exact SpinOrbit.complete (StaticCylinder.unit _) i j
    have b := congrArg (fun M : Spatial => M * (triad (fun _ => t))ᵀ) e
    simp only [← a,zero_smul,Matrix.zero_mul,Matrix.mul_assoc,k,Matrix.mul_one] at b
    have z := congrArg Matrix.det b
    rw [Matrix.det_adjugate,Matrix.det_zero] at z
    exact False.elim ((pow_ne_zero _ o.ne') z)
  exact a

/-- Among nonstationary beats, having a global oriented spatial lift
forces adjacency. For those beats the lift exists and is unique. -/
theorem lifts_iff (r : Entailment.run S y) (h : ℝ) {H : ℝ} (hn : H ≠ 0)
    (n : delta i j ≠ 0) :
    (∃! v, Carries (probability y.2 h i j H) v) ↔ Adjacent i j := by
  constructor
  · rintro ⟨v,c,_⟩
    apply (selects r h hn n).mp
    exact c.positive
  intro d
  have p := (selects r h hn n).mpr d
  exact ⟨_,(carries_iff p _).mpr (frame r h d H),
    fun w k => unique ((carries_iff p w).mp k) (frame r h d H)⟩

open FieldTheory.Cartan.RawRestrictions FieldTheory.Cartan.FourDimensions
open FieldTheory.Cartan.ProperEquivariance

def calibration := Real.sqrt (1/2)

theorem calibrated : calibration ^ 2 = 1/2 := Real.sq_sqrt (by norm_num)

/-- The fields in the mixed Einstein equation, the same stress recovered from first moments of
coefficients hidden from the currents, and the original response before contraction. -/
def Response (q : ℝ → ℝ) : Prop :=
  (∃! v, Carries q v) ∧ ∀ v, Carries q v →
    Single.regular v ∧
    (∀ p a b, Gravity.einsteinTensor v calibration p a b =
      ∑ k, SpinOrbit.stress (field q p k) a b) ∧
    (∀ p θ x, EventMoments.ReadsAt (hidden q p) θ x
      (covariant (Gravity.einsteinTensor v calibration p))) ∧
    ∀ (B : RawBiv) (V : RawVec), Admissible calibration B V → Gravity.gain V ≠ 0 ∧
      ∀ p, originalVolumes B V (torsion v.E v.Γ p) (curvature v.E v.Γ p) =
        (0,fun a b => Gravity.gain V * stress q p a b)

theorem response (r : Entailment.run S y) {q : ℝ → ℝ} (pos : ∀ t, 0 < q t)
    {v : Single.Patch} (lift : Projects q v) (reg : Single.regular v)
    (matchG : ∀ p a b, Gravity.einsteinTensor v calibration p a b = stress q p a b) :
    Response q := by
  refine ⟨⟨v,(carries_iff pos v).mpr lift,
    fun w k => unique ((carries_iff pos w).mp k) lift⟩,?_⟩
  intro w h
  rw [unique ((carries_iff pos w).mp h) lift]
  refine ⟨reg,fun p a b => (matchG p a b).trans (total q p a b).symm,?_,?_⟩
  · intro p θ x
    rw [show Gravity.einsteinTensor v calibration p = stress q p from
      funext fun a => funext (matchG p a)]
    exact invisible r q p θ x
  intro B V ad
  obtain ⟨n,k⟩ := Gravity.sourced_iff ad reg (stress q)
  exact ⟨n,fun p => k.mpr ⟨fun _ _ => congrFun lift.2.1 _,fun x _ => matchG x⟩ p
    (by rw [lift.1]; trivial)⟩

/-- Exact classification of the nonzero hopping channels. -/
theorem response_iff (r : Entailment.run S y) (h : ℝ) {H : ℝ} (hn : H ≠ 0)
    (n : delta i j ≠ 0) :
    Response (probability y.2 h i j H) ↔ Adjacent i j ∧ H^2 = 1/2 := by
  constructor
  · intro e
    have d := (lifts_iff r h hn n).mp e.1
    have pos := (selects r h hn n).mpr d
    obtain ⟨v,f,_⟩ := e.1
    have g := (e.2 v f).2.1
    exact ⟨d,((compatible r h d hn ((carries_iff pos v).mp f) calibration 1).mp
      (fun p a b => by rw [g,total,one_mul])).1⟩
  rintro ⟨d,k⟩
  apply response r ((selects r h hn n).mpr d) (frame r h d H) (ExpandingCylinder.regular _)
  rw [source r h d H]
  exact fun p => (ExpandingCylinder.rate_iff _ p).mpr ((calibrate d H).mpr k)

theorem stationary (r : Entailment.run S y) (h : ℝ) (ne : i ≠ j) (H : ℝ) :
    Response (fun t => read y.2 h i j (support i j) (Settling.angle H t)) := by
  have a := settled r h ne H calibration 1
  apply response r (fun t => by rw [static r h _ ne]; norm_num) a.1 StaticCylinder.regular
  simpa only [one_mul] using a.2.mpr ⟨calibrated,rfl⟩

private theorem half : ¬ Response (fun _ => 1/2) := by
  intro e
  have u (t : ℝ) : ExpandingCylinder.u 0 t ^ 2 = 1/2 := by
    rw [ExpandingCylinder.u,inv_pow,ExpandingCylinder.radius_sq]
    norm_num
  have f : Projects (fun _ => 1/2) (ExpandingCylinder.patch 0) := by
    refine ⟨rfl,rfl,fun p k => ?_⟩
    rw [← u (p 0),Real.sqrt_sq (ExpandingCylinder.upos _ _).le]
    simp only [ExpandingCylinder.patch,Physics.ExpandingCylinder.axis_eq,Physics.StaticCylinder.axis_eq,
      ExpandingCylinder.scale,StaticCylinder.scale,ExpandingCylinder.w,smul_smul]
    split <;> simp
  have k := (e.2 _ ((carries_iff (fun _ => by norm_num) _).mpr f)).2.1
  have m : ExpandingCylinder.matchesGeometry 0 0 := by
    intro a b
    rw [show Real.sqrt (1/2) = calibration by rfl,k,total,stress,
      ExpandingCylinder.scale_stress,← u ((0 : Point) 0),← pow_mul]
  have n := (ExpandingCylinder.rate_iff 0 0).mp m
  norm_num at n

theorem classification (r : Entailment.run S y) (h : ℝ) (ne : i ≠ j) (H : ℝ) :
    Response (probability y.2 h i j H) ↔ Adjacent i j ∧ H^2 = 1/2 := by
  by_cases n : H = 0 ∨ delta i j = 0
  · have e : probability y.2 h i j H = fun _ => 1/2 := by
      funext t
      rw [probability,weight r h _ ne]
      rcases n with z|z <;> simp [Settling.angle,z]
    rw [e]
    exact iff_of_false half (fun a => n.elim
      (fun z => by have k := a.2; rw [z] at k; norm_num at k)
      (fun z => by have k := a.1; simp [Adjacent,z] at k))
  exact response_iff r h (not_or.mp n).1 (not_or.mp n).2

/-- Both signs and the stationary event occur inside one determination.
The same two reference modes simultaneously record every scalar shell. -/
theorem fromRun (r : Entailment.run S y) (h : ℝ) :
    ∃ C : Single.Cov, C ∈ (y.2.1 h).scalars ∧ VacuumScalar.adjacent C ∧
      ∃ i j : Mode, delta i j = BeatMass.visible ∧
      IsStarProjection (signal i j) ∧ IsStarProjection (probe i j) ∧
      probe i j = positive (-deriv (fun t => (y.2.2 h).flow t (contrast i j)) 0) ∧
      (∀ k, SignedMass.Match C k (rate i j calibration) ∧
        SignedMass.Match C k (rate j i calibration)) ∧
      (∀ m : BeatSpectrum.ScalarMode, ∃ l : Mode, delta i l = 2*(m.1:ℝ)+3 ∧
        ∀ t : ℝ, 0 ≤ t → BeatMass.read y.2 h i l j t =
          Equilibrium.Round.decay (FieldTheory.Scalar.RoundBasis.eigenvalue m + 2) t) ∧
      Response (probability y.2 h i j calibration) ∧
      Response (probability y.2 h j i calibration) ∧
      (∀ t, probability y.2 h i j calibration t + probability y.2 h j i calibration t = 1) ∧
      Response (fun t => read y.2 h i j (support i j) (Settling.angle calibration t)) := by
  obtain ⟨C,⟨hc,records,eq⟩,_⟩ := BeatMass.fromRun r h
  have adj := (BeatMass.adjacent r h C).mp records
  obtain ⟨i,j,l,d,all⟩ := records
  have f : delta i j = 1 := d.trans BeatMass.visible_eq
  have a : Adjacent i j := Or.inl f
  have b : Adjacent j i :=
    Or.inr ((show delta j i = -delta i j by unfold RotatedTransport.delta; ring).trans
      (congrArg Neg.neg f))
  obtain ⟨s,p,_⟩ := projections a.ne
  refine ⟨C,hc,adj,i,j,d,s,p,?_,fun k =>
    ⟨(eq k _).mpr ((calibrate a _).mpr calibrated),
      (eq k _).mpr ((calibrate b _).mpr calibrated)⟩,?_,
    (classification r h a.ne _).mpr ⟨a,calibrated⟩,
    (classification r h b.ne _).mpr ⟨b,calibrated⟩,opposite r h a.ne calibration,
    stationary r h a.ne calibration⟩
  · simpa [f] using intrinsic r h a
  intro m
  refine ⟨l m,(all m).1,fun t ht => ?_⟩
  have g := BeatMass.rate r h (m := m) (all m).1 (show 0 < delta i j by rw [f]; norm_num) ht
  rw [BeatMass.read,g.limUnder_eq,f]
  norm_num

/-- Direct lift of the three operator-valued two-forms. There is no scalar
weight in this definition. The columns of F are the spatial axes. -/
def Lift (z : AllScales) (h : ℝ) (i j : Mode) (η : ℝ → ℝ) (v : Single.Patch) :=
  v.U = Set.univ ∧ v.Γ = levi v.E ∧ ∀ p, axis v.E 0 p = axis StaticCylinder.E 0 p ∧
    ∃ F : Spatial, 0 < F.det ∧
      (∀ a k, (((F.adjugate * triad p) k a:ℝ):ℂ) • probe i j =
        probe i j * (z.2 h).flow (η (p 0)) ((triad p k a:ℂ) • signal i j) * probe i j) ∧
      ∀ a : Fin 3, axis v.E a.succ p =
        ∑ b : Fin 3, F b a • axis StaticCylinder.E b.succ p

theorem lift_iff (r : Entailment.run S y) (h : ℝ) (ne : i ≠ j) (H : ℝ) (v : Single.Patch) :
    Lift y.2 h i j (Settling.angle H) v ↔ Carries (probability y.2 h i j H) v := by
  have e (p : Point) (F : Spatial) :
      (∀ a k, (((F.adjugate * triad p) k a:ℝ):ℂ) • probe i j =
        probe i j * (y.2.2 h).flow (Settling.angle H (p 0))
          ((triad p k a:ℂ) • signal i j) * probe i j) ↔
        F.adjugate * triad p = probability y.2 h i j H (p 0) • triad p := by
    simp only [reading r h ne,smul_left_inj (detected ne),Complex.ofReal_inj]
    exact ⟨fun f => Matrix.ext (fun k a => f a k),fun f a k => congrArg (fun M => M k a) f⟩
  simp only [Lift,Carries,e]

/-- The same classification directly on the operator lift, for every
clock obeying the central free-fall identity. -/
theorem operators (r : Entailment.run S y) (h : ℝ) (ne : i ≠ j) (H : ℝ) (η : ℝ → ℝ)
    (start : η 0 = 0) (clock : ∀ t, HasDerivAt η (H * Real.cos (η t)) t) :
    ((∃! v, Lift y.2 h i j η v) ∧
      ∀ v, Lift y.2 h i j η v → Single.regular v ∧ ∀ p a b, Gravity.einsteinTensor v calibration p a b =
        ∑ k, SpinOrbit.stress (field (probability y.2 h i j H) p k) a b) ↔
      Adjacent i j ∧ H^2 = 1/2 := by
  rw [(Settling.proper H η).mp ⟨start,clock⟩]
  simp only [ExistsUnique,lift_iff r h ne]
  constructor
  · rintro ⟨⟨v,c,_⟩,f⟩
    have eq (p a b) := ((f v c).2 p a b).trans (total _ _ _ _)
    have pos := c.positive
    have g := (carries_iff pos v).mp c
    have reg := (f v c).1
    exact (classification r h ne H).mp (response r pos g reg eq)
  intro e
  have g := (classification r h ne H).mpr e
  exact ⟨g.1,fun v c => ⟨(g.2 v c).1,(g.2 v c).2.1⟩⟩

end
end Physics.GravityFlow
