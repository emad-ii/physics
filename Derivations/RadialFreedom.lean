module

public import Derivations.FamilyMass

@[expose] public section

/-! Unit-orbit tests and radial freedom of the signed insertion.
The cubic comes directly from the pre-projection response. A separate
determinant argument tests the global quartic constraint on arbitrary maps. -/
namespace Physics.RadialFreedom
noncomputable section
open Gauge (Pair Two unitPoint)
open SignedMass (V F paired)
open Pairing (Input Output)
open DoubletMap (insert Map Square Q)
open scoped Matrix Kronecker ComplexOrder
set_option maxHeartbeats 1600000

/-- The scalar factor is the squared radius of the original doublet. -/
def cubic (A : V) (z : Pair) := (Higgs.size z : ℂ) • insert A z

theorem response (A : V) (k : Fin 3) (z : Pair) :
    cubic A z = insert A (z + BeforeProjection.response k z) := by
  rw [BeforeProjection.cubic,sub_smul,one_smul,add_sub_cancel,
    ((DoubletMap.unique A _).mpr rfl).2.1]
  rfl

theorem on_unit (A : V) {z : Pair} (hz : unitPoint z) : cubic A z = insert A z := by
  rw [cubic,(BeforeProjection.unit_iff _).mp hz,Complex.ofReal_one,one_smul]

theorem on_event (A : V) (z : Pair)
    (h : EightEvent.Null (EightEvent.graph (EightEvent.chart 1 z))) : cubic A z = insert A z := by
  have e := (BeforeProjection.event determination.{0,0}.events 0 z).mp h
  rw [BeforeProjection.compression,smul_eq_zero,or_iff_left one_ne_zero,sub_eq_zero,
    Complex.ofReal_eq_one] at e
  exact on_unit A ((BeforeProjection.unit_iff _).mpr e)

theorem pole (A : V) : cubic A EightPulse.origin = A ⊗ₖ (1:Two) := by
  rw [on_unit A determination.{0,0}.tomography.points.1,DoubletMap.insert,DoubletMap.origin]

private theorem rotated {z : Pair} (hz : unitPoint z) (w : Pair) :
    Higgs.size (SpinOrbit.rotate z w) = Higgs.size w := by
  have g := DoubletMap.gram (SpinOrbit.rotate z w)
  rw [DoubletMap.composition,Matrix.conjTranspose_mul,← Matrix.mul_assoc,
    Matrix.mul_assoc _ (Q z)ᴴ,DoubletMap.gram z,(BeforeProjection.unit_iff z).mp hz,
    Complex.ofReal_one,one_smul,Matrix.mul_one,DoubletMap.gram,
    smul_left_inj (one_ne_zero : (1:Two) ≠ 0),Complex.ofReal_inj] at g
  exact g.symm

theorem spin (A : V) (z : Pair) (hz : unitPoint z) (w : Pair) :
    cubic A (SpinOrbit.rotate z w) =
      ((1 : Matrix Output Output ℂ) ⊗ₖ Q z) * cubic A w := by
  rw [cubic,cubic,rotated hz,((DoubletMap.unique A _).mpr rfl).2.2 z hz,Matrix.mul_smul]

theorem phase (A : V) (c : ℂ) (hc : c * star c = 1) (z : Pair) :
    cubic A (c • z) = cubic A z * ((1:F) ⊗ₖ Matrix.diagonal ![c,star c]) := by
  have e : Complex.normSq c = 1 := by
    rw [Complex.star_def,Complex.mul_conj,Complex.ofReal_eq_one] at hc
    exact hc
  rw [cubic,cubic,DoubletMap.phase,Matrix.smul_mul]
  simp [Higgs.size,e]

private theorem radial (c : ℝ) (z : Pair) : Higgs.size (c • z) = c^2 * Higgs.size z := by
  simp [Higgs.size,Complex.real_smul,Complex.normSq_ofReal]
  ring

theorem degree (A : V) (c : ℝ) (z : Pair) :
    cubic A (c • z) = (c:ℂ)^3 • cubic A z := by
  rw [cubic,cubic,radial,((DoubletMap.unique A _).mpr rfl).2.1,smul_smul,smul_smul]
  push_cast
  congr 1
  ring

/-- This realizes exactly the same allowed channel as the scalar family
matrix size(z) I. The charge mask alone does not test radial homogeneity. -/
theorem channel (A : V) (z : Pair) (x : Family.EvenFive) :
    let Y := (Higgs.size z:ℂ) • (1 : EightCurrent.Three)
    Yukawa.allowed Y x (DoubletFlow.weight (DoubletFlow.column x)) ∧
      cubic A z = insert (FamilyMass.change A Y) z := by
  intro Y
  refine ⟨(FamilyMass.channel Y x _).mpr (.inr rfl),?_⟩
  unfold Y
  rw [FamilyMass.change,Matrix.smul_kronecker,Matrix.one_kronecker_one,
    Matrix.mul_smul,Matrix.mul_one,DoubletMap.insert,Matrix.smul_kronecker]
  rfl

theorem diagonal {A : V} (h : Aᴴ * A = (2:ℂ) • (1:F)) (z : Pair) :
    (cubic A z)ᴴ * cubic A z = (2*(Higgs.size z:ℂ)^3) • (1:Square) := by
  rw [cubic,Matrix.conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
    Matrix.smul_mul,Matrix.mul_smul,DoubletMap.diagonal h,smul_smul,smul_smul]
  congr 1
  ring

/-- The diagonal tests would have to be constant multiples if both
nonnegative masses came from a common scalar with fixed couplings. -/
def Proportional (Y Z : Pair → Map) : Prop :=
  ∃ c : ℂ, ∀ z, (Y z)ᴴ * Y z = c • ((Z z)ᴴ * Z z)

private theorem neutral (r : ℝ) : Higgs.size (Higgs.neutral r) = r^2 := by
  simp [Higgs.size,Higgs.neutral,Complex.normSq_ofReal,pow_two]

theorem different {A : V} (h : Aᴴ * A = (2:ℂ) • (1:F)) :
    ¬ Proportional (cubic A) (insert A) := by
  rintro ⟨c,e⟩
  have f (r : ℝ) : 2*((r:ℂ)^2)^3 = c*(2*(r:ℂ)^2) := by
    have g := e (Higgs.neutral r)
    rw [diagonal h,DoubletMap.diagonal h,smul_smul,
      smul_left_inj (one_ne_zero : (1:Square) ≠ 0),neutral,Complex.ofReal_pow] at g
    exact g
  have c1 : c = 1 := by
    have e1 := f 1
    norm_num at e1
    exact e1
  have q := f 2
  norm_num [c1] at q

theorem not_extends {A : V} (h : Aᴴ * A = (2:ℂ) • (1:F)) :
    ¬ DoubletMap.Extends A (cubic A) := by
  intro e
  apply different h
  rw [(DoubletMap.unique A _).mp e]
  exact ⟨1,fun _ => (one_smul _ _).symm⟩

theorem not_homogeneous {A : V} (h : Aᴴ * A = (2:ℂ) • (1:F)) :
    ¬ (∀ c : ℝ, ∀ z, cubic A (c • z) = (c:ℂ) • cubic A z) := by
  exact fun homogeneous => not_extends h ⟨pole A,homogeneous,spin A⟩

theorem all_scalings {A : V} {Y : Pair → Map}
    (p : Y EightPulse.origin = A ⊗ₖ (1:Two))
    (g : ∀ z, unitPoint z → ∀ w, Y (SpinOrbit.rotate z w) =
      ((1 : Matrix Output Output ℂ) ⊗ₖ Q z) * Y w) :
    (∀ c : ℂ, ∀ z, Y (c • z) = Y z * ((1:F) ⊗ₖ Matrix.diagonal ![c,star c])) ↔
      Y = insert A := by
  constructor
  · intro f
    refine (DoubletMap.unique A _).mp ⟨p,?_,g⟩
    intro c z
    have e : Matrix.diagonal ![(c:ℂ),star (c:ℂ)] = (c:ℂ) • (1:Two) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    rw [← Complex.coe_smul,f,e,Matrix.kronecker_smul,Matrix.one_kronecker_one,
      Matrix.mul_smul,Matrix.mul_one]
  · rintro rfl
    exact DoubletMap.phase A

/-! The global quartic test works in any finite dimensions. -/
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β]

/-- The quartic relation proved for the original insertion, now used as a
test on an arbitrary map. -/
def EnergyLaw (Y : Pair → Matrix β α ℂ) : Prop :=
  ∀ z, ((Y z)ᴴ * Y z - (2:ℂ) • 1)^2 = (16*(BeforeProjection.energy z:ℂ)) • 1

private def second (G : Matrix α α ℂ) (s : ℝ) :=
  G + ((2*s-4 : ℝ):ℂ) • (1:Matrix α α ℂ)

private theorem factors {Y : Pair → Matrix β α ℂ} (q : EnergyLaw Y) (z : Pair) :
    let G := (Y z)ᴴ * Y z
    let s := Higgs.size z
    (G - (2*(s:ℂ)) • 1) * second G s = 0 := by
  intro G s
  have e := q z
  change (G - (2:ℂ) • 1)^2 = (16*(((s-1)^2/4:ℝ):ℂ)) • 1 at e
  rw [← sub_eq_zero] at e
  refine Eq.trans ?_ e
  rw [second,pow_two]
  simp only [sub_mul,mul_sub,mul_add,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,
    Matrix.one_mul,smul_smul]
  push_cast
  module

private theorem regular {Y : Pair → Matrix β α ℂ} (q : EnergyLaw Y) (z : Pair)
    (u : IsUnit (second ((Y z)ᴴ * Y z) (Higgs.size z))) :
    (Y z)ᴴ * Y z = (2*(Higgs.size z:ℂ)) • 1 := by
  apply sub_eq_zero.mp
  apply u.mul_right_cancel
  rw [zero_mul]
  exact factors q z

private theorem unit_case {Y : Pair → Matrix β α ℂ} (q : EnergyLaw Y) (z : Pair)
    (e : Higgs.size z = 1) : (Y z)ᴴ * Y z = (2*(Higgs.size z:ℂ)) • 1 := by
  rw [e,Complex.ofReal_one,mul_one]
  apply sub_eq_zero.mp
  apply Matrix.conjTranspose_mul_self_eq_zero.mp
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,Matrix.conjTranspose_smul,star_ofNat,
    Matrix.conjTranspose_one,← pow_two,q z]
  simp [BeforeProjection.energy,e]

private theorem large {Y : Pair → Matrix β α ℂ} (q : EnergyLaw Y) (z : Pair)
    (e : 2 < Higgs.size z) : (Y z)ᴴ * Y z = (2*(Higgs.size z:ℂ)) • 1 := by
  apply regular q
  rw [second,Complex.coe_smul]
  exact (Matrix.PosDef.posSemidef_add (Matrix.posSemidef_conjTranspose_mul_self _)
    (Matrix.PosDef.one.smul (by linarith : 0 < 2*Higgs.size z-4))).isUnit

/-- The determinant is either zero or the determinant on the standard
branch. On an interval avoiding the unit sphere these cannot meet. -/
private theorem segment {Y : Pair → Matrix β α ℂ} (q : EnergyLaw Y)
    (z : Pair) (cont : Continuous (fun t : ℝ => Y (t • z)))
    {S : Set ℝ} (conn : IsPreconnected S)
    (sep : ∀ t ∈ S, Higgs.size (t • z) ≠ 1) {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S)
    (start : (Y (a • z))ᴴ * Y (a • z) = (2*(Higgs.size (a • z):ℂ)) • 1) :
    (Y (b • z))ᴴ * Y (b • z) = (2*(Higgs.size (b • z):ℂ)) • 1 := by
  let s (t : ℝ) := Higgs.size (t • z)
  let G (t : ℝ) := (Y (t • z))ᴴ * Y (t • z)
  let d (t : ℝ) := (second (G t) (s t)).det
  let v (t : ℝ) := ((4*s t-4:ℝ):ℂ) ^ Fintype.card α
  let f (t : ℝ) := ‖d t‖ - ‖v t‖ / 2
  have cs : Continuous s := by
    simp only [s,radial]
    fun_prop
  have cg : Continuous G := cont.matrix_conjTranspose.matrix_mul cont
  have cd : Continuous d := by
    unfold d second
    apply Continuous.matrix_det
    fun_prop
  have cv : Continuous v := by
    unfold v
    fun_prop
  have cf : Continuous f := cd.norm.sub (cv.norm.div_const 2)
  have pos (t) (ht : t ∈ S) : 0 < ‖v t‖ := by
    apply norm_pos_iff.mpr
    apply pow_ne_zero
    apply Complex.ofReal_ne_zero.mpr
    have ne : s t ≠ 1 := sep t ht
    exact fun h => ne (by linarith)
  have eq (t) (h : G t = (2*(s t:ℂ)) • 1) : d t = v t := by
    unfold d second
    rw [h,← add_smul,Matrix.det_smul,Matrix.det_one,mul_one]
    unfold v
    push_cast
    congr 1
    ring
  by_contra bad
  have zero : d b = 0 := by
    by_contra ne
    exact bad (regular q _ ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr ne)))
  have lo : f b ≤ 0 := by
    rw [show f b = ‖d b‖ - ‖v b‖/2 by rfl,zero,norm_zero]
    linarith [pos b hb]
  have hi : 0 ≤ f a := by
    rw [show f a = ‖d a‖ - ‖v a‖/2 by rfl,eq a start]
    linarith [pos a ha]
  obtain ⟨t,ht,ht0⟩ := conn.intermediate_value hb ha cf.continuousOn ⟨lo,hi⟩
  change ‖d t‖ - ‖v t‖/2 = 0 at ht0
  by_cases h : d t = 0
  · rw [h,norm_zero] at ht0
    linarith [pos t ht]
  · have orig : G t = (2*(s t:ℂ)) • 1 :=
      regular q _ ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h))
    rw [eq t orig] at ht0
    linarith [pos t ht]

/-- Radial continuity, a vanishing insertion at zero and the full quartic
identity force the entire Gram. No covariance, homogeneity, preferred
direction or scalar-Gram assumption is needed. -/
theorem rigidity {Y : Pair → Matrix β α ℂ} (q : EnergyLaw Y)
    (zero : Y 0 = 0) (cont : ∀ z, Continuous (fun t : ℝ => Y (t • z))) (z : Pair) :
    (Y z)ᴴ * Y z = (2*(Higgs.size z:ℂ)) • 1 := by
  rcases lt_trichotomy (Higgs.size z) 1 with lo|eq|hi
  · have start : (Y ((0:ℝ) • z))ᴴ * Y ((0:ℝ) • z) =
        (2*(Higgs.size ((0:ℝ) • z):ℂ)) • 1 := by
      simp [zero,Higgs.size]
    have sep : ∀ t ∈ Set.Icc (0:ℝ) 1, Higgs.size (t • z) ≠ 1 := by
      intro t ht
      rw [radial]
      have hs : 0 ≤ Higgs.size z :=
        add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
      have sq : t^2 ≤ 1 := by nlinarith [ht.1,ht.2]
      exact ne_of_lt (lt_of_le_of_lt (mul_le_of_le_one_left hs sq) lo)
    simpa only [one_smul] using segment q z (cont z) isPreconnected_Icc sep
      (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) start
  · exact unit_case q z eq
  · have start := large q ((2:ℝ) • z) (by rw [radial]; linarith)
    have sep : ∀ t ∈ Set.Ici (1:ℝ), Higgs.size (t • z) ≠ 1 := by
      intro t ht
      rw [radial]
      have sq : 1 ≤ t^2 := by nlinarith [show 1 ≤ t from ht]
      exact ne_of_gt (lt_of_lt_of_le hi (le_mul_of_one_le_left (by linarith) sq))
    simpa only [one_smul] using segment q z (cont z) isPreconnected_Ici sep
      (show (2:ℝ) ∈ Set.Ici 1 from by norm_num) (Set.mem_Ici.mpr le_rfl) start

theorem energy_iff {Y : Pair → Matrix β α ℂ} (zero : Y 0 = 0)
    (cont : ∀ z, Continuous (fun t : ℝ => Y (t • z))) :
    EnergyLaw Y ↔ ∀ z, (Y z)ᴴ * Y z = (2*(Higgs.size z:ℂ)) • 1 := by
  refine ⟨fun q => rigidity q zero cont,?_⟩
  intro g z
  rw [g,← sub_smul,pow_two,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,smul_smul]
  congr 1
  unfold BeforeProjection.energy
  push_cast
  ring

theorem fails_energy {A : V} (h : Aᴴ * A = (2:ℂ) • (1:F)) :
    ¬ EnergyLaw (cubic A) := by
  intro law
  have cont (z : Pair) : Continuous (fun t : ℝ => cubic A (t • z)) := by
    simp only [degree]
    fun_prop
  have g := rigidity law (by simp [cubic,Higgs.size]) cont
  apply different h
  refine ⟨1,fun z => ?_⟩
  rw [one_smul,g,DoubletMap.diagonal h]

/-- Even without homogeneity, the central spin rotation rules out a
constant offset. -/
theorem spin_zero {Y : Pair → Map}
    (g : ∀ z, unitPoint z → ∀ w, Y (SpinOrbit.rotate z w) =
      ((1 : Matrix Output Output ℂ) ⊗ₖ Q z) * Y w) : Y 0 = 0 := by
  let m := (-1:ℝ) • EightPulse.origin
  have hm : unitPoint m := by
    rw [BeforeProjection.unit_iff,radial,
      (BeforeProjection.unit_iff _).mp determination.{0,0}.tomography.points.1]
    norm_num
  have e := g m hm 0
  rw [show SpinOrbit.rotate m 0 = 0 by simp [SpinOrbit.rotate],DoubletMap.real,
    DoubletMap.origin,Matrix.kronecker_smul,Matrix.one_kronecker_one,Matrix.smul_mul,
    Matrix.one_mul,Complex.ofReal_neg,Complex.ofReal_one,neg_one_smul] at e
  ext i j
  have k := congrArg (fun M : Map => M i j) e
  simp only [Matrix.neg_apply] at k
  change Y 0 i j = 0
  linear_combination k / 2

open Foundation.Root
universe u v
variable {L : Type u} {G : Type v} {S : Consequence L G}

/-- Both maps use the same signed contraction and agree on the full
unit orbit where the adjacent scalar record calibrates squared mass two.
The cubic is an alternative under the weaker tests only. -/
theorem underMU (mu : S.MU) :
    ∃! y, Entailment.run S y ∧ ∀ H : ℝ,
      ∃ C ∈ (y.2.1 H).scalars, VacuumScalar.adjacent C ∧
        (∀ k m, SignedMass.Match C k m ↔ m^2 = 2) ∧
        ∀ i j : Fin 3, i ≠ j →
          let A := paired i j 2
          (∀ z, unitPoint z → cubic A z = insert A z) ∧
          (∀ z, (insert A z)ᴴ * insert A z = (2*(Higgs.size z:ℂ)) • (1:Square)) ∧
          (∀ z, (cubic A z)ᴴ * cubic A z = (2*(Higgs.size z:ℂ)^3) • (1:Square)) ∧
          ¬ Proportional (cubic A) (insert A) ∧
          EnergyLaw (insert A) ∧ ¬ EnergyLaw (cubic A) ∧ ¬ DoubletMap.Extends A (cubic A) := by
  obtain ⟨y,r,unique⟩ := (determination.entailment S).determined.mp mu
  refine ⟨y,⟨r,?_⟩,fun w hw => unique w hw.1⟩
  intro H
  obtain ⟨C,⟨hc,adj,reading,_⟩,_⟩ := SignedMass.fromRun r H
  refine ⟨C,hc,adj,reading,?_⟩
  intro i j ij A
  have h : Aᴴ * A = (2:ℂ) • (1:F) := DoubletMap.actual r H ij
  exact ⟨fun _ => on_unit A,DoubletMap.diagonal h,diagonal h,different h,DoubletMap.quartic h,
    fails_energy h,not_extends h⟩

end
end Physics.RadialFreedom
