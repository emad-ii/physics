module

public import Derivations.RadialFreedom

@[expose] public section

/-! Two species can reproduce the full scalar energy primitive on average
while their individual Gram matrices scale differently. -/
namespace Physics.TraceFreedom
noncomputable section
open Gauge (Pair unitPoint)
open SignedMass (V F paired)
open DoubletMap (insert Map Square)
open scoped Matrix Kronecker
set_option maxHeartbeats 1500000

/-- Squared norm s of the doublet. Clearing denominators before taking
square roots avoids a singular expression at the zero doublet. -/
def D (s : ℝ) := 16+32*s+17*s^2
def P (b : Bool) (s : ℝ) := if b then 8+34*s+23*s^2 else 24+34*s+7*s^2
def G (b : Bool) (s : ℝ) := 2*s*(P b s/D s)

private theorem dp {s : ℝ} (h : 0 ≤ s) : 0 < D s := by unfold D; positivity
private theorem pp (b : Bool) {s : ℝ} (h : 0 ≤ s) : 0 < P b s := by
  unfold P
  split <;> positivity

theorem positive (b : Bool) {s : ℝ} (h : 0 < s) : 0 < G b s :=
  mul_pos (by positivity) (div_pos (pp b h.le) (dp h.le))

theorem endpoints (b : Bool) : G b 0 = 0 ∧ G b 1 = 2 := by
  cases b <;> norm_num [G,P,D]

/-- A rotation of the centered two-component Gram readings. -/
theorem rotation (b : Bool) {s : ℝ} (h : 0 ≤ s) :
    let t := s/(4*(1+s))
    G b s = 2*(1+(s-1)*((1-t^2)+(if b then 2*t else -2*t))/(1+t^2)) := by
  intro t
  have dn := (dp h).ne'
  have en : 1+t^2 ≠ 0 := by positivity
  unfold G
  field_simp
  unfold t D P
  cases b <;> simp only [Bool.false_eq_true,↓reduceIte] <;> field_simp <;> ring

theorem average {s : ℝ} (h : 0 ≤ s) :
    ((G true s-2)^2/16 + (G false s-2)^2/16)/2 = (s-1)^2/4 := by
  have dn := (dp h).ne'
  unfold G
  field_simp
  norm_num [P,D]
  ring

theorem difference {s : ℝ} (h : 0 ≤ s) :
    G true s - G false s = 32*s*(s^2-1)/D s := by
  have dn := (dp h).ne'
  unfold G
  field_simp
  norm_num [P]
  ring

theorem slopes : HasDerivAt (G true) (158/65) 1 ∧ HasDerivAt (G false) (94/65) 1 := by
  have h := hasDerivAt_id' (1:ℝ)
  have d := ((h.const_mul 32).const_add 16).add ((h.pow 2).const_mul 17)
  have a := ((h.const_mul 34).const_add 8).add ((h.pow 2).const_mul 23)
  have b := ((h.const_mul 34).const_add 24).add ((h.pow 2).const_mul 7)
  have ne : D 1 ≠ 0 := (dp zero_le_one).ne'
  constructor
  · refine ((h.const_mul 2).mul (a.div d ne)).congr_deriv ?_
    norm_num
  · refine ((h.const_mul 2).mul (b.div d ne)).congr_deriv ?_
    norm_num

private theorem nonneg (z : Pair) : 0 ≤ Higgs.size z :=
  add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)

def primitive (z : Pair) :=
  ((G true (Higgs.size z)-2)^2/16 + (G false (Higgs.size z)-2)^2/16)/2

theorem exact_energy : primitive = BeforeProjection.energy :=
  funext fun z => average (nonneg z)

theorem exact_response (k : Fin 3) (z w : Pair) :
    HasDerivAt (fun t : ℝ => primitive (z + t • w))
      (Higgs.pairing (BeforeProjection.response k z) w) 0 := by
  rw [exact_energy]
  exact BeforeProjection.differential k z w

def weight (b : Bool) (s : ℝ) := Real.sqrt (P b s / D s)
def sector (A : V) (b : Bool) (z : Pair) : Map :=
  (weight b (Higgs.size z):ℂ) • insert A z

theorem weight_pos (b : Bool) {s : ℝ} (h : 0 ≤ s) : 0 < weight b s :=
  Real.sqrt_pos.mpr (div_pos (pp b h) (dp h))

theorem on_unit (A : V) (b : Bool) {z : Pair} (h : unitPoint z) :
    sector A b z = insert A z := by
  have e : weight b 1 = 1 := by cases b <;> norm_num [weight,P,D]
  rw [sector,(BeforeProjection.unit_iff _).mp h,e,Complex.ofReal_one,one_smul]

theorem at_zero (A : V) (b : Bool) : sector A b 0 = 0 := by
  have e := ((DoubletMap.unique A _).mpr rfl).2.1 0 EightPulse.origin
  rw [zero_smul,Complex.ofReal_zero,zero_smul] at e
  rw [sector,e,smul_zero]

theorem rays (A : V) (b : Bool) (z : Pair) :
    Continuous (fun t : ℝ => sector A b (t • z)) := by
  have cs : Continuous (fun t : ℝ => Higgs.size (t • z)) := by
    have e (t : ℝ) : Higgs.size (t • z) = t^2 * Higgs.size z := by
      simp [Higgs.size,Complex.real_smul,Complex.normSq_ofReal]
      ring
    simp_rw [e]
    fun_prop
  have cd : Continuous (fun t : ℝ => D (Higgs.size (t • z))) := by unfold D; fun_prop
  have cp : Continuous (fun t : ℝ => P b (Higgs.size (t • z))) := by
    cases b <;> simp [P] <;> fun_prop
  have cw := (cp.div cd (fun t => (dp (nonneg (t • z))).ne')).sqrt
  simp only [sector,((DoubletMap.unique A _).mpr rfl).2.1]
  exact (Complex.continuous_ofReal.comp cw).smul (Complex.continuous_ofReal.smul continuous_const)

theorem spin (A : V) (b : Bool) (z : Pair) (h : unitPoint z) (w : Pair) :
    sector A b (SpinOrbit.rotate z w) =
      ((1 : Matrix Pairing.Output Pairing.Output ℂ) ⊗ₖ DoubletMap.Q z) * sector A b w := by
  have g := DoubletMap.gram (SpinOrbit.rotate z w)
  rw [DoubletMap.composition,Matrix.conjTranspose_mul,← Matrix.mul_assoc,
    Matrix.mul_assoc _ (DoubletMap.Q z)ᴴ,DoubletMap.gram z,(BeforeProjection.unit_iff z).mp h,
    Complex.ofReal_one,one_smul,Matrix.mul_one,DoubletMap.gram,
    smul_left_inj (one_ne_zero : (1:Gauge.Two) ≠ 0),Complex.ofReal_inj] at g
  rw [sector,sector,← g,((DoubletMap.unique A _).mpr rfl).2.2 z h,Matrix.mul_smul]

theorem phase (A : V) (b : Bool) (c : ℂ) (hc : c * star c = 1) (z : Pair) :
    sector A b (c • z) = sector A b z * ((1:F) ⊗ₖ Matrix.diagonal ![c,star c]) := by
  have e : Complex.normSq c = 1 := by
    rw [Complex.star_def,Complex.mul_conj,Complex.ofReal_eq_one] at hc
    exact hc
  rw [sector,sector,DoubletMap.phase,Matrix.smul_mul]
  simp [Higgs.size,e]

variable {A : V} (h : Aᴴ * A = (2:ℂ) • (1:F))
include h

theorem diagonal (b : Bool) (z : Pair) :
    (sector A b z)ᴴ * sector A b z = (G b (Higgs.size z):ℂ) • (1:Square) := by
  rw [sector,Matrix.conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
    Matrix.smul_mul,Matrix.mul_smul,DoubletMap.diagonal h,smul_smul,smul_smul]
  congr 1
  have e : weight b (Higgs.size z) ^ 2 = P b (Higgs.size z) / D (Higgs.size z) :=
    Real.sq_sqrt (div_pos (pp b (nonneg z)) (dp (nonneg z))).le
  rw [G,← e]
  push_cast
  ring

/-- The full averaged matrix identity implies the normalized trace test. -/
theorem matrix_average (z : Pair) :
    ((sector A true z)ᴴ * sector A true z - (2:ℂ) • 1)^2 +
      ((sector A false z)ᴴ * sector A false z - (2:ℂ) • 1)^2 =
      (32*(BeforeProjection.energy z:ℂ)) • 1 := by
  rw [diagonal h,diagonal h,← sub_smul,← sub_smul,pow_two,pow_two,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.one_mul,smul_smul,smul_smul,← add_smul]
  congr 1
  rw [← exact_energy]
  unfold primitive
  push_cast
  ring

theorem different : ¬ RadialFreedom.Proportional (sector A true) (sector A false) := by
  rintro ⟨c,e⟩
  have eq (r : ℝ) : (G true (r^2):ℂ) = c*(G false (r^2):ℂ) := by
    have g := e (Higgs.neutral r)
    have n : Higgs.size (Higgs.neutral r) = r^2 := by
      simp [Higgs.size,Higgs.neutral,Complex.normSq_ofReal,pow_two]
    rw [diagonal h,diagonal h,smul_smul,smul_left_inj (one_ne_zero : (1:Square) ≠ 0),n] at g
    exact g
  have one : c = 1 := by simpa [(endpoints true).2,(endpoints false).2] using eq 1
  have d := eq 2
  norm_num [one,G,P,D] at d

theorem trace_average (z : Pair) :
    ((((sector A true z)ᴴ * sector A true z - (2:ℂ) • 1)^2).trace +
      (((sector A false z)ᴴ * sector A false z - (2:ℂ) • 1)^2).trace) / (2*16*30) =
      (BeforeProjection.energy z:ℂ) := by
  rw [← Matrix.trace_add,matrix_average h,Matrix.trace_smul,Matrix.trace_one]
  norm_num [Pairing.Input]
  ring

theorem fails_individual (b : Bool) : ¬ RadialFreedom.EnergyLaw (sector A b) := by
  intro q
  have e := RadialFreedom.rigidity q (at_zero A b) (rays A b) (Higgs.neutral 2)
  rw [diagonal h,smul_left_inj (one_ne_zero : (1:Square) ≠ 0)] at e
  cases b <;> norm_num [G,P,D,Higgs.size,Higgs.neutral,Complex.normSq_ofReal] at e

omit h in
theorem fromRun {L T : Type*} {S : Foundation.Root.Consequence L T}
    {y : (ℝ → Trial) × AllScales} (r : Entailment.run S y) (H : ℝ)
    {i j : Fin 3} (ne : i ≠ j) :
    let A := paired i j 2
    (∀ z, ((sector A true z)ᴴ * sector A true z - (2:ℂ) • 1)^2 +
      ((sector A false z)ᴴ * sector A false z - (2:ℂ) • 1)^2 =
      (32*(BeforeProjection.energy z:ℂ)) • 1) ∧
    (∀ b, ¬ RadialFreedom.EnergyLaw (sector A b)) ∧
    ¬ RadialFreedom.Proportional (sector A true) (sector A false) := by
  have a := DoubletMap.actual r H ne
  exact ⟨matrix_average a,fails_individual a,different a⟩

end
end Physics.TraceFreedom
