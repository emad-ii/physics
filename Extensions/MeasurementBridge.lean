/-
Measurement and subsequent inference in the cascade
Run after building Cascade and Solution with
    lake env lean -DwarningAsError=true Extensions/MeasurementBridge.lean

Class theorem
  DetectorClass.class_iff fixes the detector before quantifying over
  systems. DetectorClass.everyRun and DetectorClass.everyModel cover
  arbitrary accepted runs and public models. DetectorClass.implements_iff
  gives the classification directly in terms of two-register readings.
  DetectorClass.atJudgment restricts it to any individual judgment.

Measurement theorem
  MeasurementBridge.fromInference derives one run from MU alone. At every
  nonzero H a single original solution works also for the consequence
  systems of the two-register experiments. The latter are defined by
  support of record weights. Their exact transition formula is proved.

Free dynamics
  Autonomous.afterAnyHistory uses the 4π period, in field-flow time.
  Free.conditional checks repeated occupations. Free.noCopy rules out
  recording a different eigenmode by waiting for a blank mode to fill.
  Swap.exactRecord uses the sum and difference of two modes separated
  by a unit gap. Their occupations swap at π without a pulse. This
  transfers the occupation and does not preserve both initial readings.

Controlled experiment
  Meter.control uses three modes per write, including the shared signal.
  Meter.turn derives the coupling from the branch's exponential pulse.
  Meter.instrument compresses that pulse on a prepared blank register.
  Meter.cut computes the effect of the subsequent signal drive.
  Meter.prediction proves the conditional weight using two actual
  register projections with positive preparation weight. Meter.preserves
  checks that the drive and the second write leave the first record intact.
  Meter.threeSettings gives the logical consequences for 0, π and π/2.
  The drive parameter θ is a pulse strength. The waiting time t between
  drive and second readout is a separate field-flow parameter.
  Signal.calibrated and Signal.twoReadings predict ensemble mean changes
  for the five-mode protocol already defined in the branch.

Scope
  The detector, its initial blank sector, and any driving pulses specify
  the experiment. They are constructed within the recovered algebra.
  No uniqueness or spontaneous occurrence of this protocol is assumed.
  The inference convention warrants a claim when every continuation
  of positive conditional weight satisfies it. Arbitrary sentences of
  an unrelated or unlabelled consequence system are not assigned readings.
  The weights are algebraic state evaluations, without a sampling axiom.
-/
import Cascade
import Solution

namespace MeasurementBridge.Autonomous
noncomputable section
open Equilibrium.Heat FieldTheory.Vacuum FieldTheory.Vacuum.WeylOccupation
open FieldTheory.Vacuum.FieldEvolution
open Real (pi)
local notation "A" => FieldAlgebra
universe u v
variable {L : Type u} {G : Type v} {S : Palomar.Consequence L G} {y : Physics.Entries.Pair}

/-- No change in the experiment is allowed in this timing comparison.
The preparation K and the later effect E can include other field modes.
No independence of the observed system and the register is required. -/
def delayed (y : Physics.Entries.Pair) (H : ℝ) (K E : A) (t : ℝ) :=
  star K * (y.2.2 H).flow t E * K

theorem recurrence (r : Physics.Recovery.run S.stock y) (H : ℝ) (K E : A) (t : ℝ) :
    delayed y H K E (t+4*pi) = delayed y H K E t := by
  rw [((Physics.Recovery.complete S.stock y).mp r).2]
  unfold delayed
  rw [Physics.physical.period H t]

theorem fullTurn (r : Physics.Recovery.run S.stock y) (H : ℝ) (E : A) :
    (y.2.2 H).flow (4*pi) E = E := by
  rw [((Physics.Recovery.complete S.stock y).mp r).2]
  have a := Physics.physical.period H 0
  rw [zero_add] at a
  rw [a]
  change fieldEvolution 0 E = E
  apply (fieldEvolution 0).injective
  change fieldEvolution 0 (fieldEvolution 0 E) = fieldEvolution 0 E
  rw [← fieldEvolution_add,zero_add]

/-- Any recorded event P with P K = K recurs after a free period.
In particular K can be P times any earlier history operator. -/
theorem repeatEvent (r : Physics.Recovery.run S.stock y) (H : ℝ)
    {P K : A} (registered : P*K=K) :
    delayed y H K P (4*pi) = star K * K ∧ delayed y H K (1-P) (4*pi) = 0 := by
  rw [delayed,delayed,fullTurn r,fullTurn r,mul_assoc,mul_assoc _ (1-P),
    sub_mul,one_mul,registered,sub_self,mul_zero]
  exact ⟨rfl,rfl⟩

theorem afterAnyHistory (r : Physics.Recovery.run S.stock y) (H : ℝ)
    {P : A} (p : IsStarProjection P) (B : A) :
    delayed y H (P*B) P (4*pi) = star (P*B) * (P*B) ∧
    delayed y H (P*B) (1-P) (4*pi) = 0 :=
  repeatEvent r H (by rw [← mul_assoc,p.isIdempotentElem.eq])

end
end MeasurementBridge.Autonomous

namespace MeasurementBridge.Free
noncomputable section
open Equilibrium.Heat FieldTheory.Vacuum FieldTheory.Vacuum.WeylBasis
open FieldTheory.Vacuum.WeylOccupation
universe u v
variable {L : Type u} {G : Type v} {S : Palomar.Consequence L G} {y : Physics.Entries.Pair}
variable (r : Physics.Recovery.run S.stock y) (H : ℝ)
include r

/-- The eigenfrequencies of the adjoint and lowering operator cancel. -/
theorem number_fixed (t : ℝ) (i : Mode) :
    (y.2.2 H).flow t (number i) = number i := by
  rw [((Physics.Recovery.complete S.stock y).mp r).2]
  change FieldEvolution.fieldEvolution t (star (lower i) * lower i) = star (lower i) * lower i
  have e := spectral_mul (spectral_star (lower_spectrum i)) (lower_spectrum i) t
  simpa only [neg_add_cancel,mul_zero,neg_zero,Complex.ofReal_zero,zero_mul,
    Complex.exp_zero,one_smul,Evolution.phase] using e

theorem click_fixed (t : ℝ) (i : Mode) (v : Bool) :
    (y.2.2 H).flow t (click i v) = click i v := by
  cases v <;> simp [click,number_fixed r H t i]

variable {ι : Type*}

private theorem event_fixed (t : ℝ) (e : ι ↪ Mode) (x : ι → Bool) (l : List ι) :
    (y.2.2 H).flow t (event e x l) = event e x l := by
  induction l with
  | nil => simp [event]
  | cons _ _ ih => rw [event,map_mul,ih,click_fixed r]

variable [Fintype ι]

theorem block_fixed (t : ℝ) (e : ι ↪ Mode) (x : ι → Bool) :
    (y.2.2 H).flow t (block e x) = block e x :=
  event_fixed r H t e x _

/-- The two projections commute, with zero product on a mismatch.
This statement is independent of any choice of state or update rule. -/
theorem repeat_read [DecidableEq ι] (s t : ℝ) (e : ι ↪ Mode) (x z : ι → Bool) :
    (y.2.2 H).flow s (block e x) * (y.2.2 H).flow t (block e z) =
      if x = z then block e x else 0 := by
  rw [block_fixed r,block_fixed r]
  split
  · subst z
    exact (block_proj e x).isIdempotentElem.eq
  · exact Equilibrium.Heat.disjoint _ (by assumption)

/-- With the thermal state, every possible first word has positive
weight. The classical conditional ratio of the commuting events is exact. -/
theorem conditional [DecidableEq ι] (b : Temp) (s t : ℝ) (e : ι ↪ Mode) (x z : ι → Bool) :
    let φ := (y.2.2 H).family b
    let α := (y.2.2 H).flow
    0 < (φ (α s (block e x))).re ∧
      (φ (α s (block e x) * α t (block e z))).re / (φ (α s (block e x))).re =
        if x = z then (1 : ℝ) else 0 := by
  have pos : 0 < table ((y.2.2 H).family b) e x := by
    rw [((Physics.Recovery.complete S.stock y).mp r).2]
    exact (table_facts e b).positive.1 x
  dsimp only
  rw [repeat_read r,block_fixed r]
  refine ⟨pos,?_⟩
  split
  · exact div_self pos.ne'
  · simp

/-- A source in state 1 and a distinct occupation pointer in state 0
give a nonzero joint event. Under the undriven flow the pointer stays 0. -/
theorem noCopy (t : ℝ) {i j : Mode} (hij : i ≠ j) :
    ∃ P : FieldAlgebra, IsStarProjection P ∧ P ≠ 0 ∧
      P * number i = P ∧ P * number j = 0 ∧ P * (y.2.2 H).flow t (number j) = 0 := by
  let e : Bool ↪ Mode :=
    ⟨fun b => if b then i else j, by
      intro b c h
      cases b <;> cases c <;> simp [hij, Ne.symm hij] at h ⊢⟩
  have full : block e id * number i = block e id :=
    spectral_event e id (i := true) (Finset.nodup_toList _) (by simp)
  have empty : block e id * number j = 0 :=
    spectral_event e id (i := false) (Finset.nodup_toList _) (by simp)
  exact ⟨_,block_proj e id,block_nonzero e id,full,empty,by rw [number_fixed r,empty]⟩

end
end MeasurementBridge.Free

namespace MeasurementBridge.Swap
noncomputable section
open FieldTheory.Vacuum FieldTheory.Vacuum.WeylBasis FieldTheory.Vacuum.WeylOccupation
open FieldTheory.Vacuum.FieldEvolution Equilibrium.Heat
open Real (pi)
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 1200000
local notation "A" => FieldAlgebra

/-- Two modes of the free field, fixed independently of the record. -/
def mode (n : ℕ) : Mode := (Physics.Frequency.attained n).choose

theorem band (n : ℕ) : gap (mode n) = (n:ℝ)+3/2 := by
  unfold gap
  rw [show omega (mode n) = -((n:ℝ)+3/2) from (Physics.Frequency.attained n).choose_spec]
  rw [abs_neg,abs_of_nonneg (by positivity)]

private theorem different : mode 0 ≠ mode 1 := by
  intro h
  have q := congrArg gap h
  norm_num [band] at q

/-- The unnormalized sum and difference modes. -/
def sumMode := lower (mode 0) + lower (mode 1)
def diffMode := lower (mode 0) - lower (mode 1)

def occ (x : A) : A := (1/2:ℂ) • (star x * x)

def signal : A := occ sumMode
def pointer : A := occ diffMode

private theorem occ_proj {x : A} (nil : x*x = 0)
    (car : x * star x + star x * x = 1+1) : IsStarProjection (occ x) := by
  have h : x * (star x * x) = x + x := by
    rw [← mul_assoc, eq_sub_of_add_eq car, sub_mul, add_mul, one_mul,
      mul_assoc (star x), nil, mul_zero, sub_zero]
  rw [isStarProjection_iff']
  constructor
  · rw [occ,smul_mul_assoc,mul_smul_comm,mul_assoc (star x) x, h, mul_add]
    module
  · simp [occ]

theorem signal_proj : IsStarProjection signal := by
  apply occ_proj
  · rw [sumMode,add_mul,mul_add,mul_add,square,square,anticomm (mode 0) (mode 1)]
    abel
  · simp only [sumMode,star_add,add_mul,mul_add,
      anticomm' different,anticomm' different.symm,eq_sub_of_add_eq (mixed (mode 0)),
      eq_sub_of_add_eq (mixed (mode 1))]
    unfold number
    abel

theorem pointer_proj : IsStarProjection pointer := by
  apply occ_proj
  · rw [diffMode,sub_mul,mul_sub,mul_sub,square,square,anticomm (mode 0) (mode 1)]
    abel
  · simp only [diffMode,star_sub,sub_mul,mul_sub,
      anticomm' different,anticomm' different.symm,eq_sub_of_add_eq (mixed (mode 0)),
      eq_sub_of_add_eq (mixed (mode 1))]
    unfold number
    abel

theorem compatible : Commute signal pointer := by
  have anti : sumMode * diffMode = -(diffMode * sumMode) := by
    simp only [sumMode,diffMode,add_mul,sub_mul,mul_add,mul_sub,square]
    abel
  have dual : sumMode * star diffMode = -(star diffMode * sumMode) := by
    simp only [sumMode,diffMode,star_sub,sub_mul,add_mul,mul_sub,mul_add,
      anticomm' different,anticomm' different.symm,eq_sub_of_add_eq (mixed (mode 0)),
      eq_sub_of_add_eq (mixed (mode 1))]
    unfold number
    abel
  have c : sumMode * pointer = pointer * sumMode := by
    rw [pointer,occ,mul_smul_comm,smul_mul_assoc,← mul_assoc,dual,neg_mul,mul_assoc,
      anti,mul_neg,neg_neg,← mul_assoc]
  have d : star sumMode * pointer = pointer * star sumMode := by
    simpa only [star_mul,pointer_proj.isSelfAdjoint.star_eq] using congrArg star c.symm
  change signal * pointer = pointer * signal
  rw [signal,occ,smul_mul_assoc,mul_smul_comm,mul_assoc,c,← mul_assoc,d,mul_assoc]

private theorem phase_shift :
    Evolution.phase (gap (mode 1)) pi = -Evolution.phase (gap (mode 0)) pi := by
  rw [band,band,Evolution.phase,Evolution.phase]
  have e : -(pi * ((1:ℕ) + 3/2)) = -(pi * ((0:ℕ) + 3/2)) + -pi := by push_cast; ring
  rw [e,Complex.ofReal_add,add_mul,Complex.exp_add,Complex.ofReal_neg pi,
    neg_mul (pi:ℂ),Complex.exp_neg ((pi:ℂ)*Complex.I),Complex.exp_pi_mul_I]
  simp

private theorem occ_phase (r : ℝ) (x : A) :
    occ (Evolution.phase r pi • x) = occ x := by
  have k : star (Evolution.phase r pi) * Evolution.phase r pi = 1 := by
    rw [Single.star_phase, Evolution.phase, Evolution.phase, ← Complex.exp_add, ← add_mul,
      ← Complex.ofReal_add]
    simp
  rw [occ,star_smul,smul_mul_assoc,mul_smul_comm,smul_smul (star (Evolution.phase r pi)),k,one_smul]
  rfl

theorem transfer : fieldEvolution pi pointer = signal ∧ fieldEvolution pi signal = pointer := by
  have first : fieldEvolution pi diffMode = Evolution.phase (gap (mode 0)) pi • sumMode := by
    rw [diffMode,map_sub,lower_spectrum _ _,lower_spectrum _ _,phase_shift,neg_smul,sub_neg_eq_add,
      sumMode,smul_add]
  have second : fieldEvolution pi sumMode = Evolution.phase (gap (mode 0)) pi • diffMode := by
    rw [sumMode,map_add,lower_spectrum _ _,lower_spectrum _ _,phase_shift,neg_smul,← sub_eq_add_neg,
      diffMode,smul_sub]
  constructor
  · rw [pointer,occ,map_smul,map_mul,map_star,first]
    exact occ_phase _ _
  · rw [signal,occ,map_smul,map_mul,map_star,second]
    exact occ_phase _ _

/-- Both readouts may be checked in the same algebra at the same time. -/
theorem total : signal + pointer = number (mode 0) + number (mode 1) := by
  simp only [signal,pointer,occ,sumMode,diffMode,star_add,star_sub,add_mul,
    sub_mul,mul_add,mul_sub,number]
  module

theorem joint : signal * pointer = number (mode 0) * number (mode 1) := by
  have c : Commute (number (mode 0)) (number (mode 1)) :=
    event_comm (number_proj _) true (other different.symm true)
  have h := congrArg (fun x : A => x * x - x) total
  simp only [add_mul,mul_add,signal_proj.isIdempotentElem.eq,
    pointer_proj.isIdempotentElem.eq, (number_proj _).isIdempotentElem.eq,
    ← compatible.eq, ← c.eq] at h
  apply smul_right_injective A (two_ne_zero : (2:ℂ) ≠ 0)
  simp only [two_smul]
  calc
    _ = signal * signal + signal * pointer + (signal * pointer + pointer * pointer) -
          (signal + pointer) := by
            rw [signal_proj.isIdempotentElem.eq,pointer_proj.isIdempotentElem.eq]; abel
    _ = _ := by
      rw [signal_proj.isIdempotentElem.eq,pointer_proj.isIdempotentElem.eq,h]
      abel

def reading (X : A) (v : Bool) : A := if v then X else 1-X

theorem read_proj {X : A} (p : IsStarProjection X) (v : Bool) :
    IsStarProjection (reading X v) := by
  cases v
  · exact p.one_sub
  · exact p

theorem recorded (v : Bool) : fieldEvolution pi (reading pointer v) = reading signal v := by
  cases v <;> simp [reading,transfer.1]

theorem joint_read (v w : Bool) :
    reading signal v * fieldEvolution pi (reading pointer w) =
      if v = w then reading signal v else 0 := by
  rw [recorded]
  by_cases eq : v = w
  · subst w
    exact ((read_proj signal_proj _).isIdempotentElem.eq).trans (ite_eq_left rfl).symm
  · cases v <;> cases w <;> simp [reading,mul_sub,sub_mul,signal_proj.isIdempotentElem.eq] at eq ⊢

universe u v
variable {L : Type u} {G : Type v} {S : Palomar.Consequence L G} {y : Physics.Entries.Pair}

theorem fromRun (r : Physics.Recovery.run S.stock y) (H : ℝ) (v w : Bool) :
    (y.2.2 H).flow pi (reading pointer w) = reading signal w ∧
    reading signal v * (y.2.2 H).flow pi (reading pointer w) =
      if v = w then reading signal v else 0 := by
  rw [((Physics.Recovery.complete S.stock y).mp r).2]
  exact ⟨recorded w,joint_read v w⟩

/-- The apparatus consists of the second rotated mode, prepared empty.
A positive weight in the actual thermal state makes preparation possible
for either value of the input. -/
def prepared (v : Bool) : A := reading signal v * (1-pointer)

theorem prepared_proj (v : Bool) : IsStarProjection (prepared v) := by
  apply (read_proj signal_proj v).mul pointer_proj.one_sub
  cases v
  · exact (Commute.one_right _).sub_right ((Commute.one_left _).sub_left compatible)
  · exact (Commute.one_right _).sub_right compatible

theorem available (b : Temp) (v : Bool) : 0 < (state b.val (prepared v)).re := by
  have t := congrArg (state b.val) total
  rw [map_add,map_add,occupation,occupation] at t
  have eq := fixed b.property pi pointer
  rw [transfer.1] at eq
  have a := congrArg Complex.re eq
  have u := congrArg Complex.re t
  simp only [Complex.add_re,Complex.ofReal_re] at u
  have m : state b.val (signal * pointer) =
      (fermi b.val (mode 1) : ℂ) * (fermi b.val (mode 0) : ℂ) := by
    rw [joint, split b.val (mode 1) (number (mode 0)) (other different.symm true).eq,occupation]
  have h (n : ℕ) : 0 < 1 - fermi b.val (mode n) := by
    rw [sub_pos,fermi]
    exact (div_lt_one (by positivity)).mpr (by linarith [Real.exp_pos (b.val * gap (mode n))])
  cases v
  · simp only [prepared,reading,Bool.false_eq_true,ite_false,sub_mul,mul_sub,one_mul,mul_one,
      map_sub,(spec b.val).1,m,Complex.sub_re, Complex.one_re,Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul]
    linarith [mul_pos (h 0) (h 1)]
  · simp only [prepared,reading,ite_true,mul_sub,mul_one,map_sub,m,Complex.sub_re,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im, zero_mul]
    linarith [mul_pos (fermi_pos b.val (mode 0)) (h 1),
      mul_pos (fermi_pos b.val (mode 1)) (h 0)]

theorem exactRecord (r : Physics.Recovery.run S.stock y) (H : ℝ) (b : Temp) (v w : Bool) :
    0 < ((y.2.2 H).family b (prepared v)).re ∧
    (y.2.2 H).family b (prepared v * (y.2.2 H).flow pi (reading pointer w) * prepared v) =
      if v = w then (y.2.2 H).family b (prepared v) else 0 := by
  constructor
  · rw [((Physics.Recovery.complete S.stock y).mp r).2]
    exact available b v
  · have c : Commute (reading signal v) (1-pointer) := by
      cases v
      · exact (Commute.one_right _).sub_right ((Commute.one_left _).sub_left compatible)
      · exact (Commute.one_right _).sub_right compatible
    have h : prepared v * (y.2.2 H).flow pi (reading pointer w) =
        if v = w then prepared v else 0 := by
      conv => lhs; lhs; unfold prepared; rw [c.eq]
      rw [mul_assoc,(fromRun r H v w).2]
      split
      · exact c.eq.symm
      · rw [mul_zero]
    rw [h]
    split
    · rw [(prepared_proj v).isIdempotentElem.eq]
    · rw [zero_mul,map_zero]

end
end MeasurementBridge.Swap

namespace MeasurementBridge.Meter
noncomputable section
open Equilibrium.Heat FieldTheory.Vacuum FieldTheory.Vacuum.WeylBasis
open FieldTheory.Vacuum.WeylOccupation NormedSpace
open Complex (I)
open Real (pi)
local notation "A" => FieldAlgebra

/-- A product of two distinct mode quadratures, multiplied by i,
is an even, self-adjoint involution. One mode is a pointer and the
other is auxiliary. Everything here lives in the recovered algebra. -/
def X (i : Mode) : A := lower i + star (lower i)
def F (i j : Mode) : A := I • (X i * X j)
variable {i j k l : Mode}

theorem Xstar (i : Mode) : star (X i) = X i := by simp [X,add_comm]

theorem Xsq (i : Mode) : X i * X i = 1 := by
  have a : star (lower i) * star (lower i) = 0 := by
    simpa using congrArg star (square i)
  unfold X
  rw [add_mul,mul_add,mul_add,square,a,zero_add,add_zero]
  exact mixed i

theorem anti {i j : Mode} (h : i ≠ j) : X i * X j = -(X j * X i) := by
  have a : star (lower i) * star (lower j) = -(star (lower j) * star (lower i)) := by
    simpa using congrArg star (anticomm j i)
  have b : star (lower i) * lower j = -(lower j * star (lower i)) :=
    (neg_eq_iff_eq_neg.mp (anticomm' h.symm).symm)
  unfold X
  simp only [mul_add,add_mul,anticomm i j,anticomm' h,a,b]
  abel

theorem Xother (h : i ≠ j) : Commute (X i) (number j) := by
  have c : Commute (lower i) (number j) := other h true
  have d := c.star_star
  rw [(number_proj j).isSelfAdjoint.star_eq] at d
  exact c.add_left d

theorem Xhere (i : Mode) : X i * number i = (1-number i) * X i := by
  have l : lower i * number i = lower i := by
    rw [number,← mul_assoc,eq_sub_of_add_eq (mixed i),sub_mul,one_mul,number,
      mul_assoc,square,mul_zero,sub_zero]
  have r : number i * lower i = 0 := by rw [number,mul_assoc,square,mul_zero]
  have l' := congrArg star l
  have r' := congrArg star r
  rw [star_mul,(number_proj i).isSelfAdjoint.star_eq] at l'
  rw [star_mul,(number_proj i).isSelfAdjoint.star_eq,star_zero] at r'
  rw [X,add_mul,l,r',sub_mul,mul_add (number i),r,l',one_mul]
  abel

theorem Fstar (h : i ≠ j) : star (F i j) = F i j := by
  rw [F,star_smul,star_mul,Xstar,Xstar,anti h.symm,Complex.star_def,Complex.conj_I,neg_smul,smul_neg,neg_neg]

theorem Fsq (h : i ≠ j) : F i j * F i j = 1 := by
  rw [F,smul_mul_assoc,mul_smul_comm,smul_smul,Complex.I_mul_I,mul_assoc,
    ← mul_assoc (X j),anti h.symm,neg_mul,mul_assoc (X i),Xsq,mul_one,
    mul_neg,Xsq,neg_smul,one_smul,neg_neg]

theorem Fother (a : i ≠ k) (b : j ≠ k) : Commute (F i j) (number k) :=
  ((Xother a).mul_left (Xother b)).smul_left _

theorem Fhere (h : i ≠ j) : F i j * number i = (1-number i) * F i j := by
  rw [F,smul_mul_assoc,mul_smul_comm,mul_assoc,(Xother h.symm).eq,← mul_assoc,Xhere,mul_assoc]

theorem F_X (a : i ≠ k) (b : j ≠ k) : Commute (F i j) (X k) := by
  unfold Commute SemiconjBy
  rw [F,smul_mul_assoc,mul_smul_comm,mul_assoc,anti b,mul_neg,← mul_assoc,anti a,
    neg_mul,neg_neg,mul_assoc]

theorem F_F (a : i ≠ k) (b : j ≠ k) (c : i ≠ l) (d : j ≠ l) :
    Commute (F i j) (F k l) :=
  ((F_X a b).mul_right (F_X c d)).smul_right _

/-- Reflection generator. The branch's pulse has exactly the following
finite propagator, via the exponential of an idempotent. -/
def gen (U : A) : A := (1/2 : ℂ) • (1-U)

variable {U P Q : A}

theorem gen_sq (s : U * U = 1) : gen U * gen U = gen U := by
  rw [gen,smul_mul_assoc,mul_smul_comm,smul_smul,sub_mul,mul_sub U,one_mul,mul_one,s]
  module

theorem gen_proj (s : U * U = 1) (a : star U = U) : IsStarProjection (gen U) := by
  rw [isStarProjection_iff']
  refine ⟨gen_sq s,?_⟩
  simp [gen,star_smul,a]

theorem exp_proj (p : P*P=P) (z : ℂ) :
    exp (z • P) = 1 + (Complex.exp z - 1) • P := by
  have a : SemiconjBy P (z • P) (algebraMap ℂ A z) := by
    rw [Algebra.algebraMap_eq_smul_one]
    unfold SemiconjBy
    rw [mul_smul_comm,p,smul_mul_assoc,one_mul]
  have b : SemiconjBy (1-P) (z • P) 0 := by
    unfold SemiconjBy
    rw [mul_smul_comm,sub_mul,one_mul,p,sub_self,smul_zero,zero_mul]
  let _ : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  have h := a.exp_right.eq
  have k := b.exp_right.eq
  rw [← algebraMap_exp_comm,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul] at h
  rw [exp_zero,one_mul,sub_mul,one_mul,h] at k
  rw [Complex.exp_eq_exp_ℂ,sub_smul,one_smul]
  rw [sub_eq_iff_eq_add.mp k]
  abel

theorem propagator (s : U * U = 1) (z : ℂ) :
    exp (z • gen U) = ((1+Complex.exp z)/2) • (1:A) + ((1-Complex.exp z)/2) • U := by
  rw [exp_proj (gen_sq s),gen]
  module

theorem turn (s : U * U = 1) (Y : A) : pulse (gen U) Y pi = U * Y * U := by
  have a : ∀ z : ℂ, Complex.exp z = -1 → exp (z • gen U) = U := by
    intro z h
    rw [propagator s,h]
    norm_num
  rw [pulse,smul_neg,← smul_assoc,Complex.real_smul,← neg_smul,
    a _ Complex.exp_pi_mul_I,a _ (by rw [Complex.exp_neg,Complex.exp_pi_mul_I,inv_neg,inv_one])]

/-- Signal i controls a simultaneous flip of pointer j and auxiliary k. -/
def control (i j k : Mode) : A := 1 - number i + number i * F j k

structure Device (i j k : Mode) : Prop where
  ij : i ≠ j
  ik : i ≠ k
  jk : j ≠ k

theorem nc (h : i ≠ j) : Commute (number i) (number j) :=
  event_comm (number_proj _) true (other h.symm true)

variable (D : Device i j k)
include D

theorem quiet : Commute (F j k) (number i) := Fother D.ij.symm D.ik.symm

theorem control_star : star (control i j k) = control i j k := by
  rw [control,star_add,star_sub,star_one,star_mul,(number_proj i).isSelfAdjoint.star_eq,
    Fstar D.jk,(quiet D).eq]

theorem control_sq : control i j k * control i j k = 1 := by
  have p := (number_proj i).isIdempotentElem.eq
  have a : (1-number i) * number i = 0 := by rw [sub_mul,one_mul,p,sub_self]
  have c := (Commute.one_right (F j k)).sub_right (quiet D)
  have m : number i * F j k * (1-number i) = 0 := by
    rw [c.right_comm,mul_sub,mul_one,p,sub_self,zero_mul]
  rw [control,add_mul,mul_add,mul_add,(number_proj i).one_sub.isIdempotentElem.eq,
    ← mul_assoc (1-number i),a,zero_mul,m,(quiet D).mul_mul_mul_comm,p,Fsq D.jk,
    mul_one,add_zero,zero_add,sub_add_cancel]

theorem coupling : IsStarProjection (gen (control i j k)) :=
  gen_proj (control_sq D) (control_star D)

theorem branches (x : Bool) :
    (1-number j) * control i j k * click j x =
      (1-number j) * click i x * (if x then F j k else 1) := by
  have a := nc D.ij.symm
  have h := (Commute.one_left (number i)).sub_left a
  have c := (Commute.one_right _).sub_right h
  have zero : (1-number j) * number j = 0 := by
    rw [sub_mul,one_mul,(number_proj j).isIdempotentElem.eq,sub_self]
  have rF : (1-number j) * F j k * number j = (1-number j) * F j k := by
    rw [mul_assoc,Fhere D.jk,← mul_assoc,(number_proj j).one_sub.isIdempotentElem.eq]
  have l : (1-number j) * (1-number i) * number j = 0 := by
    rw [c.eq,mul_assoc,zero,mul_zero]
  have r : (1-number j) * (number i * F j k) * number j =
      (1-number j) * number i * F j k := by
    rw [h.left_comm,mul_assoc (number i) _ (number j),rF,h.eq,mul_assoc]
  cases x
  · change _ * (1-number j) = _ * (1-number i) * 1
    rw [control,mul_sub,mul_one,mul_add,add_mul,l,r,mul_one,← mul_assoc]
    abel
  · change _ * number j = _ * number i * F j k
    rw [control,mul_add,add_mul,l,r,zero_add]

omit D in
/-- A blank pointer is prepared by restriction to R = 1 - number j.
The click and later observable are read through the actual pulse. -/
def record (i j k : Mode) (x : Bool) (Y : A) :=
  (1-number j) * pulse (gen (control i j k)) (click j x * Y * click j x) pi * (1-number j)

/-- The standard projection sandwich follows from the detector dynamics.
We have imposed no post-measurement state update on the signal. -/
theorem instrument (x : Bool) (Y : A) (h : Commute (F j k) Y) :
    record i j k x Y =
      (1-number j) * (click i x * Y * click i x) * (1-number j) := by
  let W := (1-number j) * control i j k * click j x
  have eq : record i j k x Y = W * Y * star W := by
    simp only [record,turn (control_sq D),W,star_mul,(click_proj _ _).isSelfAdjoint.star_eq,
      control_star D,star_sub,star_one,(number_proj j).isSelfAdjoint.star_eq,mul_assoc]
  rw [eq,show W = _ from branches D x]
  let V : A := if x then F j k else 1
  have m : V * Y * star V = Y := by
    cases x
    · simp [V]
    · change F j k * Y * star (F j k) = _
      rw [Fstar D.jk,h.eq,mul_assoc,Fsq D.jk,mul_one]
  change ((1-number j) * click i x * V) * Y * star ((1-number j) * click i x * V) = _
  rw [star_mul,star_mul,(click_proj _ _).isSelfAdjoint.star_eq,
    star_sub,star_one,(number_proj j).isSelfAdjoint.star_eq]
  simp only [mul_assoc]
  rw [← mul_assoc Y (star V), ← mul_assoc V (Y * star V), ← mul_assoc V Y,m]

theorem writes (x : Bool) :
    record i j k x 1 = click i x * (1-number j) := by
  have c : Commute (1-number j) (click i x) := by
    have l := (Commute.one_left _).sub_left (nc D.ij.symm)
    cases x
    · exact (Commute.one_right _).sub_right l
    · exact l
  rw [instrument D x 1 (Commute.one_right _),mul_one,(click_proj i x).isIdempotentElem.eq,
    c.eq,mul_assoc,(number_proj j).one_sub.isIdempotentElem.eq]

end
end MeasurementBridge.Meter

namespace MeasurementBridge.Meter
noncomputable section
open Equilibrium.Heat FieldTheory.Vacuum FieldTheory.Vacuum.WeylBasis
open FieldTheory.Vacuum.WeylOccupation NormedSpace
open Complex (I)
local notation "A" => FieldAlgebra
variable {i j k l : Mode} {U P : A}

/-- The drive between the two readings is another pulse in the same
field algebra. Its strength θ is set independently of either answer. -/
def later (i l : Mode) (θ : ℝ) (z : Bool) := pulse (gen (F i l)) (click i z) θ

def transition (θ : ℝ) (x z : Bool) : ℝ :=
  if x = z then (1 + Real.cos θ)/2 else (1 - Real.cos θ)/2

theorem pulse_one (B : A) (θ : ℝ) : pulse B 1 θ = 1 := by
  let _ : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  rw [pulse,mul_one,smul_neg,← exp_add_of_commute (Commute.refl _).neg_right,
    add_neg_cancel,exp_zero]

theorem pulse_compl (B Y : A) (θ : ℝ) : pulse B (1-Y) θ = 1 - pulse B Y θ := by
  have h := pulse_one B θ
  unfold pulse at h ⊢
  rw [mul_sub,sub_mul,h]

theorem cutPhase (s : U * U = 1) (p : P * P = P) (zero : P * U * P = 0) (a : ℂ) :
    P * exp (a • gen U) * P = ((1+Complex.exp a)/2) • P := by
  rw [propagator s,mul_add,add_mul,mul_smul_comm,mul_one,smul_mul_assoc,p,
    mul_smul_comm,smul_mul_assoc,zero,smul_zero,add_zero]

theorem phaseProbability (θ : ℝ) :
    ((1 + Complex.exp (↑θ * I))/2) * ((1 + Complex.exp (-(↑θ * I)))/2) =
      (↑((1 + Real.cos θ)/2) : ℂ) := by
  have a : Complex.exp (↑θ * I) * Complex.exp (-(↑θ * I)) = 1 := by
    rw [← Complex.exp_add,add_neg_cancel,Complex.exp_zero]
  have b : Complex.exp (↑θ * I) + Complex.exp (-(↑θ * I)) = 2 * (↑(Real.cos θ) : ℂ) := by
    rw [← neg_mul,← Complex.ofReal_neg,Complex.exp_ofReal_mul_I,Complex.exp_ofReal_mul_I,
      Real.sin_neg,Real.cos_neg]
    push_cast
    ring
  push_cast at b ⊢
  linear_combination (a + b) / 4

theorem same (s : U * U = 1) (p : P * P = P) (zero : P * U * P = 0) (θ : ℝ) :
    P * pulse (gen U) P θ * P = (↑((1 + Real.cos θ)/2) : ℂ) • P := by
  have h (a b : A) : P * (a * P * b) * P = (P * a * P) * (P * b * P) := by
    simp only [mul_assoc]
    rw [← mul_assoc P P,p]
  rw [pulse,smul_neg,← smul_assoc,Complex.real_smul,← neg_smul,h,
    cutPhase s p zero,cutPhase s p zero,smul_mul_assoc,mul_smul_comm,p,smul_smul,phaseProbability]

theorem cut (a : i ≠ l) (θ : ℝ) (x z : Bool) :
    click i x * later i l θ z * click i x =
      (transition θ x z : ℂ) • click i x := by
  have p := (click_proj i x).isIdempotentElem.eq
  have flip : F i l * click i x = (1-click i x) * F i l := by
    cases x
    · change F i l * (1-number i) = (1-(1-number i)) * F i l
      rw [mul_sub,mul_one,Fhere a,sub_mul,one_mul,sub_sub_cancel,sub_sub_cancel]
    · exact Fhere a
  have zero : click i x * F i l * click i x = 0 := by
    rw [mul_assoc,flip,← mul_assoc,mul_sub,mul_one,p,sub_self,zero_mul]
  unfold later transition
  split
  next eq =>
    subst z
    exact same (Fsq a) p zero θ
  next ne =>
    have otherBit : click i z = 1 - click i x := by
      cases x <;> cases z <;> simp [click] at ne ⊢
    rw [otherBit,pulse_compl,mul_sub,sub_mul,mul_one,p,same (Fsq a) p zero]
    push_cast
    module

theorem commutes {V : A} (h : Commute V (F i l)) (q : Commute V (number i))
    (θ : ℝ) (z : Bool) : Commute V (later i l θ z) := by
  have c : Commute V (click i z) := by
    cases z
    · exact (Commute.one_right _).sub_right q
    · exact q
  have m : Commute V (gen (F i l)) :=
    ((Commute.one_right _).sub_right h).smul_right _
  let _ : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  exact (((m.smul_right I).smul_right θ).exp_right.mul_right c).mul_right
    (((m.smul_right I).neg_right.smul_right θ).exp_right)

structure Setup (i j k l : Mode) : Prop extends Device i j k where
  il : i ≠ l
  jl : j ≠ l
  kl : k ≠ l

variable (d : Setup i j k l)
include d
theorem joint (θ : ℝ) (x z : Bool) :
    record i j k x (later i l θ z) =
    (transition θ x z : ℂ) • record i j k x 1 := by
  have c := commutes (F_F d.ij.symm d.ik.symm d.jl d.kl) (quiet d.toDevice) θ z
  rw [instrument d.toDevice x _ c,cut d.il,instrument d.toDevice x 1 (Commute.one_right _),
    mul_one,(click_proj i x).isIdempotentElem.eq,mul_smul_comm,smul_mul_assoc]

theorem stored (θ : ℝ) (x z : Bool) : Commute (click j x) (later i l θ z) := by
  have c := commutes (Fother d.ij d.jl.symm).symm (nc d.ij.symm) θ z
  cases x
  · exact (Commute.one_left _).sub_left c
  · exact c

end
end MeasurementBridge.Meter

namespace MeasurementBridge.Meter
noncomputable section
open Equilibrium.Heat FieldTheory.Vacuum FieldTheory.Vacuum.WeylBasis
open FieldTheory.Vacuum.WeylOccupation
open Real (pi)
local notation "A" => FieldAlgebra
universe u v
variable {L : Type u} {G : Type v} {S : Palomar.Consequence L G} {y : Physics.Entries.Pair}
variable {i j k l : Mode}

theorem available : Setup (Swap.mode 0) (Swap.mode 1) (Swap.mode 2) (Swap.mode 3) := by
  have inj : Function.Injective Swap.mode := by
    intro a b eq
    have h := congrArg gap eq
    rw [Swap.band,Swap.band] at h
    exact_mod_cast add_right_cancel h
  exact ⟨⟨inj.ne (by decide),inj.ne (by decide),inj.ne (by decide)⟩,
    inj.ne (by decide),inj.ne (by decide),inj.ne (by decide)⟩

/-- The first branch includes preparation of the blank pointer. -/
def first (y : Physics.Entries.Pair) (H : ℝ) (b : Temp) (i j k : Mode) (x : Bool) :=
  ((y.2.2 H).family b (record i j k x 1)).re

/-- Heisenberg order. Start with the final occupation z, pull it back
through a free delay t, the drive of strength θ and the write pulse,
and restrict to the initially blank pointer. The observed first record
is x. No probability kernel occurs in the construction. -/
def history (y : Physics.Entries.Pair) (H : ℝ) (b : Temp)
    (i j k l : Mode) (x : Bool) (θ t : ℝ) (z : Bool) : ℝ :=
  let p := y.2.2 H
  (p.family b (record i j k x (pulse (gen (F i l)) (p.flow t (click i z)) θ))).re

def nextWeight (y : Physics.Entries.Pair) (H : ℝ) (b : Temp)
    (i j k l : Mode) (x : Bool) (θ t : ℝ) (z : Bool) :=
  history y H b i j k l x θ t z / first y H b i j k x

theorem vac (b : Temp) (i : Mode) : 0 < 1 - fermi b.val i := by
  rw [sub_pos,fermi]
  exact (div_lt_one (by positivity)).mpr (by linarith [Real.exp_pos (b.val * gap i)])

theorem firstMass (r : Physics.Recovery.run S.stock y) (d : Device i j k)
    (H : ℝ) (b : Temp) (x : Bool) :
    first y H b i j k x = (1 - fermi b.val j) * chance b.val i x := by
  rw [first,writes d,((Physics.Recovery.complete S.stock y).mp r).2]
  change (state b.val (click i x * (1-number j))).re = _
  have a : state b.val (click i x) = (chance b.val i x : ℂ) := by
    cases x <;> simp [click,chance,map_sub,(spec b.val).1,occupation]
  rw [mul_sub,mul_one,map_sub,Equilibrium.Heat.split b.val j _ (other d.ij.symm x).eq,a]
  simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem firstPos (r : Physics.Recovery.run S.stock y) (d : Device i j k)
    (H : ℝ) (b : Temp) (x : Bool) : 0 < first y H b i j k x := by
  rw [firstMass r d]
  apply mul_pos (vac b j)
  cases x
  · exact vac b i
  · exact fermi_pos b.val i

theorem transition_prob (θ : ℝ) (x : Bool) :
    Equilibrium.ThermalTable.Prob (transition θ x) := by
  constructor
  · intro z
    unfold transition
    split <;> linarith [Real.cos_le_one θ,Real.neg_one_le_cos θ]
  · cases x <;> simp [transition] <;> ring

theorem history_eq (r : Physics.Recovery.run S.stock y) (d : Setup i j k l)
    (H : ℝ) (b : Temp) (x : Bool) (θ t : ℝ) (z : Bool) :
    history y H b i j k l x θ t z = transition θ x z * first y H b i j k x := by
  dsimp only [history]
  rw [Free.click_fixed r H t]
  change ((y.2.2 H).family b (record i j k x (later i l θ z))).re = _
  rw [joint d,map_smul,smul_eq_mul,Complex.re_ofReal_mul]
  rfl

theorem forecast (r : Physics.Recovery.run S.stock y) (d : Setup i j k l)
    (H : ℝ) (b : Temp) (x : Bool) (θ t : ℝ) :
    nextWeight y H b i j k l x θ t = transition θ x := by
  funext z
  rw [nextWeight, history_eq r d, mul_div_cancel_right₀ _ (firstPos r d.toDevice H b x).ne']

/-- A context consists of a stored bit, a drive setting and a free delay.
A claim about the next bit is warranted if it holds at every positive
weight continuation. This is a defined inference rule on physical records.
It only uses the state and operations, never the transition formula. -/
def inferences (y : Physics.Entries.Pair) (H : ℝ) (b : Temp) (i j k l : Mode) :
    Palomar.Consequence (Bool → Prop) (Bool × ℝ × ℝ) where
  consistent c := 0 < first y H b i j k c.1
  valid c Q := ∀ z, 0 < history y H b i j k l c.1 c.2.1 c.2.2 z → Q z

theorem entails (r : Physics.Recovery.run S.stock y) (d : Setup i j k l)
    (H : ℝ) (b : Temp) (x : Bool) (θ t : ℝ) (Q : Bool → Prop) :
    (inferences y H b i j k l).CI ((x,θ,t),Q) ↔ ∀ z, 0 < transition θ x z → Q z := by
  change 0 < first y H b i j k x ∧ (∀ z, 0 < history y H b i j k l x θ t z → Q z) ↔ _
  have a := firstPos r d.toDevice H b x
  simp only [history_eq r d,mul_pos_iff_of_pos_right a,and_iff_right a]

/-- Exact distinction between a forced answer and a genuinely open one. -/
theorem threeSettings (r : Physics.Recovery.run S.stock y) (d : Setup i j k l)
    (H : ℝ) (b : Temp) (x : Bool) (t : ℝ) (Q : Bool → Prop) :
    let C := inferences y H b i j k l
    (C.CI ((x,0,t),Q) ↔ Q x) ∧
    (C.CI ((x,pi,t),Q) ↔ Q (!x)) ∧
    (C.CI ((x,pi/2,t),Q) ↔ Q true ∧ Q false) := by
  dsimp only
  simp only [entails r d]
  cases x <;> norm_num [Bool.forall_bool, transition, and_comm]

/-- The inference system constructed from the detector itself returns
the very same cascade run, including all six entries and the law. -/
theorem returns (r : Physics.Recovery.run S.stock y) (d : Setup i j k l)
    (H : ℝ) (b : Temp) :
    Physics.Recovery.run (inferences y H b i j k l).stock y := by
  have h := (threeSettings r d H b true 0 (fun v => v = true)).1.mpr rfl
  rw [Physics.Recovery.complete,Physics.SoundDistinction.distinction_iff]
  exact ⟨⟨_,h⟩, ((Physics.Recovery.complete S.stock y).mp r).2⟩

/-- The same past pointer reading admits opposite certain outcomes when
the intervening physical process changes, even at fixed law and state. -/
theorem settingMatters (r : Physics.Recovery.run S.stock y) (d : Setup i j k l)
    (H : ℝ) (b : Temp) (x : Bool) (t : ℝ) :
    nextWeight y H b i j k l x 0 t x = 1 ∧
    nextWeight y H b i j k l x pi t x = 0 ∧
    ∀ z, nextWeight y H b i j k l x (pi/2) t z = 1/2 := by
  simp only [forecast r d]
  norm_num [transition]

end
end MeasurementBridge.Meter

namespace MeasurementBridge.Meter
noncomputable section
open Equilibrium.Heat FieldTheory.Vacuum FieldTheory.Vacuum.WeylBasis
open FieldTheory.Vacuum.WeylOccupation NormedSpace
open Real (pi)
local notation "A" => FieldAlgebra
universe u v
variable {L : Type u} {G : Type v} {S : Palomar.Consequence L G} {y : Physics.Entries.Pair}
variable {i j k l m n : Mode}

/-- A second register m with auxiliary n, disjoint from the first
register j, its auxiliary k and the drive auxiliary l. -/
structure Pairing (i j k l m n : Mode) : Prop where
  one : Setup i j k l
  two : Device i m n
  jm : j ≠ m
  km : k ≠ m
  lm : l ≠ m
  jn : j ≠ n
  kn : k ≠ n
  ln : l ≠ n

theorem six : Pairing (Swap.mode 0) (Swap.mode 1) (Swap.mode 2)
    (Swap.mode 3) (Swap.mode 4) (Swap.mode 5) := by
  have h : Function.Injective Swap.mode := by
    intro a b eq
    have e := congrArg gap eq
    rw [Swap.band,Swap.band] at e
    exact_mod_cast add_right_cancel e
  exact ⟨available,⟨h.ne (by decide),h.ne (by decide),h.ne (by decide)⟩,
    h.ne (by decide),h.ne (by decide),h.ne (by decide),
    h.ne (by decide),h.ne (by decide),h.ne (by decide)⟩

theorem pulse_right {B Z : A} (c : Commute Z B) (Y : A) (θ : ℝ) :
    pulse B (Y * Z) θ = pulse B Y θ * Z := by
  let _ : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  have h := (((c.smul_right Complex.I).neg_right).smul_right θ).exp_right
  rw [pulse,pulse,← mul_assoc,h.right_comm]

theorem pulse_fixed {B Z : A} (c : Commute Z B) (θ : ℝ) :
    pulse B Z θ = Z := by
  simpa only [one_mul,pulse_one] using pulse_right c 1 θ

theorem comm_gen {Z B : A} (c : Commute Z B) : Commute Z (gen B) :=
  ((Commute.one_right _).sub_right c).smul_right _

theorem comm_control {Z : A} (a : Commute Z (number i)) (c : Commute Z (F j k)) :
    Commute Z (control i j k) :=
  ((Commute.one_right _).sub_right a).add_right (a.mul_right c)

theorem comm_click {Z : A} (a : Commute Z (number i)) (x : Bool) :
    Commute Z (click i x) := by
  cases x
  · exact (Commute.one_right _).sub_right a
  · exact a

/-- The writing interaction does not change the measured number. -/
theorem nondemolition (d : Device i j k) (x : Bool) :
    pulse (gen (control i j k)) (click i x) pi = click i x :=
  pulse_fixed (comm_click (comm_gen (comm_control (Commute.refl _) (quiet d).symm)).symm x).symm _

variable (D : Pairing i j k l m n)
include D

/-- The second write and the drive both leave the first pointer intact. -/
theorem preserves (θ : ℝ) (x : Bool) :
    pulse (gen (F i l)) (click j x) θ = click j x ∧
    pulse (gen (control i m n)) (click j x) pi = click j x := by
  have c := comm_control (nc D.one.ij.symm) (Fother D.jm.symm D.jn.symm).symm
  exact ⟨pulse_fixed (comm_click (comm_gen (Fother D.one.ij D.one.jl.symm).symm).symm x).symm _,
    pulse_fixed (comm_click (comm_gen c).symm x).symm _⟩

theorem blank_right (x : Bool) (Y : A) :
    record i j k x (Y * (1-number m)) = record i j k x Y * (1-number m) := by
  have h := (Commute.one_left _).sub_left (nc D.jm.symm)
  have c := comm_control (nc D.two.ij.symm) (Fother D.jm D.km).symm
  have z := (Commute.one_left _).sub_left (comm_gen c)
  rw [record,record,← mul_assoc (click j x) Y,(comm_click h x).right_comm,
    pulse_right z,← mul_assoc (1-number j),((Commute.one_right _).sub_right h).right_comm]

omit D in
/-- Two pointer readings. The second is formed by the same detector pulse
on another blank register, after the drive and an arbitrary free delay. -/
def pairEvent (y : Physics.Entries.Pair) (H : ℝ) (i j k l m n : Mode)
    (x : Bool) (θ t : ℝ) (z : Bool) : A :=
  record i j k x (pulse (gen (F i l))
    ((y.2.2 H).flow t (record i m n z 1)) θ)

theorem twoRegisters (r : Physics.Recovery.run S.stock y) (H : ℝ)
    (x : Bool) (θ t : ℝ) (z : Bool) :
    pairEvent y H i j k l m n x θ t z =
      (transition θ x z : ℂ) • (record i j k x 1 * (1-number m)) := by
  have c := (Commute.one_left _).sub_left (comm_gen (Fother D.two.ij D.lm).symm)
  rw [pairEvent,writes D.two,map_mul,map_sub,map_one,Free.click_fixed r,Free.number_fixed r,
    pulse_right c,blank_right D]
  change record i j k x (later i l θ z) * _ = _
  rw [joint D.one,smul_mul_assoc]

theorem bothPos (r : Physics.Recovery.run S.stock y) (H : ℝ) (b : Temp) (x : Bool) :
    0 < ((y.2.2 H).family b (record i j k x 1 * (1-number m))).re := by
  have a := firstPos r D.one.toDevice H b x
  have c : Commute (lower m) (record i j k x 1) := by
    rw [writes D.one.toDevice]
    exact (other D.two.ij.symm x).mul_right (other D.jm.symm false)
  unfold first at a
  rw [((Physics.Recovery.complete S.stock y).mp r).2] at a ⊢
  let R := record i j k x 1
  change 0 < (state b.val (R * (1-number m))).re
  rw [mul_sub,mul_one,map_sub,Equilibrium.Heat.split b.val m R c.eq,
    Complex.sub_re,Complex.re_ofReal_mul,← one_sub_mul]
  exact mul_pos (vac b m) a

theorem prediction (r : Physics.Recovery.run S.stock y) (H : ℝ) (b : Temp)
    (x : Bool) (θ t : ℝ) (z : Bool) :
    let φ := (y.2.2 H).family b
    let base := (φ (record i j k x 1 * (1-number m))).re
    0 < base ∧ (φ (pairEvent y H i j k l m n x θ t z)).re / base =
      nextWeight y H b i j k l x θ t z := by
  have pos := bothPos D r H b x
  refine ⟨pos,?_⟩
  rw [twoRegisters D r,map_smul,smul_eq_mul,Complex.re_ofReal_mul,
    mul_div_cancel_right₀ _ pos.ne',forecast r D.one]

end
end MeasurementBridge.Meter

namespace MeasurementBridge.Signal
noncomputable section
open Physics.Response Physics.Gauge Equilibrium.Heat
open Real (pi)
universe u v w x
variable {L : Type u} {G : Type v} {S : Palomar.Consequence L G}
variable {y : Physics.Entries.Pair}

/-- Change in an ensemble mean under a pulse in the recovered field algebra.
The unperturbed baseline is subtracted at the same time. -/
def reading (y : Physics.Entries.Pair) (H : ℝ) (b : Temp) (z : Pair) :=
  changeOfMean (y.2.2 H) b z

theorem recovered (r : Physics.Recovery.run S.stock y) (H : ℝ) :
    PulseFacts (y.2.2 H) := by
  rw [((Physics.Recovery.complete S.stock y).mp r).2]
  exact Physics.determination.{0,0}.pulse

/-- The only input from the experiment is one mean change d at (π/2,π/2). -/
def forecast (d : ℂ) (a t : ℝ) : ℂ :=
  d * ((51 * Real.sin a * Real.sin t - 8 * (1 - Real.cos a) * (1 - Real.cos t) : ℝ) : ℂ) / 43

theorem calibrated (r : Physics.Recovery.run S.stock y) (H : ℝ) (b : Temp)
    {z : Pair} (hz : unitPoint z) {d : ℂ} (early : reading y H b z (pi/2) (pi/2) = d) :
    0 < d.re ∧ (∀ a t, reading y H b z a t = forecast d a t) ∧
    reading y H b z (pi/2) pi = -(16/43:ℂ) * d ∧
    reading y H b z pi pi = -(32/43:ℂ) * d := by
  have h := recovered r H
  obtain ⟨pos,first,_,last⟩ := h.readings b hz
  have eq : d = 43 * (contrast b : ℂ) / 54 := early.symm.trans first
  have all (a t : ℝ) : reading y H b z a t = forecast d a t := by
    rw [reading,h.exact b hz,forecast,eq]
    push_cast
    ring
  refine ⟨?_,all,?_,?_⟩
  · have re : d = ((43 * contrast b / 54 : ℝ) : ℂ) := by rw [eq]; push_cast; rfl
    rw [re,Complex.ofReal_re]
    positivity
  · rw [all,forecast]
    norm_num
    ring
  · rw [reading,last,eq]
    ring

/-- Even the pulse strength can be unknown. Two early values of the mean
change for a fixed pulse determine its full time trace. -/
def traceFrom (d₁ d₂ : ℂ) (t : ℝ) : ℂ :=
  (d₁ - d₂ / 2) * Real.sin t + d₂ / 2 * (1 - Real.cos t)

theorem twoReadings (r : Physics.Recovery.run S.stock y) (H : ℝ) (b : Temp)
    {z : Pair} (hz : unitPoint z) (a : ℝ) {d₁ d₂ : ℂ}
    (first : reading y H b z a (pi/2) = d₁) (second : reading y H b z a pi = d₂) :
    reading y H b z a = traceFrom d₁ d₂ := by
  have h := (recovered r H).exact b hz
  funext t
  rw [← first,← second,reading,traceFrom,h,h,h]
  simp only [Real.sin_pi_div_two,Real.sin_pi,Real.cos_pi_div_two,Real.cos_pi]
  push_cast
  ring

/-- The experiments may come from unrelated inference systems, at different
temperatures, directions, scales and unknown fixed pulse strengths. -/
theorem sameFuture {M : Type w} {D : Type x} {T : Palomar.Consequence M D}
    {q : Physics.Entries.Pair} (r : Physics.Recovery.run S.stock y)
    (s : Physics.Recovery.run T.stock q) {H K a c : ℝ} {b e : Temp}
    {z w : Pair} (hz : unitPoint z) (hw : unitPoint w)
    (first : reading y H b z a (pi/2) = reading q K e w c (pi/2))
    (second : reading y H b z a pi = reading q K e w c pi) :
    reading y H b z a = reading q K e w c :=
  (twoReadings r H b hz a first second).trans (twoReadings s K e hw c rfl rfl).symm

end
end MeasurementBridge.Signal

namespace MeasurementBridge
noncomputable section
open Meter Equilibrium.Heat FieldTheory.Vacuum.WeylBasis
universe u v
variable {L : Type u} {G : Type v} {S : Palomar.Consequence L G} {y : Physics.Entries.Pair}

theorem run_iff (S : Palomar.Consequence L G) (y : Physics.Entries.Pair) :
    Physics.Recovery.run S.stock y ↔ S.MU ∧ y = (Physics.values, Physics.determinedLaw) := by
  rw [Physics.Recovery.complete, Physics.SoundDistinction.distinction_iff]
  rfl

/-- In the branch's own direct law test, asking about one particular
judgment on this measurement yields exactly the support criterion. -/
theorem ask {i j k l : Mode} (r : Physics.Recovery.run S.stock y) (d : Setup i j k l)
    (H : ℝ) (b : Temp) (x : Bool) (θ t : ℝ) (Q : Bool → Prop) :
    Physics.Direct.fitsLaw
      (fun w => (inferences y H b i j k l).CI w ∧ w = ((x,θ,t),Q)) y.2 ↔
      ∀ z, 0 < transition θ x z → Q z := by
  have e : y.2 = Physics.determinedLaw := congrArg Prod.snd ((run_iff S y).mp r).2
  rw [Physics.Direct.complete,Physics.SoundDistinction.distinction_iff,
      and_iff_left e,← entails r d H b x θ t Q]
  exact ⟨fun ⟨_,h,eq⟩ => eq ▸ h,fun h => ⟨_,h,rfl⟩⟩

/-- Each protocol is a construction, using just modes of the recovered
system. Readout statistics, the logical conclusions and the return to
the same physical solution are required simultaneously. -/
def Predictions (S : Palomar.Consequence L G) (y : Physics.Entries.Pair) : Prop :=
  Physics.Recovery.run S.stock y ∧ Physics.Derived y.2 ∧
  (∃ i j k l m n, Pairing i j k l m n) ∧
  ∀ H : ℝ, (∃ a p C g r, Physics.geometric S.stock H a p C g r (y.2.2 H) ∧
    ∀ (b : Temp) (i j k l m n : Mode), Pairing i j k l m n →
      let T := inferences y H b i j k l
      Physics.Recovery.run T.stock y ∧
      Physics.geometric T.stock H a p C g r (y.2.2 H) ∧
      ∀ (x : Bool) (θ t : ℝ),
        (∀ Q : Bool → Prop, T.CI ((x,θ,t),Q) ↔ ∀ z, 0 < transition θ x z → Q z) ∧
        let φ := (y.2.2 H).family b
        let mass := (φ (record i j k x 1 * (1-number m))).re
        0 < mass ∧ ∀ z, (φ (pairEvent y H i j k l m n x θ t z)).re / mass =
          transition θ x z) ↔ H ≠ 0

theorem fromInference (S : Palomar.Consequence L G) :
    S.MU ↔ ∃! y, Predictions S y := by
  constructor
  · intro mu
    have live := (Palomar.mu_stock S).mp mu
    obtain ⟨y,⟨e,d⟩,_⟩ := (Physics.equationsFromInference S.stock).mp live
    have r := (Physics.Recovery.original S.stock y).mpr ((Physics.Comparison.run_iff S.stock y).mpr e)
    have eq := ((run_iff S y).mp r).2
    refine ⟨y,⟨r,d,⟨_,_,_,_,_,_,six⟩,fun H => ?_⟩,fun z h =>
      ((run_iff S z).mp h.1).2.trans eq.symm⟩
    constructor
    · rintro ⟨_,_,_,_,_,h,_⟩
      exact ((Physics.determination.domain S.stock H).mp ⟨_,_,_,_,_,_,h⟩).2
    · intro nz
      obtain ⟨a,p,C,g,v,f,h⟩ := (Physics.determination.domain S.stock H).mpr ⟨live,nz⟩
      have row := ((Physics.determination.geometric_iff S.stock H ..).mp h).2
      rw [Physics.rows,live.fullSupport] at row
      have prof : f = y.2.2 H := by
        rw [eq]
        exact ((Physics.projected H a p C g v f).mp row).2
      subst f
      refine ⟨a,p,C,g,v,h,?_⟩
      intro b i j k l m n device T
      have again : Physics.Recovery.run T.stock y := returns r device.one H b
      have active := (Palomar.mu_stock T).mp (((run_iff T y).mp again).1)
      refine ⟨again,?_,fun x θ t => ⟨entails r device.one H b x θ t,?_⟩⟩
      · rw [Physics.geometric,live.fullSupport] at h
        rw [Physics.geometric,active.fullSupport]
        exact h
      · exact ⟨bothPos device r H b x,fun z =>
          (prediction device r H b x θ t z).2.trans (congrFun (forecast r device.one H b x θ t) z)⟩
  · rintro ⟨y,h,_⟩
    exact ((run_iff S y).mp h.1).1

end
end MeasurementBridge

namespace MeasurementBridge.DetectorClass
noncomputable section
open Palomar
universe u v w
variable {L : Type u} {G : Type v} {S : Consequence L G} {y : Physics.Entries.Pair}

/-- Class membership uses only the branch's inference premise.
The detector and all its settings are fixed independently of S. -/
def detector (H : ℝ) (b : Equilibrium.Heat.Temp) :=
  Meter.inferences (Physics.values,Physics.determinedLaw) H b
    (Swap.mode 0) (Swap.mode 1) (Swap.mode 2) (Swap.mode 3)

theorem live (H : ℝ) (b : Equilibrium.Heat.Temp) : (detector H b).MU := by
  let seed : Consequence Unit Unit := ⟨fun _ => True,fun _ _ => True⟩
  have r := (run_iff seed (Physics.values,Physics.determinedLaw)).mpr
    ⟨⟨((),()),trivial,trivial⟩,rfl⟩
  exact ((run_iff (detector H b) _).mp (Meter.returns r Meter.available H b)).1

/-- Universality over runs, with no additional condition on a chosen run. -/
theorem everyRun (S : Consequence L G) (y : Physics.Entries.Pair) :
    Physics.Recovery.run S.stock y ↔ Predictions S y := by
  constructor
  · intro r
    obtain ⟨z,h,_⟩ := (fromInference S).mp (((run_iff _ _).mp r).1)
    have e : z = y := ((run_iff S z).mp h.1).2.trans ((run_iff S y).mp r).2.symm
    exact e ▸ h
  · exact fun h => h.1

/-- No public model is lost by requiring the measurement conclusions.
The same change of representation works across all source systems. -/
theorem everyModel :
    ∃ e : Candidate ≃ Equilibrium.Heat.Candidate,
      ∀ (L : Type u) (G : Type v) (S : Consequence L G) (z : Candidate),
        z ∈ physicalModels S ↔ ∃! y, Predictions S y ∧ e z = Physics.Comparison.positive y.2 := by
  obtain ⟨e,h⟩ := Physics.Cascade.models_iff.{u,v}
  refine ⟨e,fun L G S z => ?_⟩
  rw [h]
  apply existsUnique_congr
  intro y
  rw [← everyRun,Physics.Recovery.original]

/-- Compare all runs as predicates, including their full tables.
The right side contains no additional MU or nonemptiness test on S. -/
theorem class_iff (H : ℝ) (b : Equilibrium.Heat.Temp) (S : Consequence L G) :
    S.MU ↔ Physics.Recovery.run S.stock = Physics.Recovery.run (detector H b).stock := by
  constructor
  · intro a
    funext z
    exact propext (by rw [run_iff,run_iff,and_iff_right a,and_iff_right (live H b)])
  · intro e
    have a := (run_iff (detector H b) (Physics.values,Physics.determinedLaw)).mpr
      ⟨live H b,rfl⟩
    rw [← e] at a
    exact ((run_iff _ _).mp a).1

/-- An equivalent classification by equality of original solution
predicates, simultaneously at all scales and for all field data. -/
theorem rows_iff (H : ℝ) (b : Equilibrium.Heat.Temp) (S : Consequence L G) :
    S.MU ↔ Physics.geometric S.stock = Physics.geometric (detector H b).stock := by
  have d := (mu_stock _).mp (live H b)
  constructor
  · intro a
    unfold Physics.geometric
    rw [((mu_stock S).mp a).fullSupport,d.fullSupport]
  · intro e
    have atOne := (Physics.determination.domain (detector H b).stock 1).mpr ⟨d,one_ne_zero⟩
    rw [← e] at atOne
    exact (mu_stock S).mpr (((Physics.determination.domain S.stock 1).mp atOne).1)

/-- Every system in the class has exactly the public models of this
one detector. This also reflects class membership. -/
theorem models_iff (H : ℝ) (b : Equilibrium.Heat.Temp) (S : Consequence L G) :
    S.MU ↔ physicalModels S = physicalModels (detector H b) := by
  constructor
  · intro a
    have e := (rows_iff H b S).mp a
    have transport (d : Σ A : Algebra, FullSpinor → ↥A)
        (eq : d = ⟨stockAlgebra,stockField⟩) :
        physicalModelsFor d.1 d.2 S = physicalModelsFor d.1 d.2 (detector H b) := by
      subst d
      ext z
      rw [Palomar.models_iff,Palomar.models_iff,Physics.physicalModels,Physics.physicalModels,e]
    exact transport _ field_pair_eq
  · intro e
    obtain ⟨z,h,_⟩ := Physics.oneLaw.{0,0}
    have m := (live H b)
    obtain ⟨⟨g,l⟩,c⟩ := m
    have a := (h _ _ (detector H b) z).mpr ⟨⟨g,l,c⟩,rfl⟩
    rw [← e] at a
    obtain ⟨_,rule,_⟩ := Physics.oneLaw.{u,v}
    obtain ⟨⟨g',l',w⟩,_⟩ := (rule L G S z).mp a
    exact ⟨(g',l'),w⟩

/-- At the more primitive level of sound distinctions the classification
also works on arbitrary carriers. This applies to each nonempty restriction
of an inference system, even when its carrier has only one element. -/
theorem distinction_iff (H : ℝ) (b : Equilibrium.Heat.Temp) {W : Type w} (C : W → Prop) :
    Physics.SoundDistinction.Distinction C ↔
      Physics.Direct.fitsLaw C = Physics.Direct.fitsLaw (detector H b).CI := by
  have d := (Physics.SoundDistinction.distinction_iff _).mpr (live H b)
  constructor
  · intro a
    funext z
    exact propext (by rw [Physics.Direct.complete,Physics.Direct.complete,
      and_iff_right a,and_iff_right d])
  · intro e
    have a := (Physics.Direct.complete (detector H b).CI Physics.determinedLaw).mpr ⟨d,rfl⟩
    rw [← e] at a
    exact ((Physics.Direct.complete C _).mp a).1

/-- Equality of classes of systems on any carriers. The right hand
side uses a single fixed physical detector, with no choice per source. -/
theorem class_eq (H : ℝ) (b : Equilibrium.Heat.Temp) (L : Type u) (G : Type v) :
    {S : Consequence L G | S.MU} =
      {S : Consequence L G | physicalModels S = physicalModels (detector H b)} :=
  Set.ext fun S => models_iff H b S

/-- The same characterization applies to any subcollection of judgments.
Singleton queries recover each consistent inference. -/
theorem event_iff (H : ℝ) (b : Equilibrium.Heat.Temp) (S : Consequence L G)
    (P : G × L → Prop) :
    (∃ x, S.CI x ∧ P x) ↔
      Physics.Direct.fitsLaw (fun x => S.CI x ∧ P x) =
        Physics.Direct.fitsLaw (detector H b).CI :=
  (Physics.SoundDistinction.distinction_iff _).symm.trans (distinction_iff H b _)

/-- One and the same run realizes the predictions for the entire class.
The existential for the run precedes the universal over inference systems. -/
theorem oneRun :
    ∃! y, ∀ (L : Type u) (G : Type v) (S : Consequence L G), S.MU ↔ Predictions S y := by
  refine ⟨(Physics.values,Physics.determinedLaw),fun L G S => ?_,fun z h => ?_⟩
  · rw [← everyRun,run_iff,and_iff_left rfl]
  · let seed : Consequence PUnit.{u+1} PUnit.{v+1} := ⟨fun _ => True,fun _ _ => True⟩
    exact ((run_iff seed z).mp ((h _ _ seed).mp
      ⟨(PUnit.unit,PUnit.unit),trivial,trivial⟩).1).2

end

#print axioms everyRun
#print axioms everyModel
#print axioms class_iff
#print axioms rows_iff
#print axioms models_iff
#print axioms distinction_iff
#print axioms class_eq
#print axioms event_iff
#print axioms oneRun

end MeasurementBridge.DetectorClass

namespace MeasurementBridge.DetectorClass
noncomputable section
open Palomar Meter Equilibrium.Heat FieldTheory.Vacuum FieldTheory.Vacuum.WeylBasis
open FieldTheory.Vacuum.WeylOccupation
universe u v
variable {L : Type u} {G : Type v} {S : Consequence L G}
variable {i j k l m n : Mode}

/-- Each original solution supplies a whole table of conditional weights.
The only operations used to read it are the two writes, a drive, free
evolution and evaluation in the solution's own state. -/
def readings (S : Consequence L G) (H : ℝ) (b : Equilibrium.Heat.Temp) (i j k l m n : Mode) :
    Set (Bool → ℝ → ℝ → Bool → ℝ) :=
  {w | ∃ a p C g r f, Physics.geometric S.stock H a p C g r f ∧
    ∀ (x : Bool) (θ t : ℝ),
      let base := (f.family b (record i j k x 1 * (1-number m))).re
      0 < base ∧ ∀ z,
        let E := record i j k x (pulse (gen (F i l)) (f.flow t (record i m n z 1)) θ)
        (f.family b E).re / base = w x θ t z}

/-- Every original solution gives both preparations positive weight and
the same conditional table. No solution is discarded by normalization. -/
theorem eachSolution {H : ℝ} {a p C g r f} (ok : Physics.geometric S.stock H a p C g r f)
    (b : Equilibrium.Heat.Temp) (d : Pairing i j k l m n) (x : Bool) (θ t : ℝ) :
    let base := (f.family b (record i j k x 1 * (1-number m))).re
    0 < base ∧ ∀ z,
      let E := record i j k x (pulse (gen (F i l)) (f.flow t (record i m n z 1)) θ)
      (f.family b E).re / base = transition θ x z := by
  have live := ((Physics.determination.domain S.stock H).mp ⟨_,_,_,_,_,_,ok⟩).1
  have row := ((Physics.determination.geometric_iff S.stock H ..).mp ok).2
  rw [Physics.rows,live.fullSupport] at row
  have prof : f = Physics.determinedLaw.2 H := ((Physics.projected H a p C g r f).mp row).2
  subst f
  have run := (run_iff S (Physics.values,Physics.determinedLaw)).mpr ⟨(mu_stock S).mpr live,rfl⟩
  exact ⟨bothPos d run H b x,fun z =>
    (prediction d run H b x θ t z).2.trans (congrFun (forecast run d.one H b x θ t) z)⟩

/-- No formula, run or membership premise is built into readings.
A single solution must supply all settings and both initial bits. -/
theorem readings_iff (S : Consequence L G) (H : ℝ) (b : Equilibrium.Heat.Temp) (d : Pairing i j k l m n)
    (w : Bool → ℝ → ℝ → Bool → ℝ) :
    w ∈ readings S H b i j k l m n ↔
      S.MU ∧ H ≠ 0 ∧ w = fun x θ _ => transition θ x := by
  constructor
  · rintro ⟨a,p,C,g,r,f,ok,test⟩
    obtain ⟨live,nz⟩ := (Physics.determination.domain S.stock H).mp ⟨_,_,_,_,_,_,ok⟩
    refine ⟨(mu_stock S).mpr live,nz,?_⟩
    funext x θ t z
    exact ((test x θ t).2 z).symm.trans ((eachSolution ok b d x θ t).2 z)
  · rintro ⟨mu,nz,rfl⟩
    obtain ⟨a,p,C,g,r,f,ok⟩ :=
      (Physics.determination.domain S.stock H).mpr ⟨(mu_stock S).mp mu,nz⟩
    exact ⟨a,p,C,g,r,f,ok,eachSolution ok b d⟩

/-- Class membership can be tested by an operational equality alone.
The singleton requires existence and excludes every alternative table. -/
theorem implements_iff (S : Consequence L G) (H : ℝ) (nz : H ≠ 0) (b : Equilibrium.Heat.Temp)
    (d : Pairing i j k l m n) :
    S.MU ↔ readings S H b i j k l m n = {fun x θ _ => transition θ x} := by
  constructor
  · intro mu
    ext w
    rw [readings_iff S H b d, and_iff_right mu, and_iff_right nz]
    rfl
  · intro e
    have h : (fun x θ (_ : ℝ) => transition θ x) ∈ readings S H b i j k l m n := by
      rw [e]
      exact Set.mem_singleton _
    exact ((readings_iff S H b d _).mp h).1

/-- Restrict the original validity predicate to one judgment. -/
def atClaim (S : Consequence L G) (q : G × L) : Consequence L G :=
  ⟨S.consistent, fun g l => S.valid g l ∧ (g,l) = q⟩

/-- The same experiment characterizes each judgment separately, even
if the full system carries no other consistent inference. -/
theorem atJudgment (S : Consequence L G) (q : G × L) (H : ℝ) (nz : H ≠ 0) (b : Equilibrium.Heat.Temp)
    (d : Pairing i j k l m n) :
    S.CI q ↔ readings (atClaim S q) H b i j k l m n = {fun x θ _ => transition θ x} := by
  rw [← implements_iff _ H nz b d]
  constructor
  · exact fun h => ⟨q,h.1,h.2,rfl⟩
  · rintro ⟨⟨g,l⟩,hc,hv,rfl⟩
    exact ⟨hc,hv⟩

end
#print axioms eachSolution
#print axioms readings_iff
#print axioms implements_iff
#print axioms atJudgment
end MeasurementBridge.DetectorClass

namespace MeasurementBridge
#print axioms Autonomous.afterAnyHistory
#print axioms Autonomous.recurrence
#print axioms Free.conditional
#print axioms Free.noCopy
#print axioms Swap.exactRecord
#print axioms Meter.coupling
#print axioms Meter.instrument
#print axioms Meter.nondemolition
#print axioms Meter.preserves
#print axioms Meter.transition_prob
#print axioms Meter.forecast
#print axioms Meter.threeSettings
#print axioms Meter.settingMatters
#print axioms Meter.prediction
#print axioms Meter.returns
#print axioms Signal.calibrated
#print axioms Signal.twoReadings
#print axioms Signal.sameFuture
#print axioms ask
#print axioms fromInference
end MeasurementBridge
