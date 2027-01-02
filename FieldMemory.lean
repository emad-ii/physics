module

public import CurvedApparatus

@[expose] public section

/-!
# An autonomous register in the field

Companion to emad-ii/physics at 4e8e6a45004ee39c838cffda888e5829a8737dbf.
The public formulation and oneLaw are unchanged. All names below are in
Physics.FieldMemory. For the main results see autonomous, field_coincidence,
state_transport, subsequent and coincidence_test.

## What evolves

The register is built from two annihilation operators in the public
algebra. We use the sum and difference modes of Limits/RotatedTransport
and derive the exchange directly for the public candidates. The readout
P and its partner Q are their normalized occupations. They commute.
The logical input is the odd occupation S = P + Q - 2 P Q.
The four sectors are the joint spectral projections of S and P.

* autonomous supplies one register and a positive time d shorter than
  any given bound. The same choice works in every public model, at all
  calibrations and all positive inverse temperatures. Every input and
  old memory combination has strictly positive weight.
* Operates.unique_control recovers S as the unique control for the
  reversible bit update. The identity holds in the field algebra.
  The input is conserved. At d the memory m becomes b xor m. A blank
  memory therefore receives b. This is a truth table on commuting
  projections. No claim of an entangling quantum gate is needed.
* state_transport proves the corresponding update of the entire
  conditional state, tested on any field observable. The initial
  preparation is conditioning on a joint sector. The unconditioned
  equilibrium state stays stationary. There is no applied write pulse.
* Operates.read_profile gives the conditional mean at every instant.
  If the input is one and the memory starts empty, the mean is
  (1 - cos(w t))/2, with d w = π. It peaks at d and stays above half for
  another d/2. subsequent exhibits a consistent inference from this mean.
  Exact transfer at d is stronger than a statement about a mean.
  Away from d, a threshold on that mean need not predict a single trial.
* reset gives a return of the conditional state at 2d. More generally
  period and no_permanent_change apply to the full public evolution.
  no_jump excludes an instantaneous jump of the expectation of a fixed
  observable in any fixed initial state.

## What counts as a coincidence

field_coincidence proves a two-way implication. A complete write in the
four logical sectors occurs exactly when the two carriers agree up to
phase at their respective times. Both sides evolve under the field flow.
The condition uses a time difference. Equal time evolution preserves the
distinction of initially distinct carriers.

A spacetime meeting means equality of events along two trajectories.
coincidence_test puts a complete write at such a meeting on any admitted
patch and constructs a control where the other trajectory misses.
The very same field observable undergoes the same update in both runs.
The calculation uses the proper-time evaluation of CurvedApparatus.
No method for localizing field modes in spacetime is assumed or derived.
no_collision_decoder concerns only the individual field histories and
the first trajectory. It does not exclude a detector using additional
joint spatial information. A geometric meeting is therefore not identified
with mode alignment in this proof.

## Verification

Build the companion modules as described in CurvedApparatus.lean, then run

    lake env lean -DwarningAsError=true -o .lake/build/lib/lean/FieldMemory.olean FieldMemory.lean
    lake env leanchecker -v FieldMemory
    lake env lean --run BridgeAudit.lean FieldMemory
-/

/-!
# Joint occupations of the symmetric and antisymmetric modes

The two rotated occupations commute. Their sum and their product are
invariant under this change of basis, so the joint occupied sector is
exactly the original doubly occupied sector.
-/

namespace Physics.FieldMemory
noncomputable section
open Equilibrium.Heat FieldTheory.Vacuum FieldTheory.Vacuum.WeylBasis
open FieldTheory.Vacuum.WeylOccupation FieldTheory.Vacuum.FieldEvolution
open scoped ComplexOrder
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000

local notation "occ" => Equilibrium.Heat.number

def port (i j : Mode) : FieldAlgebra :=
  (1/2 : ℂ) • (star (lower i + lower j) * (lower i + lower j))

def opposite (i j : Mode) : FieldAlgebra :=
  (1/2 : ℂ) • (star (lower i - lower j) * (lower i - lower j))

theorem port_sum (i j : Mode) :
    port i j + opposite i j = occ i + occ j := by
  simp only [port,opposite,Equilibrium.Heat.number,star_add,star_sub,
    add_mul,mul_add,sub_mul,mul_sub]
  module

variable {i j : Mode}

private theorem normalized (A : FieldAlgebra) (nil : A * A = 0)
    (car : A * star A + star A * A = 1 + 1) :
    IsStarProjection ((1/2 : ℂ) • (star A * A)) := by
  have one : A * (star A * A) = A + A := by
    rw [← mul_assoc,eq_sub_of_add_eq car,sub_mul,add_mul,one_mul,
      mul_assoc,nil,mul_zero,sub_zero]
  rw [isStarProjection_iff']
  constructor
  · rw [smul_mul_assoc,mul_smul_comm,mul_assoc,one,mul_add]
    module
  · simp

theorem port_proj (ne : i ≠ j) : IsStarProjection (port i j) := by
  apply normalized
  · rw [add_mul,mul_add,mul_add,square,square,anticomm i j]
    abel
  · simp only [star_add,add_mul,mul_add]
    rw [anticomm' ne,anticomm' ne.symm,eq_sub_of_add_eq (mixed i),eq_sub_of_add_eq (mixed j)]
    unfold Equilibrium.Heat.number
    abel

theorem opposite_proj (ne : i ≠ j) : IsStarProjection (opposite i j) := by
  apply normalized
  · rw [sub_mul,mul_sub,mul_sub,square,square,anticomm i j]
    abel
  · simp only [star_sub,sub_mul,mul_sub]
    rw [anticomm' ne,anticomm' ne.symm,eq_sub_of_add_eq (mixed i),eq_sub_of_add_eq (mixed j)]
    unfold Equilibrium.Heat.number
    abel

private theorem commuting (ne : i ≠ j) : Commute (occ i) (occ j) :=
  event_comm (number_proj i) true (other ne.symm true)

private theorem total_square (ne : i ≠ j) :
    (occ i + occ j) * (occ i + occ j) =
      (occ i + occ j) + (occ i * occ j + occ i * occ j) := by
  rw [add_mul,mul_add,mul_add,(number_proj i).isIdempotentElem.eq,
    (number_proj j).isIdempotentElem.eq,← (commuting ne).eq]
  abel

/-- A hopping term is supported on the one-particle sector. -/
private theorem hop_total (ne : i ≠ j) :
    star (lower i) * lower j * (occ i + occ j) = star (lower i) * lower j := by
  have skip : Commute (lower j) (occ i) := other ne.symm true
  have nil : star (lower i) * star (lower i) = 0 := by
    simpa using congrArg star (square i)
  have left : star (lower i) * occ i = 0 := by
    rw [Equilibrium.Heat.number,← mul_assoc,nil,zero_mul]
  have right : lower j * occ j = lower j := by
    rw [Equilibrium.Heat.number,← mul_assoc,eq_sub_of_add_eq (mixed j),
      sub_mul,one_mul,Equilibrium.Heat.number,mul_assoc,square,mul_zero,sub_zero]
  rw [mul_add,mul_assoc,skip.eq,← mul_assoc,left,zero_mul,zero_add,mul_assoc,right]

theorem port_mul (ne : i ≠ j) :
    port i j * opposite i j = occ i * occ j := by
  have shape : port i j = (1/2 : ℂ) •
      ((occ i + occ j) + (star (lower i) * lower j + star (lower j) * lower i)) := by
    rw [port,star_add,add_mul,mul_add,mul_add]
    unfold Equilibrium.Heat.number
    congr 1
    abel
  have rev := hop_total ne.symm
  rw [add_comm (occ j)] at rev
  rw [eq_sub_of_add_eq' (port_sum i j),mul_sub,(port_proj ne).isIdempotentElem.eq,
    shape,smul_mul_assoc,add_mul,total_square ne,add_mul,hop_total ne,rev]
  module

theorem port_comm (ne : i ≠ j) : Commute (port i j) (opposite i j) := by
  have e := congrArg star (port_mul ne)
  rw [star_mul,star_mul,(opposite_proj ne).isSelfAdjoint.star_eq,
    (port_proj ne).isSelfAdjoint.star_eq,(number_proj j).isSelfAdjoint.star_eq,
    (number_proj i).isSelfAdjoint.star_eq,← (commuting ne).eq] at e
  exact (port_mul ne).trans e.symm

end
end Physics.FieldMemory

namespace Physics.FieldMemory
noncomputable section
open Palomar
open scoped Topology
universe u v
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 160000

variable {A : Palomar.Algebra}

/-- Two field carriers describe the same mode up to a unit phase. -/
def Aligned (α : FlowFor A) (L R : ↥A) (t : ℝ) : Prop :=
  ∃ c : ℂ, ‖c‖ = 1 ∧ α t L = c • R

def occOf (L : ↥A) : ↥A := (1/2 : ℂ) • (star L * L)

theorem Aligned.transfer {α : FlowFor A} {L R : ↥A} {t : ℝ} (e : Aligned α L R t) :
    α t (occOf L) = occOf R := by
  obtain ⟨c,n,e⟩ := e
  have k : star c * c = 1 := by
    rw [Complex.star_def,mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,n]
    norm_num
  rw [occOf,map_smul,map_mul,map_star,e,star_smul,smul_mul_assoc,mul_smul_comm,
    smul_smul (star c),k,one_smul]
  rfl

open Equilibrium.Heat FieldTheory.Vacuum FieldTheory.Vacuum.WeylBasis
open FieldTheory.Vacuum.WeylOccupation FieldTheory.Vacuum.FieldEvolution
open FieldTheory.Vacuum.Evolution
variable {i j : Mode}

/-- A CAR commutator retrieves the carrier from its occupation. -/
private theorem retrieve (a b : FieldAlgebra)
    (car : a * star b + star b * a = 1) (anti : a * b = -(b * a)) :
    a * occOf b - occOf b * a = (1/2 : ℂ) • b := by
  unfold occOf
  rw [mul_smul_comm,smul_mul_assoc,← smul_sub,← mul_assoc,eq_sub_of_add_eq car,
    sub_mul,one_mul,mul_assoc (star b) a b,anti,mul_neg,sub_neg_eq_add,← mul_assoc,
    add_sub_cancel_right]

theorem recover_plus (ne : i ≠ j) :
    lower i * port i j - port i j * lower i = (1/2 : ℂ) • (lower i + lower j) := by
  apply retrieve
  · rw [star_add,mul_add,add_mul,anticomm' ne,eq_sub_of_add_eq (mixed i)]
    unfold Equilibrium.Heat.number
    abel
  · rw [mul_add,add_mul,square,anticomm i j]
    abel

theorem recover_minus (ne : i ≠ j) :
    lower i * opposite i j - opposite i j * lower i = (1/2 : ℂ) • (lower i - lower j) := by
  apply retrieve
  · rw [star_sub,mul_sub,sub_mul,anticomm' ne,eq_sub_of_add_eq (mixed i)]
    unfold Equilibrium.Heat.number
    abel
  · rw [mul_sub,sub_mul,square,anticomm i j]
    abel

theorem transfer_iff (ne : i ≠ j) (t : ℝ) :
    fieldEvolution t (port i j) = opposite i j ↔
    Aligned fieldEvolution (lower i + lower j) (lower i - lower j) t := by
  refine ⟨fun e => ⟨phase (gap i) t,norm_phase _ _,?_⟩,Aligned.transfer⟩
  have k := congrArg (fieldEvolution t) (recover_plus ne)
  rw [map_sub,map_mul,map_mul,e,lower_spectrum i t,smul_mul_assoc,mul_smul_comm,
    ← smul_sub,recover_minus ne,map_smul,smul_comm] at k
  exact (smul_right_injective _ (show (1/2 : ℂ) ≠ 0 by norm_num)) k.symm

/-- Perfect transfer occurs at an intrinsic half period. -/
theorem aligns {t : ℝ} (e : t * (gap j - gap i) = Real.pi) :
    Aligned fieldEvolution (lower i + lower j) (lower i - lower j) t := by
  have q : phase (gap j) t = -phase (gap i) t := by
    have g : -(t * gap j) = -(t * gap i) + -Real.pi := by linarith
    rw [phase,phase,g,Complex.ofReal_add,add_mul,Complex.exp_add]
    simp
  refine ⟨phase (gap i) t,norm_phase _ _,?_⟩
  rw [map_add,lower_spectrum i t,lower_spectrum j t,q,neg_smul,smul_sub,sub_eq_add_neg]

theorem gaps {r : ℝ} (pos : 0 < r) :
    ∃ (i j : Mode) (t : ℝ), i ≠ j ∧ t ∈ Set.Ioo 0 r ∧ t * (gap j - gap i) = Real.pi := by
  obtain ⟨n,hn⟩ := exists_nat_gt (Real.pi / r)
  have np : 0 < (n : ℝ) := lt_trans (by positivity) hn
  obtain ⟨i,hi⟩ := Frequency.attained 0
  obtain ⟨j,hj⟩ := Frequency.attained n
  have gi : gap i = 3/2 := by rw [gap,hi]; norm_num
  have gj : gap j = n + 3/2 := by rw [gap,hj,abs_neg,abs_of_pos (by positivity)]
  have ne : i ≠ j := by intro e; rw [e] at gi; linarith
  refine ⟨i,j,Real.pi/n,ne,⟨by positivity,?_⟩,?_⟩
  · rw [div_lt_iff₀ np,mul_comm]
    exact (div_lt_iff₀ pos).mp hn
  · rw [gj,gi,add_sub_cancel_right,div_mul_cancel₀ _ np.ne']

end
end Physics.FieldMemory

/-!
# Thermal weights of the rotated occupations

The free swap and stationarity force the two marginal means to agree.
The preserved sum and product then determine all four joint weights.
No independence of the two rotated occupations is assumed.
-/

namespace Physics.FieldMemory
noncomputable section
open Equilibrium.Heat FieldTheory.Vacuum FieldTheory.Vacuum.WeylBasis
open FieldTheory.Vacuum.WeylOccupation FieldTheory.Vacuum.FieldEvolution
open scoped ComplexOrder
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000

variable {i j : Mode} {b : ℝ}

/-- Both outputs have the same occupation mean, including for distinct gaps. -/
theorem marginals (hb : 0 < b)
    (swap : ∃ t, fieldEvolution t (port i j) = opposite i j) :
    (state b (port i j)).re = (fermi b i + fermi b j) / 2 ∧
    (state b (opposite i j)).re = (fermi b i + fermi b j) / 2 := by
  obtain ⟨t,e⟩ := swap
  have match' := fixed hb t (port i j)
  rw [e] at match'
  have total := congrArg (state b) (port_sum i j)
  rw [map_add,map_add,occupation,occupation,match'] at total
  have r := congrArg Complex.re total
  simp only [Complex.add_re,Complex.ofReal_re] at r
  rw [match']
  constructor <;> linarith

/-- The original number projections obey the thermal splitting law.
The double occupation is unchanged under rotation. -/
theorem double_weight (ne : i ≠ j) (b : ℝ) :
    (state b (port i j * opposite i j)).re = fermi b i * fermi b j := by
  have c : Commute (lower j) (Equilibrium.Heat.number i) := other ne.symm true
  rw [port_mul ne,Equilibrium.Heat.split b j _ c.eq,occupation,← Complex.ofReal_mul,
    Complex.ofReal_re,mul_comm]

theorem joint_weights (ne : i ≠ j) (hb : 0 < b)
    (swap : ∃ t, fieldEvolution t (port i j) = opposite i j) (u v : Bool) :
    (state b ((if u then port i j else 1-port i j) *
      (if v then opposite i j else 1-opposite i j))).re =
    let p := fermi b i
    let q := fermi b j
    match u, v with
      | true, true => p*q
      | false, false => (1-p)*(1-q)
      | _, _ => (p*(1-q) + q*(1-p))/2 := by
  obtain ⟨left,right⟩ := marginals hb swap
  cases u <;> cases v <;>
    simp only [Bool.false_eq_true,ite_false,ite_true,sub_mul,mul_sub,one_mul,mul_one,
      map_sub,Complex.sub_re,(spec b).1,Complex.one_re,left,right,double_weight ne b] <;>
    ring

private theorem vacant (b : ℝ) (k : Mode) : 0 < 1 - fermi b k := by
  apply sub_pos.mpr
  unfold fermi
  exact (div_lt_one (by positivity)).mpr (lt_add_of_pos_right _ (Real.exp_pos _))

theorem full_support (ne : i ≠ j) (hb : 0 < b)
    (swap : ∃ t, fieldEvolution t (port i j) = opposite i j) (u v : Bool) :
    0 < (state b ((if u then port i j else 1-port i j) *
      (if v then opposite i j else 1-opposite i j))).re := by
  rw [joint_weights ne hb swap]
  have p := fermi_pos b i
  have q := fermi_pos b j
  have a := vacant b i
  have c := vacant b j
  cases u <;> cases v <;> dsimp only <;> positivity

end
end Physics.FieldMemory

namespace Physics.FieldMemory
noncomputable section
open Equilibrium.Heat FieldTheory.Vacuum FieldTheory.Vacuum.WeylBasis
open FieldTheory.Vacuum.WeylOccupation FieldTheory.Vacuum.FieldEvolution
open FieldTheory.Vacuum.Evolution
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000

def armed (i j : Mode) : FieldAlgebra := (1 - port i j) * opposite i j
def emptyPair (i j : Mode) : FieldAlgebra := (1 - port i j) * (1 - opposite i j)

variable {i j : Mode}

private theorem weight (a b t : ℝ) :
    star ((phase a t - phase b t)/2) * ((phase a t - phase b t)/2) =
      (((1 - Real.cos ((b-a)*t))/2 : ℝ) : ℂ) := by
  have unit (x : ℝ) : star (phase x t) * phase x t = 1 := by
    rw [Complex.star_def,mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_phase]
    norm_num
  have plus : star (phase b t) * phase a t =
      Complex.exp (((b:ℂ) - a) * t * Complex.I) := by
    rw [Single.star_phase,phase,phase,← Complex.exp_add]
    push_cast
    ring_nf
  have minus : star (phase a t) * phase b t =
      Complex.exp (-(((b:ℂ) - a) * t) * Complex.I) := by
    rw [Single.star_phase,phase,phase,← Complex.exp_add]
    push_cast
    ring_nf
  push_cast
  rw [Complex.cos,star_div₀,star_sub,show star (2:ℂ) = 2 from Complex.conj_ofNat 2]
  linear_combination (unit a + unit b - plus - minus)/4

private theorem consumes (ne : i ≠ j) :
    (lower i + lower j) * port i j = lower i + lower j := by
  let A := lower i + lower j
  have nil : A * A = 0 := by
    unfold A
    rw [add_mul,mul_add,mul_add,square,square,anticomm i j]
    abel
  have car : A * star A + star A * A = 1 + 1 := by
    simp only [A,star_add,add_mul,mul_add]
    rw [anticomm' ne,anticomm' ne.symm,eq_sub_of_add_eq (mixed i),eq_sub_of_add_eq (mixed j)]
    unfold Equilibrium.Heat.number
    abel
  change A * ((1/2 : ℂ) • (star A * A)) = A
  rw [mul_smul_comm,← mul_assoc,eq_sub_of_add_eq car,sub_mul,add_mul,one_mul,
    mul_assoc,nil,mul_zero,sub_zero]
  module

/-- Restrict to any self-adjoint operator with the symmetric mode empty.
Only the antisymmetric amplitude can contribute to a later occupation. -/
private theorem compression (ne : i ≠ j) (t : ℝ) (P : FieldAlgebra)
    (sa : star P = P) (vacant : port i j * P = 0) :
    P * fieldEvolution t (port i j) * P =
      (((1 - Real.cos ((gap j-gap i)*t))/2 : ℝ) : ℂ) • (P * opposite i j * P) := by
  let a := phase (gap i) t
  let b := phase (gap j) t
  let A := lower i + lower j
  let B := lower i - lower j
  have out : A * P = 0 := by
    calc
      _ = (A * port i j) * P := by rw [show A * port i j = A from consumes ne]
      _ = 0 := by rw [mul_assoc,vacant,mul_zero]
  have decomp : fieldEvolution t A = ((a+b)/2) • A + ((a-b)/2) • B := by
    unfold A B a b
    rw [map_add,lower_spectrum i t,lower_spectrum j t]
    module
  have act : fieldEvolution t A * P = ((a-b)/2) • (B * P) := by
    rw [decomp,add_mul,smul_mul_assoc,out,smul_zero,zero_add,smul_mul_assoc]
  have sandwich (Z : FieldAlgebra) :
      P * ((1/2 : ℂ) • (star Z * Z)) * P =
        (1/2 : ℂ) • (star (Z*P) * (Z*P)) := by
    rw [star_mul,sa,mul_smul_comm,smul_mul_assoc]
    simp only [mul_assoc]
  rw [port,map_smul,map_mul,map_star,sandwich,opposite,sandwich]
  change (1/2 : ℂ) • (star (fieldEvolution t A * P) * (fieldEvolution t A * P)) =
    _ • ((1/2 : ℂ) • (star (B * P) * (B * P)))
  rw [act,star_smul,smul_mul_assoc,mul_smul_comm,smul_smul (star ((a-b)/2)),
    show star ((a-b)/2) * ((a-b)/2) = _ from weight (gap i) (gap j) t,smul_comm]

theorem armed_profile (ne : i ≠ j) (t : ℝ) :
    armed i j * fieldEvolution t (port i j) * armed i j =
      (((1 - Real.cos ((gap j-gap i)*t))/2 : ℝ) : ℂ) • armed i j := by
  have sa : star (armed i j) = armed i j := by
    rw [armed,star_mul,star_sub,star_one,(port_proj ne).isSelfAdjoint.star_eq,
      (opposite_proj ne).isSelfAdjoint.star_eq,mul_sub,sub_mul,mul_one,one_mul,(port_comm ne).eq]
  have vacant : port i j * armed i j = 0 := by
    rw [armed,← mul_assoc,mul_sub,mul_one,(port_proj ne).isIdempotentElem.eq,sub_self,zero_mul]
  have full : armed i j * opposite i j = armed i j := by
    rw [armed,mul_assoc,(opposite_proj ne).isIdempotentElem.eq]
  have idem : armed i j * armed i j = armed i j := by
    have left := congrArg star vacant
    rw [star_mul,sa,(port_proj ne).isSelfAdjoint.star_eq,star_zero] at left
    calc
      _ = armed i j * ((1 - port i j) * opposite i j) := rfl
      _ = armed i j := by rw [← mul_assoc,mul_sub,mul_one,left,sub_zero,full]
  rw [compression ne t _ sa vacant,full,idem]

theorem empty_profile (ne : i ≠ j) (t : ℝ) :
    emptyPair i j * fieldEvolution t (port i j) * emptyPair i j = 0 := by
  have sa : star (emptyPair i j) = emptyPair i j := by
    simp only [emptyPair,star_mul,star_sub,star_one,(port_proj ne).isSelfAdjoint.star_eq,
      (opposite_proj ne).isSelfAdjoint.star_eq,mul_sub,sub_mul,mul_one,one_mul,(port_comm ne).eq]
  have vacant : port i j * emptyPair i j = 0 := by
    rw [emptyPair,← mul_assoc,mul_sub (port i j),mul_one,(port_proj ne).isIdempotentElem.eq,sub_self,zero_mul]
  have none : emptyPair i j * opposite i j = 0 := by
    rw [emptyPair,mul_assoc,sub_mul 1 (opposite i j),one_mul,(opposite_proj ne).isIdempotentElem.eq,
      sub_self,mul_zero]
  rw [compression ne t _ sa vacant,none,zero_mul,smul_zero]

end
end Physics.FieldMemory

namespace Physics.FieldMemory
noncomputable section
open Palomar
open scoped Topology
universe u v
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 160000

variable {A : Palomar.Algebra} {P Q : ↥A}

/-- The truth sector of one projection. -/
def select (X : ↥A) (b : Bool) := if b then X else 1-X

/-- The source is the odd occupation of the two-mode sector.
Its definition refers to no time, trajectory, measurement, or outcome. -/
def odd (P Q : ↥A) := P + Q - (P*Q + P*Q)

/-- The joint spectral projection for input bit b and initial memory m.
The physical occupations are m and b xor m. -/
def sector (P Q : ↥A) (b m : Bool) := select P m * select Q (b ^^ m)

theorem sector_proj (p : IsStarProjection P) (q : IsStarProjection Q)
    (c : Commute P Q) (b m : Bool) : IsStarProjection (sector P Q b m) := by
  have u : IsStarProjection (select P m) := by cases m; exact p.one_sub; exact p
  have v : IsStarProjection (select Q (b ^^ m)) := by
    cases b ^^ m; exact q.one_sub; exact q
  have w : Commute (select P m) Q := by
    cases m; exact (Commute.one_left Q).sub_left c; exact c
  exact u.mul v (by cases b ^^ m; exact (Commute.one_right _).sub_right w; exact w)

theorem sector_total (P Q : ↥A) :
    sector P Q false false + sector P Q true false +
      (sector P Q false true + sector P Q true true) = 1 := by
  simp only [sector,select,Bool.false_xor,Bool.true_xor,Bool.not_true,Bool.not_false,
    Bool.false_eq_true,ite_false,ite_true,mul_sub,mul_one,sub_mul,one_mul]
  abel

theorem sector_ext {X Y : ↥A}
    (h : ∀ b m, sector P Q b m * X = sector P Q b m * Y) : X = Y := by
  have e : (sector P Q false false + sector P Q true false +
      (sector P Q false true + sector P Q true true)) * X =
      (sector P Q false false + sector P Q true false +
      (sector P Q false true + sector P Q true true)) * Y := by
    simp only [add_mul,h]
  rwa [sector_total,one_mul,one_mul] at e

theorem select_value (p : IsStarProjection P) (b : Bool) :
    select P b * P = if b then select P b else 0 := by
  cases b <;> simp [select,sub_mul,p.isIdempotentElem.eq]

theorem stored (p : IsStarProjection P) (c : Commute P Q) (b m : Bool) :
    sector P Q b m * P = if m then sector P Q b m else 0 := by
  have w : Commute P (select Q (b ^^ m)) := by
    cases b ^^ m; exact (Commute.one_right _).sub_right c; exact c
  rw [sector,mul_assoc,← w.eq,← mul_assoc,select_value p]
  cases m <;> simp

theorem other_bit (q : IsStarProjection Q) (b m : Bool) :
    sector P Q b m * Q = if b ^^ m then sector P Q b m else 0 := by
  rw [sector,mul_assoc,select_value q]
  cases b ^^ m <;> simp

theorem source_bit (p : IsStarProjection P) (q : IsStarProjection Q)
    (c : Commute P Q) (b m : Bool) :
    sector P Q b m * odd P Q = if b then sector P Q b m else 0 := by
  rw [odd,mul_sub,mul_add,mul_add,← mul_assoc,stored p c,other_bit q]
  cases b <;> cases m <;> simp [other_bit q]

theorem odd_proj (p : IsStarProjection P) (q : IsStarProjection Q)
    (c : Commute P Q) : IsStarProjection (odd P Q) := by
  rw [isStarProjection_iff']
  refine ⟨sector_ext (P := P) (Q := Q) fun b m => ?_,?_⟩
  · rw [← mul_assoc,source_bit p q c]
    cases b <;> simp [source_bit p q c]
  · have m := (p.mul q c).isSelfAdjoint
    exact ((p.isSelfAdjoint.add q.isSelfAdjoint).sub (m.add m)).star_eq

/-- A reversible logical write. The source is common to all four
sectors. An arbitrary old memory value is allowed. -/
def Writes (α : FlowFor A) (P Q : ↥A) (t : ℝ) : Prop :=
  ∀ b m : Bool, sector P Q b m * α t P =
    if b ^^ m then sector P Q b m else 0

theorem writes_iff (q : IsStarProjection Q) (α : FlowFor A) (t : ℝ) :
    Writes α P Q t ↔ α t P = Q := by
  refine ⟨fun w => sector_ext (P := P) (Q := Q) fun b m =>
    (w b m).trans (other_bit q b m).symm,fun e b m => ?_⟩
  rw [e,other_bit q]

end
end Physics.FieldMemory

namespace Physics.FieldMemory
noncomputable section
open Palomar
open scoped Topology
universe u v
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 160000

/-- A register consists entirely of two elements of the field algebra.
The plus and minus combinations used below have squared normalization 2.
The factor 1/2 in occOf compensates for this. -/
structure Register (A : Palomar.Algebra) where
  plus : ↥A
  minus : ↥A

variable {A : Palomar.Algebra} (R : Register A)

def Register.memory := occOf R.plus
def Register.partner := occOf R.minus
def Register.input := odd R.memory R.partner
def Register.cell := sector R.memory R.partner
def Register.matchAt (α : FlowFor A) := Aligned α R.plus R.minus
def Register.writeAt (α : FlowFor A) := Writes α R.memory R.partner

/-- The observable on the fixed memory, conditioned on its initial
occupation being zero and on the value of the conserved input. -/
def Register.read (α : FlowFor A) (φ : StateFor A) (b : Bool) (t : ℝ) :=
  JointField.conditional φ (R.cell b false) (α t R.memory)

/-- Properties to be derived from the public law, including the whole
time profile on both blank sectors. No gate or impact pulse is an argument. -/
structure Operates (α : FlowFor A) (φ : StateFor A) (w d : ℝ) : Prop where
  mem : IsStarProjection R.memory
  aux : IsStarProjection R.partner
  compat : Commute R.memory R.partner
  conserved : ∀ t, α t R.input = R.input
  supported : ∀ b m, 0 < (φ (R.cell b m)).re
  carrier : ∀ t, α t R.memory = R.partner ↔ R.matchAt α t
  half : R.matchAt α d
  precise : ∀ t, R.cell true false * α t R.memory * R.cell true false =
    (((1 - Real.cos (w*t))/2 : ℝ) : ℂ) • R.cell true false
  zero : ∀ t, R.cell false false * α t R.memory * R.cell false false = 0

section Native

open Equilibrium.Heat FieldTheory.Vacuum FieldTheory.Vacuum.WeylBasis
open FieldTheory.Vacuum.WeylOccupation FieldTheory.Vacuum.FieldEvolution
open FieldTheory.Vacuum.Evolution
variable {i j : Mode}

def rotated (i j : Mode) : Register Palomar.stockAlgebra :=
  ⟨lower i + lower j,lower i - lower j⟩

theorem parity_conserved (ne : i ≠ j) (t : ℝ) :
    fieldEvolution t (odd (port i j) (opposite i j)) = odd (port i j) (opposite i j) := by
  rw [odd,port_sum,port_mul ne]
  simp only [map_sub,map_add,map_mul,JointField.fixed_number]

theorem native_register (ne : i ≠ j) {d : ℝ} (eq : d*(gap j-gap i) = Real.pi)
    {b : ℝ} (hb : 0 < b) :
    Operates (rotated i j) fieldEvolution (Equilibrium.Heat.state b) (gap j-gap i) d := by
  have sw : ∃ t, fieldEvolution t (port i j) = opposite i j :=
    ⟨d,(transfer_iff ne d).mpr (aligns eq)⟩
  exact ⟨port_proj ne,opposite_proj ne,port_comm ne,parity_conserved ne,
    fun bit m => full_support ne hb sw m (bit ^^ m),transfer_iff ne,aligns eq,
    armed_profile ne,empty_profile ne⟩

end Native

private def universal (r : ℝ) (p : Σ A : Palomar.Algebra, FullSpinor → ↥A) : Prop :=
  ∃ (M : Register p.1) (w d : ℝ), d ∈ Set.Ioo 0 r ∧ d*w = Real.pi ∧
    ∀ (L : Type u) (G : Type v) (S : Consequence L G) (z : CandidateFor p.1),
      z ∈ physicalModelsFor p.1 p.2 S → ∀ h b,
        Operates M (z.2 h).flow ((z.2 h).family b) w d

/-- One register works before the choice of inference system, temperature,
positive calibration or geometry. Transfer times can be arbitrarily short. -/
theorem autonomous {r : ℝ} (pos : 0 < r) :
    ∃ (M : Register Palomar.fieldAlgebra) (w d : ℝ), d ∈ Set.Ioo 0 r ∧ d*w = Real.pi ∧
      ∀ (L : Type u) (G : Type v) (S : Consequence L G) (z : Palomar.Candidate),
        z ∈ Palomar.physicalModels S → ∀ h b,
          Operates M (z.2 h).flow ((z.2 h).family b) w d := by
  change universal.{u,v} r ⟨Palomar.fieldAlgebra,Palomar.field⟩
  rw [Palomar.field_pair_eq]
  obtain ⟨i,j,d,ne,hd,eq⟩ := gaps pos
  refine ⟨rotated i j,_,d,hd,eq,fun L G S z hz h b => ?_⟩
  obtain ⟨y,hy,rfl⟩ := (Palomar.models_iff S z).mp hz
  obtain ⟨_,rfl⟩ := (Physics.exact_answer S.stock y).mp hy
  exact native_register ne eq b.property

end
end Physics.FieldMemory

namespace Physics.FieldMemory
noncomputable section

/-- The real response of a single oscillating mode. -/
def response (w t : ℝ) := (1 - Real.cos (w*t))/2

theorem response_bounds (w t : ℝ) : response w t ∈ Set.Icc 0 1 := by
  obtain ⟨lo,hi⟩ := Real.cos_mem_Icc (w*t)
  unfold response
  exact ⟨by linarith,by linarith⟩

theorem positive_frequency {d w : ℝ} (hd : 0 < d) (hw : d*w = Real.pi) : 0 < w :=
  pos_of_mul_pos_right (hw.symm ▸ Real.pi_pos : 0 < d*w) hd.le

theorem response_pos {d w : ℝ} (hd : 0 < d) (hw : d*w = Real.pi)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 (2*d)) : 0 < response w t := by
  have h := positive_frequency hd hw
  have lo := mul_pos h ht.1
  have hi : w*t < 2*Real.pi := by nlinarith [mul_lt_mul_of_pos_left ht.2 h]
  have lt : Real.cos (w*t) < 1 := by
    refine lt_of_le_of_ne (Real.cos_le_one _) ?_
    exact fun e => lo.ne' ((Real.cos_eq_one_iff_of_lt_of_lt
      (by linarith [Real.pi_pos]) hi).mp e)
  unfold response
  linarith

/-- The first complete cycle has a unique maximum. -/
theorem peak {d w : ℝ} (hd : 0 < d) (hw : d*w = Real.pi)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 (2*d)) : response w t = 1 ↔ t = d := by
  have h := positive_frequency hd hw
  have lo := mul_pos h ht.1
  have hi : w*t < 2*Real.pi := by nlinarith [mul_lt_mul_of_pos_left ht.2 h]
  unfold response
  constructor
  · intro e
    have c : Real.cos (w*t - Real.pi) = 1 := by rw [Real.cos_sub_pi]; linarith
    have r := (Real.cos_eq_one_iff_of_lt_of_lt
      (by linarith [Real.pi_pos] : -(2*Real.pi) < w*t - Real.pi)
      (by linarith [Real.pi_pos])).mp c
    exact mul_left_cancel₀ h.ne' (by nlinarith)
  · rintro rfl
    rw [mul_comm w,hw,Real.cos_pi]
    norm_num

theorem retained {d w : ℝ} (hd : 0 < d) (hw : d*w = Real.pi)
    {t : ℝ} (ht : t ∈ Set.Ioo (d/2) (3*d/2)) : 1/2 < response w t := by
  have h := positive_frequency hd hw
  have lo : Real.pi/2 < w*t := by nlinarith [mul_lt_mul_of_pos_left ht.1 h]
  have hi : w*t < Real.pi + Real.pi/2 := by nlinarith [mul_lt_mul_of_pos_left ht.2 h]
  unfold response
  linarith [Real.cos_neg_of_pi_div_two_lt_of_lt lo hi]

theorem first_half {d w : ℝ} (hd : 0 < d) (hw : d*w = Real.pi)
    {t : ℝ} (ht : t ∈ Set.Ioc 0 (d/2)) : response w t ≤ 1/2 := by
  have h := positive_frequency hd hw
  have lo : -(Real.pi/2) ≤ w*t := by linarith [mul_pos h ht.1, Real.pi_pos]
  have hi : w*t ≤ Real.pi/2 := by nlinarith [mul_le_mul_of_nonneg_left ht.2 h.le]
  unfold response
  linarith [Real.cos_nonneg_of_neg_pi_div_two_le_of_le lo hi]

/-- The high state occupies exactly the central half of each first cycle. -/
theorem retained_iff {d w : ℝ} (hd : 0 < d) (hw : d*w = Real.pi)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 (2*d)) :
    1/2 < response w t ↔ t ∈ Set.Ioo (d/2) (3*d/2) := by
  refine ⟨fun high => ⟨lt_of_not_ge (fun e => high.not_ge (first_half hd hw ⟨ht.1,e⟩)),?_⟩,
    retained hd hw⟩
  by_contra! late
  have low := first_half hd hw (t := 2*d - t) ⟨by linarith [ht.2],by linarith⟩
  have e : w * (2*d - t) = 2*Real.pi - w*t := by rw [← hw]; ring
  rw [response,e,Real.cos_two_pi_sub] at low
  exact high.not_ge low

end
end Physics.FieldMemory

/-!
# Return of the full public field evolution

A fixed readout of the free orbit revisits its initial value arbitrarily
late. This holds for any initial functional, without a stationarity
hypothesis. It does not rule out finite retention, a time-dependent
readout or a change of the evolution by an interaction.
-/

namespace Physics.FieldMemory
open Palomar
noncomputable section
universe u v w
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000

private def simultaneous (d : Σ A : Palomar.Algebra, FullSpinor → ↥A) : Prop :=
  ∀ (L : Type u) (G : Type v) (S : Consequence L G) (z : CandidateFor d.1),
    z ∈ physicalModelsFor d.1 d.2 S → ∀ h : Cal,
      Function.Periodic (z.2 h).flow (4 * Real.pi) ∧
      ∀ s : ℝ, 0 < s → (z.2 h).flow s = (z.2 h).flow 0 → 4 * Real.pi ≤ s

variable {L : Type u} {G : Type v} {S : Consequence L G} {z : Palomar.Candidate}

/-- The entire automorphism has least positive return time 4π.
Individual modes or readouts can have shorter periods. -/
theorem period (hz : z ∈ Palomar.physicalModels S) (h : Cal) :
    Function.Periodic (z.2 h).flow (4 * Real.pi) ∧
    ∀ s : ℝ, 0 < s → (z.2 h).flow s = (z.2 h).flow 0 → 4 * Real.pi ≤ s := by
  suffices k : simultaneous.{u,v} ⟨Palomar.fieldAlgebra,Palomar.field⟩ from k L G S z hz h
  rw [field_pair_eq]
  intro L' G' S' z' hz' h'
  obtain ⟨y,hy,rfl⟩ := (Palomar.models_iff S' z').mp hz'
  obtain ⟨_,rfl⟩ := (Physics.exact_answer S'.stock y).mp hy
  exact ⟨Physics.Frequency.full,Physics.Frequency.least⟩

theorem recurs (hz : z ∈ Palomar.physicalModels S) (h : Cal) (t : ℝ)
    (X : ↥Palomar.fieldAlgebra) :
    (z.2 h).flow (t + 4*Real.pi) X = (z.2 h).flow t X := by
  rw [(period hz h).1 t]

theorem initial (hz : z ∈ Palomar.physicalModels S) (h : Cal)
    (X : ↥Palomar.fieldAlgebra) : (z.2 h).flow 0 X = X := by
  apply ((z.2 h).flow 0).injective
  change (z.2 h).flow 0 ((z.2 h).flow 0 X) = (z.2 h).flow 0 X
  rw [← (PassiveDynamics.stationary hz).add,zero_add]

/-- A single arbitrarily late return works for every calibration,
observable and relative delay simultaneously. -/
theorem late (hz : z ∈ Palomar.physicalModels S) (T : ℝ) :
    ∃ P : ℝ, T < P ∧ ∀ h : Cal, Function.Periodic (z.2 h).flow P := by
  obtain ⟨n,hn⟩ := exists_nat_gt (T / (4 * Real.pi))
  exact ⟨n * (4 * Real.pi), (div_lt_iff₀ (by positivity)).mp hn,
    fun h => (period hz h).1.nat_mul n⟩

/-- Grant a readout the whole evolution relative to the evaluation time,
including all calibrations and arbitrary relative delays. -/
def history (z : Palomar.Candidate) (t : ℝ) : Cal → FlowFor Palomar.fieldAlgebra :=
  fun h s => (z.2 h).flow (s + t)

/-- Any fixed condition on such a record that holds eventually must have
held at every time. No continuity or computability assumption is used. -/
theorem eventual_iff (hz : z ∈ Palomar.physicalModels S)
    (Q : (Cal → FlowFor Palomar.fieldAlgebra) → Prop) :
    (∀ᶠ t in Filter.atTop, Q (history z t)) ↔ ∀ t, Q (history z t) := by
  refine ⟨fun e t => ?_,Filter.Eventually.of_forall⟩
  obtain ⟨T,hT⟩ := Filter.eventually_atTop.1 e
  obtain ⟨P,hp,per⟩ := late hz (T-t)
  have ret : history z (t+P) = history z t := by
    funext h s
    unfold history
    rw [← add_assoc,per h (s+t)]
  rw [← ret]
  exact hT _ (by linarith)

/-- In particular no processing of one freely evolved observable can
permanently differ from the initial reading. The decoder may include any
fixed state, stationary or otherwise. -/
theorem no_permanent_change (hz : z ∈ Palomar.physicalModels S)
    (h : Cal) (X : ↥Palomar.fieldAlgebra) {Y : Type w}
    (decode : ↥Palomar.fieldAlgebra → Y) :
    ¬ (∀ᶠ t in Filter.atTop, decode ((z.2 h).flow t X) ≠ decode X) := by
  intro e
  obtain ⟨T,hT⟩ := Filter.eventually_atTop.1 e
  obtain ⟨P,hp,per⟩ := late hz T
  apply hT P hp.le
  rw [(per h).eq,initial hz]

/-- For an arbitrary initial state and a bit reader, there are
arbitrarily late times at which the original bit is seen again. -/
theorem bit_returns (hz : z ∈ Palomar.physicalModels S)
    (h : Cal) (X : ↥Palomar.fieldAlgebra) (φ : StateFor Palomar.fieldAlgebra)
    (read : ℂ → Bool) (T : ℝ) :
    ∃ t : ℝ, T < t ∧ read (φ ((z.2 h).flow t X)) = read (φ X) := by
  obtain ⟨P,hp,per⟩ := late hz T
  exact ⟨P,hp,by rw [(per h).eq,initial hz]⟩

end
end Physics.FieldMemory

namespace Physics.FieldMemory
noncomputable section
open Palomar
open scoped Topology
universe u v
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 160000

namespace Operates

variable {A : Palomar.Algebra} {R : Register A} {α : FlowFor A}
  {φ : StateFor A} {w d : ℝ} (run : Operates R α φ w d)

include run

theorem inputs : IsStarProjection R.input := odd_proj run.mem run.aux run.compat

theorem cell_proj (b m : Bool) : IsStarProjection (R.cell b m) :=
  sector_proj run.mem run.aux run.compat b m

theorem live (b m : Bool) : φ (R.cell b m) ≠ 0 := by
  intro e
  have pos := run.supported b m
  rw [e,Complex.zero_re] at pos
  exact lt_irrefl _ pos

theorem before (b m : Bool) :
    R.cell b m * R.input = (if b then R.cell b m else 0) ∧
    R.cell b m * R.memory = (if m then R.cell b m else 0) :=
  ⟨source_bit run.mem run.aux run.compat b m,stored run.mem run.compat b m⟩

/-- An exact equivalence of a relation between carriers and a relation
between four occupation sectors. Neither definition invokes the other. -/
theorem write_iff (t : ℝ) : R.writeAt α t ↔ R.matchAt α t :=
  (writes_iff run.aux α t).trans (run.carrier t)

theorem half_write : R.writeAt α d := (run.write_iff d).mpr run.half

/-- On the entire blank subspace, the discrepancy is zero as an operator.
The identity can be tested against any state and any subsequent operator. -/
theorem blank_transfer {t : ℝ} (hit : R.matchAt α t) :
    (1-R.memory) * (α t R.memory - R.input) = 0 := by
  have e : 1-R.memory = R.cell false false + R.cell true false := by
    change 1-R.memory = (1-R.memory)*(1-R.partner) + (1-R.memory)*R.partner
    rw [mul_sub,mul_one,sub_add_cancel]
  have bit (b : Bool) : R.cell b false * α t R.memory = R.cell b false * R.input :=
    ((run.write_iff t).mpr hit b false).trans (by
      rw [(run.before b false).1,Bool.xor_false]; rfl)
  rw [e,add_mul,mul_sub,mul_sub,bit,bit,sub_self,sub_self,add_zero]

/-- The input remains available. This equation holds in front of any
subsequent observable, including an observable that does not commute
with the memory. -/
theorem continuation {t : ℝ} (hit : R.matchAt α t) (b m : Bool) (Y : ↥A) :
    JointField.conditional φ (R.cell b m) (α t R.memory * Y) =
      if b ^^ m then JointField.conditional φ (R.cell b m) Y else 0 := by
  have h : R.cell b m * α t R.memory = if b ^^ m then R.cell b m else 0 :=
    (run.write_iff t).mpr hit b m
  rw [JointField.conditional,← mul_assoc (R.cell b m),h]
  cases b ^^ m <;> simp [JointField.conditional]

theorem read_profile (b : Bool) (t : ℝ) :
    R.read α φ b t = if b then (response w t : ℂ) else 0 := by
  unfold Register.read JointField.conditional
  cases b
  · rw [run.zero,map_zero,zero_div]
    rfl
  · rw [run.precise,map_smul,smul_eq_mul,mul_div_cancel_right₀ _ (run.live true false)]
    rfl

theorem read_exact {t : ℝ} (hit : R.matchAt α t) (b : Bool) :
    R.read α φ b t = if b then 1 else 0 := by
  have h := run.continuation hit b false 1
  have one : JointField.conditional φ (R.cell b false) 1 = 1 := by
    rw [JointField.conditional,mul_one,(run.cell_proj b false).isIdempotentElem.eq,
      div_self (run.live b false)]
  rw [mul_one,one,Bool.xor_false] at h
  exact h

theorem exact_time (hd : 0 < d) (hw : d*w = Real.pi) {t : ℝ}
    (ht : t ∈ Set.Ioo 0 (2*d)) : R.writeAt α t ↔ t = d := by
  refine ⟨fun e => ?_,fun h => h.symm ▸ run.half_write⟩
  have out := run.read_exact ((run.write_iff t).mp e) true
  rw [run.read_profile] at out
  exact (peak hd hw ht).mp (by simpa using out)

/-- The fixed projector gives a reliable threshold on its conditional
mean for an open interval after perfect transfer. -/
theorem delayed_bit (hd : 0 < d) (hw : d*w = Real.pi) {s : ℝ}
    (hs : s ∈ Set.Ico 0 (d/2)) (b : Bool) :
    1/2 < (R.read α φ b (d+s)).re ↔ b = true := by
  have p := retained hd hw (t := d+s) ⟨by linarith [hs.1],by linarith [hs.2]⟩
  rw [run.read_profile]
  cases b <;> norm_num
  exact p

/-- The fixed mode starts transferring before alignment. -/
theorem already_changing (hd : 0 < d) (hw : d*w = Real.pi) {s : ℝ} (hs : s ∈ Set.Ioo 0 d) :
    (R.read α φ true s).re ∈ Set.Ioo 0 1 := by
  have h : s ∈ Set.Ioo 0 (2*d) := ⟨hs.1,by linarith [hs.2]⟩
  rw [run.read_profile,ite_eq_left rfl,Complex.ofReal_re]
  exact ⟨response_pos hd hw h,lt_of_le_of_ne (response_bounds w s).2
    (fun e => hs.2.ne ((peak hd hw h).mp e))⟩

end Operates

end
end Physics.FieldMemory

namespace Physics.FieldMemory
noncomputable section
open Palomar
open scoped Topology
universe u v
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 160000

/-- The reversible bit update with a putative control X and a memory P.
X need not even be assumed to be a projection in the uniqueness theorem. -/
def toggle {A : Palomar.Algebra} (X P : ↥A) := (1-X)*P + X*(1-P)

theorem toggle_injective {A : Palomar.Algebra} {P : ↥A} (p : IsStarProjection P) :
    Function.Injective (fun X => toggle X P) := by
  have recover (X : ↥A) : toggle (toggle X P) P = X := by
    simp only [toggle,sub_mul,mul_sub,mul_one,one_mul,add_mul,mul_assoc,
      p.isIdempotentElem.eq]
    abel
  intro X Y h
  exact (recover X).symm.trans ((congrArg (fun Z => toggle Z P) h).trans (recover Y))

theorem toggle_odd {A : Palomar.Algebra} {P Q : ↥A} (p : IsStarProjection P)
    (c : Commute P Q) : toggle (odd P Q) P = Q := by
  simp only [toggle,odd,sub_mul,mul_sub,mul_one,one_mul,add_mul,mul_assoc,
    ← c.eq,p.isIdempotentElem.eq]
  rw [← mul_assoc P P Q,p.isIdempotentElem.eq]
  abel

/-- The evolution of the memory singles out one and only one control.
It is a conserved field projection. This is uniqueness for the reversible
update shown above, with no restriction to a list of candidate inputs. -/
theorem Operates.unique_control {A : Palomar.Algebra} {R : Register A}
    {α : FlowFor A} {φ : StateFor A} {w d : ℝ} (run : Operates R α φ w d) :
    IsStarProjection R.input ∧ (∀ t, α t R.input = R.input) ∧
    ∀ X, α d R.memory = toggle X R.memory ↔ X = R.input := by
  refine ⟨run.inputs,run.conserved,fun X => ?_⟩
  have eq : α d R.memory = toggle R.input R.memory :=
    ((run.carrier d).mpr run.half).trans (toggle_odd run.mem run.compat).symm
  rw [eq]
  exact ⟨fun h => (toggle_injective run.mem h).symm,fun e => by rw [e]⟩

/-- An intrinsic relation between two freely evolved carriers. -/
def Overlap {A : Palomar.Algebra} (R : Register A) (α : FlowFor A) (s t : ℝ) : Prop :=
  ∃ c : ℂ, ‖c‖ = 1 ∧ α s R.plus = c • α t R.minus

/-- The earlier joint sector is transported by the very same flow.
Both arguments are times in one autonomous evolution. -/
def Transfer {A : Palomar.Algebra} (R : Register A) (α : FlowFor A) (s t : ℝ) : Prop :=
  ∀ b m, α t (R.cell b m) * α s R.memory = if b ^^ m then α t (R.cell b m) else 0

variable {L : Type u} {G : Type v} {S : Consequence L G} {z : Palomar.Candidate}
  {h : Cal} {R : Register Palomar.fieldAlgebra} {β : Temp} {w d : ℝ}

theorem overlap_iff (hz : z ∈ Palomar.physicalModels S)
    (s t : ℝ) : Overlap R (z.2 h).flow s t ↔ R.matchAt (z.2 h).flow (s-t) := by
  refine exists_congr fun c => and_congr_right fun _ => ?_
  have inj : Function.Injective ((z.2 h).flow t) := ((z.2 h).flow t).injective
  conv_rhs => rw [← inj.eq_iff]
  rw [map_smul,← (PassiveDynamics.stationary hz).add,add_sub_cancel]

theorem transfer_lag (hz : z ∈ Palomar.physicalModels S)
    (s t : ℝ) : Transfer R (z.2 h).flow s t ↔ R.writeAt (z.2 h).flow (s-t) := by
  refine forall_congr' fun b => forall_congr' fun m => ?_
  change _ ↔ R.cell b m * (z.2 h).flow (s-t) R.memory =
    if b ^^ m then R.cell b m else 0
  have inj : Function.Injective ((z.2 h).flow t) := ((z.2 h).flow t).injective
  conv_rhs => rw [← inj.eq_iff]
  rw [map_mul,← (PassiveDynamics.stationary hz).add,add_sub_cancel]
  cases b ^^ m <;> simp

/-- At arbitrary time origins, a write occurs exactly at a projective
mode coincidence. This statement contains no condition on spacetime. -/
theorem field_coincidence (hz : z ∈ Palomar.physicalModels S)
    (run : Operates R (z.2 h).flow ((z.2 h).family β) w d) (s t : ℝ) :
    Transfer R (z.2 h).flow s t ↔ Overlap R (z.2 h).flow s t := by
  rw [transfer_lag hz,overlap_iff hz,run.write_iff]

theorem during_transport (hz : z ∈ Palomar.physicalModels S)
    (run : Operates R (z.2 h).flow ((z.2 h).family β) w d) (t : ℝ) :
    Transfer R (z.2 h).flow (d+t) t ∧
      (z.2 h).flow (d+t) R.memory = (z.2 h).flow t R.partner := by
  constructor
  · rw [transfer_lag hz,add_sub_cancel_right]
    exact run.half_write
  rw [add_comm,(PassiveDynamics.stationary hz).add,(run.carrier d).mpr run.half]

/-- Simultaneously evolving two initially distinct modes cannot identify
them. It is relative evolution that produces a transfer. -/
theorem no_equal_time (hz : z ∈ Palomar.physicalModels S)
    (run : Operates R (z.2 h).flow ((z.2 h).family β) w d) (t : ℝ) :
    ¬ Overlap R (z.2 h).flow t t := by
  rw [overlap_iff hz,sub_self]
  intro eq
  have k := run.read_exact eq true
  rw [run.read_profile] at k
  norm_num [response] at k

end
end Physics.FieldMemory

namespace Physics.FieldMemory
noncomputable section
open Palomar
open scoped Topology
universe u v
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 160000

variable {A : Palomar.Algebra} {R : Register A} {α : FlowFor A}
  {φ : StateFor A} {w d : ℝ}

theorem Operates.full_swap (run : Operates R α φ w d) {t : ℝ} (hit : R.matchAt α t) :
    α t R.memory = R.partner ∧ α t R.partner = R.memory := by
  have e := (run.carrier t).mpr hit
  have f : toggle R.input R.memory = R.partner := toggle_odd run.mem run.compat
  have g : toggle R.input R.partner = R.memory := by
    have k : R.input = odd R.partner R.memory := by
      rw [Register.input,odd,odd,run.compat.eq,add_comm R.memory]
    rw [k,toggle_odd run.aux run.compat.symm]
  refine ⟨e,?_⟩
  rw [← f,toggle,map_add,map_mul,map_mul,map_sub,map_one,map_sub,map_one,run.conserved,e]
  exact g

theorem select_comm {P Q : ↥A} (c : Commute P Q) (b m : Bool) :
    Commute (select P b) (select Q m) := by
  have e : Commute (select P b) Q := by
    cases b; exact (Commute.one_left Q).sub_left c; exact c
  cases m; exact (Commute.one_right _).sub_right e; exact e

/-- The evolution permutes the four spectral projections themselves. -/
theorem Operates.move_cell (run : Operates R α φ w d) {t : ℝ} (hit : R.matchAt α t)
    (b m : Bool) : α t (R.cell b (b ^^ m)) = R.cell b m := by
  obtain ⟨p,q⟩ := run.full_swap hit
  have shift (X : ↥A) (a : Bool) : α t (select X a) = select (α t X) a := by
    cases a <;> simp [select]
  rw [Register.cell,sector,map_mul,shift,shift,p,q,
    show (b ^^ (b ^^ m)) = m from by cases b <;> cases m <;> rfl,
    ← (select_comm run.compat m (b ^^ m)).eq]
  rfl

variable {L : Type u} {G : Type v} {S : Consequence L G} {z : Palomar.Candidate}
  {h : Cal} {M : Register Palomar.fieldAlgebra} {β : Temp}

/-- Schrödinger-picture statement. The free field flow transports the
whole conditional functional into the updated sector, for every field
observable. No second projection operation is required at the output. -/
theorem state_transport (hz : z ∈ Palomar.physicalModels S)
    (run : Operates M (z.2 h).flow ((z.2 h).family β) w d)
    {t : ℝ} (hit : M.matchAt (z.2 h).flow t) (b m : Bool) (X : ↥Palomar.fieldAlgebra) :
    JointField.conditional ((z.2 h).family β) (M.cell b m) ((z.2 h).flow t X) =
    JointField.conditional ((z.2 h).family β) (M.cell b (b ^^ m)) X := by
  have inv := (PassiveDynamics.stationary hz).thermal h β t
  rw [JointField.conditional,JointField.conditional,← run.move_cell hit b m,
    ← map_mul,← map_mul,inv,inv]

/-- After writing, arbitrary later observations evolve from exactly the
same conditional state as an initially updated memory. -/
theorem future_state (hz : z ∈ Palomar.physicalModels S)
    (run : Operates M (z.2 h).flow ((z.2 h).family β) w d)
    (b m : Bool) (delay : ℝ) (X : ↥Palomar.fieldAlgebra) :
    JointField.conditional ((z.2 h).family β) (M.cell b m) ((z.2 h).flow (d+delay) X) =
    JointField.conditional ((z.2 h).family β) (M.cell b (b ^^ m)) ((z.2 h).flow delay X) := by
  rw [(PassiveDynamics.stationary hz).add,state_transport hz run run.half]

/-- Even the entire conditional state returns at the next half-period. -/
theorem reset (hz : z ∈ Palomar.physicalModels S)
    (run : Operates M (z.2 h).flow ((z.2 h).family β) w d)
    (b m : Bool) (X : ↥Palomar.fieldAlgebra) :
    JointField.conditional ((z.2 h).family β) (M.cell b m) ((z.2 h).flow (2*d) X) =
    JointField.conditional ((z.2 h).family β) (M.cell b m) X := by
  rw [two_mul,future_state hz run,state_transport hz run run.half]
  cases b <;> cases m <;> rfl

end
end Physics.FieldMemory

namespace Physics.FieldMemory
noncomputable section
open Palomar
open scoped Topology ComplexOrder
universe u v
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 160000

private def smoothReadout (p : Σ A : Palomar.Algebra, FullSpinor → ↥A) : Prop :=
  ∀ (L : Type u) (G : Type v) (S : Consequence L G) (z : CandidateFor p.1),
    z ∈ physicalModelsFor p.1 p.2 S → ∀ h : Cal,
      ∀ (φ : StateFor p.1) (X : ↥p.1), Continuous (fun t => φ ((z.2 h).flow t X))

variable {L : Type u} {G : Type v} {S : Consequence L G} {z : Palomar.Candidate}

/-- The readout may use any fixed positive functional. It does not
have to be a stationary state. -/
theorem read_continuous (hz : z ∈ Palomar.physicalModels S) (h : Cal)
    (φ : StateFor Palomar.fieldAlgebra) (X : ↥Palomar.fieldAlgebra) :
    Continuous (fun t => φ ((z.2 h).flow t X)) := by
  suffices k : smoothReadout.{u,v} ⟨Palomar.fieldAlgebra,Palomar.field⟩ from
    k L G S z hz h φ X
  rw [Palomar.field_pair_eq]
  intro L' G' S' z' hz' h' ψ Y
  obtain ⟨y,hy,rfl⟩ := (Palomar.models_iff S' z').mp hz'
  obtain ⟨_,rfl⟩ := (Physics.exact_answer S'.stock y).mp hy
  change FieldTheory.Vacuum.State FieldTheory.Vacuum.WeylOccupation.FieldAlgebra at ψ
  exact (map_continuous ψ).comp (Equilibrium.Heat.continuous_orbit Y)

/-- An exact zero up to an event cannot become an exact one at that
event under the unmodified field flow. No choice of memory or
nonstationary preparation avoids this continuity constraint. -/
theorem no_jump (hz : z ∈ Palomar.physicalModels S) (h : Cal)
    (φ : StateFor Palomar.fieldAlgebra) (X : ↥Palomar.fieldAlgebra) {a d : ℝ}
    (lt : a < d) (blank : ∀ t ∈ Set.Ioo a d, φ ((z.2 h).flow t X) = 0) :
    φ ((z.2 h).flow d X) = 0 := by
  have e : d ∈ closure (Set.Ioo a d) := by
    rw [closure_Ioo lt.ne]
    exact ⟨lt.le,le_rfl⟩
  exact Set.EqOn.closure (f := fun t => φ ((z.2 h).flow t X)) (g := fun _ => (0:ℂ))
    (fun t ht => blank t ht) (read_continuous hz h φ X) continuous_const e

end
end Physics.FieldMemory

/-!
# Meeting or missing with the same individual clock histories

One launch of the left clock is kept fixed. The other clock follows the
same free orbit in both experiments, started at different points. In one
experiment it meets the first clock, in the other the crossing is beyond
the observation interval. Both results hold for every evolution from the
launch data. The collision test is omitted only from the comparison of
the individual histories.
-/

namespace Physics.FieldMemory
open Palomar Physics.FreeMotion
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000

variable {n : ℕ} {H r : ℝ} {V : Spacetime}

/-- A missed encounter throughout the positive observation interval. -/
structure Miss (v : Palomar.Patch n) (D : Launch n) : Prop where
  separate : D.left.1 ≠ D.right.1
  live : ∃ γ δ, From v D γ δ
  all : ∀ γ δ, From v D γ δ →
    LevelRun (-1) v D.radius γ ∧ LevelRun (-1) v D.radius δ ∧
    ∀ s t y, ¬Encounter D.radius γ δ s t y

theorem Miss.never {v : Palomar.Patch n} {D : Launch n} (m : Miss v D) (y : Point n) :
    ¬Marks v D y := by
  rintro ⟨γ,δ,f,s,t,k⟩
  exact (m.all γ δ f).2.2 s t y k

theorem Miss.disjoint {v : Palomar.Patch n} {D : Launch n} (m : Miss v D)
    {γ δ : ℝ → State n} (f : From v D γ δ) {s t : ℝ}
    (hs : s ∈ Set.Ioo 0 D.radius) (ht : t ∈ Set.Ioo 0 D.radius) :
    (γ s).1 ≠ (δ t).1 := fun e => (m.all γ δ f).2.2 s t _ ⟨hs,ht,e,rfl⟩

/-- A run is forced by its initial data on the full time interval. -/
theorem same_run (adm : Cartan.accepts H V) (hr : 0 < r)
    {g γ : ℝ → State V.1} (known : LevelRun (-1) V.2 r g)
    (f : Evolves V.2 r (g 0) γ) :
    LevelRun (-1) V.2 r γ ∧ Set.EqOn γ g (Set.Ioo (-r) r) := by
  obtain ⟨start,run⟩ := (evolves_iff adm).mp f
  have eq := deterministic adm hr run known.1 start
  exact ⟨⟨run,fun t ht => by rw [eq ht]; exact known.2 t ht⟩,eq⟩

theorem future_nonzero {v : Palomar.Patch n} {g : ℝ → State n}
    (run : LevelRun (-1) v r g) {s : ℝ} (hs : s ∈ Set.Ioo (-r) r) :
    momentum (g s).2 ≠ 0 := by
  intro e
  have z := congrFun e 0
  simp [momentum,Cartan.sign] at z
  exact (run.2 s hs).2.ne' z

/-- The radii can be arbitrarily small and the desired positive elapsed
time inside the chosen interval is arbitrary. The trajectory γ itself
is shared. Miss and Forces constrain every solution, not just these runs. -/
theorem hit_miss (adm : Cartan.accepts H V) {x : Point V.1} (hx : x ∈ V.2.U) :
    ∃ R : ℝ, 0 < R ∧ ∀ r ∈ Set.Ioc 0 R, ∀ a ∈ Set.Ioo 0 r,
      ∃ (D F : Launch V.1) (γ δ ε : ℝ → State V.1),
        D.radius = r ∧ F.radius = r ∧ D.left = F.left ∧
        Forces V.2 D (-1) a a x ∧ Miss V.2 F ∧
        From V.2 D γ δ ∧ From V.2 F γ ε := by
  obtain ⟨R,pos,make⟩ := launch (Or.inl rfl) adm hx
  refine ⟨R/2,by positivity,?_⟩
  intro r hr a ha
  have hr2 : 2*r ∈ Set.Ioc 0 R := ⟨by linarith [hr.1],by linarith [hr.2]⟩
  have ha2 : a ∈ Set.Ioo 0 (2*r) := ⟨ha.1,by linarith [ha.2,hr.1]⟩
  obtain ⟨g,d,gr,dr,sep,gx,dx,iso⟩ := make _ hr2 _ ha2 _ ha2
  let b := r - a/2
  have hb : b ∈ Set.Ioo 0 r := by
    unfold b
    exact ⟨by linarith [ha.1,ha.2],by linarith [ha.1]⟩
  have sub : Set.Ioo (-r) r ⊆ Set.Ioo (-(2*r)) (2*r) :=
    Set.Ioo_subset_Ioo (by linarith [hr.1]) (by linarith [hr.1])
  have small {f : ℝ → State V.1} (h : LevelRun (-1) V.2 (2*r) f) :
      LevelRun (-1) V.2 r f :=
    ⟨fun t ht => h.1 t (sub ht),fun t ht => h.2 t (sub ht)⟩
  have g' := small gr
  have d' := small dr
  have e' := shifted (R:=2*r) le_rfl hb dr
  have no (s : ℝ) (hs : s ∈ Set.Ioo (-r) r) (t : ℝ) (ht : t ∈ Set.Ioo (-r) r) :
      (g s).1 ≠ (shift d b t).1 := by
    intro eq
    have bt : t-b ∈ Set.Ioo (-(2*r)) (2*r) :=
      ⟨by linarith [ht.1,hb.2],by linarith [ht.2,hb.1,hr.1]⟩
    have impossible := (iso s (sub hs) (t-b) bt eq).2
    unfold b at impossible
    linarith [ha.1,ht.2]
  let D : Launch V.1 := ⟨r,g 0,d 0⟩
  let F : Launch V.1 := ⟨r,g 0,shift d b 0⟩
  have hit : From V.2 D g d := ⟨(evolves_iff adm).mpr ⟨rfl,g'.1⟩,
    (evolves_iff adm).mpr ⟨rfl,d'.1⟩⟩
  have miss : From V.2 F g (shift d b) := ⟨(evolves_iff adm).mpr ⟨rfl,g'.1⟩,
    (evolves_iff adm).mpr ⟨rfl,e'.1⟩⟩
  have zero : (0 : ℝ) ∈ Set.Ioo (-r) r := ⟨neg_lt_zero.mpr hr.1,hr.1⟩
  refine ⟨D,F,g,d,shift d b,rfl,rfl,rfl,⟨sep,⟨g,d,hit⟩,?_⟩,
    ⟨no _ zero _ zero,⟨g,shift d b,miss⟩,?_⟩,hit,miss⟩
  · intro γ δ run
    obtain ⟨c,w⟩ := same_run adm hr.1 g' run.1
    obtain ⟨k,u⟩ := same_run adm hr.1 d' run.2
    refine ⟨c,k,fun _ hs => ⟨future_nonzero c hs,future_nonzero k hs⟩,?_⟩
    intro s t y
    constructor
    · rintro ⟨hs,ht,sy,ty⟩
      rw [w (inside hs)] at sy
      rw [u (inside ht)] at ty
      obtain ⟨p,q⟩ := iso s (sub (inside hs)) t (sub (inside ht)) (sy.trans ty.symm)
      exact ⟨p,q,by rw [← sy,p,gx]⟩
    · rintro ⟨rfl,rfl,rfl⟩
      exact ⟨ha,ha,by rw [w (inside ha),gx],by rw [u (inside ha),dx]⟩
  · intro γ ε run
    obtain ⟨c,w⟩ := same_run adm hr.1 g' run.1
    obtain ⟨k,u⟩ := same_run adm hr.1 e' run.2
    refine ⟨c,k,?_⟩
    rintro s t y ⟨hs,ht,sy,ty⟩
    rw [w (inside hs)] at sy
    rw [u (inside ht)] at ty
    exact no s (inside hs) t (inside ht) (sy.trans ty.symm)

theorem total_tide (adm : Cartan.accepts H V) {γ : ℝ → State V.1}
    (g : LevelRun (-1) V.2 r γ) {s : ℝ} (hs : s ∈ Set.Ioo 0 r) :
    tidalIntegral V.2 γ s = -(s * (3*H^2)) := by
  have e : tidalIntegral V.2 γ s = ∫ _ in (0:ℝ)..s, (-(3*H^2)) := by
    refine intervalIntegral.integral_congr_Ioo_of_le hs.1.le ?_
    intro t ht
    dsimp only
    have ht' := inside (show t ∈ Set.Ioo 0 r from ⟨ht.1,ht.2.trans hs.2⟩)
    rw [trace_eq adm (g.1 _ ht').1,(g.2 _ ht').1,mul_neg_one]
  rw [e,intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_neg]

/-- Equality of the individual histories includes equality of both
automorphisms, hence their action on every field operator. -/
theorem same_readings (adm : Cartan.accepts H V) (z : Palomar.Candidate) (h : Cal)
    {γ δ η ε : ℝ → State V.1} (g : LevelRun (-1) V.2 r γ) (d : LevelRun (-1) V.2 r δ)
    (j : LevelRun (-1) V.2 r η) (e : LevelRun (-1) V.2 r ε) :
    (transcript V.2 z h r γ δ).1 = (transcript V.2 z h r η ε).1 := by
  funext s
  simp only [transcript,age g s.property,age d s.property,age j s.property,age e s.property,
    total_tide adm g s.property,total_tide adm d s.property,total_tide adm j s.property,
    total_tide adm e s.property]

end
end Physics.FieldMemory

namespace Physics.FieldMemory
open Palomar Physics.FreeMotion
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
variable {H : ℝ} {V : Spacetime}

abbrev IndividualHistories (r : ℝ) :=
  ↥(Set.Ioo 0 r) → (Evolution × Evolution) × ℝ × ℝ

/-- Same first trajectory, identical elapsed times and individual
histories. The omitted coincidence record is a singleton versus empty. -/
theorem distinct_coincidences (adm : Cartan.accepts H V) {x : Point V.1} (hx : x ∈ V.2.U) :
    ∃ R : ℝ, 0 < R ∧ ∀ r ∈ Set.Ioc 0 R, ∀ a ∈ Set.Ioo 0 r,
      ∃ (D F : Launch V.1) (γ δ ε : ℝ → State V.1),
        D.radius = r ∧ F.radius = r ∧ D.left = F.left ∧ D.right ≠ F.right ∧
        Forces V.2 D (-1) a a x ∧ Miss V.2 F ∧
        From V.2 D γ δ ∧ From V.2 F γ ε ∧
        (∀ s ∈ Set.Ioo 0 r, elapsed V.2.E γ s = s ∧ elapsed V.2.E δ s = s ∧
          elapsed V.2.E ε s = s) ∧
        ∀ (z : Palomar.Candidate) (h : Cal),
          (transcript V.2 z h r γ δ).1 = (transcript V.2 z h r γ ε).1 ∧
          (transcript V.2 z h r γ δ).2 = {(a,a)} ∧
          (transcript V.2 z h r γ ε).2 = ∅ := by
  obtain ⟨R,pos,make⟩ := hit_miss adm hx
  refine ⟨R,pos,fun r hr a ha => ?_⟩
  obtain ⟨D,F,γ,δ,ε,dr,fr,left,hit,miss,hg,mg⟩ := make r hr a ha
  obtain ⟨g,d,_,meet⟩ := hit.all _ _ hg
  obtain ⟨_,e,avoid⟩ := miss.all _ _ mg
  rw [dr] at g d meet
  rw [fr] at e avoid
  have right : D.right ≠ F.right := by
    intro eq
    have same : D = F := by
      cases D
      cases F
      simp only [Launch.mk.injEq]
      exact ⟨dr.trans fr.symm,left,eq⟩
    exact miss.never x (same ▸ (hit.exact x).mpr rfl)
  refine ⟨D,F,γ,δ,ε,dr,fr,left,right,hit,miss,hg,mg,
    fun s hs => ⟨age g hs,age d hs,age e hs⟩,
    fun z h => ⟨same_readings adm z h g d g e,?_,?_⟩⟩
  · ext ⟨s,t⟩
    change (∃ y, Encounter r γ δ s t y) ↔ (s,t) = (a,a)
    simp [meet]
  · ext ⟨s,t⟩
    change (∃ y, Encounter r γ ε s t y) ↔ False
    exact ⟨fun ⟨y,m⟩ => avoid _ _ y m,False.elim⟩

/-- Even an arbitrary predicate given the entire first trajectory and both
individual histories cannot decide the occurrence of a meeting on all
valid runs. This concerns the stated inputs. A joint interaction or the
other launch state can carry extra information. -/
theorem no_collision_decoder (adm : Cartan.accepts H V) (z : Palomar.Candidate) (h : Cal) :
    ¬ ∃ decode : ∀ r : ℝ, (ℝ → State V.1) → IndividualHistories r → Prop,
      ∀ (D : Launch V.1) (γ δ : ℝ → State V.1), 0 < D.radius →
      D.left.1 ≠ D.right.1 → From V.2 D γ δ →
      LevelRun (-1) V.2 D.radius γ → LevelRun (-1) V.2 D.radius δ →
        (decode D.radius γ (transcript V.2 z h D.radius γ δ).1 ↔
          ∃ s t y, Encounter D.radius γ δ s t y) := by
  rintro ⟨decode,ok⟩
  obtain ⟨x,hx⟩ := adm.2.1.2.1
  obtain ⟨r,pos,make⟩ := distinct_coincidences adm hx
  have ha : r/2 ∈ Set.Ioo 0 r := ⟨by linarith,by linarith⟩
  obtain ⟨D,F,γ,δ,ε,dr,fr,_,_,hit,miss,hg,mg,_,obs⟩ := make r ⟨pos,le_rfl⟩ _ ha
  obtain ⟨g,d,_,meet⟩ := hit.all _ _ hg
  obtain ⟨j,e,avoid⟩ := miss.all _ _ mg
  have yes := (ok D γ δ (dr.symm ▸ pos) hit.separate hg g d).mpr
    ⟨_,_,_,(meet _ _ _).mpr ⟨rfl,rfl,rfl⟩⟩
  have no := ok F γ ε (fr.symm ▸ pos) miss.separate mg j e
  rw [dr,(obs z h).1] at yes
  rw [fr] at no avoid
  obtain ⟨s,t,y,m⟩ := no.mp yes
  exact avoid s t y m

end
end Physics.FieldMemory

namespace Physics.FieldMemory
noncomputable section
open Palomar
open scoped Topology
universe u v
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 160000

open FreeMotion

variable {L : Type u} {G : Type v} {S : Consequence L G} {z : Palomar.Candidate}
  {h : Cal} {V : Spacetime}

/-- Evaluate the free field register using the proper time of a trajectory.
There is no encounter test on the right hand side. -/
def written (z : Palomar.Candidate) (h : Cal) (M : Register Palomar.fieldAlgebra)
    {n : ℕ} (v : Palomar.Patch n) (γ : ℝ → State n) (s : ℝ) :=
  M.writeAt (z.2 h).flow (elapsed v.E γ s)

/-- Compare two admissible experiments in one geometry. The first launch
and the register are identical. The second trajectory either intersects
the first or misses it throughout the time interval. In both experiments
the register goes through the same perfect transfer. -/
structure Comparison (z : Palomar.Candidate) (h : Cal) (V : Spacetime)
    (M : Register Palomar.fieldAlgebra) (x : Point V.1) (d : ℝ)
    (D F : Launch V.1) : Prop where
  lengthD : D.radius = 2*d
  lengthF : F.radius = 2*d
  common : D.left = F.left
  distinct : D.right ≠ F.right
  hit : Forces V.2 D (-1) d d x
  miss : Miss V.2 F
  synchronized : ∀ γ δ, From V.2 D γ δ →
    ∀ s ∈ Set.Ioo 0 (2*d), ∀ t ∈ Set.Ioo 0 (2*d), ∀ y,
      Encounter (2*d) γ δ s t y ↔
        y = x ∧ written z h M V.2 γ s ∧ written z h M V.2 δ t
  without_meeting : ∀ γ ε, From V.2 F γ ε →
    written z h M V.2 γ d ∧ written z h M V.2 ε d ∧
    ∀ s t y, ¬ Encounter (2*d) γ ε s t y
  identical : ∃ γ δ ε, From V.2 D γ δ ∧ From V.2 F γ ε ∧
    (transcript V.2 z h (2*d) γ δ).1 = (transcript V.2 z h (2*d) γ ε).1 ∧
    ∀ (X : ↥Palomar.fieldAlgebra) (s : ℝ), s ∈ Set.Ioo 0 (2*d) →
      (z.2 h).flow (elapsed V.2.E δ s) X = (z.2 h).flow (elapsed V.2.E ε s) X

/-- Necessary timing of the field update for every solution of each
launch. The positive example and the control have the same dynamical law.
The site chooses launch data in this construction, never a coupling. -/
theorem coincidence_test (hz : z ∈ Palomar.physicalModels S)
    (hv : V ∈ (z.1 h).patches) {x : Point V.1} (hx : x ∈ V.2.U) {r : ℝ} (hr : 0 < r) :
    ∃ (M : Register Palomar.fieldAlgebra) (w d : ℝ) (D F : Launch V.1),
      d ∈ Set.Ioo 0 r ∧ d*w = Real.pi ∧
      (∀ β, Operates M (z.2 h).flow ((z.2 h).family β) w d) ∧
      Comparison z h V M x d D F := by
  obtain ⟨B,hB,make⟩ := distinct_coincidences (LocalGerms.restrictions hz (h := h) hv).1 hx
  obtain ⟨M,w,d,hd,hw,law⟩ := autonomous.{u,v} (lt_min hr (show 0 < B/2 by positivity))
  have live := law L G S z hz h
  have run := live (⟨1,by norm_num⟩ : Temp)
  have h2 : 2*d ∈ Set.Ioc 0 B :=
    ⟨by linarith [hd.1],by linarith [lt_of_lt_of_le hd.2 (min_le_right r (B/2))]⟩
  have hd' : d ∈ Set.Ioo 0 (2*d) := ⟨hd.1,by linarith [hd.1]⟩
  obtain ⟨D,F,g,j,e,dr,fr,eq,ne,hit,miss,gj,ge,ages,same⟩ := make _ h2 _ hd'
  have timing {γ : ℝ → State V.1} (u : LevelRun (-1) V.2 (2*d) γ)
      {s : ℝ} (hs : s ∈ Set.Ioo 0 (2*d)) :
      written z h M V.2 γ s ↔ s = d := by
    rw [written,age u hs,run.exact_time hd.1 hw hs]
  refine ⟨M,w,d,D,F,⟨hd.1,lt_of_lt_of_le hd.2 (min_le_left _ _)⟩,hw,live,
    dr,fr,eq,ne,hit,miss,?_,?_,?_⟩
  · intro γ δ pair s hs t ht y
    obtain ⟨a,b,_,meet⟩ := hit.all _ _ pair
    rw [dr] at a b meet
    rw [meet,timing a hs,timing b ht]
    exact ⟨fun ⟨k,l,m⟩ => ⟨m,k,l⟩,fun ⟨m,k,l⟩ => ⟨k,l,m⟩⟩
  · intro γ ε pair
    obtain ⟨a,b,no⟩ := miss.all _ _ pair
    rw [fr] at a b no
    exact ⟨(timing a hd').mpr rfl,(timing b hd').mpr rfl,no⟩
  · refine ⟨g,j,e,gj,ge,(same z h).1,fun X s hs => ?_⟩
    rw [(ages _ hs).2.1,(ages _ hs).2.2]

/-- A consistent subsequent inference from the conditional thermal mean.
The bit is recoverable for a nonzero interval after transfer. A single
threshold rule is fixed before choosing a register or geometry. -/
theorem subsequent (hz : z ∈ Palomar.physicalModels S) :
    ∃ T : Consequence (L × Bool) (G × ℝ), Palomar.physicalModels T = {z} ∧
      (∀ g l x b, T.CI ((g,x),(l,b)) ↔ S.CI (g,l) ∧ (b = true ↔ 1/2 < x)) ∧
      ∀ (h : Cal) (β : Temp) (M : Register Palomar.fieldAlgebra) (w d : ℝ), 0 < d →
        d*w = Real.pi → Operates M (z.2 h).flow ((z.2 h).family β) w d →
        ∀ s ∈ Set.Ico 0 (d/2), ∀ b c : Bool,
          (∃ g l, T.CI ((g,(M.read (z.2 h).flow ((z.2 h).family β) b (d+s)).re),(l,c))) ↔
            c = b := by
  obtain ⟨T,model,rule,ans⟩ := InferenceFreedom.any_relation hz
    (fun (x : ℝ) (b : Bool) => b = true ↔ 1/2 < x) ⟨0,false,by norm_num⟩
  refine ⟨T,model,rule,?_⟩
  intro h β M w d hd hw run s hs b c
  rw [ans,run.delayed_bit hd hw hs]
  cases b <;> cases c <;> simp

end
end Physics.FieldMemory
