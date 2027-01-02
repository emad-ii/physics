module

public import Limits.RotatedTransport

@[expose] public section

/-! # Reversible records in two field modes

The occupations P and Q belong to the sum and the difference of two modes.
The two-mode dynamics preserve their total and their product. We derive
the times of a reversible write and the only possible nonzero input bit.
-/

namespace Physics.FieldMemory
noncomputable section
open FieldTheory.Vacuum FieldTheory.Vacuum.WeylBasis FieldTheory.Vacuum.WeylOccupation
open FieldTheory.Vacuum.FieldEvolution Equilibrium.Heat Foundation.Root RotatedTransport
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000
local notation "A" => FieldAlgebra
local notation "occ" => Equilibrium.Heat.number

universe u v
variable {L : Type u} {G : Type v} {S : Consequence L G}
    {y : (ℝ → Trial) × AllScales} {i j : Mode}

private theorem normalized (B : FieldAlgebra) (nil : B * B = 0)
    (car : B * star B + star B * B = 1 + 1) :
    IsStarProjection ((1/2 : ℂ) • (star B * B)) := by
  have one : B * (star B * B) = B + B := by
    rw [← mul_assoc,eq_sub_of_add_eq car,sub_mul,add_mul,one_mul,
      mul_assoc,nil,mul_zero,sub_zero]
  rw [isStarProjection_iff']
  constructor
  · rw [smul_mul_assoc,mul_smul_comm,mul_assoc,one,mul_add]
    module
  · simp

theorem partner (ne : i ≠ j) : IsStarProjection (Q i j) := by
  unfold Q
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

theorem joint (ne : i ≠ j) :
    P i j * Q i j = occ i * occ j := by
  have shape : P i j = (1/2 : ℂ) •
      ((occ i + occ j) + (star (lower i) * lower j + star (lower j) * lower i)) := by
    rw [P,sumMode,star_add,add_mul,mul_add,mul_add]
    unfold Equilibrium.Heat.number
    congr 1
    abel
  have rev := hop_total ne.symm
  rw [add_comm (occ j)] at rev
  rw [eq_sub_of_add_eq' ((rotated i j).1),mul_sub,(projection ne).isIdempotentElem.eq,
    shape,smul_mul_assoc,add_mul,total_square ne,add_mul,hop_total ne,rev]
  module

theorem commutes (ne : i ≠ j) : Commute (P i j) (Q i j) := by
  have e := congrArg star (joint ne)
  rw [star_mul,star_mul,(partner ne).isSelfAdjoint.star_eq,
    (projection ne).isSelfAdjoint.star_eq,(number_proj j).isSelfAdjoint.star_eq,
    (number_proj i).isSelfAdjoint.star_eq,← (commuting ne).eq] at e
  exact (joint ne).trans e.symm

/-- Parity of two commuting bits. -/
def bit (p q : A) : A := p + q - (p*q + p*q)
def select (p : A) (b : Bool) : A := if b then p else 1-p

/-- All four initial sectors, with the input first and memory second. -/
def Records (p q B : A) :=
  IsStarProjection B ∧ B ≠ 0 ∧ ∀ b m : Bool,
    select B b * select p m * q = if b ^^ m then select B b * select p m else 0

theorem involute {p : A} (hp : IsStarProjection p) (B : A) :
    bit (bit B p) p = B := by
  simp only [bit,sub_mul,add_mul,mul_assoc,hp.isIdempotentElem.eq]
  abel

theorem bit_proj {p q : A} (hp : IsStarProjection p) (hq : IsStarProjection q)
    (c : Commute p q) : IsStarProjection (bit p q) := by
  rw [isStarProjection_iff']
  refine ⟨?_,?_⟩
  · simp only [bit,sub_mul,mul_sub,add_mul,mul_add,mul_assoc,hp.isIdempotentElem.eq,
      hq.isIdempotentElem.eq,← c.eq, ← mul_assoc p p q,
      ← mul_assoc q p q]
    noncomm_ring
  · have m := (hp.mul hq c).isSelfAdjoint
    exact ((hp.isSelfAdjoint.add hq.isSelfAdjoint).sub (m.add m)).star_eq

theorem records_bit {p q B : A} (k : Records p q B) : q = bit B p := by
  have a := k.2.2 false false
  have b := k.2.2 false true
  have c := k.2.2 true false
  have d := k.2.2 true true
  simp [select,sub_mul,mul_sub] at a b c d
  unfold bit
  linear_combination (norm := abel) a + b + c + d

/-- A nontrivial reversible record fixes its input. The two memory
    projections commute as a consequence of the four sector equations. -/
theorem records_iff {p q B : A} (hp : IsStarProjection p) (hq : IsStarProjection q) :
    Records p q B ↔ Commute p q ∧ p ≠ q ∧ B = bit p q := by
  constructor
  · intro a
    have e : B = bit q p := by rw [records_bit a,involute hp]
    have sa := a.1.isSelfAdjoint.star_eq
    rw [e,bit,star_sub,star_add,star_add,star_mul,hp.isSelfAdjoint.star_eq,
      hq.isSelfAdjoint.star_eq] at sa
    have c : Commute p q := by
      apply sub_eq_zero.mp
      suffices k : (2 : ℂ) • (p*q-q*p) = 0 from (smul_eq_zero.mp k).resolve_left two_ne_zero
      rw [two_smul]
      linear_combination (norm := abel) -sa
    refine ⟨c,?_,by rw [e,bit,bit,c.eq,add_comm p q]⟩
    rintro rfl
    exact a.2.1 (by rw [e,bit,hp.isIdempotentElem.eq,sub_self])
  · rintro ⟨c,n,rfl⟩
    refine ⟨bit_proj hp hq c,?_,fun b m => ?_⟩
    · intro z
      have f := involute hp q
      rw [show bit q p = bit p q by rw [bit,bit,c.eq,add_comm p q],z] at f
      exact n (by simpa [bit] using f)
    · have r : bit p q * p = p - p*q := by
        rw [bit,sub_mul,add_mul,add_mul,mul_assoc,← c.eq,← mul_assoc,
          hp.isIdempotentElem.eq]
        abel
      have s : bit p q * q = q - p*q := by
        rw [bit,sub_mul,add_mul,add_mul,mul_assoc,hq.isIdempotentElem.eq]
        abel
      cases b <;> cases m <;>
        simp [select,mul_sub,sub_mul,r,s, mul_assoc p q q, hq.isIdempotentElem.eq]
      unfold bit
      abel

section

variable (r : Entailment.run S y) (h t : ℝ)
include r

theorem number_fixed (i : Mode) : (y.2.2 h).flow t (occ i) = occ i := by
  rw [((determination.entailment S).complete y |>.mp r).2]
  change fieldEvolution t (occ i) = occ i
  have k := spectral_mul (spectral_star (lower_spectrum i)) (lower_spectrum i) t
  simpa [Equilibrium.Heat.number, Evolution.phase] using k

theorem total (i j : Mode) :
    (y.2.2 h).flow t (P i j) + (y.2.2 h).flow t (Q i j) = P i j + Q i j := by
  rw [← map_add,(rotated i j).1,map_add,number_fixed r,number_fixed r]

theorem conserved (ne : i ≠ j) :
    (y.2.2 h).flow t (bit (P i j) (Q i j)) = bit (P i j) (Q i j) := by
  rw [bit,(rotated i j).1,joint ne,map_sub,map_add,map_add,map_mul,number_fixed r,number_fixed r]

omit r in
theorem contrast_sq (ne : i ≠ j) :
    contrast i j * contrast i j = bit (P i j) (Q i j) := by
  rw [← (rotated i j).2,sub_mul,mul_sub,mul_sub,(projection ne).isIdempotentElem.eq,
    (partner ne).isIdempotentElem.eq,← (commutes ne).eq,bit]
  abel

omit r in
theorem different (ne : i ≠ j) : P i j ≠ Q i j :=
  fun k => distinct ne (by rw [← (rotated i j).2,k,sub_self])

omit r in
theorem parity_nonzero (ne : i ≠ j) : bit (P i j) (Q i j) ≠ 0 := by
  intro z
  have a := involute (partner ne) (P i j)
  rw [z] at a
  exact different ne (by simpa [bit] using a.symm)

end

section

variable (r : Entailment.run S y) (h t : ℝ)
include r

theorem compatible_phase (ne : i ≠ j)
    (c : Commute (P i j) ((y.2.2 h).flow t (P i j))) :
    (y.2.2 h).flow t (contrast i j) =
      (Real.cos (delta i j*t) : ℂ) • contrast i j := by
  have d : Commute (P i j) ((y.2.2 h).flow t (Q i j)) := by
    rw [eq_sub_of_add_eq' (total r h t i j)]
    exact ((Commute.refl _).add_right (commutes ne)).sub_right c
  have g : Commute (P i j) ((y.2.2 h).flow t (contrast i j)) := by
    rw [← (rotated i j).2,map_sub]
    exact c.sub_right d
  have e := RotatedTransport.projected r h t ne
  rw [RotatedTransport.step,RotatedTransport.erase,g.eq,((Commute.one_left _).sub_left g).eq, mul_assoc,
    mul_assoc, (projection ne).isIdempotentElem.eq, (projection ne).one_sub.isIdempotentElem.eq,
    ← mul_add,add_sub_cancel,mul_one] at e
  exact e

/-- When the evolved occupation commutes with the original, it equals the original or its partner. -/
theorem two_times (ne : i ≠ j)
    (c : Commute (P i j) ((y.2.2 h).flow t (P i j))) :
    (Real.cos (delta i j*t) = 1 ∧ (y.2.2 h).flow t (P i j) = P i j) ∨
    (Real.cos (delta i j*t) = -1 ∧ (y.2.2 h).flow t (P i j) = Q i j) := by
  have e := compatible_phase r h t ne c
  have k := congrArg ((y.2.2 h).flow t) (contrast_sq ne)
  rw [map_mul,e,conserved r h t ne,smul_mul_assoc,mul_smul_comm,smul_smul,contrast_sq ne] at k
  have l := (smul_left_injective ℂ (parity_nonzero ne)) (k.trans (one_smul ℂ _).symm)
  have s : (Real.cos (delta i j*t))^2 = 1 := by
    rw [sq]
    exact_mod_cast l
  rw [← (rotated i j).2,map_sub] at e
  have g := total r h t i j
  rcases sq_eq_one_iff.mp s with u | u
  · left
    refine ⟨u,?_⟩
    rw [u,Complex.ofReal_one,one_smul] at e
    apply sub_eq_zero.mp
    suffices k : (2:ℂ) • ((y.2.2 h).flow t (P i j) - P i j) = 0 from (smul_eq_zero.mp k).resolve_left two_ne_zero
    rw [two_smul]
    linear_combination (norm := abel) g + e
  · right
    refine ⟨u,?_⟩
    rw [u,Complex.ofReal_neg,Complex.ofReal_one,neg_one_smul] at e
    apply sub_eq_zero.mp
    suffices k : (2:ℂ) • ((y.2.2 h).flow t (P i j) - Q i j) = 0 from (smul_eq_zero.mp k).resolve_left two_ne_zero
    rw [two_smul]
    linear_combination (norm := abel) g + e

end

section

variable (r : Entailment.run S y) (h t : ℝ)
include r

def Aligned (z : AllScales) (h t : ℝ) (i j : Mode) : Prop :=
  ∃ c : ℂ, ‖c‖ = 1 ∧ (z.2 h).flow t (sumMode i j) = c • (lower i - lower j)

theorem align {i j : Mode} (e : Real.cos (delta i j*t) = -1) :
    Aligned y.2 h t i j := by
  have ss := Real.sin_sq_add_cos_sq (delta i j*t)
  rw [e] at ss
  have s : Real.sin (delta i j*t) = 0 := by nlinarith
  have ratio : Evolution.phase (gap j) t = -Evolution.phase (gap i) t := by
    have g : -(t * gap j) = -(t * gap i) + -(delta i j * t) := by unfold RotatedTransport.delta; ring
    rw [Evolution.phase,Evolution.phase,g,Complex.ofReal_add,add_mul,Complex.exp_add]
    rw [Complex.exp_ofReal_mul_I (-(delta i j*t)),Real.cos_neg,Real.sin_neg,e,s]
    simp
  rw [Aligned,((determination.entailment S).complete y |>.mp r).2]
  refine ⟨Evolution.phase (gap i) t,Evolution.norm_phase _ _,?_⟩
  change fieldEvolution t (lower i + lower j) = _
  rw [map_add,lower_spectrum i t,lower_spectrum j t,ratio,neg_smul,smul_sub,sub_eq_add_neg]

omit r in
theorem aligned_swap {z : AllScales} {h t : ℝ} (e : Aligned z h t i j) :
    (z.2 h).flow t (P i j) = Q i j := by
  obtain ⟨c,n,a⟩ := e
  have k : star c * c = 1 := by
    rw [Complex.star_def,mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,n]
    norm_num
  rw [P,map_smul,map_mul,map_star,a,star_smul,smul_mul_assoc,mul_smul_comm,
    smul_smul (star c),k,one_smul]
  rfl

theorem swap_time (ne : i ≠ j) :
    (y.2.2 h).flow t (P i j) = Q i j ↔ Real.cos (delta i j*t) = -1 := by
  refine ⟨fun e => ?_,fun k => aligned_swap (align r h t k)⟩
  have c := commutes ne
  rw [← e] at c
  rcases two_times r h t ne c with k|k
  · exact (different ne (k.2.symm.trans e)).elim
  · exact k.1

theorem carrier (ne : i ≠ j) :
    Aligned y.2 h t i j ↔ (y.2.2 h).flow t (P i j) = Q i j :=
  ⟨aligned_swap,fun k => align r h t ((swap_time r h t ne).mp k)⟩

/-- All nontrivial writes and their inputs, for every pair of distinct modes. -/
theorem unique_input (ne : i ≠ j) (B : A) :
    Records (P i j) ((y.2.2 h).flow t (P i j)) B ↔
      Real.cos (delta i j*t) = -1 ∧ B = bit (P i j) (Q i j) := by
  have p := projection ne
  have q : IsStarProjection ((y.2.2 h).flow t (P i j)) := by
    rw [isStarProjection_iff',← map_mul,p.isIdempotentElem.eq,← map_star,p.isSelfAdjoint.star_eq]
    exact ⟨rfl,rfl⟩
  rw [records_iff p q]
  constructor
  · rintro ⟨c,n,e⟩
    rcases two_times r h t ne c with k|k
    · exact (n k.2.symm).elim
    · exact ⟨k.1,e.trans (by rw [k.2])⟩
  · rintro ⟨c,rfl⟩
    rw [(swap_time r h t ne).mpr c]
    exact ⟨commutes ne,different ne,rfl⟩

end

section

/-- Initial parity b and memory m. The partner contains b XOR m. -/
def cell (i j : Mode) (b m : Bool) := select (P i j) m * select (Q i j) (b ^^ m)

theorem cell_proj (ne : i ≠ j) (b m : Bool) : IsStarProjection (cell i j b m) := by
  have p := projection ne
  have q := partner ne
  have c := commutes ne
  have u : IsStarProjection (select (P i j) m) := by cases m; exact p.one_sub; exact p
  have v : IsStarProjection (select (Q i j) (b ^^ m)) := by
    cases b ^^ m; exact q.one_sub; exact q
  have w : Commute (select (P i j) m) (Q i j) := by
    cases m; exact (Commute.one_left _).sub_left c; exact c
  exact u.mul v (by cases b ^^ m; exact (Commute.one_right _).sub_right w; exact w)

private theorem no_hop (ne : i ≠ j) (β : ℝ) : state β (hop i j) = 0 := by
  have k := (spec β).2 j (star (lower i))
  rw [anticomm' ne.symm,map_neg,mul_neg] at k
  have u : ((odds β j : ℂ) + 1) * state β (hop i j) = 0 := by
    rw [hop,add_mul,one_mul,add_comm,← eq_neg_iff_add_eq_zero]
    exact k
  have v : (odds β j : ℂ) + 1 ≠ 0 := by
    exact_mod_cast (add_pos (odds_pos β j) zero_lt_one).ne'
  exact (mul_eq_zero.mp u).resolve_left v

private theorem marginals (ne : i ≠ j) (β : ℝ) :
    (state β (P i j)).re = (fermi β i + fermi β j) / 2 ∧
    (state β (Q i j)).re = (fermi β i + fermi β j) / 2 := by
  have a := congrArg (state β) (rotated i j).1
  have d := congrArg (state β) (rotated i j).2
  rw [map_add,map_add,occupation,occupation] at a
  rw [map_sub,contrast,map_add,no_hop ne β,no_hop ne.symm β,add_zero] at d
  have u := congrArg Complex.re a
  simp only [Complex.add_re,Complex.ofReal_re,sub_eq_zero.mp d] at u
  rw [sub_eq_zero.mp d]
  constructor <;> linarith

private theorem double (ne : i ≠ j) (β : ℝ) :
    (state β (P i j * Q i j)).re = fermi β i * fermi β j := by
  have c : Commute (lower j) (occ i) := other ne.symm true
  rw [joint ne,Equilibrium.Heat.split β j _ c.eq,occupation,← Complex.ofReal_mul,
    Complex.ofReal_re,mul_comm]

def weight (p q : ℝ) (b m : Bool) :=
  if b then (p*(1-q)+q*(1-p))/2 else if m then p*q else (1-p)*(1-q)

theorem weights (r : Entailment.run S y) (h : ℝ) (ne : i ≠ j) (β : Temp) (b m : Bool) :
    (((y.2.2 h).family β) (cell i j b m)).re = weight (fermi β.val i) (fermi β.val j) b m := by
  rw [((determination.entailment S).complete y |>.mp r).2]
  change (state β.val (cell i j b m)).re = _
  obtain ⟨left,right⟩ := marginals ne β.val
  cases b <;> cases m <;>
    simp [weight,cell,select,sub_mul,mul_sub,map_sub,(spec β.val).1,left,right,double ne] <;>
    ring

theorem positive (r : Entailment.run S y) (h : ℝ) (ne : i ≠ j) (β : Temp) (b m : Bool) :
    0 < (((y.2.2 h).family β) (cell i j b m)).re := by
  have v (k : Mode) : 0 < 1 - fermi β.val k := by
    apply sub_pos.mpr
    unfold fermi
    exact (div_lt_one (by positivity)).mpr (lt_add_of_pos_right _ (Real.exp_pos _))
  have p := fermi_pos β.val i
  have q := fermi_pos β.val j
  have a := v i
  have d := v j
  rw [weights r h ne,weight]
  split_ifs <;> positivity

end

section

/-- The algebraic bit and the memory have these same joint sectors. -/
theorem sector (ne : i ≠ j) (b m : Bool) :
    select (bit (P i j) (Q i j)) b * select (P i j) m = cell i j b m := by
  have k : bit (P i j) (Q i j) * P i j = P i j - P i j * Q i j := by
    rw [bit,sub_mul,add_mul,add_mul,mul_assoc,← (commutes ne).eq,← mul_assoc,
      (projection ne).isIdempotentElem.eq]
    abel
  cases b <;> cases m <;> simp [cell,select,sub_mul,mul_sub,k] <;>
    (try unfold bit)
  all_goals abel

theorem port_value (ne : i ≠ j) (b m : Bool) :
    cell i j b m * P i j = if m then cell i j b m else 0 := by
  rw [← sector ne, mul_assoc]
  cases m <;> simp [select,sub_mul,(projection ne).isIdempotentElem.eq]

theorem partner_value (ne : i ≠ j) (b m : Bool) :
    cell i j b m * Q i j = if b ^^ m then cell i j b m else 0 := by
  rw [cell,mul_assoc]
  cases b ^^ m <;> simp [select,sub_mul,(partner ne).isIdempotentElem.eq]

variable (r : Entailment.run S y) (h t : ℝ)
include r

/-- At an exchange time the whole joint projection follows the XOR rule. -/
theorem move_cell (ne : i ≠ j) (k : Real.cos (delta i j*t) = -1) (b m : Bool) :
    (y.2.2 h).flow t (cell i j b m) = cell i j b (b ^^ m) := by
  have p := (swap_time r h t ne).mpr k
  have q : (y.2.2 h).flow t (Q i j) = P i j := by
    have a := total r h t i j
    rwa [p,add_comm (P i j),add_right_inj] at a
  cases b <;> cases m <;> simp [cell,select,map_sub,p,q,sub_mul,mul_sub,(commutes ne).eq]
  abel

/-- The thermal functional conditioned on the initial joint projection. -/
def conditioned (z : AllScales) (h : ℝ) (β : Temp) (i j : Mode) (b m : Bool) (X : A) :=
  let E := cell i j b m
  let φ := (z.2 h).family β
  φ (E * X * E) / φ E

theorem stationary (β : Temp) (X : A) :
    (y.2.2 h).family β ((y.2.2 h).flow t X) = (y.2.2 h).family β X := by
  rw [((determination.entailment S).complete y |>.mp r).2]
  exact fixed β.property t X

theorem transport (ne : i ≠ j) (k : Real.cos (delta i j*t) = -1)
    (β : Temp) (b m : Bool) (X : A) :
    conditioned y.2 h β i j b m ((y.2.2 h).flow t X) =
    conditioned y.2 h β i j b (b ^^ m) X := by
  have a := move_cell r h t ne k b (b ^^ m)
  rw [show (b ^^ (b ^^ m)) = m by cases b <;> cases m <;> rfl] at a
  simp only [conditioned,← a,← map_mul,stationary r]

end

section

private theorem compression (ne : i ≠ j) (b m : Bool) (X : A) :
    cell i j b m * RotatedTransport.erase i j X * cell i j b m =
      cell i j b m * X * cell i j b m := by
  have a := port_value ne b m
  have d := congrArg star a
  rw [star_mul,(projection ne).isSelfAdjoint.star_eq,
    (cell_proj ne b m).isSelfAdjoint.star_eq] at d
  rw [RotatedTransport.erase,mul_add,add_mul,
    ← mul_assoc (cell i j b m) (P i j * X),← mul_assoc (cell i j b m) (P i j),
    ← mul_assoc (cell i j b m) ((1-P i j) * X),← mul_assoc (cell i j b m) (1-P i j),
    mul_sub (cell i j b m) 1]
  cases m <;> simp at a d <;> simp [a,mul_assoc,d,sub_mul,(cell_proj ne b true).isSelfAdjoint.star_eq]

def level (c : ℝ) (b m : Bool) : ℝ :=
  if b then (if m then (1+c)/2 else (1-c)/2) else if m then 1 else 0

variable (r : Entailment.run S y) (h t : ℝ)
include r

/-- Compression of the evolved occupation in all four initial sectors. -/
theorem profile (ne : i ≠ j) (b m : Bool) :
    cell i j b m * (y.2.2 h).flow t (P i j) * cell i j b m =
      (level (Real.cos (delta i j*t)) b m : ℂ) • cell i j b m := by
  let E := cell i j b m
  have u := congrArg (fun X => E * X * E) (RotatedTransport.projected r h t ne)
  dsimp only [E,RotatedTransport.step] at u
  rw [compression ne,← (rotated i j).2,map_sub,mul_sub,sub_mul,
    mul_smul_comm,smul_mul_assoc,mul_sub,sub_mul,port_value ne,partner_value ne] at u
  have v := congrArg (fun X => E * X * E) (total r h t i j)
  dsimp only [E] at v
  rw [mul_add,add_mul,mul_add,add_mul,port_value ne,partner_value ne] at v
  suffices id : cell i j b m * (y.2.2 h).flow t (P i j) * cell i j b m =
    (1/2:ℂ) • (((if m then cell i j b m else 0) * cell i j b m +
    (if b ^^ m then cell i j b m else 0) * cell i j b m) +
    (Real.cos (delta i j*t):ℂ) • ((if m then cell i j b m else 0) * cell i j b m -
    (if b ^^ m then cell i j b m else 0) * cell i j b m)) by
    rw [id]
    cases b <;> cases m <;>
      simp [level,(cell_proj ne _ _).isIdempotentElem.eq] <;> module
  rw [← u,← v]
  module

theorem mean (ne : i ≠ j) (β : Temp) (b m : Bool) :
    conditioned y.2 h β i j b m ((y.2.2 h).flow t (P i j)) =
    (level (Real.cos (delta i j*t)) b m : ℂ) := by
  have k : (y.2.2 h).family β (cell i j b m) ≠ 0 := by
    intro e
    have a := positive r h ne β b m
    rw [e,Complex.zero_re] at a
    exact lt_irrefl _ a
  simp only [conditioned,profile r h t ne,map_smul,smul_eq_mul,mul_div_cancel_right₀ _ k]

end

section

variable (r : Entailment.run S y) (h t : ℝ)
include r

/-- The mean on one initial sector reaches one exactly at a full write. -/
theorem peak_iff (ne : i ≠ j) (β : Temp) :
    conditioned y.2 h β i j true false ((y.2.2 h).flow t (P i j)) = 1 ↔
    Real.cos (delta i j*t) = -1 := by
  rw [mean r h t ne,← Complex.ofReal_one,Complex.ofReal_inj]
  simp only [level,ite_true,Bool.false_eq_true,ite_false]
  constructor <;> intro k <;> linarith

theorem read_one (ne : i ≠ j) (β : Temp) :
    conditioned y.2 h β i j true true (P i j) = 1 := by
  have k : (y.2.2 h).family β (cell i j true true) ≠ 0 := by
    intro e
    have a := positive r h ne β true true
    rw [e,Complex.zero_re] at a
    exact lt_irrefl _ a
  simp [conditioned,port_value ne,(cell_proj ne true true).isIdempotentElem.eq,div_self k]

/-- Exactness on a single scalar reading is equivalent to transport
    of all four conditional states on every field observable. -/
theorem one_reading (ne : i ≠ j) (β : Temp) :
    conditioned y.2 h β i j true false ((y.2.2 h).flow t (P i j)) = 1 ↔
      ∀ b m X, conditioned y.2 h β i j b m ((y.2.2 h).flow t X) =
        conditioned y.2 h β i j b (b ^^ m) X := by
  refine ⟨fun k => transport r h t ne ((peak_iff r h t ne β).mp k) β,fun e => ?_⟩
  exact (e true false _).trans (read_one r h ne β)

theorem future (ne : i ≠ j) (k : Real.cos (delta i j*t) = -1)
    (β : Temp) (b m : Bool) (s : ℝ) (X : A) :
    conditioned y.2 h β i j b m ((y.2.2 h).flow (t+s) X) =
      conditioned y.2 h β i j b (b ^^ m) ((y.2.2 h).flow s X) := by
  have d : (y.2.2 h).flow (t+s) X = (y.2.2 h).flow t ((y.2.2 h).flow s X) := by
    rw [((determination.entailment S).complete y |>.mp r).2]
    exact fieldEvolution_add _ _ _
  rw [d,transport r h t ne k]

theorem reset (ne : i ≠ j) (k : Real.cos (delta i j*t) = -1)
    (β : Temp) (b m : Bool) (X : A) :
    conditioned y.2 h β i j b m ((y.2.2 h).flow (2*t) X) =
      conditioned y.2 h β i j b m X := by
  rw [two_mul,future r h t ne k,transport r h t ne k]
  cases b <;> cases m <;> rfl

/-- Two evolving carriers align up to phase exactly at the exchange delay. -/
theorem relative (ne : i ≠ j) (s : ℝ) :
    (∃ c : ℂ, ‖c‖ = 1 ∧
      (y.2.2 h).flow t (sumMode i j) = c • (y.2.2 h).flow s (lower i - lower j)) ↔
    Real.cos (delta i j*(t-s)) = -1 := by
  rw [← swap_time r h (t-s) ne,← carrier r h (t-s) ne,Aligned]
  have k : (y.2.2 h).flow t (sumMode i j) =
      (y.2.2 h).flow s ((y.2.2 h).flow (t-s) (sumMode i j)) := by
    rw [((determination.entailment S).complete y |>.mp r).2]
    change fieldEvolution t _ = fieldEvolution s (fieldEvolution (t-s) _)
    rw [← fieldEvolution_add,add_sub_cancel]
  simp only [k,← map_smul,EquivLike.apply_eq_iff_eq]

end

section

/-- Realizable delays for arbitrary distinct modes, in the clock of the
    field. Each positive integer frequency difference occurs. -/
def Clock (t : ℝ) :=
  ∃ n : ℕ, 0 < n ∧ ∃ k : ℤ, (n:ℝ) * t = (2 * (k:ℝ) + 1) * Real.pi

private theorem attained (n : ℕ) (hn : 0 < n) :
    ∃ i j : Mode, i ≠ j ∧ delta i j = (n:ℝ) := by
  obtain ⟨i,hi⟩ := Frequency.attained 0
  obtain ⟨j,hj⟩ := Frequency.attained n
  have gi : gap i = 3/2 := by rw [gap,hi]; norm_num
  have gj : gap j = n + 3/2 := by rw [gap,hj,abs_neg,abs_of_pos (by positivity)]
  have e : delta i j = (n:ℝ) := by rw [RotatedTransport.delta,gj,gi,add_sub_cancel_right]
  refine ⟨i,j,?_,e⟩
  rintro rfl
  exact (Nat.cast_pos.mpr hn : (0:ℝ) < n).ne' (by rw [← e,RotatedTransport.delta,sub_self])

private theorem delay (t : ℝ) :
    (∃ i j : Mode, i ≠ j ∧ Real.cos (delta i j*t) = -1) ↔ Clock t := by
  constructor
  · rintro ⟨i,j,_,h⟩
    obtain ⟨m,u,_⟩ := Frequency.levels i
    obtain ⟨n,v,_⟩ := Frequency.levels j
    rw [RotatedTransport.delta,gap,gap,u,v,add_sub_add_right_eq_sub] at h
    have g (a b : ℕ) (l : a ≤ b) (f : Real.cos (((b:ℝ)-a)*t) = -1) : Clock t := by
      obtain ⟨k,e⟩ := Real.cos_eq_neg_one_iff.mp f
      refine ⟨b-a,Nat.sub_pos_of_lt (lt_of_le_of_ne l ?_),k,?_⟩
      · rintro rfl
        norm_num at f
      · rw [Nat.cast_sub l,← e]
        ring
    rcases le_total m n with l|l
    · exact g m n l h
    · apply g n m l
      rw [← Real.cos_neg,← neg_mul,neg_sub]
      exact h
  · rintro ⟨n,l,k,e⟩
    obtain ⟨i,j,ne,q⟩ := attained n l
    exact ⟨i,j,ne,Real.cos_eq_neg_one_iff.mpr ⟨k,by rw [q,e]; ring⟩⟩

/-- A write is possible at t exactly when n t is an odd multiple of π for some positive integer n. -/
theorem clock_iff (r : Entailment.run S y) (h t : ℝ) :
    (∃ i j : Mode, i ≠ j ∧ ∃ B, Records (P i j) ((y.2.2 h).flow t (P i j)) B) ↔ Clock t := by
  rw [← delay]
  constructor
  · rintro ⟨i,j,n,B,w⟩
    exact ⟨i,j,n,((unique_input r h t n B).mp w).1⟩
  · rintro ⟨i,j,n,k⟩
    exact ⟨i,j,n,_,(unique_input r h t n _).mpr ⟨k,rfl⟩⟩

theorem dense {a b : ℝ} (lt : a < b) :
    ∃ t ∈ Set.Ioo a b, Clock t := by
  obtain ⟨n,h⟩ := exists_nat_gt (2*Real.pi / (b-a))
  have p : 0 < (n:ℝ) := lt_trans (by have := sub_pos.mpr lt; positivity) h
  have gap := (div_lt_iff₀ (sub_pos.mpr lt)).mp h
  let u := ((n:ℝ)*a - Real.pi) / (2 * Real.pi)
  have e := (le_div_iff₀ (by positivity : 0 < 2*Real.pi)).mp (Int.floor_le u)
  have f := (div_lt_iff₀ (by positivity : 0 < 2*Real.pi)).mp (Int.lt_floor_add_one u)
  let k := ⌊u⌋ + 1
  refine ⟨(2*(k:ℝ)+1)*Real.pi/n,⟨?_,?_⟩,n,Nat.cast_pos.mp p,k,
    mul_div_cancel₀ _ p.ne'⟩
  · rw [lt_div_iff₀ p]
    dsimp only [k]
    push_cast
    nlinarith
  · rw [div_lt_iff₀ p]
    dsimp only [k]
    push_cast
    nlinarith

end

/-- One pair can be fixed before the system, the scale and the thermal parameter.
    The unique nonzero input and the full conditional state update then hold
    in the solution of every system with a consistent inference. -/
theorem autonomous {a b : ℝ} (lt : a < b) :
    ∃ t ∈ Set.Ioo a b, ∃ i j : Mode, i ≠ j ∧
      ∀ (L : Type u) (G : Type v) (S : Consequence L G),
        S.MU ↔ ∃! y, Entailment.run S y ∧ ∀ h : ℝ,
          (∀ B, Records (P i j) ((y.2.2 h).flow t (P i j)) B ↔ B = bit (P i j) (Q i j)) ∧
          (∀ s, (y.2.2 h).flow s (bit (P i j) (Q i j)) = bit (P i j) (Q i j)) ∧
          ∀ (β : Temp) (b m : Bool), 0 < ((y.2.2 h).family β (cell i j b m)).re ∧
            ∀ X, conditioned y.2 h β i j b m ((y.2.2 h).flow t X) =
              conditioned y.2 h β i j b (b ^^ m) X := by
  obtain ⟨t,ht,k⟩ := dense lt
  obtain ⟨i,j,ne,u⟩ := (delay t).mpr k
  refine ⟨t,ht,i,j,ne,fun L G S => ?_⟩
  constructor
  · intro m
    obtain ⟨y,r,uniq⟩ := (determination.entailment S).determined.mp m
    refine ⟨y,⟨r,fun h => ⟨?_,fun s => conserved r h s ne,?_⟩⟩,fun z hz => uniq z hz.1⟩
    · exact fun B => (unique_input r h t ne B).trans (and_iff_right u)
    · exact fun β b m => ⟨positive r h ne β b m,transport r h t ne u β b m⟩
  · rintro ⟨y,⟨r,_⟩,_⟩
    exact (((determination.entailment S).complete y).mp r).1

end
end Physics.FieldMemory
