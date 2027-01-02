module

public import Limits.BellClifford

@[expose] public section

namespace Physics.ModeBell
open FieldTheory.Vacuum FieldTheory.Vacuum.WeylOccupation FieldTheory.Vacuum.WeylBasis
open Equilibrium.Heat
open VacuumBell (binary chsh)
open scoped ComplexOrder Topology
noncomputable section
local notation "A" => FieldAlgebra
local notation "St" => State FieldAlgebra
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 140000

open Filter
local notation "N" => Equilibrium.Heat.number
variable {φ : St} {i j : Mode} {q : Mode → ℝ} {w : A}

/-! Averaging one quadrature flip resets the odds of that mode to one.
For positive odds, any vector of expectation norm zero remains null.
A directed limit of finite averages therefore transfers an exact zero
to the unique normalized trace, on the full completed algebra. -/

def average (φ : St) (i : Mode) : St where
  toLinearMap :=
    { toFun := fun x => (((1/2 : ℝ)) : ℂ) * (φ x + φ (P i * x * P i))
      map_add' := by
        intro x y
        simp only [mul_add,add_mul,map_add]
        ring
      map_smul' := by
        intro c x
        simp only [mul_smul_comm,smul_mul_assoc,map_smul,smul_eq_mul,RingHom.id_apply]
        ring }
  monotone' := by
    intro x y h
    have m := star_right_conjugate_le_conjugate h (P i)
    rw [(p_binary i).1] at m
    exact mul_le_mul_of_nonneg_left (add_le_add (φ.monotone h) (φ.monotone m))
      (Complex.zero_le_real.mpr (by norm_num))

theorem avg (φ : St) (i : Mode) (x : A) :
    average φ i x = (1/2:ℂ) * (φ x + φ (P i * x * P i)) := by
  change ((↑(1/2 : ℝ)) : ℂ) * _ = _
  push_cast
  rfl

theorem average_unit (u : φ 1 = 1) (i : Mode) : average φ i 1 = 1 := by
  rw [avg,mul_one,(p_binary i).2,u]
  norm_num

private theorem upper_square (i : Mode) : star (lower i) * star (lower i) = 0 := by
  simpa only [star_mul,star_zero] using congrArg star (square i)

/-- On the chosen mode P exchanges the two occupation sectors. -/
theorem average_here (h : Fits q φ) (i : Mode) : Cyclic (average φ i) i 1 := by
  intro x
  have lp : lower i * P i = 1 - N i := by
    rw [P,mul_add,square,zero_add,eq_sub_of_add_eq (mixed i)]
  have pl : P i * lower i = N i := by
    rw [P,add_mul,square,zero_add];rfl
  have pn : P i * N i = lower i := by
    rw [Equilibrium.Heat.number,←mul_assoc]
    have e : P i * star (lower i) = 1 - N i := by
      rw [P,add_mul,upper_square,add_zero,eq_sub_of_add_eq (mixed i)]
    rw [e,sub_mul,one_mul,Equilibrium.Heat.number,mul_assoc,square,mul_zero,sub_zero]
  have np : (1-N i) * P i = lower i := by
    rw [←lp,mul_assoc,(p_binary i).2,mul_one]
  have central := (h.2 i).central
  have l : φ (P i * (x * lower i) * P i) = φ (lower i * x) := by
    rw [←mul_assoc,mul_assoc,lp,mul_sub,mul_one,map_sub,←central,←map_sub,
      show P i * x - N i * (P i * x) = (1 - N i) * (P i * x) by rw [sub_mul,one_mul],←mul_assoc,np]
  have r : φ (P i * (lower i * x) * P i) = φ (x * lower i) := by
    rw [←mul_assoc,pl,mul_assoc,central,mul_assoc,pn]
  rw [avg,avg,l,r,Complex.ofReal_one,one_mul,add_comm]

theorem average_else (h : Fits q φ) (ne : i ≠ j) :
    Cyclic (average φ j) i (q i) := by
  intro x
  have f : Flip (lower i) (P j) := Flip.join (anticomm i j) (anticomm' ne)
  have l : P j * (x * lower i) * P j = -(P j * x * P j * lower i) := by
    rw [←mul_assoc,mul_assoc,f,mul_neg,←mul_assoc]
  have r : P j * (lower i * x) * P j = -(lower i * (P j * x * P j)) := by
    rw [←mul_assoc,f.rev,neg_mul,neg_mul,mul_assoc,mul_assoc,←mul_assoc (P j) x]
  rw [avg,avg,l,r,map_neg,map_neg,h.2 i,h.2 i]
  ring

/-- If a vector has zero norm in the state, all of its left multiples
have zero mean. -/
theorem null_left (p : φ (star w*w) = 0) (x : A) : φ (x*w) = 0 := by
  have l := PositiveLinearMap.norm_map_star_mul_sq_le φ (star x) w
  rw [star_star,p,norm_zero,mul_zero] at l
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (φ (x*w))])

theorem average_zero (h : Fits q φ) (i : Mode) (pos : 0 < q i)
    (p : φ (star w*w) = 0) : average φ i (star w*w) = 0 := by
  let x := P i * (star w*w)
  have z (a : A) : φ (a*x) = 0 := by
    unfold x
    rw [←mul_assoc,←mul_assoc,null_left p]
  have e : φ (x * lower i) = 0 := by rw [h.2 i,z,mul_zero]
  have k : φ (x * star (lower i)) = 0 := by
    have m := (h.2 i).dual x
    rw [z] at m
    exact (mul_eq_zero.mp m.symm).resolve_left (by exact_mod_cast pos.ne')
  rw [avg,p]
  change (1/2:ℂ) * (0 + φ (x * P i)) = 0
  rw [P,mul_add x,map_add,e,k,zero_add,zero_add,mul_zero]

def hotOn (q : Mode → ℝ) (s : Finset Mode) (i : Mode) := if i ∈ s then 1 else q i

theorem finite_hot (h : Fits q φ) (pos : ∀ i, 0 < q i) (p : φ (star w*w) = 0)
    (s : Finset Mode) : ∃ χ, Fits (hotOn q s) χ ∧ χ (star w*w) = 0 := by
  induction s using Finset.induction_on with
  | empty =>
    rw [show hotOn q ∅ = q by funext k; simp [hotOn]]
    exact ⟨φ,h,p⟩
  | @insert j s hj ih =>
    obtain ⟨χ,y,z⟩ := ih
    refine ⟨average χ j,⟨average_unit y.1 j,fun i => ?_⟩,average_zero y j ?_ z⟩
    · by_cases e : i = j
      · subst i
        simpa [hotOn] using average_here y j
      · simpa [hotOn,e] using average_else y e
    · simpa [hotOn,hj] using pos j

/-- Every state with strictly positive exchange odds detects every square
detected by the normalized trace. No assumption about a density matrix
for the infinite system is used. -/
theorem trace_zero (h : Fits q φ) (pos : ∀ i, 0 < q i)
    (p : φ (star w*w) = 0) : state 0 (star w*w) = 0 := by
  choose σ ok van using finite_hot h pos p
  have limit (i : Mode) : Tendsto (fun s => hotOn q s i) atTop (𝓝 (odds 0 i)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop ({i} : Finset Mode)] with s hs
    have hi : i ∈ s := hs (Finset.mem_singleton_self i)
    simp [hotOn,hi,odds]
  have lim : Tendsto (fun s x => σ s x) atTop (𝓝 (fun x => state 0 x)) := by
    apply compact.tendsto_nhds_of_unique_mapClusterPt
      (Eventually.of_forall fun s => bounded _ (ok s).1)
    intro f _ hf
    obtain ⟨ψ,a,rfl⟩ := cluster (q := odds 0) ok limit hf
    rw [all_odds (fun i => (odds_pos 0 i).le) a (spec 0)]
  exact tendsto_nhds_unique_of_eventuallyEq ((tendsto_pi_nhds.mp lim) (star w*w))
    tendsto_const_nhds (Eventually.of_forall van)

end
end Physics.ModeBell
