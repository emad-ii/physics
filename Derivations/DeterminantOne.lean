module

public import Derivations.ThermalGauge
public import Physics.Cascade.Roots
public import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

@[expose] public section

/-! # Determinant one

The thermal correlation of the five modes is preserved by U(3) × U(2).
The first five transported coordinates give the charges of 81 matter
weights in a diagonal basis. Thirty pair off and 51 remain. The linear
and cubic sums each vanish on the 51 exactly when the direction’s
five charges add to zero, which is also exactly when the thirty pair off
with opposite charges. These directions generate S(U(3) × U(2)).
-/

namespace Physics.DeterminantOne
open TwoClocks Pairing

abbrev Slots := Fin 5 → ℤ
def slot (r : Fin 5) : Slots := Pi.single r 2
def states (i j : Fin 3) (xs : List Weight) : List Slots :=
  xs.map fun x k => transported i j x (k.castAdd 3)
def survivors (i j : Fin 3) : List Slots := states i j (rest i j)
def families : List Slots :=
  let f := List.finRange 5
  let ten := f.flatMap fun i => (f.filter (i < ·)).map fun j => slot i + slot j - 1
  ten ++ ten ++ ten ++ (f.map fun i => -slot i) ++ (f.map fun i => -slot i) ++
    (f.map fun i => 1 - slot i) ++ [-1,-1,-1,0,0,0]
def couples : List Slots :=
  let f := (List.finRange 5).map slot
  (f ++ f ++ f) ++ (f.map (1 - ·) ++ f.map (1 - ·) ++ f.map (- ·))

theorem survive : ∀ i j : Fin 3, i ≠ j → (survivors i j).Perm families := by decide +kernel
theorem whole : ∀ i j : Fin 3, i ≠ j → (states i j matter).Perm (families ++ couples) := by
  decide +kernel

noncomputable section
def charge (m : Fin 5 → ℝ) (x : Slots) : ℝ := ∑ i, m i * x i

private theorem listed : families = [![1,1,-1,-1,-1],![1,-1,1,-1,-1],![1,-1,-1,1,-1],![1,-1,-1,-1,1],
    ![-1,1,1,-1,-1],![-1,1,-1,1,-1],![-1,1,-1,-1,1],![-1,-1,1,1,-1],![-1,-1,1,-1,1],![-1,-1,-1,1,1],
    ![1,1,-1,-1,-1],![1,-1,1,-1,-1],![1,-1,-1,1,-1],![1,-1,-1,-1,1],
    ![-1,1,1,-1,-1],![-1,1,-1,1,-1],![-1,1,-1,-1,1],![-1,-1,1,1,-1],![-1,-1,1,-1,1],![-1,-1,-1,1,1],
    ![1,1,-1,-1,-1],![1,-1,1,-1,-1],![1,-1,-1,1,-1],![1,-1,-1,-1,1],
    ![-1,1,1,-1,-1],![-1,1,-1,1,-1],![-1,1,-1,-1,1],![-1,-1,1,1,-1],![-1,-1,1,-1,1],![-1,-1,-1,1,1],
    ![-2,0,0,0,0],![0,-2,0,0,0],![0,0,-2,0,0],![0,0,0,-2,0],![0,0,0,0,-2],
    ![-2,0,0,0,0],![0,-2,0,0,0],![0,0,-2,0,0],![0,0,0,-2,0],![0,0,0,0,-2],
    ![-1,1,1,1,1],![1,-1,1,1,1],![1,1,-1,1,1],![1,1,1,-1,1],![1,1,1,1,-1],
    ![-1,-1,-1,-1,-1],![-1,-1,-1,-1,-1],![-1,-1,-1,-1,-1],0,0,0] := by decide +kernel

theorem linear {i j : Fin 3} (h : i ≠ j) (m : Fin 5 → ℝ) :
    ((survivors i j).map (charge m)).sum = -10 * ∑ k, m k := by
  rw [((survive i j h).map _).sum_eq,listed]
  simp [charge,Fin.sum_univ_five]
  ring

theorem cubic {i j : Fin 3} (h : i ≠ j) (m : Fin 5 → ℝ) :
    ((survivors i j).map fun x => charge m x ^ 3).sum =
      2 * (∑ k, m k) * ((∑ k, m k) ^ 2 - 12 * ∑ k, m k ^ 2) := by
  rw [((survive i j h).map _).sum_eq,listed]
  simp [charge,Fin.sum_univ_five]
  ring

def Cancels (i j : Fin 3) (m : Fin 5 → ℝ) : Prop :=
  ((survivors i j).map (charge m)).sum = 0 ∧ ((survivors i j).map fun x => charge m x ^ 3).sum = 0

theorem linear_iff {i j : Fin 3} (h : i ≠ j) (m : Fin 5 → ℝ) :
    ((survivors i j).map (charge m)).sum = 0 ↔ ∑ k, m k = 0 := by
  rw [linear h]; simp

theorem cubic_iff {i j : Fin 3} (h : i ≠ j) (m : Fin 5 → ℝ) :
    ((survivors i j).map fun x => charge m x ^ 3).sum = 0 ↔ ∑ k, m k = 0 := by
  rw [cubic h]
  refine ⟨fun e => by_contra fun n => ?_,fun e => by rw [e]; ring⟩
  have z := (mul_eq_zero.mp e).resolve_left (mul_ne_zero two_ne_zero n)
  have p : 0 < (∑ k, m k) ^ 2 := by positivity
  have c : (∑ k, m k) ^ 2 ≤ 5 * ∑ k, m k ^ 2 := by
    simp only [Fin.sum_univ_five]
    linarith [sq_nonneg (m 0 - m 1),sq_nonneg (m 0 - m 2),sq_nonneg (m 0 - m 3),sq_nonneg (m 0 - m 4),
      sq_nonneg (m 1 - m 2),sq_nonneg (m 1 - m 3),sq_nonneg (m 1 - m 4),sq_nonneg (m 2 - m 3),
      sq_nonneg (m 2 - m 4),sq_nonneg (m 3 - m 4)]
  linarith

theorem cancels_iff {i j : Fin 3} (h : i ≠ j) (m : Fin 5 → ℝ) : Cancels i j m ↔ ∑ k, m k = 0 := by
  rw [Cancels,linear_iff h,cubic_iff h,and_self_iff]

def Pairs (i j : Fin 3) (m : Fin 5 → ℝ) : Prop := ∃ p : List ℝ,
  ((states i j matter).map (charge m)).Perm
    ((survivors i j).map (charge m) ++ (p ++ p.map (- ·)))

private theorem charge_slot (m : Fin 5 → ℝ) (r : Fin 5) : charge m (slot r) = 2 * m r := by
  simp [charge,slot,Pi.single_apply,mul_comm]

private theorem charge_sub (m : Fin 5 → ℝ) (x y : Slots) :
    charge m (x - y) = charge m x - charge m y := by
  simp [charge,mul_sub]

private theorem charge_neg (m : Fin 5 → ℝ) (x : Slots) : charge m (-x) = -charge m x := by
  simp [charge]

private theorem opposite (p : List ℝ) : p.sum + (p.map (- ·)).sum = 0 := by
  induction p with
  | nil => simp
  | cons a p ih => rw [List.map_cons,List.sum_cons,List.sum_cons]; linarith

private theorem charge_one (m : Fin 5 → ℝ) : charge m 1 = ∑ k, m k := by simp [charge]

theorem couples_sum (m : Fin 5 → ℝ) : (couples.map (charge m)).sum = 10 * ∑ k, m k := by
  simp [couples,charge_slot,charge_sub,charge_neg,charge_one,List.finRange_succ,
    Fin.sum_univ_five]
  ring

theorem pairs_iff {i j : Fin 3} (h : i ≠ j) (m : Fin 5 → ℝ) : Pairs i j m ↔ ∑ k, m k = 0 := by
  have all := (whole i j h).map (charge m)
  rw [List.map_append] at all
  constructor
  · rintro ⟨p,hp⟩
    have e := hp.sum_eq.symm.trans all.sum_eq
    rw [List.sum_append,List.sum_append,List.sum_append,opposite,add_zero,
      ← ((survive i j h).map _).sum_eq,couples_sum] at e
    linarith
  · intro z
    let f := (List.finRange 5).map slot
    refine ⟨(f ++ f ++ f).map (charge m),all.trans (((survive i j h).map _).symm.append ?_)⟩
    refine List.Perm.of_eq ?_
    have a (x : Slots) : charge m (1 - x) = -charge m x := by rw [charge_sub,charge_one,z,zero_sub]
    simp only [couples,f,List.map_append,List.map_map,Function.comp_def,a,charge_neg]

theorem agree {i j : Fin 3} (h : i ≠ j) (m : Fin 5 → ℝ) : Cancels i j m ↔ Pairs i j m :=
  (cancels_iff h m).trans (pairs_iff h m).symm

open Matrix ThermalGauge Equilibrium.Heat Gauge
open Complex (I)
open scoped Matrix

def turn {n : ℕ} (m : Fin n → ℝ) : U n :=
  ⟨diagonal fun i => Complex.exp (m i * I),by
    rw [Matrix.mem_unitaryGroup_iff,star_eq_conjTranspose,diagonal_conjTranspose,diagonal_mul_diagonal,
      ← diagonal_one]
    congr 1
    ext i
    simp [← Complex.exp_conj,← Complex.exp_add]⟩

open scoped Matrix.Norms.L2Operator in
theorem diagonalize {n : ℕ} (u : U n) : ∃ v : U n, ∃ m, u = v * turn m * v⁻¹ := by
  let H := cfc (fun z : ℂ => (Complex.arg z : ℂ)) u.val
  have normal : IsStarNormal u.val := ⟨(Matrix.mem_unitaryGroup_iff'.mp u.property).trans
    (Matrix.mem_unitaryGroup_iff.mp u.property).symm⟩
  have fin : (spectrum ℂ u.val).Finite := Matrix.finite_spectrum u.val
  have exp : NormedSpace.exp (I • H) = u.val := by
    rw [← CFC.exp_eq_normedSpace_exp (𝕜 := ℂ),← cfc_comp_smul ..,
      ← cfc_comp' (hg := by fun_prop) (hf := fin.continuousOn _)]
    conv_rhs => rw [← cfc_id' ℂ u.val]
    refine cfc_congr fun y hy => ?_
    have one : ‖y‖ = 1 := spectrum.norm_eq_one_of_unitary u.property hy
    have e := Complex.norm_mul_exp_arg_mul_I y
    rw [one,Complex.ofReal_one,one_mul] at e
    simpa [← Complex.exp_eq_exp_ℂ,mul_comm] using e
  have herm : H.IsHermitian := IsSelfAdjoint.cfc_arg u.val
  let v := herm.eigenvectorUnitary
  refine ⟨v,herm.eigenvalues,Subtype.ext ?_⟩
  have inv : (v⁻¹).val = (v.val)⁻¹ := by
    refine (Matrix.inv_eq_left_inv ?_).symm
    exact congrArg Subtype.val (inv_mul_cancel v)
  have spec : I • H = v.val * (I • diagonal (RCLike.ofReal ∘ herm.eigenvalues)) * (v.val)⁻¹ := by
    conv_lhs => rw [herm.spectral_theorem,Unitary.conjStarAlgAut_apply]
    rw [Matrix.mul_smul,Matrix.smul_mul,← inv]
    rfl
  have unit : IsUnit v.val := ⟨⟨v.val,(v⁻¹).val,congrArg Subtype.val (mul_inv_cancel v),
    congrArg Subtype.val (inv_mul_cancel v)⟩,rfl⟩
  rw [← exp,spec,Matrix.exp_conj _ _ unit,← diagonal_smul,Matrix.exp_diagonal]
  change _ = v.val * _ * (v⁻¹).val
  rw [inv]
  congr 2
  ext i j
  by_cases e : i = j
  · subst j
    simp [turn,Pi.coe_exp,← Complex.exp_eq_exp_ℂ,mul_comm]
  · simp [turn,e]

theorem turn_det (m : Fin 5 → ℝ) : (turn m).val.det = Complex.exp ((∑ k, m k : ℝ) * I) := by
  change (diagonal _).det = _
  rw [det_diagonal,← Complex.exp_sum,Complex.ofReal_sum,Finset.sum_mul]

private theorem turn_stable (b : Temp) (m : Fin 5 → ℝ) :
    turn m ∈ stabilizer (correlation resolved b) :=
  (centralizer b _).mpr fun _ _ h => diagonal_apply_ne _ fun e => h (congrArg w e)

private theorem special_iff (C : Five) (u : U 5) :
    u ∈ special C ↔ u ∈ stabilizer C ∧ u.val.det = 1 := by
  rw [special,Subgroup.mem_inf,MonoidHom.mem_ker,det_val]

private theorem conjugate_det (v u : U 5) : (v * u * v⁻¹).val.det = u.val.det := by
  rw [← det_val,map_mul,map_mul,mul_right_comm,← map_mul,mul_inv_cancel,map_one,one_mul,det_val]

def along (v : U 5) (m : Fin 5 → ℝ) (s : ℝ) : U 5 := v * turn (s • m) * v⁻¹

theorem along_stable (b : Temp) {v : U 5} (hv : v ∈ stabilizer (correlation resolved b))
    (m : Fin 5 → ℝ) (s : ℝ) : along v m s ∈ stabilizer (correlation resolved b) :=
  mul_mem (mul_mem hv (turn_stable b _)) (inv_mem hv)

theorem along_det (v : U 5) (m : Fin 5 → ℝ) (s : ℝ) :
    (along v m s).val.det = Complex.exp ((s * ∑ k, m k : ℝ) * I) := by
  rw [along,conjugate_det,turn_det,Finset.mul_sum]
  rfl

theorem direction (b : Temp) {i j : Fin 3} (h : i ≠ j) {v : U 5}
    (hv : v ∈ stabilizer (correlation resolved b)) (m : Fin 5 → ℝ) :
    (∀ s, along v m s ∈ special (correlation resolved b)) ↔ Cancels i j m := by
  rw [cancels_iff h]
  constructor
  · intro all
    by_contra n
    have e := ((special_iff _ _).mp (all (Real.pi / ∑ k, m k))).2
    rw [along_det,div_mul_cancel₀ _ n,Complex.exp_pi_mul_I] at e
    norm_num at e
  · intro z s
    refine (special_iff _ _).mpr ⟨along_stable b hv m s,?_⟩
    rw [along_det,z]
    simp

/-- Every thermal symmetry admits a block eigenbasis, for arbitrary determinant. -/
theorem spectral (b : Temp) (u : U 5) (st : u ∈ stabilizer (correlation resolved b)) :
    ∃ v ∈ stabilizer (correlation resolved b), ∃ m, u = along v m 1 := by
  obtain ⟨p,rfl⟩ := (blocks_iff u).mp ((centralizer b _).mp st)
  obtain ⟨x,f,hx⟩ := diagonalize p.1
  obtain ⟨y,g,hy⟩ := diagonalize p.2
  let m : Fin 5 → ℝ := Sum.elim f g ∘ slots.symm
  have same : embed (turn f,turn g) = turn m := by
    apply Subtype.ext
    change combine (diagonal _) (diagonal _) = diagonal _
    rw [combine,fromBlocks_diagonal,submatrix_diagonal_equiv]
    congr 1
    ext k
    simp only [Function.comp_apply,m]
    cases slots.symm k <;> rfl
  have split : embed p = embed (x,y) * turn m * (embed (x,y))⁻¹ := by
    rw [← same,← map_inv,← map_mul,← map_mul]
    exact congrArg embed (Prod.ext hx hy)
  refine ⟨embed (x,y),(centralizer b _).mpr ((blocks_iff _).mpr ⟨_,rfl⟩),m,?_⟩
  simpa only [along,one_smul] using split

theorem generated (b : Temp) {i j : Fin 3} (h : i ≠ j) (u : U 5) :
    u ∈ special (correlation resolved b) ↔
      ∃ v ∈ stabilizer (correlation resolved b), ∃ m, Cancels i j m ∧ u = along v m 1 := by
  constructor
  · intro hu
    obtain ⟨st,one⟩ := (special_iff _ _).mp hu
    obtain ⟨v,hv,m,split⟩ := spectral b u st
    simp only [along,one_smul] at split
    rw [split,conjugate_det,turn_det,Complex.exp_eq_one_iff] at one
    obtain ⟨n,hn⟩ := one
    have total : ∑ k, m k = n * (2 * Real.pi) := by
      have e : ((∑ k, m k : ℝ) : ℂ) * I = ((n * (2 * Real.pi) : ℝ) : ℂ) * I := by
        rw [hn]; push_cast; ring
      exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero e
    let m' : Fin 5 → ℝ := m - Pi.single 0 (n * (2 * Real.pi))
    have shift : turn ((1:ℝ) • m') = turn m := by
      apply Subtype.ext
      change diagonal _ = diagonal _
      congr 1
      ext k
      by_cases e : k = 0
      · subst k
        simp only [one_smul,m',Pi.sub_apply,Pi.single_eq_same]
        rw [Complex.exp_eq_exp_iff_exists_int]
        exact ⟨-n,by push_cast; ring⟩
      · simp [m',e]
    refine ⟨v,hv,m',(cancels_iff h _).mpr ?_,?_⟩
    · simp [m',Finset.sum_sub_distrib,total]
    · rw [along,shift,split]
  · rintro ⟨v,hv,m,hm,rfl⟩
    exact (direction b h hv m).mpr hm 1

universe u v

theorem fromSolution {L : Type u} {G : Type v} {S : Foundation.Root.Consequence L G}
    {y : (ℝ → Trial) × AllScales} (r : Comparison.run S y) (H : ℝ) (b : Temp)
    {i j : Fin 3} (h : i ≠ j) : let C := correlation (y.2.2 H) b
    (∀ v ∈ stabilizer C, ∀ m, (∀ s, along v m s ∈ stabilizer C) ∧
      ((∀ s, along v m s ∈ special C) ↔ Cancels i j m)) ∧
    ∀ u, u ∈ special C ↔ ∃ v ∈ stabilizer C, ∃ m, Cancels i j m ∧ u = along v m 1 := by
  obtain ⟨_,rfl⟩ := (Comparison.complete S y).mp r
  exact ⟨fun _ hv m => ⟨along_stable b hv m,direction b h hv m⟩,generated b h⟩
end
end Physics.DeterminantOne
