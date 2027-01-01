module

public import Derivations.ComparisonCascade
public import Physics.Cascade.Response
import all Physics.Cascade.Response

@[expose] public section

namespace Physics.ThermalGauge
noncomputable section
open Matrix Equilibrium.Heat Gauge
open scoped Matrix

def correlation (p : Profile) (b : Temp) : Five := fun i j => p.family b (Response.pair i j)

def gap (b : Temp) : ℝ := Response.occ b.val (3/2) - Response.occ b.val (5/2)

theorem gap_pos (b : Temp) : 0 < gap b := by
  apply sub_pos.mpr
  exact one_div_lt_one_div_of_lt (by positivity) (add_lt_add_right
    (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left (by norm_num) b.property)) _)

private theorem diagonalForm (b : Temp) :
    correlation resolved b = (Response.occ b.val (5/2) : ℂ) • (1 : Five) +
      (gap b : ℂ) • diagonal w := by
  ext i j
  change state b.val (Response.pair i j) = _
  rw [Response.expected Affine.facts b.property]
  simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,Matrix.diagonal_apply,smul_eq_mul]
  by_cases e : i = j
  · subst j
    fin_cases i <;> simp [Response.gap5,w,gap]
  · simp [e]

theorem centralizer (b : Temp) (U : Five) :
    U * correlation resolved b = correlation resolved b * U ↔ blocks U := by
  have nz : (gap b : ℂ) ≠ 0 := by exact_mod_cast (gap_pos b).ne'
  rw [diagonalForm,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_one,Matrix.one_mul,Matrix.mul_smul,Matrix.smul_mul,add_right_inj,smul_right_inj nz]
  constructor
  · intro h i j ne
    have eq := congrFun (congrFun h i) j
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul,mul_comm] at eq
    exact by_contra fun u => ne (mul_right_cancel₀ u eq.symm)
  · intro h
    ext i j
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul,mul_comm]
    by_cases e : w i = w j
    · rw [e]
    · rw [h i j e,mul_zero,mul_zero]

abbrev U (n : ℕ) := ↥(Matrix.unitaryGroup (Fin n) ℂ)

def centered (C : Five) : Five := (5:ℂ) • (C - (C.trace/5) • (1 : Five))

def normalize (A : Five) : Five := ((A^2).trace / (A^3).trace) • A

def chargeMatrix (C : Five) : Five := normalize (centered C)

private theorem normalize_smul (A : Five) {a : ℂ} (ha : a ≠ 0) :
    normalize (a • A) = normalize A := by
  rw [normalize,normalize,smul_pow,smul_pow,trace_smul,trace_smul,
    smul_eq_mul,smul_eq_mul,smul_smul]
  congr 1
  rw [mul_div_mul_comm, mul_right_comm,div_mul_eq_mul_div,
    ← pow_succ,div_self (pow_ne_zero _ ha),one_mul]

private theorem centered_affine (C : Five) (a d : ℂ) :
    centered (a • C + d • (1 : Five)) = a • centered C := by
  rw [centered,centered,trace_add,trace_smul,trace_smul,trace_one,Fintype.card_fin,
    smul_eq_mul,smul_eq_mul]
  push_cast
  module

theorem affine (C : Five) {a : ℂ} (ha : a ≠ 0) (d : ℂ) :
    chargeMatrix (a • C + d • (1 : Five)) = chargeMatrix C := by
  rw [chargeMatrix,chargeMatrix,centered_affine,normalize_smul _ ha]

theorem conjugate (C : Five) (u : U 5) :
    chargeMatrix (u.val * C * u.valᴴ) = u.val * chargeMatrix C * u.valᴴ := by
  have left : u.valᴴ * u.val = 1 := (Matrix.mem_unitaryGroup_iff'.mp u.property)
  have right : u.val * u.valᴴ = 1 := (Matrix.mem_unitaryGroup_iff.mp u.property)
  have tr (B : Five) : (u.val * B * u.valᴴ).trace = B.trace := by
    rw [trace_mul_cycle,left,Matrix.one_mul]
  have powers (B : Five) (n : ℕ) : (u.val * B * u.valᴴ)^n = u.val * B^n * u.valᴴ := by
    induction n with
    | zero => rw [pow_zero,pow_zero,Matrix.mul_one,right]
    | succ n ih =>
      rw [pow_succ,ih,pow_succ,← Matrix.mul_assoc,← Matrix.mul_assoc,
        Matrix.mul_assoc (u.val * B^n),left,Matrix.mul_one,Matrix.mul_assoc u.val]
  have e : centered (u.val * C * u.valᴴ) = u.val * centered C * u.valᴴ := by
    rw [centered,centered,tr,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,right]
  rw [chargeMatrix,chargeMatrix,e,normalize,normalize,powers,powers,tr,tr,
    Matrix.mul_smul,Matrix.smul_mul]

theorem projection (b : Temp) :
    let C := correlation resolved b
    (centered C ^ 3).trace ≠ 0 ∧ chargeMatrix C = centered (diagonal w) := by
  let Y := centered (diagonal w)
  have form : Y = diagonal (fun i => 5*w i - 2) := by
    have t : (∑ i, w i) = 2 := by norm_num [w,Fin.sum_univ_succ]
    dsimp only [Y,centered]
    rw [trace_diagonal,t]
    ext i j
    simp only [Matrix.smul_apply,Matrix.one_apply,Matrix.sub_apply,diagonal_apply,smul_eq_mul]
    split <;> ring
  have h₂ : (Y^2).trace = 30 := by
    rw [form,Matrix.diagonal_pow,trace_diagonal]
    norm_num [w,Fin.sum_univ_succ]
  have h₃ : (Y^3).trace = 30 := by
    rw [form,Matrix.diagonal_pow,trace_diagonal]
    norm_num [w,Fin.sum_univ_succ]
  have nz : (gap b : ℂ) ≠ 0 := by exact_mod_cast (gap_pos b).ne'
  have e : centered (correlation resolved b) = (gap b : ℂ) • Y := by
    rw [diagonalForm,add_comm,centered_affine]
  dsimp only
  rw [chargeMatrix,e,normalize_smul Y nz,smul_pow,trace_smul,smul_eq_mul,h₃,normalize,h₂,h₃]
  exact ⟨mul_ne_zero (pow_ne_zero _ nz) (by norm_num),by rw [div_self (by norm_num : (30:ℂ) ≠ 0),one_smul]⟩

theorem recovered (b : Temp) :
    let C := correlation resolved b
    (centered C ^ 3).trace ≠ 0 ∧
      chargeMatrix C = diagonal (fun i => (hypercharge i : ℂ)) := by
  refine ⟨(projection b).1,(projection b).2.trans ?_⟩
  rw [centered,trace_diagonal]
  ext i j
  simp only [Matrix.smul_apply,Matrix.sub_apply,Matrix.one_apply,diagonal_apply,smul_eq_mul]
  split
  · fin_cases i <;> norm_num [w,hypercharge,Fin.sum_univ_succ]
  · simp

abbrev Blocks := U 3 × U 2
abbrev slots : Fin 3 ⊕ Fin 2 ≃ Fin 5 := finSumFinEquiv

def restrictBlocks (M : Five) := M.submatrix slots slots

def combine (A : Matrix (Fin 3) (Fin 3) ℂ) (B : Matrix (Fin 2) (Fin 2) ℂ) : Five :=
  (fromBlocks A 0 0 B).submatrix slots.symm slots.symm

private theorem restrict_inj : Function.Injective restrictBlocks :=
  submatrix_injective slots.surjective slots.surjective

private theorem restrict_combine (A B) :
    restrictBlocks (combine A B) = fromBlocks A 0 0 B := by
  ext i j
  simp [restrictBlocks,combine]

theorem unitary_iff (A B) :
    combine A B ∈ unitaryGroup (Fin 5) ℂ ↔
      A ∈ unitaryGroup (Fin 3) ℂ ∧ B ∈ unitaryGroup (Fin 2) ℂ := by
  rw [combine,show unitaryGroup (Fin 5) ℂ = unitary (Five) from rfl,submatrix_equiv_mem_unitary]
  simp only [Unitary.mem_iff,star_eq_conjTranspose,fromBlocks_conjTranspose,conjTranspose_zero,
    fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,zero_add,add_zero]
  rw [← Matrix.fromBlocks_one (l := Fin 3) (m := Fin 2) (α := ℂ)]
  simp only [fromBlocks_inj,true_and]
  tauto

def embed : Blocks →* U 5 where
  toFun p := ⟨combine p.1.val p.2.val,(unitary_iff ..).mpr ⟨p.1.property,p.2.property⟩⟩
  map_one' := by
    apply Subtype.ext
    change combine 1 1 = 1
    rw [combine,Matrix.fromBlocks_one,submatrix_one_equiv]
  map_mul' a b := by
    apply Subtype.ext
    change combine (a.1.val * b.1.val) (a.2.val * b.2.val) =
      combine a.1.val a.2.val * combine b.1.val b.2.val
    simp only [combine,submatrix_mul_equiv,fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add]

theorem embed_injective : Function.Injective embed := by
  intro a b h
  have e := congrArg (fun u : U 5 => restrictBlocks u.val) h
  change restrictBlocks (combine a.1.val a.2.val) = restrictBlocks (combine b.1.val b.2.val) at e
  rw [restrict_combine,restrict_combine,fromBlocks_inj] at e
  exact Prod.ext (Subtype.ext e.1) (Subtype.ext e.2.2.2)

theorem determinant (a : Blocks) : (embed a).val.det = a.1.val.det * a.2.val.det := by
  change (combine a.1.val a.2.val).det = _
  rw [combine,det_submatrix_equiv_self,det_fromBlocks_zero₂₁]

private theorem left (i : Fin 3) : w (slots (.inl i)) = 0 := by fin_cases i <;> rfl
private theorem right (i : Fin 2) : w (slots (.inr i)) = 1 := by fin_cases i <;> rfl

theorem blocks_iff (u : U 5) : blocks u.val ↔ ∃ p, embed p = u := by
  constructor
  · intro h
    let M := restrictBlocks u.val
    have eq : combine M.toBlocks₁₁ M.toBlocks₂₂ = u.val := by
      apply restrict_inj
      rw [restrict_combine]
      ext i j
      cases i with
      | inl i =>
        cases j with
        | inl j => rfl
        | inr j => exact (h _ _ (by rw [left,right]; exact zero_ne_one)).symm
      | inr i =>
        cases j with
        | inl j => exact (h _ _ (by rw [right,left]; exact one_ne_zero)).symm
        | inr j => rfl
    have hu := (unitary_iff _ _).mp (eq.symm ▸ u.property)
    exact ⟨(⟨_,hu.1⟩,⟨_,hu.2⟩),Subtype.ext eq⟩
  · rintro ⟨p,rfl⟩ i j ne
    obtain ⟨i,rfl⟩ := slots.surjective i
    obtain ⟨j,rfl⟩ := slots.surjective j
    change restrictBlocks (combine p.1.val p.2.val) i j = 0
    rw [restrict_combine]
    cases i <;> cases j <;> first | rfl | simp [left,right] at ne

def det (n : ℕ) : U n →* ℂ where
  toFun u := u.val.det
  map_one' := Matrix.det_one
  map_mul' u v := Matrix.det_mul u.val v.val

theorem det_val (n : ℕ) (u : U n) : det n u = u.val.det := rfl

def S32 : Subgroup Blocks :=
  ((det 3).comp (MonoidHom.fst _ (U 2)) * (det 2).comp (MonoidHom.snd (U 3) _)).ker

theorem mem_S32 (p : Blocks) : p ∈ S32 ↔ p.1.val.det * p.2.val.det = 1 := Iff.rfl

def stabilizer (C : Five) : Subgroup (U 5) where
  carrier := {u | Commute u.val C}
  one_mem' := Commute.one_left C
  mul_mem' := fun ha hb => Commute.mul_left ha hb
  inv_mem' := by
    intro u h
    change Commute u.val C at h
    change (u⁻¹).val * C = C * (u⁻¹).val
    have e : (u⁻¹).val * u.val = 1 := congrArg Subtype.val (inv_mul_cancel u)
    have d : u.val * (u⁻¹).val = 1 := congrArg Subtype.val (mul_inv_cancel u)
    calc
      _ = (u⁻¹).val * (C * u.val) * (u⁻¹).val := by rw [Matrix.mul_assoc,Matrix.mul_assoc,d,mul_one]
      _ = _ := by rw [← h.eq,← Matrix.mul_assoc,e,one_mul]

def special (C : Five) : Subgroup (U 5) := stabilizer C ⊓ (det 5).ker

theorem mem_stabilizer (C : Five) (u : U 5) :
    u ∈ stabilizer C ↔ u.val * C * u.valᴴ = C := by
  have left : u.valᴴ * u.val = 1 := (Matrix.mem_unitaryGroup_iff'.mp u.property)
  have right : u.val * u.valᴴ = 1 := (Matrix.mem_unitaryGroup_iff.mp u.property)
  change u.val * C = C * u.val ↔ _
  constructor
  · intro e
    rw [e,Matrix.mul_assoc,right,mul_one]
  · intro e
    have t := congrArg (fun x => x * u.val) e
    simpa only [Matrix.mul_assoc,left,Matrix.mul_one] using t

private theorem special_iff (C : Five) (u : U 5) :
    u ∈ special C ↔ u ∈ stabilizer C ∧ u.val.det = 1 := by
  rw [special,Subgroup.mem_inf,MonoidHom.mem_ker,det_val]

theorem mem_special (C : Five) (u : U 5) :
    u ∈ special C ↔ u.val ∈ Gauge.SU ∧ u.val * C * u.valᴴ = C := by
  rw [special_iff,Matrix.mem_specialUnitaryGroup_iff,and_iff_right u.property,← mem_stabilizer]
  exact and_comm

private theorem unitaryIso (b : Temp) :
    ∃ e : Blocks ≃* stabilizer (correlation resolved b), ∀ p, (e p).val = embed p := by
  have h (u : U 5) : u ∈ stabilizer (correlation resolved b) ↔ ∃ p, embed p = u :=
    (centralizer b u.val).trans (blocks_iff u)
  let f : Blocks →* stabilizer (correlation resolved b) :=
    embed.codRestrict _ fun p => (h _).mpr ⟨p,rfl⟩
  have bij : Function.Bijective f := by
    refine ⟨fun _ _ e => embed_injective (congrArg Subtype.val e),fun u => ?_⟩
    obtain ⟨p,e⟩ := (h u.val).mp u.property
    exact ⟨p,Subtype.ext e⟩
  exact ⟨MulEquiv.ofBijective f bij,fun _ => rfl⟩

private theorem specialIso (b : Temp) :
    ∃ e : S32 ≃* special (correlation resolved b), ∀ p, (e p).val = embed p.val := by
  have h (u : U 5) : u ∈ special (correlation resolved b) ↔ ∃ p : S32, embed p.val = u := by
    rw [special_iff]
    change (u.val * correlation resolved b = correlation resolved b * u.val ∧ u.val.det = 1) ↔ _
    rw [centralizer,blocks_iff]
    constructor
    · rintro ⟨⟨p,rfl⟩,h⟩
      exact ⟨⟨p,(mem_S32 p).mpr ((determinant p).symm.trans h)⟩,rfl⟩
    · rintro ⟨p,rfl⟩
      exact ⟨⟨p.val,rfl⟩,(determinant p.val).trans ((mem_S32 p.val).mp p.property)⟩
  let f : S32 →* special (correlation resolved b) :=
    (embed.comp S32.subtype).codRestrict _ fun p => (h _).mpr ⟨p,rfl⟩
  have bij : Function.Bijective f := by
    refine ⟨fun _ _ e => Subtype.ext (embed_injective (congrArg Subtype.val e)),fun u => ?_⟩
    obtain ⟨p,e⟩ := (h u.val).mp u.property
    exact ⟨p,Subtype.ext e⟩
  exact ⟨MulEquiv.ofBijective f bij,fun _ => rfl⟩

structure Recovery (p : Profile) (b : Temp) : Prop where
  positive : 0 < gap b
  cubic : (centered (correlation p b) ^ 3).trace ≠ 0
  charge : chargeMatrix (correlation p b) = diagonal (fun i => (hypercharge i : ℂ))
  unitary : ∃ e : Blocks ≃* stabilizer (correlation p b), ∀ x, (e x).val = embed x
  determinantOne : ∃ e : S32 ≃* special (correlation p b), ∀ x, (e x).val = embed x.val

universe u v

theorem fromSolution {L : Type u} {G : Type v} {S : Foundation.Root.Consequence L G}
    {y : (ℝ → Trial) × AllScales} (r : Comparison.run S y) (h : ℝ) (b : Temp) :
    Recovery (y.2.2 h) b := by
  obtain ⟨_,rfl⟩ := (Comparison.complete S y).mp r
  exact ⟨gap_pos b,(recovered b).1,(recovered b).2,unitaryIso b,specialIso b⟩

end
end Physics.ThermalGauge
