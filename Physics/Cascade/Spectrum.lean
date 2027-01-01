module

public import Physics.Thermal.Equilibrium

@[expose] public section

namespace Physics.Kinetic
noncomputable section
open FieldTheory.Vacuum FieldTheory.Vacuum.ConcreteWeyl FieldTheory.Vacuum.WeylBasis FieldTheory.Vacuum.Geometry
open FrameBoost
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 210000

def spread : Op :=
  (principal 0 - principal 1)^2 + (principal 1 - principal 2)^2 + (principal 2 - principal 0)^2

def K : Op := (1/2:ℂ) • spread

private theorem axis_square (i : F3) : principal i ^ 2 = -(deriv i * deriv i) := by
  have h : clifford i * clifford i = -1 := by
    obtain ⟨a,b,c,_⟩ := spin_clifford_table
    fin_cases i
    · exact a
    · exact b
    exact c
  change (pauli (clifford i) * deriv i)^2 = _
  rw [(deriv_commute_pauli i (clifford i)).symm.mul_pow,sq (pauli _),← pauli_mul,h,
    pauli_neg,pauli_one,neg_one_mul,sq]

private theorem sum_squares :
    principal 0 ^ 2 + principal 1 ^ 2 + principal 2 ^ 2 =
      (principal 0 + principal 1 + principal 2)^2 - 2*(principal 0 + principal 1 + principal 2) := by
  rw [axis_square,axis_square,axis_square,concrete_principal_square]
  abel

private theorem unscaled : 2*spread + 9 = Dbl^2 := by
  have e : spread = 3 * (principal 0 ^ 2 + principal 1 ^ 2 + principal 2 ^ 2) -
      (principal 0 + principal 1 + principal 2)^2 := by
    unfold spread
    noncomm_ring
  rw [e,sum_squares]
  unfold Dbl
  noncomm_ring
  norm_num [zsmul_eq_mul,nsmul_eq_mul]

theorem gap : K + (9/4:ℂ) • (1:Op) = dirac ^ 2 := by
  have nine : (9:Op) = (9:ℂ) • (1:Op) := by
    have e := Nat.cast_smul_eq_nsmul ℂ 9 (1:Op)
    rw [nsmul_eq_mul,mul_one] at e
    norm_num at e
    exact e.symm
  calc
    _ = (1/4:ℂ) • (2*spread + 9) := by
      rw [K,two_mul,nine]
      module
    _ = _ := by
      rw [unscaled,doubled,sq,add_mul,mul_add,sq]
      module

private theorem square_pos (x : Spinor) (i j : F3) :
    0 ≤ (inner ℂ x (((principal i - principal j)^2) x)).re := by
  let A := principal i - principal j
  have hs : LinearMap.IsSymmetric (𝕜 := ℂ) (E := Spinor) A := (principal_symmetric i).sub (principal_symmetric j)
  change 0 ≤ (inner ℂ x (A (A x))).re
  have e (y : Spinor) : (inner ℂ y y).re = ‖y‖^2 := inner_self_eq_norm_sq (𝕜:=ℂ) (E:=Spinor) y
  rw [← hs x (A x), e]
  exact sq_nonneg _

private theorem lower (k : Mode) : 3/2 ≤ |omega k| := by
  have eq : K (coreMode k) + (9/4:ℂ) • coreMode k = dirac (dirac (coreMode k)) :=
    LinearMap.congr_fun gap _
  rw [coreMode_frequency,map_smul,coreMode_frequency,smul_smul] at eq
  have pos (x : Spinor) : 0 ≤ (inner ℂ x (K x)).re := by
    rw [K, LinearMap.smul_apply, inner_smul_right (𝕜:=ℂ) (E:=Spinor), spread, LinearMap.add_apply,
      LinearMap.add_apply, inner_add_right (𝕜:=ℂ) (E:=Spinor), inner_add_right (𝕜:=ℂ) (E:=Spinor)]
    rw [Complex.mul_re, Complex.add_re, Complex.add_re]
    rw [show (1/2:ℂ).re = 1/2 by norm_num, show (1/2:ℂ).im = 0 by norm_num, zero_mul, sub_zero]
    exact mul_nonneg (by norm_num) (add_nonneg
      (add_nonneg (square_pos x 0 1) (square_pos x 1 2)) (square_pos x 2 0))
  have q := congrArg (inner ℂ (coreMode k)) eq
  have unit : inner ℂ (coreMode k) (coreMode k) = 1 :=
    (orthonormal_iff_ite.mp orthonormal_coreMode k k).trans (ite_eq_left rfl)
  rw [inner_add_right (𝕜:=ℂ) (E:=Spinor), inner_smul_right (𝕜:=ℂ) (E:=Spinor), inner_smul_right (𝕜:=ℂ) (E:=Spinor), unit, mul_one, mul_one] at q
  have r := congrArg Complex.re q
  rw [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] at r
  rw [show (9/4:ℂ).re = 9/4 by norm_num] at r
  have bound (a w : ℝ) (p : 0 ≤ a) (e : a + 9/4 = w*w - 0*0) : 3/2 ≤ |w| := by
    nlinarith [sq_abs w, abs_nonneg w]
  exact bound _ _ (pos (coreMode k)) r

end
end Physics.Kinetic

namespace Physics.Frequency
noncomputable section
open FieldTheory.Vacuum FieldTheory.Vacuum.Geometry FieldTheory.Vacuum.PolynomialDensity FieldTheory.Vacuum.PolynomialSymmetry
open FieldTheory.Vacuum.ConcreteWeyl FieldTheory.Vacuum.WeylBasis FieldTheory.Scalar.PolynomialSpectrum
open FieldTheory.Scalar.RoundEigenvalues FieldTheory.Scalar.RotationEnergy FieldTheory.Scalar.RotationCore
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 160000
open MvPolynomial
local notation "R" => Pol ℂ 4

def op (k : Fin 3) := linearField (ambientCoeffs (axis k))

private theorem axes (p : R) :
    op 0 p = rotation 0 1 p - rotation 2 3 p ∧
    op 1 p = rotation 0 2 p + rotation 1 3 p ∧
    op 2 p = rotation 0 3 p - rotation 1 2 p := by
  have coeff (k : Fin 3) (i j : Fin 4) :
    ambientCoeffs (axis k) i j = (axisTable k (Pi.single j 1) i : ℂ) := rfl
  simp only [op,linearField,coordDeriv,rotation_apply,coeff,Fin.sum_univ_succ]
  simp [axisTable,roundX,roundY,roundZ,Pi.single_apply]
  exact ⟨by ring,by ring,by ring⟩

private theorem mixed (i j : Fin 4) (p : R) : pderiv i (pderiv j p) = pderiv j (pderiv i p) := by
  have q : ⁅(pderiv i : Derivation ℂ R R),(pderiv j : Derivation ℂ R R)⁆ = 0 := by
    apply MvPolynomial.derivation_ext
    intro k
    rw [Derivation.commutator_apply,pderiv_X,pderiv_X]
    simp only [Pi.single_apply]
    split_ifs <;> simp
  have h := DFunLike.congr_fun q p
  rw [Derivation.commutator_apply] at h
  exact sub_eq_zero.mp h

private theorem cross (p : R) :
    rotation 0 1 (rotation 2 3 p) + rotation 2 3 (rotation 0 1 p) -
    (rotation 0 2 (rotation 1 3 p) + rotation 1 3 (rotation 0 2 p)) +
    (rotation 0 3 (rotation 1 2 p) + rotation 1 2 (rotation 0 3 p)) = 0 := by
  simp only [rotation_apply,map_sub,Derivation.leibniz,pderiv_X,Pi.single_apply,smul_eq_mul]
  norm_num
  simp only [mixed 3 2 p,mixed 3 1 p,mixed 3 0 p,mixed 2 1 p,mixed 2 0 p,mixed 1 0 p]
  ring

private theorem twice (p : R) :
    ∑ i : Fin 4, ∑ j : Fin 4, rotation i j (rotation i j p) =
      2 • (op 0 (op 0 p) + op 1 (op 1 p) + op 2 (op 2 p)) := by
  have anti (i j : Fin 4) (q : R) : rotation i j q = -rotation j i q := by
    rw [rotation_apply,rotation_apply,neg_sub]
  have z (i : Fin 4) : rotation i i p = 0 := by rw [rotation_apply,sub_self]
  rw [(axes _).1,(axes _).2.1,(axes _).2.2,(axes p).1,(axes p).2.1,(axes p).2.2]
  have four (f : Fin 4 → R) : ∑ i, f i = f 0 + (f 1 + (f 2 + f 3)) := by
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    rfl
  simp only [four,z,map_zero,map_sub,map_add,two_smul]
  have c := cross p
  simp only [anti 3 0,anti 3 1,anti 3 2,anti 2 0,anti 2 1,anti 1 0,map_neg,neg_neg]
  linear_combination (2 : R) * c

private theorem scalar (x : Scalar) :
    -(axisD 0 (axisD 0 x) + axisD 1 (axisD 1 x) + axisD 2 (axisD 2 x)) = roundL x := by
  let F := (evalL2 μ (roundCoord ℂ 4 1)).rangeRestrict
  obtain ⟨p,hp⟩ := x.property
  have hx : x = F p := Subtype.ext hp.symm
  have ax (k : Fin 3) (q : Pol ℂ 4) : axisD k (F q) = F (op k q) := by
    unfold axisD F
    rw [roundGenerator_eval]
    rfl
  have e := orderedCasimir_on_polynomial μ p
  change orderedCasimir μ (F p) = F _ at e
  rw [hx]
  change _ = (-1/2 : ℂ) • orderedCasimir μ (F p)
  rw [e,twice,two_smul]
  simp only [ax,map_add]
  module

private theorem components {n : ℕ} {x : Spinor} (hx : x ∈ layer piece n) :
    (unpack x).1 ∈ layer (roundCorePiece μ) n ∧
    (unpack x).2 ∈ layer (roundCorePiece μ) n := by
  cases n with
  | zero => exact hx
  | succ n =>
    have h := (mem_piece _ _).mp hx.1
    have orth := (piece n).mem_orthogonal _ |>.mp hx.2
    constructor
    · refine ⟨h.1,((roundCorePiece μ n).mem_orthogonal _).mpr ?_⟩
      intro z hz
      have a : unpack.symm (z,0) ∈ piece n := by
        rw [mem_piece,ContinuousLinearEquiv.apply_symm_apply]
        exact ⟨hz,Submodule.zero_mem _⟩
      simpa only [spinor_inner,ContinuousLinearEquiv.apply_symm_apply,
        inner_zero_left (𝕜:=ℂ) (E:=Scalar),add_zero] using orth _ a
    · refine ⟨h.2,((roundCorePiece μ n).mem_orthogonal _).mpr ?_⟩
      intro z hz
      have a : unpack.symm (0,z) ∈ piece n := by
        rw [mem_piece,ContinuousLinearEquiv.apply_symm_apply]
        exact ⟨Submodule.zero_mem _,hz⟩
      simpa only [spinor_inner,ContinuousLinearEquiv.apply_symm_apply,
        inner_zero_left (𝕜:=ℂ) (E:=Scalar),zero_add] using orth _ a

def cas : Module.End ℂ Spinor :=
  -(deriv 0 * deriv 0 + deriv 1 * deriv 1 + deriv 2 * deriv 2)

private theorem casimir {n : ℕ} {x : Spinor} (hx : x ∈ layer piece n) :
    cas x = (lambda 4 n : ℂ) • x := by
  obtain ⟨hu,hv⟩ := components hx
  apply unpack.injective
  simp only [cas,LinearMap.neg_apply,LinearMap.add_apply,Module.End.mul_apply,
    map_neg,map_add,unpack_deriv,map_smul]
  apply Prod.ext
  · exact (scalar _).trans (layer_eigen n _ hu)
  · exact (scalar _).trans (layer_eigen n _ hv)

theorem inLayer (k : Mode) : coreMode k ∈ layer piece k.1 :=
  (layerBasis piece dirac dirac_symmetric (fun n _ h => dirac_preserves n h) k.1 k.2).property

private theorem nat_apply (m : ℕ) (x : Spinor) : (m : Module.End ℂ Spinor) x = (m:ℂ) • x := by
  rw [Module.End.natCast_apply]
  exact (Nat.cast_smul_eq_nsmul ℂ m x).symm

private theorem quadratic {n : ℕ} {x : Spinor} {w : ℝ} (ne : x ≠ 0)
    (hx : x ∈ layer piece n) (he : dirac x = (w:ℂ) • x) :
    (w-((n:ℝ)+1/2)) * (w+((n:ℝ)+3/2)) = 0 := by
  have q := DFunLike.congr_fun shifted_casimir x
  change (Dbl^2 + 2 * Dbl : Module.End ℂ Spinor) x = (4 * cas + 3 : Module.End ℂ Spinor) x at q
  have two (u : Spinor) : (2 : Module.End ℂ Spinor) u = (2:ℂ) • u := nat_apply 2 _
  have three (u : Spinor) : (3 : Module.End ℂ Spinor) u = (3:ℂ) • u := nat_apply 3 _
  have four (u : Spinor) : (4 : Module.End ℂ Spinor) u = (4:ℂ) • u := nat_apply 4 _
  simp only [pow_two,LinearMap.add_apply,Module.End.mul_apply,two,three,four,
    doubled_eq,casimir hx,map_smul,he,smul_smul] at q
  have sm (a b : ℂ) : a • x + b • x = (a+b) • x := (add_smul a b x).symm
  rw [sm,sm] at q
  have e := smul_left_injective ℂ ne q
  change (2 : ℂ) * w * (2 * w) + 2 * (2 * w) = 4 * lambda 4 n + 3 at e
  have r : (2:ℝ) * w * (2 * w) + 2 * (2 * w) = 4 * lambda 4 n + 3 := by
    exact_mod_cast e
  unfold lambda at r
  push_cast at r
  linarith

theorem roots (k : Mode) :
    omega k = -((k.1:ℝ)+3/2) ∨ omega k = (k.1:ℝ)+1/2 := by
  rcases mul_eq_zero.mp (quadratic (orthonormal_coreMode.ne_zero k)
    (inLayer k) (coreMode_frequency k)) with a | a
  · exact Or.inr (sub_eq_zero.mp a)
  · exact Or.inl (eq_neg_of_add_eq_zero_left a)

open FieldTheory.Vacuum.Evolution FieldTheory.Vacuum.WeylOccupation FieldTheory.Vacuum.FieldEvolution
open Single

private theorem half (k : Mode) : ∃ m : ℤ, -omega k = (m:ℝ) + 1/2 := by
  rcases roots k with e | e
  · refine ⟨(k.1:ℤ)+1,?_⟩
    rw [e]
    push_cast
    ring
  refine ⟨-(k.1:ℤ)-1,?_⟩
  rw [e]
  push_cast
  ring

private theorem sign (k : Mode) : phase (omega k) (2*Real.pi) = -1 := by
  obtain ⟨m,h⟩ := half k
  have u : Complex.exp ((m:ℂ) * (2*Real.pi*Complex.I)) = 1 :=
    Complex.exp_eq_one_iff.mpr ⟨m,rfl⟩
  have h' : -(omega k:ℂ) = (m:ℂ)+1/2 := by
    have c := congrArg Complex.ofReal h
    push_cast at c
    exact c
  rw [phase,show (↑(-(2*Real.pi*omega k)) : ℂ) * Complex.I =
    (m:ℂ) * (2*Real.pi*Complex.I) + Real.pi*Complex.I by
      push_cast
      linear_combination (2 * (Real.pi:ℂ) * Complex.I)*h',
    Complex.exp_add,u,one_mul,Complex.exp_pi_mul_I]

theorem parity (k : Mode) : fieldEvolution (2*Real.pi) (algebraMode k) = -algebraMode k := by
  rw [fieldEvolution_mode,sign,neg_one_smul ℂ]

theorem full (t : ℝ) : fieldEvolution (t+4*Real.pi) = fieldEvolution t := by
  refine congrFun (flow_unique (fun _ => fieldEvolution (t+4*Real.pi)) (fun _ => fieldEvolution t)
    (fun _ k => ?_)) 0
  change fieldEvolution (t+4*Real.pi) (algebraMode k) = fieldEvolution t (algebraMode k)
  rw [show (4:ℝ)*Real.pi = 2*Real.pi+2*Real.pi by ring,fieldEvolution_add,
    fieldEvolution_add,parity,map_neg,parity,neg_neg]

theorem levels (k : Mode) :
    ∃ n : ℕ, |omega k| = (n:ℝ)+3/2 ∧
      Kinetic.K (coreMode k) = (lambda 5 n:ℂ) • coreMode k ∧
      ∃ i : FieldTheory.Scalar.RoundBasis.Mode 5, FieldTheory.Scalar.RoundBasis.eigenvalue i = lambda 5 n := by
  have a : ∃ n : ℕ, |omega k| = (n:ℝ)+3/2 := by
    rcases roots k with h | h
    · exact ⟨k.1,by rw [h,abs_neg,abs_of_nonneg (by positivity)]⟩
    have pos : 1 ≤ k.1 := by
      have u := Kinetic.lower k
      rw [h,abs_of_nonneg (by positivity)] at u
      exact_mod_cast (show (1:ℝ) ≤ (k.1:ℝ) by linarith)
    refine ⟨k.1-1,?_⟩
    rw [h,abs_of_nonneg (by positivity), Nat.cast_sub pos,Nat.cast_one]
    ring
  obtain ⟨n,h⟩ := a
  refine ⟨n,h,?_,FieldTheory.Scalar.RoundSpectrum.realized (by decide) n⟩
  have t : omega k ^ 2 - 9/4 = lambda 5 n := by
    rw [← sq_abs,h,lambda]
    push_cast
    ring
  have eq : Kinetic.K (coreMode k) + (9/4:ℂ) • coreMode k = dirac (dirac (coreMode k)) :=
    LinearMap.congr_fun Kinetic.gap _
  rw [coreMode_frequency,map_smul, coreMode_frequency,smul_smul] at eq
  rw [← t]
  push_cast
  apply add_right_cancel (b:=(9/4:ℂ) • coreMode k)
  rw [eq, ← add_smul ((omega k:ℂ)^2 - 9/4) (9/4:ℂ) (coreMode k), sub_add_cancel, sq]

/-- Polynomial spinors realize every absolute level. -/
private theorem negative_branch (n : ℕ) :
    ∃ x : Spinor, x ≠ 0 ∧ dirac x = ((-((n:ℝ)+3/2):ℝ):ℂ) • x := by
  let F := (evalL2 μ (roundCoord ℂ 4 1)).rangeRestrict
  let z : R := linear (complexDirection (0:Fin 4) 1)
  let p := z^n
  let u := F p
  have ax (k : Fin 3) : axisD k u = F (op k p) := by
    unfold axisD u F
    rw [roundGenerator_eval]
    rfl
  have equations : op 0 p = (Complex.I*(n:ℂ)) • p ∧ op 2 p = (-Complex.I) • op 1 p := by
    rw [(axes p).1,(axes p).2.1,(axes p).2.2]
    have power (i j : Fin 4) : rotation i j p = (n:R) * z^(n-1) * rotation i j z := by
      simp only [p, rotation_apply, Derivation.leibniz_pow, smul_eq_mul,nsmul_eq_mul]
      ring
    simp only [power, ← mul_sub, ← mul_add]
    have base : rotation 0 1 z - rotation 2 3 z = C Complex.I * z ∧
        rotation 0 3 z - rotation 1 2 z = -C Complex.I * (rotation 0 2 z + rotation 1 3 z) := by
      have ii : (C Complex.I : R)^2 = -1 := by rw [←map_pow,Complex.I_sq,map_neg,map_one]
      simp only [z,rotation_linear]
      simp [linear,complexDirection,Fin.sum_univ_succ]
      constructor
      · linear_combination - X 1 * ii
      linear_combination - X 3 * ii
    rw [base.1, base.2, smul_eq_C_mul,smul_eq_C_mul,map_mul,map_natCast,map_neg]
    cases n <;> simp [p,pow_succ]
    constructor <;> ring
  have e0 : axisD 0 u = (Complex.I*(n:ℂ)) • u := by rw [ax,equations.1,map_smul]
  have e2 : axisD 2 u = (-Complex.I) • axisD 1 u := by rw [ax,ax,equations.2,map_smul]
  refine ⟨unpack.symm (u,0), fun q => roundMode_ne_zero μ 0 1 n
    (congrArg Prod.fst ((unpack.apply_symm_apply (u,0)).symm.trans
      ((congrArg unpack q).trans (map_zero _)))),?_⟩
  apply unpack.injective
  simp only [dirac,principal,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.comp_apply,
    LinearMap.smul_apply,LinearMap.id_apply,map_add,map_sub,map_smul,
    unpack_pauli,unpack_deriv,ContinuousLinearEquiv.apply_symm_apply, map_zero]
  apply Prod.ext <;>
    simp [clifford,spinA,spinB,spinC,e0,e2,smul_smul,Complex.I_mul_I,←mul_assoc] <;> module

theorem attained (n : ℕ) : ∃ k, omega k = -((n:ℝ)+3/2) := by
  obtain ⟨x,ne,hx⟩ := negative_branch n
  obtain ⟨k,hk⟩ : ∃ k, inner ℂ (coreMode k) x ≠ 0 := by
    by_contra! z
    apply ne
    apply embedIsometry.injective
    apply completedBasis.repr.injective
    apply lp.ext
    funext i
    rw [map_zero, map_zero, HilbertBasis.repr_apply_apply, completedBasis_apply]
    exact (embed_inner (coreMode i) x).trans (z i)
  have eq := dirac_symmetric (coreMode k) x
  rw [coreMode_frequency, hx, inner_smul_left (𝕜 := ℂ) (E := Spinor),
    inner_smul_right (𝕜 := ℂ) (E := Spinor), Complex.conj_ofReal] at eq
  exact ⟨k,Complex.ofReal_injective (mul_right_cancel₀ hk eq)⟩

private theorem low_return (s : ℝ) (e : fieldEvolution s = fieldEvolution 0) (n : ℕ) :
    ∃ m : ℤ, s*((n:ℝ)+3/2) = (m:ℝ)*(2*Real.pi) := by
  obtain ⟨k,freq⟩ := attained n
  have hn : algebraMode k ≠ 0 := by
    intro hz
    have he := algebraMode_exchange (false,k) (true,k)
    simp [letter,hz] at he
    have h1 : completedWeylState 1 = 1 := GlobalOccupation.vacuumState_one
    rw [← he, map_zero] at h1
    exact zero_ne_one h1
  have back := fieldEvolution_mode s k
  rw [e,fieldEvolution_mode,phase_zero,freq] at back
  obtain ⟨m,w⟩ := Complex.exp_eq_one_iff.mp (smul_left_injective ℂ hn back.symm)
  refine ⟨m, Complex.ofReal_injective ?_⟩
  apply mul_right_cancel₀ Complex.I_ne_zero
  push_cast at w ⊢
  linear_combination w

theorem least (s : ℝ) (hs : 0 < s) (e : fieldEvolution s = fieldEvolution 0) :
    4 * Real.pi ≤ s := by
  obtain ⟨m,u⟩ := low_return s e 0
  obtain ⟨n,v⟩ := low_return s e 1
  rw [Nat.cast_zero] at u
  rw [Nat.cast_one] at v
  have eq : s = ((2*m-n:ℤ):ℝ) * (4*Real.pi) := by push_cast; linear_combination 4*u - 2*v
  rw [eq] at hs ⊢
  have hp : 0 < ((2*m-n:ℤ):ℝ) := pos_of_mul_pos_left hs (by positivity)
  apply le_mul_of_one_le_left (by positivity)
  exact_mod_cast Int.add_one_le_of_lt (show 0 < 2*m-n by exact_mod_cast hp)

end
end Physics.Frequency
