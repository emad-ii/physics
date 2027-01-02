module

public import Limits.WarmField
public import Limits.WarmUniverse
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Exponential

@[expose] public section

/-! # Weyl multiplicities and the finite part of the exponentially damped energy -/

namespace Physics.ColdEnergy
noncomputable section
open FieldTheory.Vacuum FieldTheory.Vacuum.WeylBasis FieldTheory.Vacuum.ConcreteWeyl
open FieldTheory.Vacuum.PolynomialDensity Module
open Filter Topology
set_option maxHeartbeats 1000000
open MvPolynomial (homogeneousSubmodule IsHomogeneous)
open Physics.WarmField (C D cliff cd skewC shell Op)
set_option maxHeartbeats 1000000
abbrev Poly := MvPolynomial (Fin 4) ℂ

theorem free (n : ℕ) : finrank ℂ (homogeneousSubmodule (Fin 4) ℂ n) = (n+3).choose 3 := by
  have e : homogeneousSubmodule (Fin 4) ℂ n = MvPolynomial.restrictSupport ℂ {d | d.degree = n} :=
    MvPolynomial.homogeneousSubmodule_eq_finsupp_supported (Fin 4) ℂ n
  rw [e, finrank_eq_nat_card_basis (MvPolynomial.basisRestrictSupport ℂ _)]
  have c := Finset.card_finsuppAntidiag_nat_eq_choose (s := (Finset.univ : Finset (Fin 4))) n
  rw [Nat.subtype_card (Finset.univ.finsuppAntidiag n) (by
    intro d
    rw [Finset.mem_finsuppAntidiag]
    simp [Finsupp.degree_eq_sum]), c]
  rw [Finset.card_univ, Fintype.card_fin, show 4+n-1 = n+3 by omega]
  exact Nat.choose_symm_of_eq_add (by omega)

def at' (p : Poly) (x : Fin 4 → ℝ) : ℂ := MvPolynomial.eval (fun j => (x j : ℂ)) p

theorem scale {n : ℕ} {p : Poly} (hp : p.IsHomogeneous n) (c : ℝ) (x : Fin 4 → ℝ) : at' p (c • x) = (c:ℂ)^n * at' p x := by
  unfold at'
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have h : d.degree = n := by
    rw [Finsupp.degree_eq_weight_one]; exact hp (MvPolynomial.mem_support_iff.mp hd)
  have : ∏ i, (((c • x) i : ℝ) : ℂ)^d i = (c:ℂ)^n * ∏ i, (x i : ℂ)^d i := by
    rw [← h, Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_pow]
  rw [this]; ring

theorem vanish {n : ℕ} {p : Poly} (hp : p.IsHomogeneous n) (z : ∀ x : Fin 4 → ℝ, ∑ i, x i^2 = 1 → at' p x = 0) : p = 0 := by
  refine MvPolynomial.funext_set (fun _ => Set.range Complex.ofReal) (fun _ => Set.infinite_range_of_injective Complex.ofReal_injective) fun y hy => ?_
  choose x hx using fun i => hy i (Set.mem_univ i)
  have : y = fun i => (x i : ℂ) := funext fun i => (hx i).symm
  rw [this, map_zero]
  change at' p x = 0
  by_cases w : ∑ i, x i^2 = 0
  · have x0 : x = (0:ℝ) • (Pi.single 0 1 : Fin 4 → ℝ) := by
      rw [zero_smul]; funext i
      exact pow_eq_zero_iff (two_ne_zero) |>.mp ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (x i)).mp w i (Finset.mem_univ i))
    rw [x0, scale hp, z _ (by simp [Pi.single_apply]), mul_zero]
  · have s : 0 < ∑ i, x i^2 := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg (x i)) (Ne.symm w)
    have r := Real.sqrt_pos.mpr s
    have x1 : x = Real.sqrt (∑ i, x i^2) • ((Real.sqrt (∑ i, x i^2))⁻¹ • x) := by rw [smul_smul, mul_inv_cancel₀ r.ne', one_smul]
    rw [x1, scale hp, z _ (by
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
      rw [inv_pow, Real.sq_sqrt s.le, inv_mul_cancel₀ s.ne']), mul_zero]

theorem onSphere (p : Poly) : evalL2 μ (roundCoord ℂ 4 1) p = 0 ↔ ∀ x : Fin 4 → ℝ, ∑ i, x i^2 = 1 → at' p x = 0 := by
  have inj := ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ) (E := ℂ) μ
  have pt (x : Round 4 1) : eval (roundCoord ℂ 4 1) p x = at' p (fun i => x.val i) := eval_apply _ _ _
  constructor
  · intro h x hx
    have h0 : eval (roundCoord ℂ 4 1) p = 0 := inj (h.trans (map_zero _).symm)
    let v : Round 4 1 := ⟨(EuclideanSpace.equiv (Fin 4) ℝ).symm x, by
      rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq, one_pow]; exact hx⟩
    have := pt v
    rw [h0] at this
    exact this.symm
  · intro h
    have h0 : eval (roundCoord ℂ 4 1) p = 0 := by
      ext x
      rw [pt, h _ (by
        have := mem_sphere_zero_iff_norm.mp x.property
        rw [← EuclideanSpace.real_norm_sq_eq, this, one_pow])]; rfl
    change ContinuousMap.toLp 2 μ ℂ (eval (roundCoord ℂ 4 1) p) = 0
    rw [h0, map_zero]

def square : Poly := ∑ i, MvPolynomial.X i^2

theorem square_hom : square.IsHomogeneous 2 := MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => by
  simpa using (MvPolynomial.isHomogeneous_X ℂ i).pow 2

theorem raise (p : Poly) (k : ℕ) : evalL2 μ (roundCoord ℂ 4 1) (square^k * p) = evalL2 μ (roundCoord ℂ 4 1) p := by
  rw [← sub_eq_zero, ← map_sub, onSphere]
  intro x hx
  have : MvPolynomial.eval (fun j => (x j : ℂ)) square = 1 := by
    simp only [square, map_sum, map_pow, MvPolynomial.eval_X]; exact_mod_cast hx
  simp only [at', map_sub, map_mul, map_pow, this, one_pow, one_mul, sub_self]

theorem join (n : ℕ) : finrank ℂ (degreePiece μ (roundCoord ℂ 4 1) (n+1)) = (n+4).choose 3 + (n+3).choose 3 := by
  let H := fun n => homogeneousSubmodule (Fin 4) ℂ n
  let ev := evalL2 μ (roundCoord ℂ 4 1)
  let f : (H (n+1) × H n) →ₗ[ℂ] MeasureTheory.Lp ℂ 2 μ := ev.comp ((H (n+1)).subtype.coprod (H n).subtype)
  have inj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ h
    have hp' : p.IsHomogeneous (n+1) := hp
    have hq' : q.IsHomogeneous n := hq
    have s := (onSphere (p+q)).mp h
    have both (x : Fin 4 → ℝ) (hx : ∑ i, x i^2 = 1) : at' p x = 0 ∧ at' q x = 0 := by
      have a := s x hx
      have b := s ((-1:ℝ) • x) (by simpa using hx)
      have add (y) : at' (p+q) y = at' p y + at' q y := map_add _ _ _
      rw [add] at a b
      rw [scale hp', scale hq', pow_succ] at b
      have e : ((-1:ℝ):ℂ)^n * (at' q x - at' p x) = 0 := by push_cast at b ⊢; linear_combination b
      have e2 := (mul_eq_zero.mp e).resolve_left (pow_ne_zero _ (by norm_num))
      constructor
      · linear_combination a/2 - e2/2
      · linear_combination a/2 + e2/2
    have p0 := vanish hp' fun x hx => (both x hx).1
    have q0 := vanish hq' fun x hx => (both x hx).2
    subst p0 q0; rfl
  have rng : LinearMap.range f = degreePiece μ (roundCoord ℂ 4 1) (n+1) := by
    apply le_antisymm
    · rintro _ ⟨⟨⟨p, hp⟩, ⟨q, hq⟩⟩, rfl⟩
      have hp' : p.IsHomogeneous (n+1) := hp
      have hq' : q.IsHomogeneous n := hq
      refine ⟨p+q, ?_, rfl⟩
      rw [SetLike.mem_coe, MvPolynomial.mem_restrictTotalDegree]
      exact (MvPolynomial.totalDegree_add _ _).trans (max_le hp'.totalDegree_le (hq'.totalDegree_le.trans (Nat.le_succ n)))
    · rintro _ ⟨p, hp, rfl⟩
      rw [SetLike.mem_coe, MvPolynomial.mem_restrictTotalDegree] at hp
      rw [← MvPolynomial.sum_homogeneousComponent p, map_sum]
      refine Submodule.sum_mem _ fun k hk => ?_
      have kn : k ≤ n+1 := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans hp
      have hc := MvPolynomial.homogeneousComponent_isHomogeneous k p
      have hr := (square_hom.pow ((n+1-k)/2)).mul hc
      rw [← raise _ ((n+1-k)/2)]
      rcases Nat.even_or_odd' (n+1-k) with ⟨m, e | e⟩
      · have d : 2*((n+1-k)/2)+k = n+1 := by omega
        rw [d] at hr
        exact ⟨(⟨_, hr⟩, 0), by simp [f, ev]⟩
      · have d : 2*((n+1-k)/2)+k = n := by omega
        rw [d] at hr
        exact ⟨(0, ⟨_, hr⟩), by simp [f, ev]⟩
  rw [← rng, LinearMap.finrank_range_of_inj inj]
  have f1 (n) : FiniteDimensional ℂ (H n) := Module.Finite.iff_fg.mpr (MvPolynomial.homogeneousSubmodule_fg (Fin 4) ℂ n)
  rw [finrank_prod, free, free]

theorem base : finrank ℂ (degreePiece μ (roundCoord ℂ 4 1) 0) = 1 := by
  let f : ℂ →ₗ[ℂ] MeasureTheory.Lp ℂ 2 μ := (evalL2 μ (roundCoord ℂ 4 1)).comp (Algebra.linearMap ℂ Poly)
  have h1 : (MvPolynomial.C 1 : Poly).IsHomogeneous 0 := MvPolynomial.isHomogeneous_C _ _
  have inj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c h
    have := (onSphere (MvPolynomial.C c)).mp h (Pi.single 0 1) (by simp [Pi.single_apply])
    simpa [at'] using this
  have rng : LinearMap.range f = degreePiece μ (roundCoord ℂ 4 1) 0 := by
    apply le_antisymm
    · rintro _ ⟨c, rfl⟩
      refine ⟨MvPolynomial.C c, ?_, rfl⟩
      rw [SetLike.mem_coe, MvPolynomial.mem_restrictTotalDegree, MvPolynomial.totalDegree_C]
    · rintro _ ⟨p, hp, rfl⟩
      rw [SetLike.mem_coe, MvPolynomial.mem_restrictTotalDegree, Nat.le_zero, MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hp
      rw [hp]
      exact ⟨_, rfl⟩
  rw [← rng, LinearMap.finrank_range_of_inj inj, finrank_self]

theorem degrees (n : ℕ) : 6 * finrank ℂ (degreePiece μ (roundCoord ℂ 4 1) n) = (n+1)*(n+2)*(2*n+3) := by
  have c2 (n : ℕ) : 2*(n+2).choose 2 = (n+1)*(n+2) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [show n+1+2 = (n+2)+1 from rfl, Nat.choose_succ_succ' (n+2) 1, Nat.choose_one_right, mul_add, ih]; ring
  have c3 (n : ℕ) : 6*(n+3).choose 3 = (n+1)*(n+2)*(n+3) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [show n+1+3 = (n+3)+1 from rfl, Nat.choose_succ_succ' (n+3) 2, mul_add, ih, show 6 = 3*2 from rfl, mul_assoc, show n+3 = n+1+2 from rfl, c2 (n+1)]; ring
  cases n with
  | zero => rw [base]
  | succ n => rw [join, mul_add, show n+4 = n+1+3 from rfl, c3, c3]; ring

theorem scalars (n : ℕ) : finrank ℂ (roundCorePiece μ n) = finrank ℂ (degreePiece μ (roundCoord ℂ 4 1) n) := by
  refine (Submodule.comapSubtypeEquivOfLe ?_).finrank_eq
  rintro _ ⟨p, _, rfl⟩
  exact ⟨p, rfl⟩

theorem spinors (n : ℕ) : 3 * finrank ℂ (piece n) = (n+1)*(n+2)*(2*n+3) := by
  let P := roundCorePiece μ n
  let f : P × P →ₗ[ℂ] Spinor := unpack.symm.toLinearEquiv.toLinearMap.comp (P.subtype.prodMap P.subtype)
  have inj : Function.Injective f := unpack.symm.injective.comp (Function.Injective.prodMap Subtype.val_injective Subtype.val_injective)
  have rng : LinearMap.range f = piece n := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      apply (mem_piece n _).2
      change (unpack (unpack.symm (x.1.val,x.2.val))).1 ∈ P ∧ (unpack (unpack.symm (x.1.val,x.2.val))).2 ∈ P
      rw [unpack.apply_symm_apply]
      exact ⟨x.1.property,x.2.property⟩
    · intro x hx
      obtain ⟨a,b⟩ := (mem_piece n x).1 hx
      exact ⟨(⟨_,a⟩,⟨_,b⟩), unpack.symm_apply_apply x⟩
  let _ : Module.Free ℂ P := Module.Free.of_divisionRing ℂ P
  rw [← rng, LinearMap.finrank_range_of_inj inj, finrank_prod, scalars, ← degrees]; ring

/-- Layer n of the law's modes holds exactly 2(n+1)² of them. -/
theorem total (n : ℕ) : finrank ℂ (layer piece n) = 2*(n+1)^2 := by
  have s := spinors n
  cases n with
  | zero => change finrank ℂ (piece 0) = _; omega
  | succ n =>
    have t := spinors (n+1)
    have h := Submodule.finrank_add_inf_finrank_orthogonal (piece_mono (Nat.le_succ n))
    have e : layer piece (n+1) = (piece n)ᗮ ⊓ piece (n+1) := inf_comm _ _
    have s := spinors n
    rw [e]
    have : 3*(finrank ℂ (piece n) + finrank ℂ ((piece n)ᗮ ⊓ piece (n+1) : Submodule ℂ Spinor)) = 3*finrank ℂ (piece (n+1)) := congrArg (3*·) h
    rw [mul_add, s, t] at this
    have g : 3*(2*(n+1+1)^2) + (n+1)*(n+2)*(2*n+3) = (n+1+1)*(n+1+2)*(2*(n+1)+3) := by ring
    omega

/-- An operator that one spin direction reverses has no net value over a full layer. -/
theorem reversed (n : ℕ) (j : Fin 3) (A : Op) (sym : LinearMap.IsSymmetric (𝕜 := ℂ) (E := Spinor) A)
    (inv : ∀ n x, x ∈ piece n → A x ∈ piece n) (rev : C j * A * C j = A) :
    ∑ i, inner ℂ (coreMode ⟨n,i⟩) (A (coreMode ⟨n,i⟩)) = 0 := by
  have sq : C j * C j = -1 := by
    obtain ⟨-,-,-,-,-,-,a,b,c⟩ := cliff
    fin_cases j <;> assumption
  have keepC (x : Spinor) (hx : x ∈ layer piece n) : C j x ∈ layer piece n := by
    have symC : LinearMap.IsSymmetric (𝕜 := ℂ) (E := Spinor) (Complex.I • C j) := fun x y => by
      change inner ℂ (Complex.I • C j x) y = inner ℂ x (Complex.I • C j y)
      rw [inner_smul_left (𝕜 := ℂ) (E := Spinor), inner_smul_right (𝕜 := ℂ) (E := Spinor), skewC, Complex.conj_I]; ring
    have h := (layer piece n).smul_mem (-Complex.I) (layer_preserves piece (Complex.I • C j) symC
      (fun n x h => (piece n).smul_mem _ (pauli_preserves _ n h)) n x hx)
    change -Complex.I • Complex.I • C j x ∈ _ at h
    rwa [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul] at h
  have keepA := layer_preserves piece A sym inv n
  let c : layer piece n →ₗ[ℂ] layer piece n := (C j).restrict keepC
  let a : layer piece n →ₗ[ℂ] layer piece n := A.restrict keepA
  have tr := LinearMap.trace_eq_sum_inner a (layerBasis piece dirac dirac_symmetric (fun n _ h => dirac_preserves n h) n)
  have cac : c * a * c = a := LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun rev x.val)
  have cc : c * c = -1 := LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun sq x.val)
  have t : LinearMap.trace ℂ _ a = -LinearMap.trace ℂ _ a := by
    have m : a * (c * c) = -a := by
      rw [cc]; ext x; exact congrArg Subtype.val (a.map_neg x)
    conv_lhs => rw [← cac, mul_assoc, LinearMap.trace_mul_comm, mul_assoc, m, map_neg]
  have t0 : LinearMap.trace ℂ _ a = 0 := by linear_combination t/2
  rw [t0] at tr
  exact tr.symm

theorem direction (n : ℕ) (k : Fin 3) : ∑ i, inner ℂ (coreMode ⟨n,i⟩) (principal k (coreMode ⟨n,i⟩)) = 0 := by
  obtain ⟨c01,c12,c20,c10,c21,c02,c00,c11,c22⟩ := cliff
  have go (j : Fin 3) (e : C j * C k * C j = C k) := reversed n j (principal k) (principal_symmetric k)
    (fun n _ h => pauli_preserves _ n (deriv_preserves k n h)) (by
      change C j * (C k * D k) * C j = C k * D k
      rw [mul_assoc, mul_assoc, cd, ← mul_assoc, ← mul_assoc, e])
  match k with
  | 0 => exact go 1 (by rw [c10, neg_mul, c21, neg_neg])
  | 1 => exact go 0 (by rw [c01, c20])
  | 2 => exact go 0 (by rw [c02, neg_mul, c10, neg_neg])

theorem net (n : ℕ) : ∑ i, omega ⟨n,i⟩ = -(3*((n:ℝ)+1)^2) := by
  have h (i) : (omega ⟨n,i⟩ : ℂ) = inner ℂ (coreMode ⟨n,i⟩) (principal 0 (coreMode ⟨n,i⟩)) + inner ℂ (coreMode ⟨n,i⟩) (principal 1 (coreMode ⟨n,i⟩)) +
      inner ℂ (coreMode ⟨n,i⟩) (principal 2 (coreMode ⟨n,i⟩)) - 3/2 := by
    have one : inner ℂ (coreMode ⟨n,i⟩) (coreMode ⟨n,i⟩) = (1:ℂ) := by
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (E := Spinor), orthonormal_coreMode.1]; norm_num
    have e : inner ℂ (coreMode ⟨n,i⟩) (dirac (coreMode ⟨n,i⟩)) = (omega ⟨n,i⟩ : ℂ) := by
      rw [coreMode_frequency, inner_smul_right (𝕜 := ℂ) (E := Spinor), one, mul_one]
    rw [← e]
    change inner ℂ _ (principal 0 _ + principal 1 _ + principal 2 _ - (3/2:ℂ) • coreMode ⟨n,i⟩) = _
    rw [inner_sub_right (𝕜 := ℂ) (E := Spinor), inner_add_right (𝕜 := ℂ) (E := Spinor), inner_add_right (𝕜 := ℂ) (E := Spinor),
      inner_smul_right (𝕜 := ℂ) (E := Spinor), one, mul_one]
  have c : ((∑ i, omega ⟨n,i⟩ : ℝ) : ℂ) = ((-(3*((n:ℝ)+1)^2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Finset.sum_congr rfl fun i _ => h i, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, direction, direction, direction,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, total]
    push_cast; ring
  exact_mod_cast c

/-- The exact split of every layer: (n+1)(n+2) modes at −(n+3/2) and n(n+1) modes at n+1/2. -/
theorem split (n : ℕ) : (shell n (-((n:ℝ)+3/2))).card = (n+1)*(n+2) ∧ (shell n ((n:ℝ)+1/2)).card = n*(n+1) := by
  let p := fun i => omega ⟨n,i⟩ = -((n:ℝ)+3/2)
  have other (i) (h : ¬ p i) : omega ⟨n,i⟩ = (n:ℝ)+1/2 := (Physics.Frequency.roots ⟨n,i⟩).resolve_left h
  have sh : shell n ((n:ℝ)+1/2) = Finset.univ.filter fun i => ¬ p i := by
    refine Finset.filter_congr fun i _ => ⟨fun h q => ?_, other i⟩
    have q : omega ⟨n,i⟩ = -((n:ℝ)+3/2) := q
    have := (Nat.cast_nonneg n : (0:ℝ) ≤ n)
    linarith
  have all := Finset.card_filter_add_card_filter_not (s := Finset.univ) p
  have whole : (Finset.univ : Finset (Fin (finrank ℂ (layer piece n)))).card = 2*(n+1)^2 := by rw [Finset.card_univ, Fintype.card_fin, total]
  rw [whole] at all
  have s := Finset.sum_filter_add_sum_filter_not Finset.univ p (fun i => omega ⟨n,i⟩)
  rw [net, Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2, Finset.sum_congr rfl fun i hi => other i (Finset.mem_filter.mp hi).2,
    Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul] at s
  rw [sh]
  change (Finset.univ.filter p).card = _ ∧ _
  generalize (Finset.univ.filter p).card = b at *
  generalize (Finset.univ.filter fun i => ¬ p i).card = a at *
  have all' : (b:ℝ) + a = 2*(n+1)^2 := by exact_mod_cast all
  have n0 := (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  have hb : (b:ℝ) = (n+1)*(n+2) := by
    have : (2*(n:ℝ)+2)*(b - (n+1)*(n+2)) = 0 := by linear_combination -s + (n+1/2)*all'
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith
  have ha : (a:ℝ) = n*(n+1) := by linear_combination all' - hb
  exact ⟨by exact_mod_cast hb, by exact_mod_cast ha⟩

/-- The sum over layers, damped by e^(-εω). -/
theorem closed {ε : ℝ} (he : 0 < ε) :
    HasSum (fun n : ℕ => ((n:ℝ)+1)*(n+2)*(n+3/2)*Real.exp (-(ε*(n+3/2)))) (3*Real.cosh (ε/2)/(8*Real.sinh (ε/2)^4)) := by
  have x0 := Real.exp_pos (-ε)
  have x1 : Real.exp (-ε) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  have nm : ‖Real.exp (-ε)‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos x0]; exact x1
  have a := (hasSum_choose_mul_geometric_of_norm_lt_one 3 nm).mul_left (6*Real.exp (-(3*ε/2)))
  have b := (hasSum_choose_mul_geometric_of_norm_lt_one 2 nm).mul_left (3*Real.exp (-(3*ε/2)))
  have s := a.sub b
  have c2 (n : ℕ) : (((n+2).choose 2 : ℕ) : ℝ) = (n+1)*(n+2)/2 := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [show n+1+2 = (n+2)+1 from rfl, Nat.choose_succ_succ' (n+2) 1, Nat.choose_one_right]; push_cast; rw [ih]; ring
  have c3 (n : ℕ) : (((n+3).choose 3 : ℕ) : ℝ) = (n+1)*(n+2)*(n+3)/6 := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [show n+1+3 = (n+3)+1 from rfl, Nat.choose_succ_succ' (n+3) 2]; push_cast
      have := c2 (n+1); push_cast at this
      rw [ih, show n+3 = n+1+2 from rfl, this]; ring
  convert s using 1
  · funext n
    rw [c3, c2, ← Real.exp_nat_mul]
    have : Real.exp (-(ε*(n+3/2))) = Real.exp (-(3*ε/2)) * Real.exp (n * -ε) := by rw [← Real.exp_add]; congr 1; ring
    rw [this]; ring
  · have y := Real.exp_pos (-(ε/2))
    have e1 : Real.exp (-ε) = Real.exp (-(ε/2))^2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have e2 : Real.exp (-(3*ε/2)) = Real.exp (-(ε/2))^3 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have e3 : Real.exp (ε/2) = (Real.exp (-(ε/2)))⁻¹ := by rw [Real.exp_neg, inv_inv]
    rw [e1] at x1 ⊢
    rw [e2, Real.cosh_eq, Real.sinh_eq, e3]
    generalize Real.exp (-(ε/2)) = z at *
    have n1 : 1 - z^2 ≠ 0 := by linarith
    have n2 : z⁻¹ - z ≠ 0 := by
      intro q; apply n1; field_simp at q; linarith
    have n3 : z⁻¹ - z = (1 - z^2)/z := by field_simp
    rw [n3]; field_simp; ring

theorem tail (s : ℝ) (hs : s = 1 ∨ s = -1) : Tendsto (fun x : ℝ => (Real.exp (s*x) - (1 + s*x + x^2/2 + s*x^3/6 + x^4/24 + s*x^5/120))/x^5) (𝓝[≠] 0) (𝓝 0) := by
  have o := (Real.exp_sub_sum_range_succ_isLittleO_pow 5)
  have t : Tendsto (fun x : ℝ => s*x) (𝓝 0) (𝓝 0) := by simpa using (continuous_const.mul continuous_id).tendsto (0:ℝ) (f := fun x : ℝ => s*x)
  have q := (o.comp_tendsto t).tendsto_div_nhds_zero
  have r := (q.mul_const (s^5)).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  rw [zero_mul] at r
  refine r.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx : x ≠ 0 := hx
  simp only [Function.comp_apply, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  rcases hs with rfl | rfl <;> field_simp <;> push_cast <;> ring

theorem limit : Tendsto (fun ε : ℝ => -(∑' n : ℕ, ((n:ℝ)+1)*(n+2)*(n+3/2)*Real.exp (-(ε*(n+3/2)))) + 6/ε^4 - 1/(4*ε^2))
    (𝓝[>] 0) (𝓝 (17/960)) := by
  have half : Tendsto (fun ε : ℝ => ε/2) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have : Tendsto (fun ε : ℝ => ε/2) (𝓝 0) (𝓝 (0/2)) := tendsto_id.div_const 2
      rw [zero_div] at this; exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      have : (0:ℝ) < x := hx
      exact (half_pos this).ne'
  let a (x : ℝ) := (Real.exp (1*x) - (1 + 1*x + x^2/2 + 1*x^3/6 + x^4/24 + 1*x^5/120))/x^5
  let b (x : ℝ) := (Real.exp (-1*x) - (1 + -1*x + x^2/2 + -1*x^3/6 + x^4/24 + -1*x^5/120))/x^5
  have ta : Tendsto a (𝓝[≠] 0) (𝓝 0) := tail 1 (Or.inl rfl)
  have tb : Tendsto b (𝓝[≠] 0) (𝓝 0) := tail (-1) (Or.inr rfl)
  have ti : Tendsto (fun x : ℝ => x) (𝓝[≠] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  let s (x : ℝ) := 1/120 + (a x - b x)/2
  let c (x : ℝ) := 1/24 + x*(a x + b x)/2
  have ts : Tendsto s (𝓝[≠] 0) (𝓝 (1/120)) := by
    have := ((ta.sub tb).div_const 2).const_add (1/120)
    rwa [sub_zero, zero_div, add_zero] at this
  have tc : Tendsto c (𝓝[≠] 0) (𝓝 (1/24)) := by
    have := ((ti.mul (ta.add tb)).div_const 2).const_add (1/24)
    rwa [zero_mul, zero_div, add_zero] at this
  let W (x s : ℝ) : ℝ := (4*s+1/6) + x^2*(2*s + 1/54) + x^4*(6*s^2 + s/3 + 1/1296) + x^6*(2*s^2+s/54) + x^8*(4*s^3 + s^2/6) + x^10*(2*s^3/3) + x^12*s^4
  let F (x s c : ℝ) : ℝ := (-3*c + 3*W x s - 1/3 - x^2*W x s/2) / (8*(1+x^2/6+x^4*s)^4)
  have tf : Tendsto (fun x => F x (s x) (c x)) (𝓝[≠] 0) (𝓝 (17/960)) := by
    have cf : ContinuousAt (fun q : ℝ × ℝ × ℝ => F q.1 q.2.1 q.2.2) (0, 1/120, 1/24) := by
      unfold F W
      refine ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
    have v : F 0 (1/120) (1/24) = 17/960 := by unfold F W; norm_num
    have := cf.tendsto.comp (ti.prodMk_nhds (ts.prodMk_nhds tc))
    simp only [v] at this; exact this
  refine (tf.comp half).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε : 0 < ε := hε
  rw [(closed hε).tsum_eq]
  have hx : 0 < ε/2 := half_pos hε
  have ee : ε = 2*(ε/2) := by ring
  simp only [Function.comp_apply]
  generalize ε/2 = x at *
  subst ee
  have n := hx.ne'
  have sh : Real.sinh x = x*(1 + x^2/6 + x^4*s x) := by
    rw [Real.sinh_eq]; simp only [s, a, b, one_mul, neg_mul]; field_simp; ring
  have ch : Real.cosh x = 1 + x^2/2 + x^4*c x := by
    rw [Real.cosh_eq]; simp only [c, a, b, one_mul, neg_mul]; field_simp; ring
  have sp : 0 < 1 + x^2/6 + x^4*s x := by
    have := Real.sinh_pos_iff.mpr hx
    rw [sh] at this; exact (mul_pos_iff_of_pos_left hx).mp this
  rw [sh, ch]
  generalize s x = s at *
  generalize c x = c at *
  have key : (3 - x^2/2) * (1+x^2/6+x^4*s)^4 - 3*(1 + x^2/2 + x^4*c) = x^4*(-3*c + 3*W x s - 1/3 - x^2*W x s/2) := by
    simp only [W]; ring
  have num : -3*c + 3*W x s - 1/3 - x^2*W x s/2 = ((3 - x^2/2) * (1+x^2/6+x^4*s)^4 - 3*(1 + x^2/2 + x^4*c))/x^4 := by
    rw [key]; field_simp
  change (-3*c + 3*W x s - 1/3 - x^2*W x s/2) / (8*(1+x^2/6+x^4*s)^4) = _
  rw [num]
  generalize 1 + x^2/6 + x^4*s = D at *
  have := sp.ne'
  field_simp
  ring
open WarmUniverse (w w_pos gauss U)

/-- The damped energy of one layer. -/
theorem layer_sum (ε : ℝ) (n : ℕ) : ∑ i, w ⟨n,i⟩ * Real.exp (-(ε*w ⟨n,i⟩)) =
    ((n:ℝ)+1)*(n+2)*(n+3/2)*Real.exp (-(ε*(n+3/2))) + n*(n+1)*(n+1/2)*Real.exp (-(ε*(n+1/2))) := by
  have n0 := (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  let p := fun i => omega ⟨n,i⟩ = -((n:ℝ)+3/2)
  have other (i) (h : ¬ p i) : omega ⟨n,i⟩ = (n:ℝ)+1/2 := (Physics.Frequency.roots ⟨n,i⟩).resolve_left h
  have sh : shell n ((n:ℝ)+1/2) = Finset.univ.filter fun i => ¬ p i := by
    refine Finset.filter_congr fun i _ => ⟨fun h q => ?_, other i⟩
    have q : omega ⟨n,i⟩ = -((n:ℝ)+3/2) := q
    linarith
  obtain ⟨c1, c2⟩ := split n
  rw [sh] at c2
  change (Finset.univ.filter p).card = _ at c1
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ p]
  congr 1
  · rw [Finset.sum_congr rfl (g := fun _ => ((n:ℝ)+3/2)*Real.exp (-(ε*(n+3/2)))) fun i hi => ?_, Finset.sum_const, c1, nsmul_eq_mul]
    · push_cast; ring
    · have h : omega ⟨n,i⟩ = _ := (Finset.mem_filter.mp hi).2
      unfold w; rw [h, abs_neg, abs_of_pos (by linarith)]
  · rw [Finset.sum_congr rfl (g := fun _ => ((n:ℝ)+1/2)*Real.exp (-(ε*(n+1/2)))) fun i hi => ?_, Finset.sum_const, c2, nsmul_eq_mul]
    · push_cast; ring
    · have h := other i (Finset.mem_filter.mp hi).2
      unfold w; rw [h, abs_of_pos (by linarith)]

/-- The damped energy of all the law's modes, in closed form. -/
theorem modes {ε : ℝ} (he : 0 < ε) : HasSum (fun k : Mode => w k * Real.exp (-(ε*w k))) (2*(3*Real.cosh (ε/2)/(8*Real.sinh (ε/2)^4))) := by
  have a := closed he
  have b : HasSum (fun n : ℕ => (n:ℝ)*(n+1)*(n+1/2)*Real.exp (-(ε*(n+1/2)))) (3*Real.cosh (ε/2)/(8*Real.sinh (ε/2)^4)) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
    refine a.congr_fun ?_
    intro n; push_cast
    rw [show (n:ℝ)+1+1/2 = n+3/2 by ring, show (n:ℝ)+1+1 = n+2 by ring]
  rw [two_mul]
  refine HasSum.sigma_of_hasSum (a.add b) (fun n => ?_) (gauss he)
  have h := hasSum_fintype fun i => w ⟨n,i⟩ * Real.exp (-(ε*w ⟨n,i⟩))
  rwa [layer_sum ε n] at h

/-- The exponentially damped sum of minus half the absolute frequencies has finite part 17/960. -/
theorem cold : Tendsto (fun ε : ℝ => -(1/2)*(∑' k : Mode, |omega k| * Real.exp (-(ε*|omega k|))) + 6/ε^4 - 1/(4*ε^2)) (𝓝[>] 0) (𝓝 (17/960)) := by
  refine limit.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have e : ∑' k : Mode, |omega k| * Real.exp (-(ε*|omega k|)) = _ := (modes hε).tsum_eq
  rw [e, (closed hε).tsum_eq]; ring

/-- For exponential damping, finiteness fixes both pole subtractions and the
    remaining constant within the two-power expansion. -/
theorem finitePart (A B K : ℝ) :
    Tendsto (fun ε : ℝ => -(1/2)*(∑' k : Mode, |omega k| * Real.exp (-(ε*|omega k|))) +
      A/ε^4 + B/ε^2) (𝓝[>] 0) (𝓝 K) ↔ A = 6 ∧ B = -(1/4) ∧ K = 17/960 := by
  constructor
  · intro h
    have q : Tendsto (fun ε : ℝ => ε^2) (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
      have t : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using t.pow 2
    have d : Tendsto (fun ε : ℝ => (A-6)/ε^4 + (B+1/4)/ε^2)
        (𝓝[>] 0) (𝓝 (K-17/960)) := by
      refine (h.sub cold).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε he
      have e : 0 < ε := he
      field_simp; ring_nf
    have a : A = 6 := by
      have e : Tendsto (fun ε : ℝ => A-6 + (B+1/4)*ε^2) (𝓝[>] 0)
          (𝓝 ((K-17/960)*(0*0))) := by
        refine (d.mul (q.mul q)).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with ε he
        have f : 0 < ε := he
        field_simp
      have eq := tendsto_nhds_unique e (tendsto_const_nhds.add (tendsto_const_nhds.mul q))
      linarith
    have b : B = -(1/4) := by
      have e : Tendsto (fun _ : ℝ => B+1/4) (𝓝[>] 0) (𝓝 ((K-17/960)*0)) := by
        refine (d.mul q).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with ε he
        have f : 0 < ε := he
        simp only [a,sub_self,zero_div,zero_add]
        field_simp
      have eq := tendsto_nhds_unique e tendsto_const_nhds
      linarith
    refine ⟨a,b,?_⟩
    simp only [a,b,sub_self,neg_add_cancel,zero_div,zero_add] at d
    exact sub_eq_zero.mp (tendsto_nhds_unique d tendsto_const_nhds)
  · rintro ⟨rfl,rfl,rfl⟩
    refine cold.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε he
    have f : 0 < ε := he
    field_simp; ring_nf

/-- Adding this finite part to the thermal energy gives a closed radiation solution
    for each positive inverse temperature, scale and coupling. -/
theorem curved {H κ b : ℝ} (hH : 0 < H) (hk : 0 < κ) (hb : 0 < b) :
    WarmUniverse.ClosedRadiation H κ (U b + 17/960) := by
  obtain ⟨y, y1, sm, d1, d2, con, alt⟩ := RoundUniverse.every hH (κ * (U b + 17/960) / (6*Real.pi^2))
  refine ⟨by linarith [WarmUniverse.positive hb], y, sm, alt, fun ε he p hp i j => ?_⟩
  have e := (RoundUniverse.exact sm hk.ne' d1 d2 con he p hp i j).2
  have q : 3*(κ * (U b + 17/960) / (6*Real.pi^2))/(κ * RoundUniverse.radius (RoundUniverse.squared y sm he) (p 0)^4) =
      (U b + 17/960) / (2*Real.pi^2 * RoundUniverse.radius (RoundUniverse.squared y sm he) (p 0)^4) := by
    have := RoundUniverse.pos (RoundUniverse.squared y sm he) (p 0)
    field_simp; ring
  rw [q] at e; exact e

end
end Physics.ColdEnergy
