module

public import Derivations.ModeResponse
public import Physics.Cascade.Affine

@[expose] public section

/-! # Returning spinors

The position operator plus its commutator with the Dirac operator
intertwines ordinary derivatives and the three equations for a response.
It carries the constant spinors bijectively onto their common kernel.
-/

namespace Physics.ModeSources
noncomputable section
open ModeResponse
open FieldTheory.Vacuum FieldTheory.Vacuum.ConcreteWeyl FieldTheory.Vacuum.WeylBasis
open FieldTheory.Vacuum.Geometry FieldTheory.Vacuum.PolynomialDensity
open FieldTheory.Vacuum.PolynomialSymmetry FrameBoost
open Physics.Affine (atPoint)
open Complex (I)
open scoped ComplexConjugate Matrix
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
attribute [local instance] FrameBoost.core_additive

private theorem ring_move {R : Type} [Ring R] [IsAddTorsionFree R]
    (d g p c t : R) (a : br d p = t) (b : Commute p g)
    (e : br (2*d+g) c = -(2*(p*g))) (f : g*c+c*g = -(t+t)) :
    (d+g)*(p+c) = (p+c)*d := by
  apply half_cancel
  rw [← sub_eq_zero]
  calc
    _ = 2 * (br d p - t) + (br (2*d+g) c + 2*(p*g)) +
        (g*c+c*g+(t+t)) + 2*(g*p-p*g) := by unfold br; noncomm_ring
    _ = 0 := by rw [a,e,f,b.eq]; abel_nf; simp

theorem jordanPosition (a : F3) (i : F4) :
    gam a * cliff i + cliff i * gam a = -(tangent a i + tangent a i) := by
  have t (b : F3) : gam a * (tangent b i * gam b) + tangent b i * gam b * gam a =
      if a=b then -(tangent b i + tangent b i) else 0 := by
    have h : Commute (tangent b i) (gam a) := mono_pauli _ _
    rw [← mul_assoc,← h.eq,mul_assoc (tangent b i),mul_assoc (tangent b i),← mul_add,jordanGamma]
    split <;> simp [mul_add]
  rw [cliff,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  simp_rw [t]
  simp

/-- Intertwining by coordinate multiplication and its commutator. -/
def lift (i : F4) : Op := pos i + br dirac (pos i)

theorem intertwines (i : F4) (a : F3) : J a * lift i = lift i * deriv a := by
  rw [lift,dirac_comm]
  exact ring_move _ _ _ _ _ (axis_comm a i) (mono_pauli _ _) (VectorCheck.conn_cliff a i)
    (jordanPosition a i)

private theorem square :
    cliff 0 * cliff 0 = pos 0 * pos 0 - 1 := by
  have r (a : F3) : tangent a 0 = -pos a.succ := by
    rw [tangent,pos,← map_neg]
    apply mono_equal
    intro x
    rw [value_axis,map_neg,ContinuousMap.neg_apply,value_X]
    change (axisTable a (fun j => x.val j) 0 : ℂ) = -((x.val a.succ):ℂ)
    fin_cases a <;> simp [axisTable,roundX,roundY,roundZ]
  have t (a : F3) :
      (tangent a 0 * gam a) * cliff 0 + cliff 0 * (tangent a 0 * gam a) =
        -(pos a.succ * pos a.succ + pos a.succ * pos a.succ) := by
    rw [← mul_assoc (cliff 0),(frame_commutes _ (cliff_commutes 0) a 0).eq,
      mul_assoc,mul_assoc,← mul_add,jordanPosition,r]
    noncomm_ring
  have h := sphere
  rw [Fin.sum_univ_succ] at h
  apply FrameBoost.half_cancel
  rw [two_mul,two_mul]
  nth_rw 1 4 [cliff]
  rw [Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  simp_rw [t]
  rw [Finset.sum_neg_distrib,Finset.sum_add_distrib,← h]
  abel

def backward : Op := pos 0 - cliff 0

theorem inverse :
    backward * lift 0 = 1 ∧ lift 0 * backward = 1 := by
  rw [backward,lift,dirac_comm]
  constructor <;> simp only [mul_add,sub_mul,mul_sub,add_mul,square,(cliff_commutes 0 0).eq] <;> abel

def constant : (ℂ × ℂ) →ₗ[ℂ] Spinor where
  toFun u := unpack.symm (u.1 • ev 1,u.2 • ev 1)
  map_add' u v := by apply unpack.injective; simp [add_smul]
  map_smul' z u := by apply unpack.injective; simp [smul_smul]

theorem constant_deriv (u : ℂ × ℂ) (i : F3) : deriv i (constant u) = 0 := by
  have d : axisD i (ev 1) = 0 := by
    rw [axial]
    simp [linearField,coordDeriv]
  apply unpack.injective
  simp [constant,d]

theorem constant_low (u : ℂ × ℂ) : dirac (constant u) = (-3/2:ℂ) • constant u :=
  fixed (constant_deriv u)

private theorem degree_zero {x : Spinor} (h : x ∈ piece 0) :
    x ∈ LinearMap.range constant := by
  have a (y : Scalar) (p : y ∈ roundCorePiece μ 0) : ∃ z : ℂ, y = z • ev 1 := by
    obtain ⟨q,hq,e⟩ := p
    have hq0 : q.totalDegree = 0 := Nat.eq_zero_of_le_zero
      ((MvPolynomial.mem_restrictTotalDegree (Fin 4) 0 q).mp hq)
    refine ⟨q.coeff 0,?_⟩
    have eq : y = ev q := Subtype.ext e.symm
    rw [eq,← map_smul,MvPolynomial.smul_eq_C_mul,mul_one]
    exact congrArg ev (MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hq0)
  obtain ⟨f,g⟩ := (mem_piece _ _).mp h
  obtain ⟨b,hb⟩ := a _ f
  obtain ⟨c,hc⟩ := a _ g
  refine ⟨(b,c),?_⟩
  apply unpack.injective
  simpa [constant] using Prod.ext hb.symm hc.symm
-- Project off the constant spinors. Every remaining mode coefficient
-- vanishes, either by its frequency or by its membership in layer zero.
theorem exhaust {x : Spinor} (e : dirac x = (-3/2:ℂ) • x) :
    x ∈ LinearMap.range constant := by
  let W := LinearMap.range constant
  let y := W.starProjection x
  have m : y ∈ W := W.starProjection_apply_mem x
  have h : dirac y = (-3/2:ℂ) • y := by
    obtain ⟨u,hu⟩ := (show y ∈ LinearMap.range constant from m)
    rw [← hu]
    exact constant_low u
  have r : dirac (x-y) = (-3/2:ℂ) • (x-y) := by rw [map_sub,e,h,smul_sub]
  have coeff (k : Mode) : inner ℂ (coreMode k) (x-y) = 0 := by
    by_cases same : omega k = -3/2
    · have d : (k.1:ℝ) = 0 := by
        have b : 0 ≤ (k.1:ℝ) := by positivity
        rcases Frequency.roots k with f|f <;> linarith
      have a : k.1 = 0 := by exact_mod_cast d
      have mem := layer_le piece _ (Frequency.inLayer k)
      rw [a] at mem
      exact (W.mem_orthogonal _).mp (W.sub_starProjection_mem_orthogonal x) _ (degree_zero mem)
    · have t := dirac_symmetric (coreMode k) (x-y)
      rw [coreMode_frequency,r,inner_smul_left (𝕜:=ℂ) (E:=Spinor),
        inner_smul_right (𝕜:=ℂ) (E:=Spinor),Complex.conj_ofReal] at t
      have n : (omega k:ℂ) ≠ -3/2 := by exact_mod_cast same
      exact (mul_eq_zero.mp ((sub_mul _ _ _).trans (sub_eq_zero.mpr t))).resolve_left
        (sub_ne_zero.mpr n)
  have id : x-y = 0 := by
    apply embedIsometry.injective
    apply completedBasis.repr.injective
    apply lp.ext
    funext k
    rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,completedBasis_apply]
    change inner ℂ (coreMode k) (x-y) = inner ℂ (coreMode k) 0
    rw [coeff,inner_zero_right (𝕜:=ℂ) (E:=Spinor)]
  exact (sub_eq_zero.mp id).symm ▸ m

theorem constant_injective : Function.Injective constant := by
  have nz : ev 1 ≠ 0 := by
    obtain ⟨k,hk⟩ := Frequency.attained 0
    have e : dirac (coreMode k) = (-3/2:ℂ) • coreMode k := by
      rw [coreMode_frequency,hk]
      norm_num
    obtain ⟨u,hu⟩ := exhaust e
    intro zero
    apply orthonormal_coreMode.ne_zero k
    rw [← hu]
    simp [constant,zero]
  intro u v h
  have p := congrArg unpack h
  simp only [constant,LinearMap.coe_mk,AddHom.coe_mk,ContinuousLinearEquiv.apply_symm_apply,
    Prod.mk.injEq] at p
  exact Prod.ext (smul_left_injective ℂ nz p.1) (smul_left_injective ℂ nz p.2)

def basis := (lift 0).comp constant

theorem injective : Function.Injective basis := by
  intro p q e
  have a := congrArg backward (show lift 0 (constant p) = lift 0 (constant q) from e)
  rw [← Module.End.mul_apply,← Module.End.mul_apply,inverse.1] at a
  exact constant_injective a

theorem on_source (p : ℂ × ℂ) (i : F3) : J i (basis p) = 0 := by
  rw [basis,LinearMap.comp_apply,← Module.End.mul_apply,intertwines,Module.End.mul_apply,
    constant_deriv,map_zero]

theorem source_iff (x : Spin) : (∀ i, J i x = 0) ↔ ∃! p, basis p = x := by
  constructor
  · intro e
    have k : lift 0 (backward x) = x := by
      rw [← Module.End.mul_apply,inverse.2,Module.End.one_apply]
    have z (i : F3) : deriv i (backward x) = 0 := by
      have t := congrArg backward (congrArg (J i) k)
      rw [← Module.End.mul_apply (J i),intertwines,Module.End.mul_apply,
        ← Module.End.mul_apply,inverse.1,Module.End.one_apply,e,map_zero] at t
      exact t
    obtain ⟨p,a⟩ := exhaust (fixed z)
    have b : basis p = x := by rw [basis,LinearMap.comp_apply,a,k]
    exact ⟨p,b,fun _ d => injective (d.trans b.symm)⟩
  · rintro ⟨p,rfl,_⟩
    exact on_source p

/-- The common fixed points of all permutations of the ambient coordinates. -/
def SymmetricSite (s : FrameBoost.S) :=
  ∀ σ : Equiv.Perm (Fin 4), ∀ j, s.val (σ j) = s.val j

def EqualComponents (x : Spin) :=
  ∀ s, SymmetricSite s → ∀ σ : Equiv.Perm (Fin 2), (atPoint s x) ∘ σ = atPoint s x

theorem exists_site : ∃ s, SymmetricSite s := by
  let p : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 (fun _ => 1/2)
  have e : ‖p‖^2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    norm_num [p,Fin.sum_univ_succ]
  exact ⟨⟨p,mem_sphere_zero_iff_norm.mpr (by nlinarith [norm_nonneg p])⟩,fun _ _ => rfl⟩

theorem site {s : FrameBoost.S} (a : SymmetricSite s) :
    (∀ j, s.val j = s.val 0) ∧ (s.val 0 : ℂ) ≠ 0 := by
  have e (j : Fin 4) : s.val j = s.val 0 := by simpa using a (Equiv.swap 0 j) 0
  refine ⟨e,?_⟩
  intro b
  have k : s.val 0 = 0 := by exact_mod_cast b
  have m : s.val = 0 := by ext i; exact (e i).trans k
  have t := mem_sphere_zero_iff_norm.mp s.property
  simp [m] at t

theorem multiply (s : FrameBoost.S) (q : P) (x : Spin) :
    atPoint s (mono q x) = valP q s • atPoint s x := by
  have m (a : Scalar) : Affine.point s (mult q a) = valP q s * Affine.point s a := by
    obtain ⟨p,rfl⟩ := scalar_covered a
    change Affine.read s (mult q (ev p)) = valP q s * Affine.read s (ev p)
    rw [mult_ev,Affine.read_ev,Affine.read_ev,map_mul]
    rfl
  change atPoint s (times q x) = _
  ext i
  fin_cases i <;> simp [atPoint,unpack_times,m]

theorem plain (s : FrameBoost.S) (p : ℂ × ℂ) :
    atPoint s (constant p) = ![p.1,p.2] := by
  have m : Affine.point s (ev 1) = 1 := by
    change Affine.read s (ev 1) = 1
    rw [Affine.read_ev,map_one]; rfl
  ext i
  fin_cases i <;> simp [atPoint,constant,m]

theorem symbol (s : FrameBoost.S) (D : M) (x : Spin) :
    atPoint s (pauli D x) = D *ᵥ atPoint s x := by
  funext i
  fin_cases i <;> simp [atPoint,Matrix.mulVec,dotProduct,Fin.sum_univ_two]

/-- The constant spinors transported by the operator x₀ + [Dirac,x₀]. -/
theorem transported (s : FrameBoost.S) (p : ℂ × ℂ) :
    atPoint s (basis p) =
      ![((s.val 0 : ℂ) - I*s.val 1)*p.1 - ((s.val 2 : ℂ) + I*s.val 3)*p.2,
        ((s.val 2 : ℂ) - I*s.val 3)*p.1 + ((s.val 0 : ℂ) + I*s.val 1)*p.2] := by
  change atPoint s (lift 0 (constant p)) = _
  rw [lift,dirac_comm,cliff,Fin.sum_univ_three]
  simp only [LinearMap.add_apply,Module.End.mul_apply,pos,tangent,gam,map_add,multiply,value_X,
    symbol,plain,value_axis]
  have ax (a : F3) : PolynomialSymmetry.axis a s.val 0 = -(s.val a.succ) := by
    change axisTable a (fun j => s.val j) 0 = _
    fin_cases a <;> simp [axisTable,roundX,roundY,roundZ]
  simp only [ax]
  ext i
  fin_cases i <;> simp [clifford,spinA,spinB,spinC] <;> ring

theorem value_fixed (p : ℂ × ℂ) : EqualComponents (basis p) ↔ p.2 = 0 := by
  constructor
  · intro e
    obtain ⟨s,a⟩ := exists_site
    obtain ⟨q,n⟩ := site a
    have b := congrFun (e s a (Equiv.swap 0 1)) 0
    rw [transported,q 1,q 2,q 3] at b
    simp only [Function.comp_apply,Equiv.swap_apply_left,Matrix.cons_val_one,
      Matrix.cons_val_zero] at b
    have k : (2 * (s.val 0 : ℂ) * (1+I)) * p.2 = 0 := by linear_combination b
    have nz : (1+I : ℂ) ≠ 0 := by
      intro z
      have t := congrArg Complex.re z
      simp at t
    exact (mul_eq_zero.mp k).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) n) nz)
  · intro e s a σ
    obtain ⟨q,_⟩ := site a
    rw [transported,q 1,q 2,q 3,e]
    funext i
    simp only [Function.comp_apply]
    generalize σ i = j
    fin_cases i <;> fin_cases j <;> simp

end
end Physics.ModeSources
