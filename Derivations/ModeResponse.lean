module

public import Solution

@[expose] public section

/-! # Two successive commutators with the motion

Apply a fibre matrix before and after the reported velocity and subtract.
On the resulting spinor each matrix commutator has a response
proportional to its own action. The scalar may depend on the direction.
Linearity first gives a common scalar. The derivative brackets then fix
its two possible values. On a commutator only one nonzero case remains.
-/

namespace Physics.ModeResponse
noncomputable section
open Matrix FrameBoost FieldTheory.Vacuum FieldTheory.Vacuum.ConcreteWeyl
open FieldTheory.Vacuum.Geometry
open scoped Matrix
attribute [local instance] FrameBoost.core_additive
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 160000

abbrev Spin := Spinor
abbrev M := Palomar.Spin.W
abbrev V := Palomar.Velocity

def difference (v : V) (D : M) (t : Palomar.strip) (w : Spin) : Spin :=
  v t (Palomar.Spin.pauli D w) - Palomar.Spin.pauli D (v t w)

/-- After the first difference, compare the two orders again in every
    direction A B − B A. The scalar can depend on the spinor, time and
    all three matrices. -/
def Returns (v : V) : Set Spin :=
  {w | ∀ t D A B, ∃ c : ℂ,
    difference v (A*B-B*A) t (difference v D t w) =
      c • Palomar.Spin.pauli (A*B-B*A) (difference v D t w)}

/-- The matrix directions in the return condition are exactly the
    traceless endomorphisms. -/
theorem commutator_iff (D : M) :
    (∃ A B : M, A*B-B*A = D) ↔ D.trace = 0 := by
  constructor
  · rintro ⟨A,B,rfl⟩
    rw [Matrix.trace_sub,Matrix.trace_mul_comm,sub_self]
  · intro h
    have q : D 1 1 = -D 0 0 := eq_neg_of_add_eq_zero_right (Matrix.trace_fin_two D ▸ h)
    by_cases n : D 0 1 = 0
    · refine ⟨!![0,0;1,0],!![D 1 0,-D 0 0;0,0],?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [q,n]
    · refine ⟨!![0,1;-(D 1 0)/(D 0 1),0],!![-D 0 1,0; D 0 0,0],?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [q]
      field_simp

/-- Normalize so that the nonzero return coefficient is one. -/
def back (D : M) : Spin →ₗ[ℂ] Spin :=
  (-1/4 : ℂ) • (dirac.comp (pauli D) - (pauli D).comp dirac)

theorem back_apply (D : M) (w : Spin) :
    back D w = (-1/4 : ℂ) • (dirac (pauli D w) - pauli D (dirac w)) := rfl

def Parallel (x : Spin) := ∀ D : M, D.trace = 0 → ∃ c : ℂ, back D x = c • pauli D x

theorem add_pauli (A B : M) : pauli (A+B) = pauli A + pauli B := by
  apply LinearMap.ext
  intro f
  apply unpack.injective
  simp only [LinearMap.add_apply,map_add,unpack_pauli,Matrix.add_apply]
  apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add] <;> module

theorem smul_pauli (a : ℂ) (A : M) : pauli (a • A) = a • pauli A := by
  apply LinearMap.ext
  intro f
  apply unpack.injective
  simp only [LinearMap.smul_apply,map_smul,unpack_pauli,Matrix.smul_apply]
  apply Prod.ext <;> simp only [Prod.smul_fst,Prod.smul_snd] <;> module

/-- If two linear maps are pointwise proportional, with the same direction
    of dependence at zero, the factor is common to the whole domain. -/
private theorem proportional {X : Type} [AddCommGroup X] [Module ℂ X]
    (f g : X →ₗ[ℂ] Spin) (h : ∀ x, ∃ a : ℂ, f x = a • g x) :
    ∃ a : ℂ, ∀ x, f x = a • g x := by
  by_cases z : ∀ x, g x = 0
  · refine ⟨0,fun x => ?_⟩
    obtain ⟨u,e⟩ := h x
    rw [e,z]
    module
  push Not at z
  obtain ⟨x,n⟩ := z
  obtain ⟨a,p⟩ := h x
  refine ⟨a,fun y => ?_⟩
  obtain ⟨b,q⟩ := h y
  obtain ⟨r,k⟩ := h (x+y)
  rw [map_add,map_add] at k
  have t : g ((a-r) • x + (b-r) • y) = 0 := by
    rw [map_add,map_smul,map_smul]
    linear_combination (norm := module) k - p - q
  obtain ⟨s,e⟩ := h ((a-r) • x + (b-r) • y)
  rw [t,map_add,map_smul,map_smul] at e
  by_cases same : b = r
  · subst r
    have m : a • g x = b • g x := by linear_combination (norm := module) k - p - q
    rw [smul_left_injective ℂ n m,q]
  apply smul_right_injective _ (sub_ne_zero.mpr same)
  linear_combination (norm := module) e - a • k + r • p + a • q

theorem uniform {x : Spin} (h : Parallel x) :
    ∃ c : ℂ, ∀ D : M, D.trace = 0 → back D x = c • pauli D x := by
  let W := (Matrix.traceLinearMap (Fin 2) ℂ ℂ).ker
  let f : W →ₗ[ℂ] Spin :=
    { toFun := fun D => back D.val x
      map_add' := by
        intro D E
        simp only [Submodule.coe_add,back_apply,add_pauli,LinearMap.add_apply,map_add]
        module
      map_smul' := by
        intro a D
        simp only [Submodule.coe_smul_of_tower,back_apply,smul_pauli,LinearMap.smul_apply,
          map_smul,RingHom.id_apply]
        module }
  let g : W →ₗ[ℂ] Spin :=
    { toFun := fun D => pauli D.val x
      map_add' := by intro D E; rw [Submodule.coe_add,add_pauli]; rfl
      map_smul' := by intro a D; rw [Submodule.coe_smul_of_tower,smul_pauli]; rfl }
  obtain ⟨c,r⟩ := proportional f g fun D => h D.val D.property
  exact ⟨c,fun D d => r ⟨D,d⟩⟩

def J (i : F3) : Op := deriv i + gam i

theorem jordanGamma (i j : F3) :
    gam i * gam j + gam j * gam i = if i=j then -(1+1:Op) else 0 := by
  obtain ⟨a,b,c,xy,yz,zx,yx,zy,xz⟩ := spin_clifford_table
  have g : gam = ![pauli spinA,pauli spinB,pauli spinC] := by
    funext k
    fin_cases k <;> rfl
  rw [g]
  fin_cases i <;> fin_cases j <;>
    simp [← pauli_mul,a,b,c,xy,yz,zx,yx,zy,xz,pauli_neg,pauli_one,neg_add_rev]

private theorem principal_mix (i j : F3) :
    gam i * principal j + principal j * gam i =
      if i=j then -(deriv j + deriv j) else 0 := by
  change gam i * (gam j * deriv j) + (gam j * deriv j) * gam i = _
  have h : Commute (deriv j) (gam i) := deriv_commute_pauli _ _
  rw [mul_assoc (gam j),h.eq,← mul_assoc,← mul_assoc,← add_mul,jordanGamma]
  split <;> simp [add_mul]

theorem mix (i : F3) (x : Spinor) :
    dirac (gam i x) + gam i (dirac x) = -(J i x + J i x + gam i x) := by
  let P := principal 0 + principal 1 + principal 2
  have f : gam i * P + P * gam i = -(deriv i + deriv i) := by
    have e : gam i * P + P * gam i =
        gam i * principal 0 + principal 0 * gam i +
        (gam i * principal 1 + principal 1 * gam i) +
        (gam i * principal 2 + principal 2 * gam i) := by
      unfold P
      noncomm_ring
    rw [e,principal_mix,principal_mix,principal_mix]
    rcases (show ∀ a : F3, a=0 ∨ a=1 ∨ a=2 by decide) i with rfl|rfl|rfl <;> simp
  have e := LinearMap.congr_fun f x
  simp only [LinearMap.add_apply,Module.End.mul_apply,LinearMap.neg_apply] at e
  change P (gam i x) - (3/2:ℂ) • gam i x + gam i (P x - (3/2:ℂ) • x) = _
  rw [map_sub,map_smul,show J i x = deriv i x + gam i x from rfl]
  linear_combination (norm := module) e

theorem principal_sum (x : Spinor) :
    gam 0 (J 0 x) + gam 1 (J 1 x) + gam 2 (J 2 x) = dirac x - (3/2:ℂ) • x := by
  have q (i : F3) : gam i (J i x) = principal i x - x := by
    rw [J,LinearMap.add_apply,map_add,← Module.End.mul_apply (gam i) (gam i),
      VectorCheck.g_sq,LinearMap.neg_apply,Module.End.one_apply,sub_eq_add_neg]
    rfl
  rw [q,q,q,dirac,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.add_apply,LinearMap.smul_apply,
    LinearMap.id_apply]
  module

/-- Contract the three differences. This works on every polynomial spinor. -/
theorem contract (w : Spin) :
    gam 0 (back (clifford 0) w) + gam 1 (back (clifford 1) w) +
      gam 2 (back (clifford 2) w) = -(dirac w + (3/2:ℂ) • w) := by
  have sq (i : F3) (x : Spin) : gam i (gam i x) = -x := by
    rw [← Module.End.mul_apply,VectorCheck.g_sq,LinearMap.neg_apply,Module.End.one_apply]
  have b (i : F3) : gam i (back (clifford i) w) = (1/2:ℂ) • gam i (J i w) -
      (1/4:ℂ) • w - (1/2:ℂ) • dirac w := by
    have h := congrArg (fun z => gam i z) (mix i w)
    change gam i (dirac (gam i w) + gam i (dirac w)) = _ at h
    simp only [map_add,map_neg,sq] at h
    rw [back_apply]
    change gam i ((-1/4:ℂ) • (dirac (gam i w) - gam i (dirac w))) = _
    rw [map_smul,map_sub,sq]
    linear_combination (norm := module) (-1/4:ℂ) • h
  rw [b,b,b]
  linear_combination (norm := module) (1/2:ℂ) • principal_sum w

theorem tangent_eq {x : Spin} {a : ℂ}
    (p : ∀ D : M, D.trace = 0 → back D x = a • pauli D x) (i : F3) :
    deriv i x = -a • gam i x := by
  have b (j : F3) : back (clifford j) x = a • gam j x := by
    apply p
    fin_cases j <;> simp [clifford,spinA,spinB,spinC,Matrix.trace_fin_two]
  have sq (j : F3) : gam j (gam j x) = -x := by
    rw [← Module.End.mul_apply,VectorCheck.g_sq,LinearMap.neg_apply,Module.End.one_apply]
  have l := contract x
  simp only [b,map_smul,sq] at l
  have q : dirac x = (3*a-3/2) • x := by linear_combination (norm := module) l
  have r := mix i x
  rw [q,map_smul,J,LinearMap.add_apply] at r
  have t := b i
  change (-1/4:ℂ) • (dirac (gam i x) - gam i (dirac x)) = _ at t
  rw [q,map_smul] at t
  linear_combination (norm := module) (2:ℂ) • t + (1/2:ℂ) • r

/-- The first bracket gives the scalar equation a² = a. -/
theorem slope {x : Spin} (n : x ≠ 0) {a : ℂ} (d : ∀ i, deriv i x = -a • gam i x) :
    a = 0 ∨ a = 1 := by
  have q := LinearMap.congr_fun deriv_brackets.1 x
  have g := LinearMap.congr_fun VectorCheck.gtable.2.2.2.1 x
  have e (i j : F3) : deriv i (gam j x) = gam j (deriv i x) :=
    (pauli_commutes_deriv (clifford j) i x).symm
  simp only [two_mul,LinearMap.sub_apply,LinearMap.add_apply,Module.End.mul_apply,d,map_smul,e] at q
  simp only [br,two_mul,LinearMap.sub_apply,LinearMap.add_apply,Module.End.mul_apply] at g
  have v : (a*(a-1)) • gam 2 x = 0 := by
    linear_combination (norm := module) (-1/2:ℂ) • q - (a^2/2) • g
  have m : gam 2 x ≠ 0 := by
    intro f
    have t := congrArg (gam 2) f
    rw [← Module.End.mul_apply,VectorCheck.g_sq,LinearMap.neg_apply,Module.End.one_apply,map_zero] at t
    exact n (neg_eq_zero.mp t)
  exact (mul_eq_zero.mp ((smul_eq_zero.mp v).resolve_right m)).imp_right sub_eq_zero.mp

private theorem sandwich (D : M) :
    clifford 0 * D * clifford 0 + clifford 1 * D * clifford 1 + clifford 2 * D * clifford 2 =
      D + (-(2*D.trace)) • (1:M) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.add_apply,Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul,
      Matrix.trace_fin_two,Matrix.one_apply,Fin.sum_univ_two] <;>
    simp [clifford,spinA,spinB,spinC] <;> ring_nf
  all_goals simp [Complex.I_sq]
  all_goals ring

theorem energy {x : Spin} (a : ∀ i, J i x = 0) : dirac x = (3/2:ℂ) • x := by
  have r := principal_sum x
  rw [a,a,a,map_zero,map_zero,map_zero,add_zero,add_zero] at r
  exact sub_eq_zero.mp r.symm

theorem on_parallel {x : Spin} (a : ∀ i, J i x = 0) (D : M) :
    back D x = pauli D x - (D.trace/2) • x := by
  have d (i : F3) : deriv i x = -gam i x := eq_neg_of_add_eq_zero_left (a i)
  have e := LinearMap.congr_fun (congrArg pauli (sandwich D)) x
  simp only [add_pauli,pauli_mul,smul_pauli,pauli_one,LinearMap.add_apply,Module.End.mul_apply,
    LinearMap.smul_apply,Module.End.one_apply] at e
  have t (i : F3) : principal i (pauli D x) = -(gam i (pauli D (gam i x))) := by
    rw [principal,LinearMap.comp_apply,← pauli_commutes_deriv,d,map_neg,map_neg]; rfl
  rw [back_apply,energy a,map_smul,dirac,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.add_apply,
    LinearMap.smul_apply,LinearMap.id_apply,t,t,t]
  unfold gam
  linear_combination (norm := module) (1/4:ℂ) • e

def part (D : M) (i : F3) : ℂ := -((D * clifford i).trace / 2)

theorem on_change (D : M) (i : F3) {x : Spin} (a : ∀ j, J j x = 0) :
    back D (gam i x) = part D i • x := by
  have o : (clifford i).trace = 0 := by
    fin_cases i <;> simp [clifford,spinA,spinB,spinC,Matrix.trace_fin_two]
  have f := on_parallel a (D * clifford i)
  have g := congrArg (pauli D) (on_parallel a (clifford i))
  rw [back_apply,pauli_mul,Module.End.mul_apply,Module.End.mul_apply] at f
  rw [o,back_apply,map_smul,map_sub,map_sub,map_smul] at g
  rw [back_apply,gam,part]
  linear_combination (norm := module) f - g

theorem diagonal (i j : F3) : part (clifford i) j = if i=j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [part,clifford,spinA,spinB,spinC,Matrix.trace_fin_two,
      Matrix.mul_apply,Fin.sum_univ_two]

theorem fixed {x : Spinor} (e : ∀ i, deriv i x = 0) :
    dirac x = (-3/2:ℂ) • x := by
  simp only [dirac,LinearMap.sub_apply,LinearMap.add_apply,principal,
    LinearMap.comp_apply,e,map_zero,LinearMap.smul_apply,LinearMap.id_apply]
  module

theorem adjoint (D : M) (x y : Spinor) :
    inner ℂ (pauli D x) y = inner ℂ x (pauli Dᴴ y) := by
  rw [spinor_inner,spinor_inner,unpack_pauli,unpack_pauli]
  simp only [inner_add_left,inner_add_right,scalar_smul_left,scalar_smul_right,
    Matrix.conjTranspose_apply,Complex.star_def]
  ring

theorem constant_orthogonal {x : Spin} (e : ∀ i, deriv i x = 0) (D : M) (w : Spin) :
    inner ℂ x (back D w) = 0 := by
  have d (i : F3) : deriv i (pauli Dᴴ x) = 0 := by
    rw [← pauli_commutes_deriv,e,map_zero]
  have a (y : Spin) : inner ℂ x (pauli D y) = inner ℂ (pauli Dᴴ x) y := by
    rw [adjoint,conjTranspose_conjTranspose]
  rw [back_apply,inner_smul_right (𝕜:=ℂ) (E:=Spin),inner_sub_right,← dirac_symmetric,
    fixed e,inner_smul_left (𝕜:=ℂ) (E:=Spin),a,a,← dirac_symmetric,fixed d,
    inner_smul_left (𝕜:=ℂ) (E:=Spin),sub_self,mul_zero]

/-- The constant branch is orthogonal to every response. -/
theorem parallel_iff (w : Spin) (D : M) :
    Parallel (back D w) ↔ ∀ i, J i (back D w) = 0 := by
  constructor
  · intro h
    by_cases n : back D w = 0
    · intro i; rw [n,map_zero]
    obtain ⟨a,p⟩ := uniform h
    have r := tangent_eq p
    rcases slope n r with rfl|rfl
    · have d (i : F3) : deriv i (back D w) = 0 := by rw [r]; module
      exact (n (inner_self_eq_zero.mp (constant_orthogonal d D w))).elim
    · intro i
      rw [J,LinearMap.add_apply,r]
      module
  · intro h E e
    exact ⟨1,by rw [on_parallel h,e]; module⟩

universe u v
variable {F : Type u} {G : Type v} {S : Palomar.Consequence F G} {z : Palomar.Candidate}

private def WeylReport (d : Σ A : Palomar.Algebra, Palomar.FullSpinor → ↥A) : Prop :=
  ∀ (F : Type u) (G : Type v) (S : Palomar.Consequence F G)
    (z : Palomar.CandidateFor d.1), z ∈ Palomar.physicalModelsFor d.1 d.2 S →
    ∀ h : Palomar.Cal, (z.1 h).report.1 = Dynamics.SolutionLaw.weyl

theorem velocity (hz : z ∈ Palomar.physicalModels S) (h : Palomar.Cal) :
    (z.1 h).report.1 = Dynamics.SolutionLaw.weyl := by
  suffices a : WeylReport.{u,v} ⟨Palomar.fieldAlgebra,Palomar.field⟩ from a F G S z hz h
  rw [Palomar.field_pair_eq]
  intro F G S z hz h
  obtain ⟨y,hy,rfl⟩ := (Palomar.models_iff S z).mp hz
  obtain ⟨_,rfl⟩ := (Physics.exact_answer S.stock y).mp hy
  rfl

def zeroTime : Palomar.strip := ⟨0, by constructor <;> linarith [Real.pi_pos]⟩

variable (hz : z ∈ Palomar.physicalModels S) (h : Palomar.Cal)
include hz

theorem reported (w : Spin) (D : M) (t : Palomar.strip) :
    difference (z.1 h).report.1 D t w = (4*Complex.I) • back D w := by
  rw [velocity hz h,back_apply]
  change (-Complex.I) • dirac (pauli D w) - pauli D ((-Complex.I) • dirac w) = _
  rw [map_smul]
  module

private theorem twice (w : Spin) (D E : M) (t : Palomar.strip) :
    (∃ c : ℂ, difference (z.1 h).report.1 E t (difference (z.1 h).report.1 D t w) =
      c • Palomar.Spin.pauli E (difference (z.1 h).report.1 D t w)) ↔
      ∃ c : ℂ, back E (back D w) = c • pauli E (back D w) := by
  rw [reported hz h,reported hz h]
  let k := 4*Complex.I
  have n : k ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  change (∃ c : ℂ, k • back E (k • back D w) = c • pauli E (k • back D w)) ↔ _
  constructor
  · rintro ⟨c,e⟩
    rw [map_smul,map_smul,smul_comm c k] at e
    refine ⟨c/k,smul_right_injective _ n ?_⟩
    change k • back E (back D w) = k • (c/k) • pauli E (back D w)
    rw [smul_smul,mul_div_cancel₀ _ n]
    exact smul_right_injective _ n e
  · rintro ⟨c,e⟩
    refine ⟨k*c,?_⟩
    rw [map_smul,map_smul,e,smul_comm (k*c) k,mul_smul k c]

theorem returns_iff (w : Spin) :
    w ∈ Returns (z.1 h).report.1 ↔ ∀ D i, J i (back D w) = 0 := by
  constructor
  · intro f D
    apply (parallel_iff w D).mp
    intro E e
    obtain ⟨A,B,rfl⟩ := (commutator_iff E).mpr e
    exact (twice hz h w D _ zeroTime).mp (f zeroTime D A B)
  · intro f t D A B
    have e := (commutator_iff _).mp ⟨A,B,rfl⟩
    exact (twice hz h w D _ t).mpr ((parallel_iff w D).mpr (f D) _ e)

end
end Physics.ModeResponse
