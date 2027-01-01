module

public import Derivations.CommonCoupling

@[expose] public section

/-! Geodesic motion from a conserved dust stress. The velocity is normalized
on the patch. Its acceleration and the continuity equation are conclusions. -/
namespace Physics.DustMotion
noncomputable section
open FieldTheory.Cartan FieldTheory.Cartan.FieldVacuum FieldTheory.Cartan.Contractions
open Single FixedLambda
open ExpandingCylinder (divergence)
open Filter Topology
set_option maxHeartbeats 1200000

abbrev Velocity := Idx → Point → ℝ
def norm (u : Velocity) (x : Point) := ∑ j, sign j * (u j x * u j x)
def flux (ρ : Point → ℝ) (u : Velocity) (i : Idx) (x : Point) := ρ x * u i x
def dust (ρ : Point → ℝ) (u : Velocity) (x : Point) (i j : Idx) :=
  flux ρ u i x * (sign j * u j x)

def transport (p : Patch) (ρ : Point → ℝ) (u : Velocity) (x : Point) :=
  ∑ i, (along p.E i (flux ρ u i) x + ∑ k, sign i * p.Γ x i k i * flux ρ u k x)

/-- The j-th lowered component of the covariant derivative along u. -/
def acc (p : Patch) (u : Velocity) (x : Point) (j : Idx) :=
  ∑ i, u i x * (sign j * along p.E i (u j) x - ∑ k, p.Γ x i j k * u k x)

variable {p : Patch} {ρ : Point → ℝ} {u : Velocity} {x : Point}

theorem split (p : Patch) (dρ : DifferentiableAt ℝ ρ x)
    (du : ∀ i, DifferentiableAt ℝ (u i) x) (j : Idx) :
    divergence p (dust ρ u) x j =
      transport p ρ u x * (sign j * u j x) + ρ x * acc p u x j := by
  unfold divergence transport acc
  rw [Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have df : DifferentiableAt ℝ (flux ρ u i) x := dρ.mul (du i)
  have prod : along p.E i (fun y => dust ρ u y i j) x =
      flux ρ u i x * (sign j * along p.E i (u j) x) +
      sign j * u j x * along p.E i (flux ρ u i) x := by
    simp only [along,dust,fderiv_fun_mul df ((du j).const_mul (sign j)),
      fderiv_const_mul (du j),add_apply,smul_apply,smul_eq_mul]
  rw [prod,add_mul,mul_sub,mul_sub,Finset.sum_mul,Finset.mul_sum,Finset.mul_sum]
  have conn : (∑ k, (sign i * p.Γ x i k i * dust ρ u x k j -
      sign k * p.Γ x i j k * dust ρ u x i k)) =
      (∑ k, sign i * p.Γ x i k i * flux ρ u k x * (sign j * u j x)) -
      ∑ k, ρ x * (u i x * (p.Γ x i j k * u k x)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [dust,flux,sign]
    split_ifs <;> ring
  rw [conn]
  unfold flux
  ring

theorem perpendicular (s : Smooth p) (hx : x ∈ p.U)
    (unit : ∀ y ∈ p.U, norm u y = -1)
    (du : ∀ j, DifferentiableAt ℝ (u j) x) :
    ∑ j, u j x * acc p u x j = 0 := by
  have locally : norm u =ᶠ[𝓝 x] fun _ => -1 :=
    Filter.mem_of_superset (s.reg.1.mem_nhds hx) unit
  have grad (i : Idx) : ∑ j, u j x * (sign j * along p.E i (u j) x) = 0 := by
    have h : along p.E i (norm u) x = 0 := by rw [along,locally.fderiv_eq]; simp
    have e : along p.E i (norm u) x =
        2 * ∑ j, u j x * (sign j * along p.E i (u j) x) := by
      unfold along norm
      rw [fderiv_fun_sum (A := fun j y => sign j * (u j y * u j y))
        (fun j _ => ((du j).mul (du j)).const_mul _),sum_apply,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [fderiv_const_mul ((du j).fun_mul (du j)),fderiv_fun_mul (du j) (du j)]
      simp only [add_apply,smul_apply,smul_eq_mul]
      ring
    linarith
  have skew (i j k : Idx) : p.Γ x i j k = -p.Γ x i k j := by
    rw [s.levi hx]
    exact levi_lorentz p.E p.U x hx i j k
  have zero (i : Idx) : ∑ j, u j x * (∑ k, p.Γ x i j k * u k x) = 0 := by
    let f (j k : Idx) := u j x * (p.Γ x i j k * u k x)
    have a : (∑ j, ∑ k, f j k) + (∑ k, ∑ j, f j k) = 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun k _ => ?_
      unfold f
      rw [skew i k j]
      ring
    rw [Finset.sum_comm] at a
    simp only [Finset.mul_sum]
    change (∑ j, ∑ k, f j k) = 0
    rw [Finset.sum_comm]
    linarith
  let g (i j : Idx) := sign j * along p.E i (u j) x - ∑ k, p.Γ x i j k * u k x
  change (∑ j, u j x * (∑ i, u i x * g i j)) = 0
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  have e (j : Idx) : u j x * (u i x * g i j) = u i x * (u j x * g i j) := by ring
  simp_rw [e,← Finset.mul_sum]
  suffices (∑ j, u j x * g i j) = 0 by rw [this,mul_zero]
  unfold g
  simp only [mul_sub,Finset.sum_sub_distrib,grad,zero,sub_zero]

/-- The longitudinal and perpendicular equations are exactly conservation.
No cancellation of zero density is used. -/
theorem conserved_iff (s : Smooth p) (hx : x ∈ p.U)
    (unit : ∀ y ∈ p.U, norm u y = -1)
    (dρ : DifferentiableAt ℝ ρ x) (du : ∀ i, DifferentiableAt ℝ (u i) x) :
    (∀ j, divergence p (dust ρ u) x j = 0) ↔
      transport p ρ u x = 0 ∧ ∀ j, ρ x * acc p u x j = 0 := by
  simp only [split p dρ du]
  constructor
  · intro h
    have eq : transport p ρ u x * norm u x + ρ x * (∑ j, u j x * acc p u x j) = 0 := by
      rw [norm,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun j _ => ?_
      linear_combination u j x * h j
    rw [unit x hx,perpendicular s hx unit du] at eq
    have y : transport p ρ u x = 0 := by linarith
    exact ⟨y,fun j => by simpa only [y,zero_mul,zero_add] using h j⟩
  · rintro ⟨y,h⟩ j
    rw [y,h,zero_mul,add_zero]

/-- A single dust source of the Einstein equation with constant cosmological
term moves geodesically wherever it has nonzero density. -/
theorem geodesic (s : Smooth p) {Λ : ℝ} (src : Sourced p (fun _ => Λ) (dust ρ u))
    (unit : ∀ y ∈ p.U, norm u y = -1)
    (dρ : ∀ y ∈ p.U, DifferentiableAt ℝ ρ y)
    (du : ∀ y ∈ p.U, ∀ i, DifferentiableAt ℝ (u i) y) (hx : x ∈ p.U) (ne : ρ x ≠ 0) :
    transport p ρ u x = 0 ∧ ∀ j, acc p u x j = 0 := by
  have h := (matter s src (fun y hy i j =>
    ((dρ y hy).mul (du y hy i)).mul ((du y hy j).const_mul (sign j)))).mp
    ⟨Λ,fun _ _ => rfl⟩ x hx
  obtain ⟨a,b⟩ := (conserved_iff s hx unit (dρ x hx) (du x hx)).mp h
  exact ⟨a,fun j => (mul_eq_zero.mp (b j)).resolve_left ne⟩

def fluid (ρ P : Point → ℝ) (u : Velocity) (y : Point) (i j : Idx) :=
  (if i = j then P y else 0) + dust (ρ+P) u y i j

def spatial (p : Patch) (u : Velocity) (P : Point → ℝ) (x : Point) (j : Idx) :=
  along p.E j P x + (∑ i, u i x * along p.E i P x) * (sign j * u j x)

/-- For a conserved perfect fluid the entire departure from geodesic
motion is the rest-space gradient of pressure. -/
theorem euler {P : Point → ℝ} (s : Smooth p) (hx : x ∈ p.U)
    (unit : ∀ y ∈ p.U, norm u y = -1)
    (dρ : DifferentiableAt ℝ ρ x) (dP : DifferentiableAt ℝ P x)
    (du : ∀ i, DifferentiableAt ℝ (u i) x)
    (cons : ∀ j, divergence p (fluid ρ P u) x j = 0) (j : Idx) :
    (ρ x + P x) * acc p u x j = -spatial p u P x j := by
  have e (k : Idx) := cons k
  unfold fluid at e
  have dif (i k : Idx) : DifferentiableAt ℝ (fun y => dust (ρ+P) u y i k) x :=
    ((dρ.add dP).mul (du i)).mul ((du k).const_mul (sign k))
  have law (k : Idx) : along p.E k P x + (transport p (ρ+P) u x * (sign k * u k x) +
      (ρ+P) x * acc p u x k) = 0 := by
    have a := e k
    rw [MetricTime.shift p _ _ _ _ dP (fun i => dif i k),split p (dρ.add dP) du] at a
    exact a
  have eq : (∑ k, u k x * along p.E k P x) + (transport p (ρ+P) u x * norm u x +
      (ρ+P) x * (∑ k, u k x * acc p u x k)) = 0 := by
    rw [norm,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun k _ => ?_
    linear_combination u k x * law k
  rw [unit x hx,perpendicular s hx unit du] at eq
  have tr : transport p (ρ+P) u x = ∑ k, u k x * along p.E k P x := by linarith
  have z := law j
  rw [tr,Pi.add_apply] at z
  unfold spatial
  linarith

end
end Physics.DustMotion
