module

public import Derivations.PatchConnection
import Batteries.Tactic.OpenPrivate
import all Physics.Cartan.Curvature

@[expose] public section

/-! The curvature identity before contraction to Ricci uses the
first two derivatives of the connection coefficients at the event. -/
open private FieldTheory.Cartan.FieldVacuum.draw FieldTheory.Cartan.FieldVacuum.jacobi
  FieldTheory.Cartan.FieldVacuum.expand_frame FieldTheory.Cartan.FieldVacuum.levi_solder
  FieldTheory.Cartan.FieldVacuum.levi_differentiable from Physics.Cartan.Curvature

namespace Physics.ConnectionIdentity
noncomputable section
open FieldTheory.Cartan FieldTheory.Cartan.Contractions FieldTheory.Cartan.FieldVacuum
open scoped Matrix Topology
open Filter
set_option maxHeartbeats 1900000

abbrev Mat4 := Matrix Idx Idx ℝ
def lie (X Y : Mat4) := X * Y - Y * X
def form (A : Idx → Mat4) (D : Idx → Idx → Mat4) (c : Idx → Idx → Point)
    (j k : Idx) : Mat4 :=
  D j k - D k j + lie (A j) (A k) - ∑ m, c j k m • A m

def dform (A : Idx → Mat4) (D : Idx → Idx → Mat4)
    (DD : Idx → Idx → Idx → Mat4) (c : Idx → Idx → Point)
    (dc : Idx → Idx → Idx → Point) (i j k : Idx) : Mat4 :=
  DD i j k - DD i k j + (lie (D i j) (A k) + lie (A j) (D i k)) -
    ∑ m, (dc i j k m • A m + c j k m • D i m)

def jac (c : Idx → Idx → Point) (dc : Idx → Idx → Idx → Point)
    (i j k n : Idx) := dc i j k n + ∑ m, c j k m * c i m n

def extD (A : Idx → Mat4) (F : Idx → Idx → Mat4) (dF : Idx → Idx → Idx → Mat4)
    (c : Idx → Idx → Point) (i j k : Idx) :=
  dF i j k + lie (A i) (F j k) + ∑ m, c j k m • F i m

private theorem regroup (A : Idx → Mat4) (D : Idx → Idx → Mat4)
    (DD : Idx → Idx → Idx → Mat4) (c : Idx → Idx → Point)
    (dc : Idx → Idx → Idx → Point) (i j k : Idx) :
    extD A (form A D c) (dform A D DD c dc) c i j k =
      DD i j k - DD i k j + (lie (D i j) (A k) + lie (A j) (D i k)) +
      lie (A i) (D j k - D k j + lie (A j) (A k)) -
      (∑ m, c j k m • D m i) - ∑ n, jac c dc i j k n • A n := by
  have ex : (∑ n, ∑ m, (c j k m * c i m n) • A n) =
      ∑ m, ∑ n, (c j k m * c i m n) • A n := Finset.sum_comm
  simp only [extD,dform,form,lie,jac,add_smul,Finset.sum_smul,smul_sub,smul_add,
    Finset.smul_sum,smul_smul,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    mul_sub,sub_mul,Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc,ex]
  abel

private theorem cyclic (A : Idx → Mat4) (D : Idx → Idx → Mat4)
    (DD : Idx → Idx → Idx → Mat4) (c : Idx → Idx → Point)
    (dc : Idx → Idx → Idx → Point)
    (comm : ∀ i j k, DD i j k - DD j i k = ∑ m, c i j m • D m k)
    (hc : ∀ i j k n, jac c dc i j k n + jac c dc j k i n + jac c dc k i j n = 0)
    (i j k : Idx) :
    let B := extD A (form A D c) (dform A D DD c dc) c
    B i j k + B j k i + B k i j = 0 := by
  have h : (∑ n, jac c dc i j k n • A n) + (∑ n, jac c dc j k i n • A n) +
      (∑ n, jac c dc k i j n • A n) = 0 := by
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun n _ => by rw [← add_smul,← add_smul,hc,zero_smul]
  dsimp only
  rw [regroup,regroup,regroup,← comm,← comm,← comm]
  unfold lie
  have anti : (∑ n, jac c dc i j k n • A n) =
      -((∑ n, jac c dc j k i n • A n) + (∑ n, jac c dc k i j n • A n)) := by
    rw [← add_eq_zero_iff_eq_neg,← add_assoc,h]
  rw [anti]
  noncomm_ring

/-- The first derivative exists near the event and has a derivative there.
No continuity of the second derivative is required. -/
def Twice (Γ : Connection) (x : Point) : Prop :=
  (∀ i a b, ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z => Γ z i a b) y) ∧
  ∀ i a b, DifferentiableAt ℝ (fderiv ℝ (fun y => Γ y i a b)) x

/-- The connection has first derivatives throughout the regular domain. Here its first derivative
is differentiable at x. -/
theorem ofLimit {v : Single.Patch} (g : Single.regular v) (e : Set.EqOn v.Γ (levi v.E) v.U)
    {x : Point} (hx : x ∈ v.U)
    (h : ∀ i a b, DifferentiableAt ℝ (fderiv ℝ (fun y => v.Γ y i a b)) x) : Twice v.Γ x := by
  refine ⟨fun i a b => ?_,h⟩
  filter_upwards [g.1.mem_nhds hx] with y hy
  have hr : FieldTheory.Cartan.FieldVacuum.RegularAt v.E y :=
    ⟨g.2.2.2.1 y hy,g.2.2.2.2 y hy⟩
  apply (FieldTheory.Cartan.FieldVacuum.levi_differentiable v.E hr i a b).congr_of_eventuallyEq
  filter_upwards [g.1.mem_nhds hy] with z hz
  rw [e hz]

def potential (Γ : Connection) (x : Point) (i : Idx) : Mat4 :=
  Matrix.of fun a b => sign a * Γ x i b a

def strength (E : Frame) (Γ : Connection) (x : Point) (i j : Idx) : Mat4 :=
  Matrix.of fun a b => sign a * curvature E Γ x a b i j

def coeff (E : Frame) (x : Point) (i j : Idx) := FieldTheory.Cartan.FieldVacuum.raw E i j x
def dcoeff (E : Frame) (x : Point) (i j k : Idx) : Point :=
  fun m => along E i (fun y => coeff E y j k m) x
def grad (E : Frame) (Γ : Connection) (x : Point) (i j : Idx) : Mat4 :=
  Matrix.of fun a b => along E i (fun y => potential Γ y j a b) x
def grad2 (E : Frame) (Γ : Connection) (x : Point) (i j k : Idx) : Mat4 :=
  Matrix.of fun a b => along E i (fun y => grad E Γ y j k a b) x
def rate (E : Frame) (Γ : Connection) (x : Point) (i j k : Idx) : Mat4 :=
  Matrix.of fun a b => along E i (fun y => strength E Γ y j k a b) x

private theorem sign_twice (a : Idx) (v : ℝ) : sign a * (sign a * v) = v := by
  unfold sign
  split <;> ring

private theorem along_const (E : Frame) (x : Point) (i a : Idx) (f : Point → ℝ) :
    along E i (fun y => sign a * f y) x = sign a * along E i f x := by
  unfold sign
  split <;> simp [along]

private theorem computed (E : Frame) (Γ : Connection) (x : Point) :
    strength E Γ x = form (potential Γ x) (grad E Γ x) (coeff E x) := by
  funext i j
  ext a b
  simp only [strength,form,grad,lie,Matrix.of_apply,Matrix.sub_apply,Matrix.add_apply,
    Matrix.mul_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,potential,along_const,
    curvature,coeff]
  rw [mul_add,Finset.mul_sum]
  rw [← Finset.sum_sub_distrib,add_sub_assoc,← Finset.sum_sub_distrib,mul_sub]
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  change sign a * (sign m * (_ - sign m * FieldTheory.Cartan.FieldVacuum.raw E i j x m * _)) = _
  have h := sign_twice m (FieldTheory.Cartan.FieldVacuum.raw E i j x m)
  linear_combination -(sign a * Γ x m b a) * h

private theorem potential_limit (Γ : Connection) {x : Point} (t : Twice Γ x) (k a b : Idx) :
    DifferentiableAt ℝ (fderiv ℝ (fun y => potential Γ y k a b)) x := by
  have h := t.2 k b a
  simp only [potential,Matrix.of_apply,sign]
  split
  · simp only [neg_mul,one_mul]
    have e : fderiv ℝ (fun y => -Γ y k b a) = -fderiv ℝ (fun y => Γ y k b a) := by
      funext y
      rw [fderiv_fun_neg]
      rfl
    rw [e]
    exact h.neg
  · simpa using h

private theorem commutes (E : Frame) (Γ : Connection) {x : Point} (hr : FieldTheory.Cartan.FieldVacuum.RegularAt E x)
    (t : Twice Γ x) (i j k : Idx) :
    grad2 E Γ x i j k - grad2 E Γ x j i k =
      ∑ m, coeff E x i j m • grad E Γ x m k := by
  ext a b
  let f := fun y => potential Γ y k a b
  have h : DifferentiableAt ℝ (fderiv ℝ f) x := potential_limit Γ t k a b
  have near : ∀ᶠ y in 𝓝 x, HasFDerivAt f (fderiv ℝ f y) y := by
    filter_upwards [t.1 k b a] with y hy
    exact (hy.const_mul (sign a)).hasFDerivAt
  have sym := second_derivative_symmetric_of_eventually near h.hasFDerivAt (axis E i x) (axis E j x)
  have z : fderiv ℝ f x (VectorField.lieBracket ℝ (axis E i) (axis E j) x) =
      fderiv ℝ (fun y => fderiv ℝ f y (axis E j y)) x (axis E i x) -
      fderiv ℝ (fun y => fderiv ℝ f y (axis E i y)) x (axis E j x) := by
    rw [fderiv_clm_apply h ((hr.1 j).differentiableAt (by norm_num)),
        fderiv_clm_apply h ((hr.1 i).differentiableAt (by norm_num))]
    simp [VectorField.lieBracket,sym]
  rw [← FieldTheory.Cartan.FieldVacuum.expand_frame E x (VectorField.lieBracket ℝ (axis E i) (axis E j) x),map_sum] at z
  simp only [map_smul,smul_eq_mul] at z
  simp only [Matrix.sub_apply,Matrix.sum_apply,Matrix.smul_apply]
  exact z.symm

private theorem grad_diff (E : Frame) (Γ : Connection) {x : Point} (hr : FieldTheory.Cartan.FieldVacuum.RegularAt E x)
    (t : Twice Γ x) (j k a b : Idx) :
    DifferentiableAt ℝ (fun y => grad E Γ y j k a b) x := by
  exact (potential_limit Γ t k a b).clm_apply ((hr.1 j).differentiableAt (by norm_num))


private theorem da (E : Frame) (x : Point) (i : Idx)
    {f g : Point → ℝ} (a : DifferentiableAt ℝ f x) (b : DifferentiableAt ℝ g x) :
    along E i (fun y => f y + g y) x = along E i f x + along E i g x := by
  rw [along,fderiv_fun_add a b]; rfl
private theorem ds (E : Frame) (x : Point) (i : Idx)
    {f g : Point → ℝ} (a : DifferentiableAt ℝ f x) (b : DifferentiableAt ℝ g x) :
    along E i (fun y => f y - g y) x = along E i f x - along E i g x := by
  rw [along,fderiv_fun_sub a b]; rfl
private theorem dm (E : Frame) (x : Point) (i : Idx)
    {f g : Point → ℝ} (a : DifferentiableAt ℝ f x) (b : DifferentiableAt ℝ g x) :
    along E i (fun y => f y * g y) x = along E i f x * g x + f x * along E i g x := by
  simp only [along,fderiv_fun_mul a b,add_apply,
    smul_apply,smul_eq_mul]
  ring

private theorem dsum (E : Frame) (x : Point) (i : Idx)
    {f : Idx → Point → ℝ} (a : ∀ m, DifferentiableAt ℝ (f m) x) :
    along E i (fun y => ∑ m, f m y) x = ∑ m, along E i (f m) x := by
  simp only [along,fderiv_fun_sum (fun m _ => a m) (u := Finset.univ),
    sum_apply]

private theorem differentiates (E : Frame) (Γ : Connection) {x : Point}
    (hr : FieldTheory.Cartan.FieldVacuum.RegularAt E x) (t : Twice Γ x) (i j k a b : Idx) :
    DifferentiableAt ℝ (fun y => strength E Γ y j k a b) x ∧
    rate E Γ x i j k a b =
      dform (potential Γ x) (grad E Γ x) (grad2 E Γ x) (coeff E x) (dcoeff E x) i j k a b := by
  have p (u a b : Idx) : DifferentiableAt ℝ (fun y => potential Γ y u a b) x :=
    (t.1 u b a).self_of_nhds.const_mul _
  have c (u v m : Idx) : DifferentiableAt ℝ (fun y => coeff E y u v m) x :=
    FieldTheory.Cartan.FieldVacuum.draw E hr u v m
  have d := grad_diff E Γ hr t
  have m (u v : Idx) (n : Idx) := (p u a n).fun_mul (p v n b)
  have q (n : Idx) := (c j k n).fun_mul (p n a b)
  have M (u v : Idx) := DifferentiableAt.fun_sum (u := Finset.univ) (fun n _ => m u v n)
  have Q := DifferentiableAt.fun_sum (u := Finset.univ) (fun n _ => q n)
  simp only [rate,computed,form,dform,lie,Matrix.of_apply,Matrix.sub_apply,
    Matrix.add_apply,Matrix.mul_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  have D := (d j k a b).fun_sub (d k j a b)
  have H := (M j k).fun_sub (M k j)
  refine ⟨(D.fun_add H).fun_sub Q,?_⟩
  rw [ds E x i (D.fun_add H) Q,da E x i D H,ds E x i (d j k a b) (d k j a b),
    ds E x i (M j k) (M k j),dsum E x i (m j k),dsum E x i (m k j),dsum E x i q]
  simp only [dm E x i (p _ _ _) (p _ _ _),dm E x i (c _ _ _) (p _ _ _),
    Finset.sum_add_distrib,grad2,grad,dcoeff,Matrix.of_apply]
  abel


/-- Exterior covariant derivative in the moving frame, before cycling. -/
def row (E : Frame) (Γ : Connection) (x : Point) :=
  extD (potential Γ x) (strength E Γ x) (rate E Γ x) (coeff E x)

/-- No metric compatibility, torsion equation or Ricci equation enters
the moving-frame differential Bianchi identity. -/
theorem exterior {v : Single.Patch} (g : Single.regular v) {x : Point} (hx : x ∈ v.U)
    (t : Twice v.Γ x) (i j k : Idx) :
    row v.E v.Γ x i j k + row v.E v.Γ x j k i + row v.E v.Γ x k i j = 0 := by
  have hr : FieldTheory.Cartan.FieldVacuum.RegularAt v.E x :=
    ⟨g.2.2.2.1 x hx,g.2.2.2.2 x hx⟩
  have dr : rate v.E v.Γ x =
      dform (potential v.Γ x) (grad v.E v.Γ x) (grad2 v.E v.Γ x) (coeff v.E x) (dcoeff v.E x) := by
    funext i j k
    exact Matrix.ext fun a b => (differentiates v.E v.Γ hr t i j k a b).2
  unfold row
  rw [dr,computed]
  exact cyclic _ _ _ _ _ (commutes v.E v.Γ hr t)
    (fun e f g n => FieldTheory.Cartan.FieldVacuum.jacobi v.E hr e f g n) i j k

theorem curvature_diff {v : Single.Patch} (g : Single.regular v) {x : Point} (hx : x ∈ v.U)
    (t : Twice v.Γ x) (a b i j : Idx) :
    DifferentiableAt ℝ (fun y => curvature v.E v.Γ y a b i j) x := by
  have hr : FieldTheory.Cartan.FieldVacuum.RegularAt v.E x :=
    ⟨g.2.2.2.1 x hx,g.2.2.2.2 x hx⟩
  have h := (differentiates v.E v.Γ hr t 0 i j a b).1.const_mul (sign a)
  simpa only [strength, Matrix.of_apply,sign_twice] using h

/-- A lowered component of the uncycled expression. -/
theorem lowered {v : Single.Patch} (g : Single.regular v) {x : Point} (hx : x ∈ v.U)
    (e : Set.EqOn v.Γ (levi v.E) v.U) (i j k a b : Idx) :
    let R := curvature v.E v.Γ x
    sign a * row v.E v.Γ x i j k a b =
      along v.E i (fun y => curvature v.E v.Γ y a b j k) x -
        ∑ m, sign m * (v.Γ x i a m * R m b j k + v.Γ x i b m * R a m j k -
          (v.Γ x j k m - v.Γ x k j m) * R a b i m) := by
  dsimp only
  simp only [row,extD,rate,potential,strength,lie,Matrix.add_apply,Matrix.sub_apply,
    Matrix.of_apply,Matrix.mul_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    along_const,coeff]
  rw [mul_add,mul_add,sign_twice,← Finset.sum_sub_distrib,Finset.mul_sum,
    Finset.mul_sum,add_assoc,← Finset.sum_add_distrib,sub_eq_add_neg,← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  have hs : v.Γ x j k m - v.Γ x k j m =
      sign m * FieldTheory.Cartan.FieldVacuum.raw v.E j k x m := by
    rw [e hx]
    exact FieldTheory.Cartan.FieldVacuum.levi_solder v.E x j k m
  rw [hs,g.2.2.1 x hx i m a]
  unfold sign
  split <;> split <;> ring

end
end Physics.ConnectionIdentity
