module

public import Derivations.OccupationComparison
public import Derivations.ScalarRecovery
public import Physics.Cascade.Equations

@[expose] public section

namespace Physics.PlaneComparison
noncomputable section
open Single FieldTheory.Cartan FieldTheory.RealForm FieldTheory.Scalar.ReflectedLieAction
open Comparison RadialComparison ScalarRecovery OccupationPlanes
attribute [local instance] LieRing.ofAssociativeRing

def bracket (k a : ℝ) : Prop :=
  (k • rotation 0 3) * (k • rotation 1 3) - (k • rotation 1 3) * (k • rotation 0 3) =
    a • rotation 0 1

theorem bracket_iff (k a : ℝ) : bracket k a ↔ a = -(k^2) := by
  rw [bracket,OccupationPlanes.displacement]
  constructor
  · intro h
    have e := congrFun (congrFun h 1) 2
    norm_num [rotation,planes,standard,Single.L,sg,mark,FieldTheory.RealForm.sign,space,axis] at e
    exact e.symm
  · rintro rfl
    rfl

theorem measurement (k : ℝ) (C : Cov) (a : ℝ) :
    ((∃ m, Exact good read m ∧ inverseOnModes C m) → bracket k a) ↔ measuredBracket k C a := by
  rw [massive,bracket_iff]
  constructor
  · intro h b t hb ht law
    exact (coefficient_iff t ht k a).mpr (h ⟨b,t,hb,ht,law⟩)
  · exact fun h hc => (Physics.bracket_iff k C hc a).mp h

def sample (v : Patch) (x : FieldVacuum.Point) (C : Cov) (k : ℝ) (q : ℝ × Planes) : Prop :=
  curvatureRicci (FieldVacuum.curvature v.E v.Γ x) 0 0 = -3*k^2 ∧
  ((∃ m, Exact good read m ∧ inverseOnModes C m) → bracket k q.1) ∧
  ∀ i j, ∃ X Y : Alg 5, realizes C (bisector i) X ∧ realizes C (bisector j) Y ∧
    realizes C (q.2 i j) ⁅X,Y⁆

theorem sample_iff (v : Patch) (x : FieldVacuum.Point) (C : Cov) (k : ℝ) (q : ℝ × Planes) :
    sample v x C k q ↔ Meeting.sample v x C k q := by
  simp only [sample,Meeting.sample,measurement,boost,Meeting.lift_iff]

def samples (E : Set Patch) (A : Set Cov) (q : ℝ × Planes) : Prop :=
  (∃ v ∈ E, v.U.Nonempty) ∧ A.Nonempty ∧
  ∀ v ∈ E, ∀ x ∈ v.U, ∀ C ∈ A, ∃ k : ℝ, sample v x C k q

theorem samples_iff (E : Set Patch) (A : Set Cov) (q : ℝ × Planes) :
    samples E A q ↔ Meeting.samples E A q := by
  simp only [samples,Meeting.samples,sample_iff]

end
end Physics.PlaneComparison

namespace Physics.MetricCore
open Single FieldTheory.Foundation
open scoped Matrix
noncomputable section
local notation "Θ" => thetaMatrix (m:=2)

theorem symmetric : Θᵀ = Θ := by
  ext i j
  simp [thetaMatrix,eq_comm]

theorem reflected : Θ *ᵥ (1:Vec) = -(1:Vec) := by
  rw [thetaMatrix_action]
  funext i
  norm_num [theta,mean]

theorem double (x : Vec) : Θ *ᵥ Θ *ᵥ x = x := by
  rw [thetaMatrix_action,thetaMatrix_action,theta_involutive]

theorem swap {G : Mat} (s : Gᵀ = G) (x y : Vec) :
    x ⬝ᵥ (G *ᵥ y) = y ⬝ᵥ (G *ᵥ x) := by
  rw [Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,s,dotProduct_comm]

theorem polar {G R : Mat} (s : Gᵀ = G)
    (p : ∀ x, (R *ᵥ x) ⬝ᵥ (G *ᵥ R *ᵥ x) = x ⬝ᵥ (G *ᵥ x)) :
    Rᵀ * G * R = G := by
  have eq (x y : Vec) : (R *ᵥ x) ⬝ᵥ (G *ᵥ R *ᵥ y) = x ⬝ᵥ (G *ᵥ y) := by
    have h := p (x+y)
    simp only [Matrix.mulVec_add,add_dotProduct,dotProduct_add] at h
    rw [swap s y x,swap s (R *ᵥ y) (R *ᵥ x),p x,p y] at h
    linarith
  apply Matrix.mulVec_injective
  funext y i
  have k := eq (Pi.single i 1) y
  rw [dotProduct_comm,Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,dotProduct_single,
    single_dotProduct,mul_one,one_mul] at k
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
  exact k

theorem equation {G R : Mat} {c : ℝ} (s : Gᵀ = G)
    (u : G * R = c • Θ) (v : Rᵀ * G * R = G) :
    ∀ x : Vec, G *ᵥ Θ *ᵥ G *ᵥ x = (c^2) • Θ *ᵥ x := by
  have a := congrArg Matrix.transpose u
  rw [Matrix.transpose_mul,Matrix.transpose_smul,s,symmetric] at a
  rw [a] at v
  intro x
  have h : G *ᵥ x = c • Θ *ᵥ R *ᵥ x := by
    rw [← Matrix.smul_mulVec,Matrix.mulVec_mulVec,v]
  calc
    _ = G *ᵥ Θ *ᵥ (c • Θ *ᵥ R *ᵥ x) := by rw [← h]
    _ = _ := by
      rw [Matrix.mulVec_smul,double,Matrix.mulVec_smul,Matrix.mulVec_mulVec,u,Matrix.smul_mulVec,smul_smul,pow_two]

theorem vanishes {G : Mat} {r : ℝ} (positive : ∀ x : Vec, 0 ≤ x ⬝ᵥ (G *ᵥ x))
    (hr : 0 < r) (eq : ∀ x : Vec, G *ᵥ Θ *ᵥ G *ᵥ x = (r^2) • Θ *ᵥ x) (x : Vec)
    (s : ∑ i, ((G - r • Θ) *ᵥ x) i = 0) :
    (G - r • Θ) *ᵥ x = 0 := by
  let y := (G - r • Θ) *ᵥ x
  have fixed : Θ *ᵥ y = y := by
    rw [thetaMatrix_action]
    funext i
    change (∑ j, y j) = 0 at s
    simp only [theta,mean,s,zero_div,mul_zero,sub_zero]
  have h : G *ᵥ y = (-r) • y := by
    calc
      _ = G *ᵥ Θ *ᵥ y := by rw [fixed]
      _ = _ := by
        simp only [y,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.mulVec_sub,Matrix.mulVec_smul]
        rw [double,eq]
        funext i
        simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
        ring
  have b := positive y
  rw [h,dotProduct_smul,smul_eq_mul,neg_mul,neg_nonneg] at b
  have nn : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg (fun i _ => mul_self_nonneg (y i))
  exact dotProduct_self_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right b hr) nn)

theorem angle (i j k : Ix) (a : i ≠ j) (b : i ≠ k) (d : j ≠ k) :
    let x : Vec := Pi.single i 1 + Pi.single j 1 + (2:ℝ) • Pi.single k 1
    x ⬝ᵥ (Θ *ᵥ x) = -2/5 := by
  intro x
  have s : ∑ t, x t = 4 := by
    simp [x,Finset.sum_add_distrib,← Finset.mul_sum]
    norm_num
  have m : mean (m:=2) x = 4 / 5 := by rw [mean,s]; norm_num
  have v (t : Ix) : (Θ *ᵥ x) t = x t - 2 * (4/5) := by rw [thetaMatrix_action,theta,m]
  change (Pi.single i 1 + Pi.single j 1 + (2:ℝ) • Pi.single k 1) ⬝ᵥ (Θ *ᵥ x) = _
  simp only [add_dotProduct,smul_dotProduct,single_dotProduct,v]
  norm_num [x,Pi.single_apply,a,b,d,Ne.symm a,Ne.symm b,Ne.symm d]

theorem sign_rule (v : Vec) (h : ∀ x, v ⬝ᵥ x = 0 → 0 ≤ x ⬝ᵥ (Θ *ᵥ x))
    (s : ∀ i j, v i ^ 2 = v j ^ 2) : ∀ i j, v i = v j := by
  have bad (i j k : Ix) (a : i ≠ j) (b : i ≠ k) (d : j ≠ k)
      (u : v i = -v k) (t : v j = -v k) : False := by
    let x : Vec := Pi.single i 1 + Pi.single j 1 + (2:ℝ) • Pi.single k 1
    have z : v ⬝ᵥ x = 0 := by
      simp only [x,dotProduct_add,dotProduct_smul,dotProduct_single,u,t,smul_eq_mul]
      ring
    have l := h x z
    change 0 ≤ (Pi.single i 1 + Pi.single j 1 + (2:ℝ) • Pi.single k 1) ⬝ᵥ _ at l
    rw [angle i j k a b d] at l
    norm_num at l
  intro i j
  by_contra a
  have ne : i ≠ j := fun e => a (e ▸ rfl)
  have q := (sq_eq_sq_iff_eq_or_eq_neg.mp (s i j)).resolve_left a
  obtain ⟨k,b,c⟩ := (show ∀ i j : Fin 5, ∃ k, i ≠ k ∧ j ≠ k by decide) i j
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (s k j) with r|r
  · exact bad j k i c ne.symm b.symm (by linarith) (by linarith)
  · exact bad i k j b ne c.symm q r

theorem dyad {D : Mat} (s : Dᵀ = D)
    (zero : ∀ x : Vec, ∑ i, (D *ᵥ x) i = 0 → D *ᵥ x = 0) :
    let v := D *ᵥ (1:Vec)
    ∀ i j, (∑ k, v k) * D i j = v i * v j := by
  intro v i j
  let t := ∑ k, v k
  have self : v ⬝ᵥ (1:Vec) = t := by simp [dotProduct,t]
  have z (x : Vec) : v ⬝ᵥ x = 0 → D *ᵥ x = 0 := by
    intro h
    apply zero
    change (D *ᵥ (1:Vec)) ⬝ᵥ x = 0 at h
    rw [dotProduct_comm,swap s] at h
    simpa [dotProduct] using h
  have k := z (t • Pi.single j 1 - v j • (1:Vec)) (by
    rw [dotProduct_sub,dotProduct_smul,dotProduct_smul,dotProduct_single,self]
    simp [mul_comm])
  rw [Matrix.mulVec_sub,Matrix.mulVec_smul,Matrix.mulVec_smul,Matrix.mulVec_single_one,
    sub_eq_zero] at k
  simpa [Matrix.col,v,t,mul_comm] using congrFun k i

theorem rigid {G : Mat} {r : ℝ} (s : Gᵀ = G) (a : ∀ i, G i i = 1)
    (p : ∀ x : Vec, 0 ≤ x ⬝ᵥ (G *ᵥ x)) (hr : 0 < r)
    (eq : ∀ x : Vec, G *ᵥ Θ *ᵥ G *ᵥ x = (r^2) • Θ *ᵥ x) :
    G = 1 ∧ r = 1 := by
  let D := G - r • Θ
  let v := D *ᵥ (1:Vec)
  have sym : Dᵀ = D := by
    rw [show D = G - r • Θ from rfl,Matrix.transpose_sub,Matrix.transpose_smul,s,symmetric]
  have z : ∀ x : Vec, ∑ i, (D *ᵥ x) i = 0 → D *ᵥ x = 0 := vanishes p hr eq
  have d (i j : Ix) : (∑ k, v k) * D i j = v i * v j := dyad sym z i j
  have sq (i j : Ix) : v i ^ 2 = v j ^ 2 := by
    rw [pow_two,pow_two,← d,← d]
    simp [D,thetaMatrix,a]
  have h (x) (t : v ⬝ᵥ x = 0) : 0 ≤ x ⬝ᵥ (Θ *ᵥ x) := by
    change (D *ᵥ (1:Vec)) ⬝ᵥ x = 0 at t
    rw [dotProduct_comm,swap sym] at t
    have q := z x (by simpa [dotProduct] using t)
    rw [show D = G - r • Θ from rfl,Matrix.sub_mulVec,sub_eq_zero,Matrix.smul_mulVec] at q
    have b := p x
    rw [q,dotProduct_smul,smul_eq_mul] at b
    exact nonneg_of_mul_nonneg_right b hr
  have same := sign_rule v h sq
  let l := v 0 - r
  have linear : G *ᵥ (1:Vec) = l • (1:Vec) := by
    funext i
    have m : v i = v 0 := same _ _
    change ((G - r • Θ) *ᵥ (1:Vec)) i = _ at m
    rw [Matrix.sub_mulVec,Matrix.smul_mulVec,reflected] at m
    simp only [Pi.sub_apply,Pi.smul_apply,Pi.neg_apply,Pi.one_apply,smul_eq_mul] at m ⊢
    unfold l
    linarith
  have nonneg : 0 ≤ l := by
    have b := p 1
    rw [linear] at b
    norm_num [dotProduct] at b
    linarith
  have ss := eq 1
  rw [linear,Matrix.mulVec_smul,reflected,Matrix.mulVec_smul,Matrix.mulVec_neg,linear] at ss
  have sameSquare := congrFun ss 0
  simp only [Pi.smul_apply,Pi.neg_apply,Pi.one_apply,smul_eq_mul] at sameSquare
  have a0 : l = r := by nlinarith
  have u : ∀ i, v i = 2*r := by
    intro i
    rw [same i 0]
    unfold l at a0
    linarith
  have dd (i j) : D i j = 2*r/5 := by
    have t := d i j
    simp only [u,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at t
    norm_num at t
    apply mul_left_cancel₀ hr.ne'
    linarith
  have scale : r = 1 := by
    have t := dd 0 0
    norm_num [D,thetaMatrix,a] at t
    linarith
  refine ⟨?_,scale⟩
  ext i j
  by_cases e : i = j
  · subst j
    simp [a]
  have t := dd i j
  rw [scale] at t
  norm_num [D,thetaMatrix,scale,e] at t
  simp [e]
  linarith

theorem upToSign {G R : Mat} {c : ℝ} (s : Gᵀ = G) (a : ∀ i, G i i = 1)
    (p : ∀ x : Vec, 0 ≤ x ⬝ᵥ (G *ᵥ x)) (u : G * R = c • Θ)
    (n : ∀ x, (R *ᵥ x) ⬝ᵥ (G *ᵥ R *ᵥ x) = x ⬝ᵥ (G *ᵥ x)) :
    G = 1 ∧ (R = Θ ∨ R = -Θ) := by
  have q := polar s n
  have nz : c ≠ 0 := by
    intro e
    rw [Matrix.mul_assoc,u,e,zero_smul,mul_zero] at q
    have k := a 0
    rw [← q] at k
    exact zero_ne_one k
  have l := equation s u q
  obtain ⟨rfl,k⟩ := rigid s a p (abs_pos.mpr nz) (by simpa only [sq_abs] using l)
  rw [one_mul] at u
  have b : c ^ 2 = 1 ^ 2 := by rw [← sq_abs c,k]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp b with rfl|rfl <;> simp [u]
end
end Physics.MetricCore
