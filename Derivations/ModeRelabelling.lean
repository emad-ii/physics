module

public import Derivations.MotionModes

@[expose] public section

/-! # The coordinate permutation determined by a spin component exchange

Compare values of the first differences on the whole sphere. Both the
coordinate permutation and the complex multiplier are arbitrary. A
nonzero spinor in the six admits a match exactly on the two triplets.
-/

namespace Physics.ModeRelabelling
noncomputable section
open FrameBoost ModeResponse ModeSources MotionModes
open Physics.Affine (atPoint)
open Complex (I)
open FieldTheory.Vacuum.ConcreteWeyl
open scoped Matrix
attribute [local instance] FrameBoost.core_additive
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 140000
universe u v

abbrev Perm := Equiv.Perm (Fin 4)

def reindex (σ : Perm) (s : FrameBoost.S) : FrameBoost.S := by
  let p : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 (fun i => s.val (σ i))
  have e : ‖p‖^2 = ‖s.val‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    exact Equiv.sum_comp σ (fun i => (s.val i)^2)
  rw [mem_sphere_zero_iff_norm.mp s.property] at e
  exact ⟨p, mem_sphere_zero_iff_norm.mpr (by nlinarith [norm_nonneg p])⟩

theorem coordinate (σ : Perm) (s : FrameBoost.S) (i : Fin 4) :
    (reindex σ s).val i = s.val (σ i) := rfl

def Exchanges (x : Spin) (c : ℂ) (σ : Perm) :=
  ∀ s, atPoint (reindex σ s) x 0 = c * atPoint s x 1 ∧
       atPoint (reindex σ s) x 1 = c * atPoint s x 0

def Matches (v : V) (w : Spin) (c : ℂ) (σ : Perm) :=
  ∀ t D, Exchanges (difference v D t w) c σ

def exchange : Perm := Equiv.swap 0 2 * Equiv.swap 1 3

theorem reindex_injective {σ τ : Perm} (h : ∀ s, reindex σ s = reindex τ s) : σ = τ := by
  apply Equiv.ext
  intro i
  let s : FrameBoost.S :=
    ⟨EuclideanSpace.single (σ i) 1, mem_sphere_zero_iff_norm.mpr (by simp)⟩
  have e : s.val (σ i) = s.val (τ i) := congrArg (fun x : FrameBoost.S => x.val i) (h s)
  simp [s] at e
  exact e.symm

theorem coefficients {p : B} {c : ℂ} {σ : Perm} (h : Exchanges (basis p) c σ) :
    c*p.1 = p.1 ∧ c*p.2 = -p.2 := by
  obtain ⟨s,e⟩ := exists_site
  obtain ⟨q,n⟩ := site e
  obtain ⟨l,r⟩ := h s
  have f : reindex σ s = s := Subtype.ext (by ext i; exact e σ i)
  rw [f,transported,q 1,q 2,q 3] at l r
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one] at l r
  have nz (x : ℂ) (m : x.re = 1) : 2*(s.val 0:ℂ)*x ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (by norm_num) n) ?_
    intro a
    simp [a] at m
  constructor
  · apply mul_left_cancel₀ (nz (1-I) (by simp))
    linear_combination -l - r
  · apply mul_left_cancel₀ (nz (1+I) (by simp))
    linear_combination r - l

theorem realizes {p : B} {c : ℂ} (a : c*p.1 = p.1) (b : c*p.2 = -p.2) :
    Exchanges (basis p) c exchange := by
  intro s
  rw [transported,transported,coordinate,coordinate,coordinate,coordinate]
  rw [show exchange 0 = 2 from rfl,show exchange 1 = 3 from rfl,
    show exchange 2 = 0 from rfl,show exchange 3 = 1 from rfl]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one]
  constructor
  · linear_combination -((s.val 2:ℂ)-I*s.val 3)*a - ((s.val 0:ℂ)+I*s.val 1)*b
  · linear_combination -((s.val 0:ℂ)-I*s.val 1)*a + ((s.val 2:ℂ)+I*s.val 3)*b

private theorem separated {p : B} (n : p ≠ 0) {c : ℂ} (a : c*p.1 = p.1) (b : c*p.2 = -p.2)
    {x y : FrameBoost.S} (u : atPoint x (basis p) = atPoint y (basis p)) : x = y := by
  have f := congrFun u 0
  have g := congrFun u 1
  rw [transported,transported] at f g
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one] at f g
  by_cases d : p.1 = 0
  · have m : p.2 ≠ 0 := fun q => n (Prod.ext d q)
    rw [d,mul_zero,zero_sub,mul_zero,zero_sub,neg_inj] at f
    rw [d,mul_zero,zero_add,mul_zero,zero_add] at g
    have l := Complex.ext_iff.mp (mul_right_cancel₀ m f)
    have r := Complex.ext_iff.mp (mul_right_cancel₀ m g)
    simp at l r
    apply Subtype.ext
    ext i
    fin_cases i <;> first | exact l.1 | exact l.2 | exact r.1 | exact r.2
  · have t : c = 1 := mul_right_cancel₀ d (a.trans (one_mul _).symm)
    have m : p.2 = 0 := by
      rw [t,one_mul] at b
      linear_combination (1/2:ℂ)*b
    rw [m,mul_zero,sub_zero,mul_zero,sub_zero] at f
    rw [m,mul_zero,add_zero,mul_zero,add_zero] at g
    have l := Complex.ext_iff.mp (mul_right_cancel₀ d f)
    have r := Complex.ext_iff.mp (mul_right_cancel₀ d g)
    simp at l r
    apply Subtype.ext
    ext i
    fin_cases i <;> first | exact l.1 | exact l.2 | exact r.1 | exact r.2

theorem pinned {p : B} (n : p ≠ 0) {c : ℂ} {σ : Perm} (h : Exchanges (basis p) c σ) :
    σ = exchange := by
  obtain ⟨a,b⟩ := coefficients h
  apply reindex_injective
  intro s
  apply separated n a b
  funext i
  fin_cases i
  · exact (h s).1.trans ((realizes a b s).1.symm)
  · exact (h s).2.trans ((realizes a b s).2.symm)

private theorem scale {x : Spin} {c : ℂ} {σ : Perm} (a : ℂ)
    (h : Exchanges x c σ) : Exchanges (a • x) c σ := by
  intro s
  obtain ⟨l,r⟩ := h s
  simp only [map_smul,Pi.smul_apply,smul_eq_mul,l,r]
  constructor <;> ring

private theorem sum {x : F3 → Spin} {c : ℂ} {σ : Perm}
    (h : ∀ i, Exchanges (x i) c σ) : Exchanges (∑ i, x i) c σ := by
  intro s
  simp only [map_sum,Finset.sum_apply,Finset.mul_sum]
  exact ⟨Finset.sum_congr rfl (fun i _ => (h i s).1),
    Finset.sum_congr rfl (fun i _ => (h i s).2)⟩

variable {F : Type u} {G : Type v} {S : Palomar.Consequence F G} {z : Palomar.Candidate}
  (hz : z ∈ Palomar.physicalModels S) (h : Palomar.Cal)
include hz

theorem components (u : B) (p : F3 → B) (c : ℂ) (σ : Perm) :
    Matches (z.1 h).report.1 (combine (u,p)) c σ ↔ ∀ i, Exchanges (basis (p i)) c σ := by
  constructor
  · intro a i
    have d := a zeroTime (clifford i)
    rw [reported hz h,recover] at d
    have n : 4*I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
    have e := scale (4*I)⁻¹ d
    rw [inv_smul_smul₀ n] at e
    exact e
  · intro a t D
    rw [reported hz h,extract]
    exact scale _ (sum fun i => scale (part D i) (a i))

/-- The component swap has just one possible lift to the four coordinates.
    The multiplier recovers the two triplets. -/
theorem matches_iff {w : Spin} (m : w ∈ High (z.1 h).report.1) (n : w ≠ 0)
    (c : ℂ) (σ : Perm) :
    Matches (z.1 h).report.1 w c σ ↔ σ = exchange ∧
      ((c = 1 ∧ w ∈ Triplet (z.1 h).report.1) ∨
       (c = -1 ∧ w ∈ Complement (z.1 h).report.1)) := by
  constructor
  · intro e
    obtain ⟨p,rfl,_⟩ := (high_iff hz h _).mp m
    have d := (components hz h 0 p c σ).mp e
    obtain ⟨i,ni⟩ : ∃ i, p i ≠ 0 := by
      by_contra! f
      apply n
      simp [combine,f]
    refine ⟨pinned ni (d i),?_⟩
    by_cases t : c = 1
    · refine .inl ⟨t,m,(fixed_iff hz h _).mpr ?_⟩
      intro j
      have r := (coefficients (d j)).2
      rw [t,one_mul] at r
      change (p j).2 = 0
      linear_combination (1/2:ℂ)*r
    · have f (j : F3) : (p j).1 = 0 := by
        by_contra b
        exact t (mul_right_cancel₀ b ((coefficients (d j)).1.trans (one_mul _).symm))
      have r : (p i).2 ≠ 0 := fun b => ni (Prod.ext (f i) b)
      have u : c = -1 :=
        mul_right_cancel₀ r ((coefficients (d i)).2.trans (neg_one_mul _).symm)
      have k : last (fun j => (p j).2) = (0,p) :=
        Prod.ext rfl (funext fun j => Prod.ext (f j).symm rfl)
      refine .inr ⟨u,(three_iff hz h _).mpr ?_⟩
      exact ⟨_,congrArg combine k,fun _ a => last_injective ((inject a).trans k.symm)⟩
  · rintro ⟨rfl,⟨rfl,a⟩|⟨rfl,b⟩⟩
    · obtain ⟨q,rfl,_⟩ := (triplet_iff hz h _).mp a
      exact (components hz h 0 (fun i => (q i,0)) 1 exchange).mpr
        (fun i => realizes (by simp) (by simp))
    · obtain ⟨q,rfl,_⟩ := (three_iff hz h _).mp b
      exact (components hz h 0 (fun i => (0,q i)) (-1) exchange).mpr
        (fun i => realizes (by simp) (by simp))

/-- The two components exchange under some permutation of the four coordinates,
    at every point and for every first response. -/
def Agrees (v : V) : Set Spin := {w | w ∈ Returns v ∧ ∃ σ, Matches v w 1 σ}

/-- Whole-field agreement is equivalent to equality at the symmetric sites. -/
theorem agrees : Agrees (z.1 h).report.1 = Fixed (z.1 h).report.1 := by
  ext w
  constructor
  · rintro ⟨m,σ,e⟩
    obtain ⟨a,rfl,_⟩ := (eight_iff hz h _).mp m
    apply (fixed_iff hz h a).mpr
    intro i
    have d := (coefficients (((components hz h a.1 a.2 1 σ).mp e) i)).2
    rw [one_mul] at d
    linear_combination (1/2:ℂ)*d
  · intro m
    obtain ⟨a,rfl,_⟩ := (eight_iff hz h _).mp m.1
    refine ⟨m.1,exchange,(components hz h a.1 a.2 1 exchange).mpr (fun i => ?_)⟩
    have b := (fixed_iff hz h a).mp m i
    exact realizes (one_mul _) (by rw [b, mul_zero,neg_zero])

/-- Orthogonal resolution using the exchange on the whole field. -/
def Separates (v : V) (w x : Spin) :=
  x ∈ Agrees v ∧ w-x ∈ Returns v ∧ ∀ y ∈ Agrees v, inner ℂ y (w-x) = 0

theorem separates_iff (w x : Spin) :
    Separates (z.1 h).report.1 w x ↔ Resolves (z.1 h).report.1 w x := by
  rw [Separates,agrees hz h]
  rfl

theorem decomposition (w : Spin) :
    w ∈ Returns (z.1 h).report.1 ↔ ∃! x, Separates (z.1 h).report.1 w x :=
  (resolution hz h w).trans (existsUnique_congr fun x => (separates_iff hz h w x).symm)

/-- Express the resolution in the six original columns. -/
def Represents (v : V) (A : Clock.Six) :=
  ∀ b, Separates v (six b) (six (A *ᵥ b))

theorem projector (A : Clock.Six) :
    Represents (z.1 h).report.1 A ↔ A = Clock.triplet := by
  rw [← matrix_iff hz h A]
  exact forall_congr' fun _ => separates_iff hz h _ _

end
end Physics.ModeRelabelling
