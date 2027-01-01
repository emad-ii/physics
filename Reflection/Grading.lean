module

public import Reflection.Lattice

@[expose] public section

/-!
# Universal comparison, on arbitrary additive targets
Invariance for the two chosen reflections alone permits transverse charges.
Adding invariance for the 72 perpendicular roots gives an exact iff, including
the zero grading, with one freely chosen element killed by three.
-/
namespace Return.Grading
open Physics.TwoClocks SignedWords
set_option maxHeartbeats 2100000
set_option maxRecDepth 4000

def liftRoot (r : Weight) (h : r ∈ shell) : D := ⟨r,(magnitude r h).1⟩
def w : D := liftRoot ![1,1,1,1,-1,-1,-1,-1] (by decide +kernel)
def b1 : D := liftRoot ![0,2,0,0,0,0,0,-2] (by decide +kernel)
def b2 : D := liftRoot ![0,0,2,0,0,0,0,-2] (by decide +kernel)
def b3 : D := liftRoot ![0,0,0,2,-2,0,0,0] (by decide +kernel)
def b5 : D := liftRoot ![0,0,0,0,0,2,0,-2] (by decide +kernel)
def b6 : D := liftRoot ![0,0,0,0,0,0,2,-2] (by decide +kernel)

def perpendicular (x : D) := x.val ∈ shell ∧ P x = 0 ∧ Q x = 0
instance (x : D) : Decidable (perpendicular x) := by unfold perpendicular; infer_instance

theorem basis : perpendicular w ∧ perpendicular b1 ∧ perpendicular b2 ∧
    perpendicular b3 ∧ perpendicular b5 ∧ perpendicular b6 := by decide +kernel

theorem decompose (x : D) (hp : P x = 0) (hq : Q x = 0) :
    x = (x.val 0) • w + ((x.val 1-x.val 0)/2) • b1 +
      ((x.val 2-x.val 0)/2) • b2 + ((x.val 3-x.val 0)/2) • b3 +
      ((x.val 5+x.val 0)/2) • b5 + ((x.val 6+x.val 0)/2) • b6 := by
  change p x.val = 0 at hp
  change q x.val = 0 at hq
  obtain ⟨a,h⟩ := data x
  have e1 := a 1
  have e2 := a 2
  have e3 := a 3
  have e4 := a 4
  have e5 := a 5
  have e6 := a 6
  have e7 := a 7
  norm_num [p,q,Fin.sum_univ_succ] at h hp hq
  apply Subtype.ext
  funext i
  fin_cases i <;> simp [w,b1,b2,b3,b5,b6,liftRoot] <;> omega

variable {A : Type*} [AddCommGroup A]

def invariant (g : D →+ A) (r : D) :=
  ∀ x : D, g (x - (inner r.val x.val) • r) = g x

theorem fixes (g : D →+ A) {r : D} (hr : r.val ∈ shell) :
    invariant g r ↔ g r = 0 := by
  constructor
  · intro h
    obtain ⟨y,hy,e⟩ := detected _ hr
    have q := h (liftRoot y hy)
    simp only [liftRoot,e,one_smul,map_sub,sub_eq_self] at q
    exact q
  · intro h x
    rw [map_sub,map_zsmul,h,smul_zero,sub_zero]

theorem transverse (g : D →+ A) :
    (∀ r, perpendicular r → invariant g r) ↔ ∀ x, P x = 0 → Q x = 0 → g x = 0 := by
  constructor
  · intro h x a b
    have kill (r) (s : perpendicular r) := (fixes g s.1).mp (h r s)
    obtain ⟨u,v,z,r,s,t⟩ := basis
    rw [decompose x a b]
    simp only [map_add,map_zsmul,kill _ u,kill _ v,kill _ z,kill _ r,kill _ s,kill _ t,
      smul_zero,add_zero]
  · intro h r a
    exact (fixes g a.1).mpr (h _ a.2.1 a.2.2)

def compared (g : D →+ A) : Prop :=
  invariant g F ∧ invariant g L ∧ ∀ r, perpendicular r → invariant g r

theorem single (g : D →+ A) (a : g F = 0) (b : g L = 0)
    (h : ∀ x, P x = 0 → Q x = 0 → g x = 0) (x : D) :
    g x = (level x) • g E := by
  obtain ⟨pf,qf,pl,ql,pe,qe,_⟩ := heights
  let y := x - (level x) • E + P x • F - (3*P x) • L
  have k : level x = 5*P x - Q x := by simp [level]
  have p0 : P y = 0 := by
    simp only [y,map_sub,map_add,map_zsmul,pe,pf,pl,zsmul_eq_mul,Int.cast_id]
    ring
  have q0 : Q y = 0 := by
    simp only [y,map_sub,map_add,map_zsmul,qe,qf,ql,zsmul_eq_mul,Int.cast_id,k]
    ring
  have s := h _ p0 q0
  simp only [y,map_sub,map_add,map_zsmul,a,b,smul_zero,add_zero,sub_zero] at s
  exact sub_eq_zero.mp s

/-- An additive map g from the lattice to any additive commutative group is invariant under the
reflections in F, in L and in every root perpendicular to both exactly when there is a unique c with
3 • c = 0 and g x = K x • c for all x. The element c may be zero. -/
theorem universal (g : D →+ A) : compared g ↔
    ∃! c : A, (3:ℤ) • c = 0 ∧ ∀ x : D, g x = (K x.val) • c := by
  unfold compared
  rw [fixes g two_roots.1,fixes g two_roots.2.1,transverse]
  simp only [← reading]
  obtain ⟨_,_,_,_,_,_,u,v,z⟩ := heights
  constructor
  · rintro ⟨a,b,h⟩
    have s := single g a b h
    have e := s L
    rw [z,b] at e
    refine ⟨g E,⟨e.symm,s⟩,?_⟩
    intro d k
    simpa only [u,one_smul] using (k.2 E).symm
  · rintro ⟨d,⟨k,s⟩,_⟩
    refine ⟨?_,?_,?_⟩
    · rw [s,v,show (9:ℤ)=3*3 by decide,mul_smul,k,smul_zero]
    · rw [s,z,k]
    · intro x a b
      rw [s]
      simp [level,a,b]

def contrast : D →+ ℤ where
  toFun x := x.val 0 - x.val 1
  map_zero' := rfl
  map_add' x y := by
    change (x.val 0 + y.val 0) - (x.val 1 + y.val 1) = _
    ring

theorem insufficient : invariant contrast F ∧ invariant contrast L ∧
    ¬∃ c : ℤ, (3:ℤ) • c = 0 ∧ ∀ x : D, contrast x = (K x.val) • c := by
  refine ⟨(fixes _ two_roots.1).mpr (by decide +kernel),
    (fixes _ two_roots.2.1).mpr (by decide +kernel),?_⟩
  rintro ⟨c,h,v⟩
  have a : contrast b1 = -2 := by decide +kernel
  have b : K b1.val = 0 := by decide +kernel
  have q := v b1
  rw [a,b,zero_smul] at q
  norm_num at q

#print axioms universal
#print axioms insufficient
end Return.Grading
