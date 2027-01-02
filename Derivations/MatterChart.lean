module

public import Derivations.MatterCoordinates

@[expose] public section

namespace Physics.MatterAction
open Pairing KernelSymmetry OccupationKernel
open scoped Matrix
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 2048

def pin (s : Site) : Option Site :=
  match s with
  | (_, .inl _) => none
  | (1, .inr (.inl _)) => none
  | (1, .inr (.inr (.inl _))) => none
  | (0, .inr (.inr (.inl r))) => some (dual 2 r)
  | _ => some s

private theorem fixed : ∀ s : Site,
    (kind s = 0 → pin s = none) ∧ (2 ≤ kind s → pin s = some s) := by
  decide +kernel

private theorem link : ∀ s t : Site, kind s = 1 → kind t = 2 →
    weight s = 1 + weight t → pin s = some t := by
  decide +kernel

private theorem classes : ∀ a : Addr,
    (anchor a = none ∧ mark a = 0) ∨ (anchor a = some a ∧ 2 ≤ mark a) ∨
    ∃ l : Fin 5, a = .inr (.inl ((0,2),l)) := by
  decide +kernel

private theorem cross : ∀ i j : Fin 3, i ≠ j → ∀ l : Fin 5,
    occupation (weights i j (.inr (.inl ((0,2),l)))) =
      1 + occupation (weights i j (.inr (.inl ((2,0),l)))) := by
  decide +kernel

noncomputable section

/-- The central coordinate of each component keeps its sign. Each leaf
uses the entry at its unique incident edge, with the original orientation. -/
def alignment (i j : Fin 3) : Addr → ℂ
  | .inl _ => 1
  | .inr r => (index r).elim 1 fun k => orderedForm i j (.inr r) (.inl k) * orientation r

private def center : Addr → Addr
  | .inl k => .inl k
  | .inr r => (index r).elim (.inr r) Sum.inl

variable {i j : Fin 3}

private theorem incident (a b : Addr) (h : skew (1-P) a b ≠ 0) : center a = center b := by
  rcases a with k|r <;> rcases b with l|s <;> simp [skew,rect] at h
  · simp [center,h.1]
  · simp [center,h.1]

private theorem normalized (h : i ≠ j) :
    (∀ a, alignment i j a ^ 2 = 1) ∧
    (∀ a b, orderedForm i j a b = alignment i j a * skew (1-P) a b * alignment i j b) ∧
    ∀ f, orderedForm i j *ᵥ f = 0 ↔ alignment i j * f = keep (alignment i j * f) := by
  obtain ⟨s,sq',e,k,_⟩ := KernelSymmetry.kernel i j h
  have c (a : Addr) : alignment i j a = s a * s (center a) := by
    rcases a with l|r
    · simp [alignment,center,← sq,sq']
    have o : orientation r ^ 2 = 1 := by
      rcases r with ⟨⟨m,n⟩,l⟩|l
      · fin_cases m <;> fin_cases n <;> norm_num [orientation]
      · simp [orientation]
    cases t : index r with
    | none => simp [alignment,center,t,← sq,sq']
    | some l =>
      simp [alignment,center,t,e,skew,rect]
      linear_combination (s (.inr r) * s (.inl l)) * o
  have same : ∀ a b, anchor a = some b → center a = center b := by decide +kernel
  have nz (a : Addr) : s a ≠ 0 := by
    intro z
    simpa [z] using sq' a
  refine ⟨fun a => by rw [c,mul_pow,sq',sq',one_mul],?_,?_⟩
  · intro a b
    rw [e,c,c]
    by_cases z : skew (1-P) a b = 0
    · simp [z]
    rw [incident a b z]
    linear_combination -(s a * skew (1-P) a b * s b) * sq' (center b)
  · intro f
    rw [k,funext_iff,funext_iff]
    apply forall_congr'
    intro a
    cases ha : anchor a with
    | none => simp [keep,ha,c,nz]
    | some b =>
      simp only [keep,Pi.mul_apply,c,ha,Option.elim_some,same a b ha]
      rw [mul_right_comm (s a), mul_right_comm (s b),mul_left_inj' (nz (center b))]

/-- The level and five transported entries fix the coordinates.
The kernel equations certify their relation to the original contraction. -/
structure Chart (i j : Fin 3) where
  place : Addr ≃ Site
  labels : ∀ a, model (place a) = actual i j a
  marked : ∀ a, kind (place a) = mark a
  square : ∀ a, alignment i j a ^ 2 = 1
  form : ∀ a b, orderedForm i j a b = alignment i j a * skew (1-P) a b * alignment i j b
  solves : ∀ f, orderedForm i j *ᵥ f = 0 ↔ alignment i j * f = keep (alignment i j * f)

instance : Subsingleton (Chart i j) where
  allEq := by
    rintro ⟨e,p,_,_,_,_⟩ ⟨v,q,_,_,_,_⟩
    have eq : e = v := Equiv.ext fun a => identifiable ((p a).trans (q a).symm)
    subst v
    rfl

theorem charts (h : i ≠ j) : Nonempty (Chart i j) := by
  obtain ⟨e,m,r⟩ := layout h
  obtain ⟨a,b,c⟩ := normalized h
  exact ⟨e,m,r,a,b,c⟩

def chart (h : i ≠ j) : Chart i j := Classical.choice (charts h)

theorem Chart.weigh (d : Chart i j) (a : Addr) :
    weight (d.place a) = occupation (KernelSymmetry.weights i j a) := by
  rw [← normalize]
  exact congrArg occupation (congrArg Prod.snd (d.labels a))

theorem Chart.pins (d : Chart i j) (h : i ≠ j) (a : Addr) :
    pin (d.place a) = (anchor a).map d.place := by
  rcases classes a with ⟨ha,k⟩|⟨ha,k⟩|⟨l,rfl⟩
  · rw [ha]
    exact (fixed _).1 ((d.marked a).trans k)
  · rw [ha]
    exact (fixed _).2 (by rwa [d.marked])
  · change pin _ = some (d.place (.inr (.inl ((2,0),l))))
    exact link _ _ (d.marked _) (d.marked _) (by rw [d.weigh,d.weigh,cross i j h])

abbrev Vector := Site → ℂ
abbrev Matter := Addr → ℂ

def Chart.encode (d : Chart i j) : Matter ≃ₗ[ℂ] Vector where
  toFun f s := (alignment i j * f) (d.place.symm s)
  invFun x a := alignment i j a * x (d.place a)
  left_inv f := by
    funext a
    simp only [d.place.symm_apply_apply,Pi.mul_apply,← mul_assoc,← sq,d.square,one_mul]
  right_inv x := by
    funext s
    simp only [Pi.mul_apply,d.place.apply_symm_apply,← mul_assoc,← sq,d.square,one_mul]
  map_add' f g := by ext; simp [mul_add]
  map_smul' c f := by ext; simp [mul_left_comm]

def Graph (x : Vector) :=
  (∀ k a, x (vector k a) = 0) ∧ (∀ a, x (dual 1 a) = 0) ∧
  (∀ a, x (fourth 1 a) = 0) ∧ ∀ a, x (fourth 0 a) = x (dual 2 a)

private theorem graph_iff (x : Vector) :
    Graph x ↔ ∀ s, x s = (pin s).elim 0 x := by
  constructor
  · rintro ⟨v,d,f,e⟩ ⟨k,a|a|a|p⟩
    · exact v k a
    · fin_cases k
      · rfl
      · exact d a
      · rfl
    · fin_cases k
      · exact e a
      · exact f a
      · rfl
    · rfl
  · exact fun h => ⟨fun k a => h (vector k a),fun a => h (dual 1 a),
      fun a => h (fourth 1 a),fun a => h (fourth 0 a)⟩

theorem Chart.graph (d : Chart i j) (h : i ≠ j) (f : Matter) :
    orderedForm i j *ᵥ f = 0 ↔ Graph (d.encode f) := by
  rw [d.solves,funext_iff,graph_iff,← d.place.forall_congr_right]
  apply forall_congr'
  intro a
  rw [d.pins h]
  cases e : anchor a <;> simp [keep,e,Chart.encode]

end
end Physics.MatterAction
