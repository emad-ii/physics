module

public import Physics.Inference.Patterns
public import Physics.Frame.Pairing

@[expose] public section

namespace Dynamics.OneStructure
abbrev Index (d : ℕ) := Fin (d+3)
abbrev M (d : ℕ) := Matrix (Index d) (Index d) ℝ
end Dynamics.OneStructure

section
namespace Dynamics.Opening
noncomputable section
open FieldTheory.Foundation
open scoped BigOperators Matrix

variable {d : ℕ}
local notation "I" => Fin (d+3)
local notation "V" => (I → ℝ)
local notation "Mat" => Matrix I I ℝ

/-- The sign of answer i in pattern f is 1 for yes and −1 for no. The function `reading` averages
products of two such signs over all answer patterns. -/
def sign (f : I → Bool) (i : I) : ℝ := if f i then 1 else -1

def toggle {n : ℕ} (i : Fin n) (f : Fin n → Bool) : Fin n → Bool :=
  fun k => if k = i then !(f k) else f k

def toggleAt (i : I) : Equiv.Perm (I → Bool) :=
  let inv : Function.Involutive (toggle i) := by
    intro f
    funext j
    by_cases h : j = i <;> simp [toggle, h]
  ⟨toggle i, toggle i, inv, inv⟩

def reading (i j : I) : ℝ :=
  (∑ f : I → Bool, sign f i * sign f j) / (Fintype.card (I → Bool) : ℝ)

theorem reading_delta (i j : I) : reading i j = if i = j then 1 else 0 := by
  unfold reading
  by_cases e : i = j
  · subst j
    have sq (f : I → Bool) : sign f i * sign f i = 1 := by
      unfold sign
      split <;> norm_num
    simp [sq]
  · have flip (f : I → Bool) :
        sign (toggleAt i f) i * sign (toggleAt i f) j = -(sign f i * sign f j) := by
      change sign (toggle i f) i * sign (toggle i f) j = _
      cases h : f i <;> cases k : f j <;> simp [sign, toggle, Ne.symm e, h, k]
    have sum := Equiv.sum_comp (toggleAt i) (fun f => sign f i * sign f j)
    simp only [flip, Finset.sum_neg_distrib] at sum
    have zero : (∑ f : I → Bool, sign f i * sign f j) = 0 := by linarith
    rw [zero, zero_div, ite_eq_right e]

end
end Dynamics.Opening
end

section
namespace AtTheRecord

def Complete {X G : Type} (q : X → G) (T : X → X) : Prop :=
  ∀ x y, Iff (Exists fun z => And (Eq (q z) (q x)) (Eq z y)) (Or (Eq y x) (Eq y (T x)))

theorem agree {X G : Type} {q : X → G} {F K : X → X}
    (hf : Complete q F) (hk : Complete q K) (x : X) : Eq (F x) (K x) :=
  Or.elim ((hk x (F x)).mp ((hf x (F x)).mpr (Or.inr (Eq.refl _))))
    (fun e => Or.elim ((hf x (K x)).mp ((hk x (K x)).mpr (Or.inr (Eq.refl _))))
      (fun h => Eq.trans e (Eq.symm h)) (fun h => Eq.symm h))
    (fun e => e)

end AtTheRecord

namespace Compatibility
open AtTheRecord FieldTheory.Foundation
open scoped Matrix BigOperators
noncomputable section
variable {d : ℕ}
local notation "I" => Fin (d + 3)
local notation "V" => (I → ℝ)
local notation "M" => Matrix I I ℝ

def contrast (x : V) (i j : I) := x i - x j
/-- The second moment of the signed probes over all patterns of yes/no answers. -/
def power (x : V) := ∑ i, ∑ j, x i * x j * Dynamics.Opening.reading i j

theorem power_eq (x : V) : power x = euclidean x x := by
  simp [power, Dynamics.Opening.reading_delta, euclidean, mul_ite]

def observe (x : V) := (contrast x, power x)

/-- The record of x has exactly the completions x and theta x. -/
theorem record_iff (x y : V) :
    observe y = observe x ↔ y = x ∨ y = theta x := by
  constructor
  · intro h
    obtain ⟨hc,he⟩ := Prod.mk.inj h
    let t := y 0 - x 0
    have shift (i : I) : y i = x i + t := by
      have hi := congrFun (congrFun hc i) 0
      change y i - y 0 = x i - x 0 at hi
      dsimp [t]
      linarith
    have squares (i : I) : y i * y i = x i * x i + (2*t)*x i + t*t := by
      rw [shift i]
      ring
    change power y = power x at he
    rw [power_eq,power_eq] at he
    change (∑ i, y i * y i) = ∑ i, x i * x i at he
    simp only [squares, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at he
    have hz : t * (2 * (∑ i, x i) + ((d+3 : ℕ) : ℝ)*t) = 0 := by linarith
    rcases mul_eq_zero.mp hz with h0 | ht
    · exact .inl (funext fun i => by rw [shift i,h0,add_zero])
    · have neg : t = -(2 * mean x) := by
        have hn : ((d+3 : ℕ) : ℝ) ≠ 0 := by positivity
        unfold mean
        field_simp
        linarith
      right
      funext i
      rw [shift i,neg,theta,sub_eq_add_neg]
  · rintro (rfl | rfl)
    · rfl
    · apply Prod.ext
      · change contrast (theta x) = contrast x
        funext i j
        unfold contrast theta
        ring
      · change power (theta x) = power x
        rw [power_eq,power_eq,theta_isometry]

theorem completeTheta : Complete observe (theta (m:=d)) := by
  intro x y
  rw [← record_iff]
  constructor
  · rintro ⟨z,hz,h⟩
    exact (congrArg observe h.symm).trans hz
  · exact fun h => ⟨y,h,rfl⟩

/-- F ranges over all maps from V to V, with no linearity or continuity assumed. The reflection
theta is the only one for which, at every x, the points with the same value of observe as x are
exactly x and F x. -/
theorem unique_companion (F : V → V) :
    Complete observe F ↔ F = theta := by
  exact ⟨fun hf => funext (agree hf completeTheta),fun h => h.symm ▸ completeTheta⟩

/-- The first matrix has entries `reading i j`. Multiplication by the second sends x to its partner.
The points with the same `observe` value as x are exactly x and that partner. The theorem
`same_start` identifies `first` with the predicate `readings` in Configuration.lean. -/
def first (p : M × M) : Prop :=
  (∀ i j, p.1 i j = Dynamics.Opening.reading i j) ∧
  Complete observe (fun x => p.2 *ᵥ x)

theorem matrix_iff (T : M) :
    Complete observe (fun x => T *ᵥ x) ↔ T = thetaMatrix := by
  rw [unique_companion]
  constructor
  · intro h
    ext i j
    have col := congrFun ((congrFun h (Pi.single j 1)).trans
      (thetaMatrix_action (Pi.single j 1)).symm) i
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using col
  · rintro rfl
    exact funext thetaMatrix_action

theorem first_iff (p : M × M) : first p ↔ p = (1,thetaMatrix) := by
  have gram : (∀ i j, p.1 i j = Dynamics.Opening.reading i j) ↔ p.1 = 1 := by
    constructor
    · intro e
      ext i j
      rw [e i j,Dynamics.Opening.reading_delta,Matrix.one_apply]
    · intro e i j
      rw [e,Matrix.one_apply,Dynamics.Opening.reading_delta]
  rw [first,gram,matrix_iff,Prod.ext_iff]

end
end Compatibility
end

section
namespace BinaryComparison
open FieldTheory.Foundation AtTheRecord Compatibility
open scoped Matrix BigOperators
noncomputable section

variable {d : ℕ}
local notation "I" => Fin (d + 3)
local notation "V" => (I → ℝ)
local notation "M" => Matrix I I ℝ

def label (i : I) : V := fun j => if j = i then 1 else 0

/-- The table. Only addition, multiplication and normalized counting. -/
def score (z : V) (i : I) : ℝ :=
  (∑ f : I → Bool, ((∑ j, z j * Dynamics.Opening.sign f j) - Dynamics.Opening.sign f i)^2) /
    (Fintype.card (I → Bool) : ℝ)

/-- Center the argument at the average label. -/
def profile (x : V) : V :=
  score (fun j => x j + 1 / ((d + 3 : ℕ) : ℝ))

/-- R ranges over all functions on coordinate displacements. -/
def Fits (R : V → ℝ) : Prop :=
  ∀ z i, R (z - label i) = score z i

/-- B is symmetric, additive in its first argument, and its diagonal fits the score table.
Positivity, scalar linearity and continuity are not assumed. -/
def Represents (B : V → V → ℝ) : Prop :=
  (∀ x y, B x y = B y x) ∧ (∀ x y z, B (x + y) z = B x z + B y z) ∧
    Fits (fun x => B x x)

def matchesTable (p : M × M) : Prop :=
  (∃ B : V → V → ℝ, Represents B ∧ ∀ i j, p.1 i j = B (label i) (label j)) ∧
    Complete profile (fun x => p.2 *ᵥ x)

theorem square_average (x : V) :
    (∑ f : I → Bool, (∑ i, x i * Dynamics.Opening.sign f i)^2) /
      (Fintype.card (I → Bool) : ℝ) = power x := by
  have expand (f : I → Bool) :
      (∑ i, x i * Dynamics.Opening.sign f i)^2 =
        ∑ i, ∑ j, x i * x j * (Dynamics.Opening.sign f i * Dynamics.Opening.sign f j) := by
    rw [pow_two, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  simp only [expand]
  rw [Finset.sum_comm, Finset.sum_div]
  unfold power
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum, mul_div_assoc]
  rfl

theorem score_eq (z : V) (i : I) :
    score z i = euclidean (z - label i) (z - label i) := by
  have row (f : I → Bool) :
      (∑ j, (z - label i) j * Dynamics.Opening.sign f j) =
        (∑ j, z j * Dynamics.Opening.sign f j) - Dynamics.Opening.sign f i := by
    simp [label, sub_mul, Finset.sum_sub_distrib, ite_mul]
  rw [← power_eq, ← square_average]
  simp only [row, score]

private theorem fits_iff (R : V → ℝ) :
    Fits R ↔ R = fun x => euclidean x x := by
  constructor
  · intro h
    funext x
    have a := h (x + label 0) 0
    rwa [score_eq, add_sub_cancel_right] at a
  · rintro rfl z i
    exact (score_eq z i).symm

private theorem represents_iff (B : V → V → ℝ) :
    Represents B ↔ B = euclidean := by
  constructor
  · rintro ⟨sym, add, fit⟩
    have q (x : V) : B x x = euclidean x x := congrFun ((fits_iff _).mp fit) x
    funext x y
    have z := q (x+y)
    rw [add x y, sym x (x+y), sym y (x+y), add x y x, add x y y, sym y x, q x, q y] at z
    have plus : euclidean (x+y) (x+y) =
        euclidean x x + euclidean y y + 2 * euclidean x y := by
      have term (i : I) : (x+y) i * (x+y) i =
          x i * x i + y i * y i + 2 * (x i * y i) := by
        simp only [Pi.add_apply]
        ring
      simp only [euclidean, term, Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith
  · rintro rfl
    exact ⟨fun x y => by simp [euclidean, mul_comm],
      fun x y z => by simp [euclidean, add_mul, Finset.sum_add_distrib],
      (fits_iff _).mpr rfl⟩

private theorem strict (x : V) (hx : x ≠ 0) : 0 < euclidean x x := by
  have ex : ∃ i, x i ≠ 0 := by
    by_contra! allzero
    exact hx (funext allzero)
  obtain ⟨i, hi⟩ := ex
  exact Finset.sum_pos' (fun j _ => mul_self_nonneg (x j))
    ⟨i, Finset.mem_univ _, by simpa only [sq] using sq_pos_of_ne_zero hi⟩

private theorem expanded (z : V) (i : I) :
    score z i = euclidean z z + 1 - 2 * z i := by
  have term (j : I) :
      (z - label i) j * (z - label i) j =
        z j * z j + (if j = i then 1 - 2*z j else 0) := by
    simp only [Pi.sub_apply, label]
    split <;> ring
  rw [score_eq]
  simp only [euclidean, term, Finset.sum_add_distrib]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  ring

private theorem profile_eq (x : V) (i : I) :
    profile x i = power x + (1 - 1 / ((d+3 : ℕ) : ℝ)) - 2 * (x i - mean x) := by
  have term (j : I) (c : ℝ) :
      (x j + c) * (x j + c) = x j * x j + (2*c)*x j + c*c := by ring
  have hn : ((d+3 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [profile, expanded, power_eq]
  simp only [euclidean, term, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mean]
  field_simp
  ring

private theorem same_centres (x y : V) (h : contrast y = contrast x) (i : I) :
    y i - mean y = x i - mean x := by
  have e : (∑ j, (y i - y j)) = ∑ j, (x i - x j) :=
    Finset.sum_congr rfl (fun j _ => congrFun (congrFun h i) j)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at e
  have hn : ((d+3 : ℕ) : ℝ) ≠ 0 := by positivity
  unfold mean
  field_simp
  linarith

private theorem same_info (x y : V) :
    profile y = profile x ↔ observe y = observe x := by
  constructor
  · intro h
    have a (i : I) := congrFun h i
    simp only [profile_eq] at a
    have hc : contrast y = contrast x := by
      funext i j
      unfold contrast
      linarith [a i, a j]
    exact Prod.ext hc (show power y = power x by linarith [a 0, same_centres x y hc 0])
  · intro h
    obtain ⟨hc, hp⟩ := Prod.mk.inj h
    funext i
    rw [profile_eq, profile_eq, same_centres x y hc i, hp]

private theorem same_maps (F : V → V) :
    Complete profile F ↔ Complete observe F := by
  unfold Complete
  simp only [same_info]

private theorem same_matrices (p : M × M) :
    matchesTable p ↔ Compatibility.first p := by
  have entry (i j : I) : euclidean (label i) (label j) = Dynamics.Opening.reading i j := by
    rw [Dynamics.Opening.reading_delta]
    simp [euclidean, label]
    by_cases h : i = j
    · subst j
      rfl
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h]
  unfold matchesTable Compatibility.first
  refine and_congr ?_ (same_maps _)
  constructor
  · rintro ⟨B, hB, he⟩ i j
    rw [he i j, (represents_iff B).mp hB, entry]
  · intro he
    exact ⟨euclidean, (represents_iff _).mpr rfl, fun i j => (he i j).trans (entry i j).symm⟩

theorem determination :
    {p : (V → ℝ) × (V → V → ℝ) × (V → V) |
      Fits p.1 ∧ Represents p.2.1 ∧ Complete profile p.2.2} =
      {((fun x => euclidean x x), euclidean, theta)} ∧
    (∀ x : V, x ≠ 0 → 0 < euclidean x x) ∧
    (∀ x y : V, profile y = profile x ↔ observe y = observe x) ∧
    (∀ p : M × M, matchesTable p ↔ Compatibility.first p) := by
  refine ⟨?_, strict, same_info, same_matrices⟩
  ext ⟨R,B,F⟩
  change (Fits R ∧ Represents B ∧ Complete profile F) ↔
    (R,B,F) = ((fun x => euclidean x x), euclidean, theta)
  rw [fits_iff, represents_iff, same_maps, unique_companion, Prod.mk.injEq, Prod.mk.injEq]

end
end BinaryComparison
end

section
namespace InferenceOpening
noncomputable section
open FieldTheory.Foundation AtTheRecord
open scoped Matrix BigOperators

variable {S : Type*} (valid : S → Prop) (entails : S → S → Prop)

/-- Vary all sound yes/no questions and all input pairs. A yes certifies a consistent inference. A
no says only that this particular question does not hold at the pair. -/
def attainable {n : ℕ} (f : Fin n → Bool) : Prop :=
  ∃ (a b : S) (T : Fin n → S → S → Prop),
    (∀ i x y, T i x y → valid x ∧ entails x y) ∧
    (∀ i, f i = true ↔ T i a b)

/-- One consistent inference suffices for every finite pattern of yes/no answers, even on a
singleton carrier. Conversely any yes answer to a sound question gives a consistent inference. -/
private theorem support :
    (∀ n (f : Fin n → Bool), attainable valid entails f) ↔ MU valid entails :=
  ⟨fun all =>
    Exists.elim (all 1 (fun _ => true)) fun a h₁ =>
    Exists.elim h₁ fun b h₂ => Exists.elim h₂ fun _T h =>
      let i : Fin 1 := ⟨0,Nat.zero_lt_succ 0⟩
      ⟨a,b,h.1 i a b ((h.2 i).mp rfl)⟩,
   fun mu _n f =>
    Exists.elim mu fun a h₁ => Exists.elim h₁ fun b h =>
      ⟨a,b,fun i x y => f i = true ∧ valid x ∧ entails x y,
        fun _ _ _ t => t.2, fun _ => ⟨fun eq => ⟨eq,h⟩,fun t => t.1⟩⟩⟩

/-- Every pattern of yes and no that can occur, counted once. No measure on the questions. -/
def patterns (n : ℕ) : Finset (Fin n → Bool) := by
  classical
  exact Finset.univ.filter (attainable valid entails)

private theorem occurs {n : ℕ} (f : Fin n → Bool) :
    f ∈ patterns valid entails n ↔ attainable valid entails f := by
  classical
  simp [patterns]

variable {d : ℕ}
local notation "I" => Fin (d + 3)
local notation "V" => (I → ℝ)
local notation "Mtx" => Matrix I I ℝ
open Dynamics.Opening (sign)
open BinaryComparison (label)

def score (A : Finset (I → Bool)) (z : V) (i : I) : ℝ :=
  (∑ f ∈ A, ((∑ j, z j * sign f j) - sign f i)^2) / (A.card : ℝ)

def profile (A : Finset (I → Bool)) (x : V) : V :=
  score A (fun i => x i + 1 / ((d+3 : ℕ) : ℝ))

def matchesScores (A : Finset (I → Bool)) (p : Mtx × Mtx) : Prop :=
  (∃ B : V → V → ℝ,
    ((∀ x y, B x y = B y x) ∧ (∀ x y z, B (x+y) z = B x z + B y z) ∧
      (∀ z i, B (z - label i) (z - label i) = score A z i)) ∧
    ∀ i j, p.1 i j = B (label i) (label j)) ∧
  Complete (profile A) (fun x => p.2 *ᵥ x)

/-- Without a consistent inference every answer is no. At least three distinct points then give the
same profile, even for an empty system. -/
private theorem collapsed (none : ¬ MU valid entails) (i j : I) :
    profile (patterns valid entails (d+3)) (label i) =
      profile (patterns valid entails (d+3)) (label j) := by
  funext k
  unfold profile score
  congr 1
  apply Finset.sum_congr rfl
  intro f hf
  obtain ⟨a,b,T,sound,bits⟩ := (occurs valid entails f).mp hf
  have neg (l : I) : sign f l = -1 := by
    have no : ¬ f l = true := fun h => none ⟨a,b,sound l a b ((bits l).mp h)⟩
    exact ite_eq_right no
  simp only [neg, add_mul, Finset.sum_add_distrib]
  simp [label]

private theorem distinct {i j : I} (ne : i ≠ j) : label i ≠ label j := by
  intro h
  have at_i := congrFun h i
  simp [label,ne] at at_i

private theorem impossible (none : ¬ MU valid entails) (p : Mtx × Mtx) :
    ¬ matchesScores (patterns valid entails (d+3)) p := by
  intro ok
  let a : I := ⟨0,by omega⟩
  let b : I := ⟨1,by omega⟩
  let c : I := ⟨2,by omega⟩
  have eq (i : I) (ne : i ≠ a) : label i = p.2 *ᵥ label a :=
    ((ok.2 (label a) (label i)).mp
       ⟨label i,collapsed valid entails none i a,rfl⟩).resolve_left (distinct ne)
  have ba : b ≠ a := fun h => Nat.noConfusion (congrArg Fin.val h)
  have ca : c ≠ a := fun h => Nat.noConfusion (congrArg Fin.val h)
  have bc : b ≠ c := fun h => Nat.noConfusion (Nat.succ.inj (congrArg Fin.val h : 1 = 2))
  exact distinct bc ((eq b ba).trans (eq c ca).symm)

/-- Comparison before the dimension is determined, for every matrix pair. -/
theorem entry (p : Mtx × Mtx) :
    matchesScores (patterns valid entails (d+3)) p ↔
      MU valid entails ∧ Compatibility.first p := by
  by_cases h : MU valid entails
  · have all : patterns valid entails (d+3) = Finset.univ :=
      Finset.eq_univ_of_forall fun f =>
        (occurs valid entails f).mpr ((support valid entails).mpr h _ f)
    rw [all, and_iff_right h]
    exact (BinaryComparison.determination (d := d)).2.2.2 p
  · exact ⟨fun hp => False.elim (impossible valid entails h p hp),fun e => False.elim (h e.1)⟩

end
end InferenceOpening
end

namespace Equilibrium.Context
open Foundation.Root Dynamics.OneStructure
universe u v
variable {L : Type u} {G : Type v} (S : Consequence L G)

theorem bridge_mu : FieldTheory.Foundation.MU (premise S) (step S) ↔ S.MU := by
  constructor
  · rintro ⟨x,y,h⟩
    exact ⟨(x.1,y.2),h⟩
  · rintro ⟨x,h⟩
    exact ⟨x,x,h⟩

theorem bridge_flags {n} (f : Fin n → Bool) :
    InferenceOpening.attainable (premise S) (step S) f ↔ Attainable S f := by
  constructor
  · rintro ⟨x,y,T,ok,bits⟩
    exact ⟨x.1,y.2,fun i a b => T i (a,x.2) (y.1,b),
      fun i a b h => ok i (a,x.2) (y.1,b) h,bits⟩
  · rintro ⟨g,c,T,ok,bits⟩
    exact ⟨(g,c),(g,c),fun i x y => T i x.1 y.2,
      fun i x y h => ok i x.1 y.2 h,bits⟩

theorem bridge_patterns (n : ℕ) :
    patterns S n = InferenceOpening.patterns (premise S) (step S) n := by
  classical
  ext f
  simp only [patterns,InferenceOpening.patterns,Finset.mem_filter,bridge_flags]

theorem scored (d : ℕ) (p : M d × M d) :
    InferenceOpening.matchesScores (patterns S (d+3)) p ↔
      S.MU ∧ p = (1,FieldTheory.Foundation.thetaMatrix) := by
  rw [bridge_patterns,InferenceOpening.entry,bridge_mu,Compatibility.first_iff]

end Equilibrium.Context
