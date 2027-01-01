module

public import Physics.Cascade.SignedAction
public import Physics.Cascade.EightLinear

@[expose] public section

namespace Physics.EightBridge
open Physics.TwoClocks Physics.Pairing
set_option maxHeartbeats 16000000

/-- The doubled weight of the matrix unit from mode f of the three to mode a of the five. -/
def mixed (f : Fin 3) (a : Fin 5) : Weight := fun n =>
  if n = a.castAdd 3 then 2 else if n = f.natAdd 5 then -2 else 0

/-- The mode from the complementary three in each clock packet. -/
def slot (i j k : Fin 3) := 2 - ![i,-i-j,j] k

/-- Index of a mode among the five in the ordering of the contraction graph. -/
def address (k : Fin 3) (a : Fin 5) : Fin 5 :=
  if k = 1 then ![2,3,4,1,0] a else ![4,3,2,0,1] a

/-- The occupation-basis sign of an ordered quadratic on unlike bits. -/
def unitSign (a b : Fin 8) : ℤ :=
  if Physics.OccupationSigns.twist a b (fun n => if n = b then 1 else -1) % 2 = 0 then 1 else -1

/-- The same matrix unit in the signed clock presentation. First order the three complementary
modes, then lift the reflection with the Cartan phase. -/
def clockSign (i j k : Fin 3) (a : Fin 5) : ℤ :=
  let x := mixed (slot i j k) a
  let d := unitSign (a.castAdd 3) ((2-k).natAdd 5)
  if Rotation.phase (Rotation.order i j x) % 2 = 0 then d else -d

def column (i j k : Fin 3) (a : Fin 5) : List (Weight × ℤ) :=
  [(transported i j (mixed (slot i j k) a),clockSign i j k a)]

/-- A lowering matrix unit has creation in the later slot, giving a minus
sign in ordered quadratic coordinates. Raising is its transpose. -/
def Intertwines : Prop := ∀ i j : Fin 3, i ≠ j → ∀ k a (r : Fin 4) (down : Bool),
  let p := if down then r.castSucc else r.succ
  let q := if down then r.succ else r.castSucc
  let d := -unitSign (r.castSucc.castAdd 3) (r.succ.castAdd 3)
  Physics.SignedAction.act i j r down (column i j k a) =
    if a = p then (column i j k q).map (fun (y,t) => (y,d*t)) else []

def Incoming : Prop := ∀ i j : Fin 3, i ≠ j → ∀ k a,
    let x := mixed (slot i j k) a
    let y := vertex i j (.inl (k,address k a))
    transported i j x = y ∧ transported i j y = x ∧ y ∈ matter ∧
      TwoClocks.K y = ![-5,1,4] k ∧
      (rootsAt i j y).Nodup ∧ (rootsAt i j y).length = if k = 1 then 2 else 1

open scoped Matrix Kronecker
noncomputable section

/-- Read the weight directly on the mixed block of the current coordinates. -/
def MixedAction : Prop := ∀ f a n,
  let E := EightCurrent.assemble (0,Matrix.single a f 1,0)
  let H : EightCurrent.Eight := Matrix.diagonal fun k => if n = k then 1 else 0
  (2 : ℂ) • (H * E - E * H) = (mixed f a n : ℂ) • E

private theorem mixedAction : MixedAction := by
  intro f a n E H
  have d : ∀ i : Fin 5, ∀ j : Fin 3, i.castAdd 3 ≠ j.natAdd 5 := by decide +kernel
  have u : E = Matrix.single (a.castAdd 3) (f.natAdd 5) 1 := by
    ext i j
    cases i using Fin.addCases (m:=5) (n:=3) <;>
      cases j using Fin.addCases (m:=5) (n:=3) <;>
      simp [E,EightCurrent.assemble,Matrix.single_apply,d,Ne.symm (d _ _),Fin.ext_iff]
  rw [u]
  ext i j
  simp only [H,Matrix.smul_apply,Matrix.sub_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,
    smul_eq_mul]
  by_cases q : a.castAdd 3 = i ∧ f.natAdd 5 = j
  · rcases q with ⟨rfl,rfl⟩
    have := d a f
    rw [Matrix.single_apply_same]
    unfold mixed
    split_ifs <;> norm_num
    grind
  · simp [q]

/-- The signed contraction evaluated on the transported matrix units. -/
def coupling (i j : Fin 3) : Matrix Output Input ℂ := fun r u =>
  let x := mixed (slot i j u.1) u.2
  contraction i j (vertex i j (.inr r)) (transported i j x) * clockSign i j u.1 u.2

private theorem gram (s : SignedContraction) (i j : Fin 3) (h : i ≠ j)
    (e : ∀ k a, transported i j (mixed (slot i j k) a) = vertex i j (.inl (k,address k a))) :
    (coupling i j)ᴴ * coupling i j = Matrix.diagonal fun u : Input =>
      if u.1 = 1 then 2 else 1 := by
  obtain ⟨d,t,f⟩ := s i j h
  let p := fun u : Input => (u.1,address u.1 u.2)
  let σ := fun u : Input => d (.inl (p u)) * (clockSign i j u.1 u.2 : ℂ)
  have ss (u) : σ u ^ 2 = 1 := by
    have k : ∀ i j k a, clockSign i j k a ^ 2 = 1 := by decide +kernel
    unfold σ
    rw [mul_pow,t,one_mul,← Int.cast_pow,k,Int.cast_one]
  let F := extended (1-P)
  have b (r u) : coupling i j r u = d (.inr r) * F r (p u) * σ u := by
    simp only [coupling,e,f,skew,Matrix.fromBlocks_apply₂₁,F,σ,p,mul_assoc]
  have g : Fᴴ*F = Matrix.diagonal fun u : Input => if u.1 = 1 then 2 else 1 := by
    let I₅ := (1 : Matrix (Fin 5) (Fin 5) ℂ)
    have z : Fᴴ*F = (L (1-P) ⊗ₖ I₅)ᴴ * (L (1-P) ⊗ₖ I₅) := by
      ext u v
      rw [Matrix.mul_apply,Fintype.sum_sum_type]
      simp [F,extended,I₅,Matrix.mul_apply]
    have r : (L (1-P))ᴴ * L (1-P) = 1+P := (Physics.Pairing.gram_iff _).mpr (by
      ext a b; fin_cases a <;> fin_cases b <;>
        norm_num [P,Matrix.mul_apply,Fin.sum_univ_three,Matrix.one_apply,Matrix.diagonal])
    rw [z,Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,r,Physics.Pairing.weights]
    unfold I₅
    rw [Matrix.conjTranspose_one,one_mul,← Matrix.diagonal_one,Matrix.diagonal_kronecker_diagonal]
    apply Matrix.diagonal_injective.eq_iff.mpr
    funext u
    rcases u with ⟨k,a⟩
    fin_cases k <;> simp
  have inj : Function.Injective p := by unfold Function.Injective p; decide +kernel
  have real (v : ℂ) (a : v^2 = 1) : star v = v := by
    rcases sq_eq_one_iff.mp a with rfl|rfl <;> simp
  ext u v
  have a : ((coupling i j)ᴴ * coupling i j) u v = σ u * σ v * (Fᴴ * F) (p u) (p v) := by
    rw [Matrix.mul_apply,Matrix.mul_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    simp only [Matrix.conjTranspose_apply,b,star_mul,real _ (ss u),real _ (t (.inr r))]
    linear_combination σ u * σ v * star (F r (p u)) * F r (p v) * t (.inr r)
  rw [a,g]
  by_cases eq : u = v
  · subst v
    simp only [Matrix.diagonal_apply_eq,← sq,ss,one_mul,p]
  · rw [Matrix.diagonal_apply_ne _ (inj.ne eq),Matrix.diagonal_apply_ne _ eq,mul_zero]

end

structure Facts : Prop where
  action : MixedAction
  readings : ∀ f a, let x := mixed f a
    x ∈ quadratic ∧ joint x % 3 = 2 ∧ joint (-x) % 3 = 1 ∧
    TwoClocks.K x = (if a.val < 3 then 0 else -1) ∧
    y6 x = Gauge.hypercharge a ∧ electric x = Gauge.charge a
  distinct : Function.Injective (fun u : Input => mixed u.1 u.2)
  spare : ∀ i j, i ≠ j → Function.Bijective (slot i j)
  visible : ∀ k, Function.Bijective (address k)
  incoming : Incoming
  signed : Intertwines
  gram : ∀ i j, i ≠ j → (coupling i j)ᴴ * coupling i j =
    Matrix.diagonal fun u : Input => if u.1 = 1 then 2 else 1

theorem facts (s : SignedContraction) : Facts := by
  have inc : Incoming := by unfold Incoming; decide +kernel
  constructor
  · exact mixedAction
  · decide +kernel
  · unfold Function.Injective
    decide +kernel
  · have h : ∀ i j : Fin 3, i ≠ j → ∀ a b, slot i j a = slot i j b → a = b := by decide +kernel
    exact fun i j e => _root_.Finite.injective_iff_bijective.mp (fun {_ _} => h i j e _ _)
  · have h : ∀ k a b, address k a = address k b → a = b := by decide +kernel
    exact fun k => _root_.Finite.injective_iff_bijective.mp (fun {_ _} => h k _ _)
  · exact inc
  · unfold Intertwines
    decide +kernel
  · exact fun i j h => gram s i j h fun k a => (inc i j h k a).1

end Physics.EightBridge
