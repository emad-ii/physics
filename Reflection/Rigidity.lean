module

public import Reflection.FiniteChecks

@[expose] public section

/-!
# Rigidity of a signed trilinear form
We work on all ordered triples, allowing unrelated coefficients at the outset.
The finite checks concern only roots, signs, and a decreasing tree. No linear
equation for the unknown form is supplied as a certificate.
-/
namespace SignedWords
set_option maxHeartbeats 1300000
set_option maxRecDepth 4000

def turn (b : Bool) (c : ℂ) : ℂ := if b then -c else c
theorem compose (a b : Bool) (c : ℂ) : turn a (turn b c) = turn (a ^^ b) c := by
  cases a <;> cases b <;> simp [turn]
theorem twice (a : Bool) (c : ℂ) : turn a (turn a c) = c := by
  cases a <;> simp [turn]
theorem scalar (c : ℂ) (b : Bool) (d : ℂ) : c * turn b d = turn b (c*d) := by
  cases b <;> simp [turn]
theorem six_signs (a b c d e f : Bool) : (triple a b c ^^ triple d e f) =
    triple (a ^^ d) (b ^^ e) (c ^^ f) := by
  revert a b c d e f
  decide +kernel

theorem is_key {x y : ℕ} (hx : x ∈ keys) (hy : y ∈ keys) :
    marked (x ^^^ y) = true ↔ x ^^^ y ∈ keys := by
  exact ⟨lookup _ (List.mem_range.mpr (Nat.xor_lt_two_pow (key_small x hx) (key_small y hy))),
    membership _⟩
theorem is_pair {x y : ℕ} :
    (x,y) ∈ pairs ↔ x ∈ keys ∧ y ∈ keys ∧ (x ^^^ y) ∈ keys := by
  constructor
  · intro h
    obtain ⟨a,ha,q⟩ := List.mem_flatMap.mp h
    obtain ⟨b,hb,e⟩ := List.mem_map.mp q
    change (a,b) = (x,y) at e
    cases e
    obtain ⟨m,t⟩ := List.mem_filter.mp hb
    exact ⟨ha,m,(is_key ha m).mp t⟩
  · rintro ⟨hx,hy,hz⟩
    exact List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr
      ⟨y,List.mem_filter.mpr ⟨hy,(is_key hx hy).mpr hz⟩,rfl⟩⟩

theorem bounds (i : ℕ) : i ∈ directions ↔ i < 8 := by
  change i ∈ List.range 8 ↔ _
  exact List.mem_range

abbrev Table := ℕ → ℕ → ℕ → ℂ

def Invariant (T : Table) : Prop :=
  ∀ i ∈ directions, ∀ x ∈ keys, ∀ y ∈ keys, ∀ z ∈ keys,
    T (move i x) (move i y) (move i z) = turn (parity i x y z) (T x y z)

def cubic (x y z : ℕ) : ℂ := if x ^^^ y = z then turn (phase x y) 1 else 0

private theorem square {T : Table} (h : Invariant T)
    {x y z : ℕ} (a : x ∈ keys) (b : y ∈ keys) (c : z ∈ keys)
    (i : ℕ) (hi : i ∈ directions) :
    T x y z = turn (triple (x.testBit i) (y.testBit i) (z.testBit i)) (T x y z) := by
  obtain ⟨px,rx,sx⟩ := action i hi x a
  obtain ⟨py,ry,sy⟩ := action i hi y b
  obtain ⟨pz,rz,sz⟩ := action i hi z c
  have q := h i hi _ px _ py _ pz
  rw [rx,ry,rz,h i hi x a y b z c,compose,Bool.xor_comm] at q
  unfold parity at q
  rwa [six_signs,sx,sy,sz] at q

/-- No support restriction is imposed on T. The squares of the eight
signed turns force the third key from the first two. -/
theorem support {T : Table} (h : Invariant T)
    {x y z : ℕ} (a : x ∈ keys) (b : y ∈ keys) (c : z ∈ keys) (ne : T x y z ≠ 0) :
    x ^^^ y = z := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 8
  · rw [Nat.testBit_xor]
    by_contra bad
    have neg : triple (x.testBit i) (y.testBit i) (z.testBit i) = true := by
      unfold triple
      revert bad
      cases x.testBit i ^^ y.testBit i <;> cases z.testBit i <;> decide
    have t := square h a b c i ((bounds i).mpr hi)
    rw [neg] at t
    change T x y z = -T x y z at t
    apply ne
    linear_combination t / 2
  · have n := Nat.pow_le_pow_right (n:=2) (by decide) (Nat.le_of_not_lt hi)
    rw [Nat.testBit_lt_two_pow ((Nat.xor_lt_two_pow (key_small x a) (key_small y b)).trans_le n),
      Nat.testBit_lt_two_pow ((key_small z c).trans_le n)]

theorem transported {x y : ℕ} (h : (x,y) ∈ pairs) (i : ℕ) (hi : i ∈ directions) :
    (move i x,move i y) ∈ pairs := by
  obtain ⟨a,b,c⟩ := is_pair.mp h
  have p := (action i hi _ c).1
  have e : move i (x ^^^ y) = move i x ^^^ move i y := (angles _ h i hi).1
  rw [e] at p
  exact is_pair.mpr ⟨(action _ hi _ a).1,(action _ hi _ b).1,p⟩

theorem canonical : Invariant cubic := by
  intro i hi x a y b z c
  by_cases e : x ^^^ y = z
  · subst z
    have h := is_pair.mpr ⟨a,b,c⟩
    have v : valid i x y := angles _ h i hi
    simp only [cubic, v.1, ite_true, compose, ← v.2]
    rw [Bool.xor_comm (phase x y)]
    simp
  · have w : move i x ^^^ move i y ≠ move i z := by
      intro w
      have q := (action i hi z c).1
      rw [← w] at q
      have h := is_pair.mpr ⟨(action i hi x a).1,(action i hi y b).1,q⟩
      have a' : valid i (move i x) (move i y) := angles _ h i hi
      have r := a'.1
      rw [w,(action i hi x a).2.1,(action i hi y b).2.1,(action i hi z c).2.1] at r
      exact e r.symm
    simp [cubic,w,e,turn]

def normalized (T : Table) (x y : ℕ) : ℂ := turn (phase x y) (T x y (x ^^^ y))

theorem constant {T : Table} (h : Invariant T) (x y : ℕ) (m : (x,y) ∈ pairs) :
    normalized T x y = normalized T startX startY := by
  suffices goal : ∀ n, ∀ a b, (a,b) ∈ pairs → rank a b = n →
      normalized T a b = normalized T startX startY from goal _ x y m rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rintro a b p rfl
    have e : edge a b := connected _ p
    rcases e with ⟨rfl,rfl⟩|⟨iok,smaller⟩
    · rfl
    · let i := step a b
      have v : valid i a b := angles _ p i iok
      obtain ⟨u,w,s⟩ := is_pair.mp p
      have next := ih _ smaller _ _ (transported p i iok) rfl
      refine Eq.trans ?_ next
      unfold normalized
      rw [← v.1,h i iok a u b w _ s,compose,← v.2]
      rw [Bool.xor_comm (phase a b)]
      simp

def Coefficients (T : Table) (c : ℂ) : Prop :=
  ∀ x ∈ keys, ∀ y ∈ keys, ∀ z ∈ keys, T x y z = c * cubic x y z

theorem unique (T : Table) : Invariant T ↔ ∃! c : ℂ, Coefficients T c := by
  constructor
  · intro h
    refine ⟨normalized T startX startY, ?_, ?_⟩
    · intro x a y b z d
      by_cases e : x ^^^ y = z
      · subst z
        rw [← constant h x y (is_pair.mpr ⟨a,b,d⟩)]
        simp only [normalized,cubic,ite_true,scalar,mul_one,twice]
      · have q : T x y z = 0 := by by_contra bad; exact e (support h a b d bad)
        simp [q,cubic,e]
    · intro c g
      have r := g _ seed.1 _ seed.2.1 _ seed.2.2
      simp only [normalized,r,cubic,ite_true,scalar,mul_one,twice]
  · rintro ⟨c,g,_⟩ i hi x a y b z d
    rw [g _ (action _ hi _ a).1 _ (action _ hi _ b).1 _ (action _ hi _ d).1,
      canonical i hi x a y b z d,g x a y b z d,scalar]

#print axioms unique
end SignedWords
