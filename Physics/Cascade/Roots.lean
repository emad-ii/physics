module

public import Physics.Cascade.Pairing

@[expose] public section

/-! ## Equivalence of the clock and occupation presentations -/
namespace Physics.Rotation
noncomputable section
open TwoClocks
open Pairing (exchange six y6)
set_option maxHeartbeats 1200000

def axis (j : Fin 3) : Weight := six (j.castAdd 3) - six (j.natAdd 3)
def height (x : Weight) (j : Fin 3) := (∑ i, x i * axis j i) / 4

/-- The middle reflection transports the two charges. -/
def transportedY (x : Weight) := y6 x + 6 * height x 1
def transportedQ (x : Weight) := electric x + 3 * height x 1

def clockGrade : Set Weight := {x | x ∈ shell ∧ K x % 3 = 1}
def wordGrade : Set Weight := {x | x ∈ shell ∧ TwoClocks.joint x % 3 = 2}

private theorem integral : ∀ x ∈ shell, ∀ j, 4 * height x j = ∑ i, x i * axis j i := by
  decide +kernel

private theorem add {x : Weight} (hx : x ∈ shell) (y : Weight) :
    exchange (x+y) = exchange x + exchange y := by
  have h (j : Fin 3) : height (x+y) j = height x j + height y j := by
    unfold height
    simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]
    have := integral x hx j
    omega
  funext i
  change x i + y i - ∑ j, height (x+y) j * axis j i =
    x i - (∑ j, height x j * axis j i) + (y i - ∑ j, height y j * axis j i)
  simp only [h,add_mul,Finset.sum_add_distrib]
  ring

structure Facts : Prop where
  roots : Set.BijOn exchange {x | x ∈ shell} {x | x ∈ shell}
  grades : Set.BijOn exchange clockGrade wordGrade
  count : clockGrade.ncard = 81 ∧ wordGrade.ncard = 81
  weights : ∀ x ∈ shell, let y := exchange x
    y 0-y 1 = x 0-x 1 ∧ y 1-y 2 = x 1-x 2 ∧ y 3-y 4 = x 3-x 4 ∧
    y6 y = transportedY x ∧ electric y = transportedQ x ∧
    Grade.omega3 ^ electric y = Grade.omega3 ^ electric x
  sums : ∀ x ∈ shell, ∀ y ∈ shell, ∀ z ∈ shell,
    (x+y=z ↔ exchange x+exchange y=exchange z) ∧
    (x+y+z=0 ↔ exchange x+exchange y+exchange z=0)

theorem facts (c : Statement) (p : Pairing.Restriction) (g : Grade.Facts) : Facts := by
  have mem {x : Weight} (h : x ∈ shell) : exchange x ∈ shell := by
    obtain ⟨l,n,_⟩ := p.rotation x h
    exact (c.roots _).mpr ⟨l,n⟩
  have inv {x : Weight} (h : x ∈ shell) : exchange (exchange x) = x :=
    (p.rotation x h).2.2.1
  have inj {x y : Weight} (h : x ∈ shell) (k : y ∈ shell) (e : exchange x = exchange y) : x = y :=
    (inv h).symm.trans ((congrArg exchange e).trans (inv k))
  have bij : Set.BijOn exchange clockGrade wordGrade := by
    refine ⟨?_,fun _ h _ k => inj h.1 k.1,?_⟩
    · intro x h
      refine ⟨mem h.1,?_⟩
      have q := (p.rotation (exchange x) (mem h.1)).2.2.2.2.1
      rw [inv h.1] at q
      have := h.2
      omega
    · intro y h
      refine ⟨exchange y,⟨mem h.1,?_⟩,inv h.1⟩
      have q := (p.rotation y h.1).2.2.2.2.1
      have := h.2
      omega
  refine ⟨⟨fun _ h => mem h, fun _ h _ k => inj h k,fun x h => ⟨exchange x,mem h,inv h⟩⟩,
    bij,?_,?_,?_⟩
  · have e : clockGrade = ((shell.filter fun x => K x % 3 == 1).toFinset : Set Weight) := by
      ext x
      simp [clockGrade]
    rw [← bij.ncard_eq, and_self, e, Set.ncard_coe_finset,
      List.toFinset_card_of_nodup (c.distinct.filter _)]
    decide +kernel
  · have w : ∀ x ∈ shell, let y := exchange x
        y 0-y 1 = x 0-x 1 ∧ y 1-y 2 = x 1-x 2 ∧ y 3-y 4 = x 3-x 4 ∧
        y6 y = transportedY x ∧ electric y = transportedQ x := by decide +kernel
    intro x hx
    obtain ⟨a,b,d,e,f⟩ := w x hx
    refine ⟨a,b,d,e,f,?_⟩
    have nz : Grade.omega3 ≠ 0 := by
      intro h
      have := g.root.1
      rw [h,zero_pow (by decide)] at this
      exact zero_ne_one this
    rw [f,transportedQ,zpow_add₀ nz,zpow_mul,show Grade.omega3^(3:ℤ) = 1 by exact g.root.1,
      one_zpow,mul_one]
  · intro x hx y hy z hz
    have back (a b d : Weight) (ha : a ∈ shell) (hb : b ∈ shell) :
        (a+b=d → exchange a+exchange b=exchange d) ∧
        (a+b+d=0 → exchange a+exchange b+exchange d=0) := by
      constructor
      · rintro rfl; exact (add ha b).symm
      · intro h
        rw [add_assoc,← add hb,← add ha,← add_assoc,h]
        funext i
        simp [exchange]
    obtain ⟨l,r⟩ := back x y z hx hy
    obtain ⟨s,t⟩ := back (exchange x) (exchange y) (exchange z) (mem hx) (mem hy)
    rw [inv hx,inv hy,inv hz] at s t
    exact ⟨⟨l,s⟩,⟨r,t⟩⟩

end
end Physics.Rotation

namespace Physics.Rotation
noncomputable section
open TwoClocks
open Pairing (exchange)
set_option maxHeartbeats 3600000

/-- Four times the coordinates in a simple-root basis of the doubled lattice. -/
def raw (x : Weight) : Weight :=
  let t := ∑ i, x i
  ![4*x 5-t, 2*x 0+6*x 5-t, 8*x 5-t, 10*x 5-2*(x 2+x 3+x 4+x 6+x 7),
    8*x 5-2*(x 3+x 4+x 6+x 7),6*x 5-2*(x 4+x 6+x 7),
    4*x 5-2*(x 6+x 7),2*(x 5-x 6)]
def coord (x : Weight) : Weight := fun i => raw x i / 4

/-- Unit diagonal and the strictly lower triangular part of the Cartan matrix. -/
def cocycle (x y : Weight) : ℤ :=
  x 0*y 0+x 1*y 1+x 2*(y 2-y 0)+x 3*(y 3-y 1-y 2)+x 4*(y 4-y 3)+
    x 5*(y 5-y 4)+x 6*(y 6-y 5)+x 7*(y 7-y 6)

def changeBasis (x : Weight) : Weight :=
  let p := x 0-x 2+x 7
  let q := -x 2+x 4-x 7
  let r := -x 0+x 6
  ![x 0+p+q,x 1+2*p+q-r,x 2+3*p+2*q-r,x 3+4*p+2*q-2*r,
    x 4+3*p+q-2*r,x 5+2*p+q-2*r,x 6+p+q-2*r,x 7+q-r]

/-- The three root heights times the successive signs. -/
def twist (x y : Weight) : ℤ :=
  (x 0-x 2+x 7)*(2*y 0+2*y 1+y 2-y 3-y 4-y 5-y 6) +
  (-x 2+x 4-x 7)*(y 1+y 2-y 3-2*y 7) +
  (-x 0+x 6)*(-6*y 0-y 1+6*y 2-2*y 4+y 6-2*y 7)

def phase (x : Weight) := twist (coord x) (coord x)
def sign (x y : Weight) := cocycle (coord x) (coord y)

/-- Signs are exponents of −1. The square is the weak centre. -/
structure Lift : Prop where
  square : ∀ x ∈ shell, (phase x + phase (exchange x)) % 2 = ((x 3-x 4)/2) % 2
  bracket : ∀ x ∈ shell, ∀ y ∈ shell,
    (phase (x+y) + sign x y) % 2 =
      (phase x + phase y + sign (exchange x) (exchange y)) % 2
  cubic : ∀ x ∈ shell, ∀ y ∈ shell, ∀ z ∈ shell, x+y+z = 0 →
    (phase x + phase y + phase z + sign (exchange x) (exchange y)) % 2 = sign x y % 2

theorem coords (x : Weight) (hx : x ∈ shell) (y : Weight) :
    coord (x+y) = coord x + coord y := by
  have cert : ∀ z ∈ shell, ∀ i, 4 * coord z i = raw z i := by decide +kernel
  funext i
  have e : raw (x+y) i = raw x i + raw y i := by
    fin_cases i <;> simp [raw,Finset.sum_add_distrib] <;> ring
  change raw (x+y) i / 4 = coord x i + raw y i / 4
  have := cert x hx i
  omega

theorem lift : Lift := by
  have cert : ∀ x ∈ shell, ∀ i, coord (exchange x) i = changeBasis (coord x) i := by decide +kernel
  have rot (x : Weight) (hx : x ∈ shell) : coord (exchange x) = changeBasis (coord x) :=
    funext fun i => cert x hx i
  have b (x : Weight) (hx : x ∈ shell) (y : Weight) (hy : y ∈ shell) :
      phase (x+y) + sign x y =
      phase x + phase y + sign (exchange x) (exchange y) + 2*twist (coord x) (coord y) := by
    unfold phase sign
    rw [coords x hx,rot x hx,rot y hy]
    generalize coord x = u
    generalize coord y = v
    simp [cocycle,twist,changeBasis]
    ring
  constructor
  · decide +kernel
  · intro x hx y hy
    have := b x hx y hy
    omega
  · intro x hx y hy z hz e
    have t : phase (x+y) = phase z := by
      have eq : coord (x+y) = -coord z := by
        rw [coords x hx]
        apply eq_neg_of_add_eq_zero_left
        rw [add_assoc,← coords y hy,← coords x hx,← add_assoc,e]
        funext i
        fin_cases i <;> simp [coord,raw]
      unfold phase
      rw [eq]
      simp [twist]
      ring
    have := b x hx y hy
    omega
end
end Physics.Rotation

/-! ## The root pairing in the 15 + 45 + 21 coordinates

Of the three complementary modes, i and j match the two nonzero neutral rows.
In the target basis these are numbered zero and two, respectively. -/
namespace Physics.Pairing
open TwoClocks
open scoped Matrix
noncomputable section
set_option maxHeartbeats 8000000

def matter := shell.filter fun x => TwoClocks.K x % 3 == 1
def hit (a i : Fin 3) (x : Weight) := (∑ m, partner a i x m ^ 2) == 8
/-- The K=1 members with only the second partner, both partners,
or only the first partner, respectively. -/
def centers (i j k : Fin 3) := matter.filter fun x =>
  TwoClocks.K x == 1 && hit 0 i x == (k != 0) && hit 2 j x == (k != 2)
def lone (i j : Fin 3) := matter.filter fun x => !(hit 0 i x || hit 2 j x)

/-- Assign the three incoming frequencies and the output slots
of the alternating contraction to distinct roots. -/
def vertex (i j : Fin 3) (u : Addr) : Weight :=
  let c (k : Fin 3) (l : Fin 5) := (centers i j k).getD l.val 0
  let q (n : ℕ) := (lone i j).getD n 0
  match u with
  | .inl (k,l) => ![partner 2 j (c 0 l), c 1 l, partner 0 i (c 2 l)] k
  | .inr (.inl ((r,f),l)) =>
    !![q l.val,q (5+l.val),partner 2 j (c 1 l);
       c 2 l,q (10+l.val),c 0 l;
       partner 0 i (c 1 l),q (15+l.val),q (20+l.val)] r f
  | .inr (.inr l) => q (25+l.val)

def index : Output → Option Input
  | .inl ((r,f),l) => !![none,none,some (1,l);some (2,l),none,some (0,l);
                         some (1,l),none,none] r f
  | .inr _ => none

def indices : List Addr :=
  let p := (List.finRange 3).flatMap fun r => (List.finRange 5).map fun l => (r,l)
  p.map Sum.inl ++
   ((List.finRange 3).flatMap fun f => p.map fun x => Sum.inr (Sum.inl ((x.1,f),x.2))) ++
   (List.finRange 21).map fun l => Sum.inr (Sum.inr l)

/-- Distinct integer labels certify distinct roots. -/
def hash (x : Weight) : ℤ := ∑ m, (x m + 2) * 5^m.val

private theorem census : ∀ i j : Fin 3, i ≠ j →
    matter.length = 81 ∧ (centers i j 0).length = 5 ∧ (centers i j 1).length = 5 ∧
    (centers i j 2).length = 5 ∧ (lone i j).length = 46 ∧
    (indices.map (hash ∘ vertex i j)).Nodup ∧
    ∀ u ∈ indices, let x := vertex i j u
      Lattice x ∧ (∑ m, x m ^ 2) = 8 ∧ TwoClocks.K x % 3 = 1 := by
  unfold TwoClocks.Lattice
  decide +kernel

def leaves (k : Fin 3) (l : Fin 5) : List Output :=
  ![[.inl ((1,2),l)], [.inl ((2,0),l),.inl ((0,2),l)], [.inl ((1,0),l)]] k

def neighbors : Addr → List Addr
  | .inl (k,l) => (leaves k l).map Sum.inr
  | .inr r => (index r).toList.map Sum.inl

def rootsAt (i j : Fin 3) (x : Weight) :=
  (if hit 0 i x then [partner 0 i x] else []) ++
  (if hit 2 j x then [partner 2 j x] else [])

private theorem links : ∀ i j : Fin 3, i ≠ j → ∀ u ∈ indices,
    rootsAt i j (vertex i j u) = (neighbors u).map (vertex i j) := by decide +kernel

theorem all_indices (u : Addr) : u ∈ indices := by
  rcases u with (⟨k,l⟩|⟨⟨r,f⟩,l⟩|l) <;> simp [indices]

/-- Ten isolated edges and five stars with two leaves. Each output has at
most one neighbor by construction. The other 46 vertices are isolated. -/
private theorem components :
    (indices.filter fun u => u.isLeft && (neighbors u).length == 1).length = 10 ∧
    (indices.filter fun u => u.isLeft && (neighbors u).length == 2).length = 5 ∧
    (indices.filter fun u => (neighbors u).isEmpty).length = 46 := by decide +kernel

private theorem labeling (turns : TwoClocks.Statement) (i j : Fin 3) (h : i ≠ j) :
    (indices.map (vertex i j)).Perm matter := by
  obtain ⟨e,_,_,_,_,q,t⟩ := census i j h
  rw [← List.map_map] at q
  apply List.Subperm.perm_of_length_le
  · apply (List.Nodup.of_map hash q).subperm
    intro x hx
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    obtain ⟨l,b,k⟩ := t u hu
    exact List.mem_filter.mpr ⟨(turns.roots _).mpr ⟨l,b⟩,beq_iff_eq.mpr k⟩
  rw [List.length_map,e]
  decide +kernel

private theorem locate (i j : Fin 3) (h : i ≠ j) (u v : Addr) :
    vertex i j v ∈ rootsAt i j (vertex i j u) ↔ v ∈ neighbors u := by
  have d := (census i j h).2.2.2.2.2.1
  have e : Function.Injective (vertex i j) := by
    intro x y a
    exact List.inj_on_of_nodup_map d (all_indices x) (all_indices y) (congrArg hash a)
  rw [links i j h u (all_indices u),List.mem_map_of_injective e]

def orientation : Output → ℂ
  | .inl ((r,f),_) => !![1,1,(-1:ℂ);-1,1,1;1,1,1] r f
  | .inr _ => 1
theorem rect (r : Output) (k : Input) :
    extended (1-P) r k = if index r = some k then orientation r else 0 := by
  rcases r with ⟨⟨a,b⟩,l⟩|l
  · rcases k with ⟨k,t⟩
    fin_cases a <;> fin_cases b <;> fin_cases k <;>
      norm_num [extended,Matrix.kroneckerMap_apply,Matrix.kronecker_apply,L,Matrix.mul_apply,
        Fin.sum_univ_three,index,orientation,alt,P,Matrix.one_apply]
  · simp [extended,index]

private theorem root_sum (i j : Fin 3) (x y : Weight) (n : (∑ m, y m ^ 2) = 8) :
    y ∈ rootsAt i j x ↔ root 0 i + x + y = 0 ∨ root 2 j + x + y = 0 := by
  have one (a l : Fin 3) : y ∈ (if hit a l x then [partner a l x] else []) ↔
      root a l + x + y = 0 := by
    rw [add_comm _ y,← eq_neg_iff_add_eq_zero]
    change _ ↔ y = partner a l x
    by_cases e : y = partner a l x
    · have t : hit a l x = true := by simp [hit,← e,n]
      simp [t,e]
    · split <;> simp [e]
  rw [rootsAt,List.mem_append,one,one]

/-- Every alternating form with signed units on the two root sums and
zero elsewhere is a diagonal sign congruence of the skew form. -/
private theorem signed (turns : TwoClocks.Statement) (i j : Fin 3) (h : i ≠ j) (B : Weight → Weight → ℂ)
    (sk : ∀ x y, B x y = - B y x)
    (support : ∀ x ∈ matter, ∀ y ∈ matter,
      if root 0 i + x + y = 0 ∨ root 2 j + x + y = 0 then B x y = 1 ∨ B x y = -1 else B x y = 0) :
    ∃ d : Addr → ℂ, (∀ u, d u ^ 2 = 1) ∧ ∀ u v,
      B (vertex i j u) (vertex i j v) = d u * skew (1-P) u v * d v := by
  classical
  have shape (u v : Addr) :
      if v ∈ neighbors u then B (vertex i j u) (vertex i j v) = 1 ∨ B (vertex i j u) (vertex i j v) = -1
      else B (vertex i j u) (vertex i j v) = 0 := by
    have mem (a : Addr) : vertex i j a ∈ matter := by
      obtain ⟨t,n,k⟩ := (census i j h).2.2.2.2.2.2 a (all_indices a)
      exact List.mem_filter.mpr ⟨(turns.roots _).mpr ⟨t,n⟩,beq_iff_eq.mpr k⟩
    have m := ((turns.roots _).mp (List.mem_filter.mp (mem v)).1).2
    simpa only [← root_sum i j _ _ m,locate i j h u v] using support _ (mem u) _ (mem v)
  have o (r : Output) : orientation r ^ 2 = 1 := by
    rcases r with ⟨⟨a,b⟩,l⟩|l
    · fin_cases a <;> fin_cases b <;> norm_num [orientation]
    · simp [orientation]
  let t (r : Output) (k : Input) := B (vertex i j (.inr r)) (vertex i j (.inl k))
  let z (r : Output) := match index r with | none => (1:ℂ) | some k => t r k * orientation r
  have a (r : Output) (k : Input) :
      if index r = some k then t r k = 1 ∨ t r k = -1 else t r k = 0 := by
    have m := shape (.inr r) (.inl k)
    cases e : index r <;> simpa [neighbors,e,t,eq_comm] using m
  have eq (r : Output) (k : Input) : t r k = z r * extended (1-P) r k := by
    rw [rect]
    split
    · next u => simp [z,u,mul_assoc,← sq,o]
    · next u => rw [mul_zero]; simpa [u] using a r k
  refine ⟨Sum.elim (fun _ => 1) z,?_,?_⟩
  · rintro (k|r)
    · simp
    simp only [Sum.elim_inr,z]
    split
    · simp
    · next k e =>
      have f := a r k
      rw [ite_eq_left e] at f
      rw [mul_pow,o]
      rcases f with f|f <;> simp [f]
  rintro (k|r) (l|s)
  · simpa [neighbors,skew] using shape (.inl k) (.inl l)
  · rw [sk]
    simpa [skew,t,mul_comm] using congrArg Neg.neg (eq s k)
  · simpa [skew,t] using eq r l
  · simpa [neighbors,skew] using shape (.inr r) (.inr s)


/-- Two colour differences, weak difference and integral hypercharge. -/
abbrev Label := (ℤ × ℤ × ℤ) × ℤ
def label (x : Weight) : Label := (simpleWeights x,y6 x)
def five (r : Fin 5) : Weight := fun k => if k.val = r.val then 2 else 0

/-- Λ²5, the dual five and two singlets. -/
def generation : List Label :=
  let f := List.finRange 5
  let ten := f.flatMap fun i => ((f.filter (i < ·)).map fun j => label (five i + five j))
  ten ++ (f.map fun i => label (-five i)) ++ [0,0]

/-- Each isolated root gives one kernel direction. Each two-edge component
gives one more, because its two leaves have the same transported weight. -/
def Residual : Prop := ∀ i j : Fin 3, i ≠ j →
  let R := transported i j
  let time := fun x => TwoClocks.K x + TwoClocks.K (R x)
  let middle := centers i j 1
  (∀ x ∈ middle, let a := partner 0 i x; let b := partner 2 j x
    label (R a) = label (R b) ∧ time a = time b ∧ time x + time a = 0) ∧
  let reps := lone i j ++ middle.map (partner 0 i)
  (reps.map fun x => label (R x)).Perm (generation ++ generation ++ generation)

theorem residual : Residual := by
  unfold Residual
  decide +kernel

structure GraphFacts : Prop where
  weights : Residual
  labeling : ∀ i j : Fin 3, i ≠ j → (indices.map (vertex i j)).Perm matter
  links : ∀ i j : Fin 3, i ≠ j → ∀ u,
    rootsAt i j (vertex i j u) = (neighbors u).map (vertex i j)
  components :
    (indices.filter fun u => u.isLeft && (neighbors u).length == 1).length = 10 ∧
    (indices.filter fun u => u.isLeft && (neighbors u).length == 2).length = 5 ∧
    (indices.filter fun u => (neighbors u).isEmpty).length = 46
  signed : ∀ i j : Fin 3, i ≠ j → ∀ B : Weight → Weight → ℂ,
    (∀ x y, B x y = - B y x) →
    (∀ x ∈ matter, ∀ y ∈ matter,
      if root 0 i + x + y = 0 ∨ root 2 j + x + y = 0 then B x y = 1 ∨ B x y = -1 else B x y = 0) →
    ∃ d : Addr → ℂ, (∀ u, d u ^ 2 = 1) ∧ ∀ u v,
      B (vertex i j u) (vertex i j v) = d u * skew (1-P) u v * d v

theorem graphFacts (turns : TwoClocks.Statement) : GraphFacts :=
  ⟨residual,labeling turns,fun i j h u => links i j h u (all_indices u),components,signed turns⟩

end
end Physics.Pairing

namespace Physics.Rotation
noncomputable section
open TwoClocks Pairing
set_option maxHeartbeats 5200000

/-- Put the three complementary modes in matching order before evaluating the Cartan signs. -/
def perm (i j : Fin 3) : Fin 8 → Fin 8 :=
  let b := fun k : Fin 3 => (2-k).natAdd 5
  ![0,1,2,3,4,b j,b (-i-j),b i]
def order (i j : Fin 3) (x : Weight) : Weight := x ∘ perm i j

def Matchings : Prop := ∀ i j : Fin 3, i ≠ j → ∀ x ∈ shell,
  let R := transported i j
  let a := order i j
  let f := phase ∘ a
  let c := fun u v => sign (a u) (a v)
  a x ∈ shell ∧ R (R x) = x ∧ R x ∈ shell ∧ a (R x) = exchange (a x) ∧
  TwoClocks.K (R x) % 3 = (-TwoClocks.joint x) % 3 ∧
  y6 (R x) = y6 x + 6 * ((∑ k, x k * root 1 (-i-j) k)/4) ∧
  electric (R x) % 3 = electric x % 3 ∧
  (f x + f (R x)) % 2 = ((x 3-x 4)/2) % 2 ∧
  ∀ y ∈ shell, (f (x+y) + c x y) % 2 = (f x + f y + c (R x) (R y)) % 2 ∧
    ∀ z ∈ shell, x+y+z=0 → (f x + f y + f z + c (R x) (R y)) % 2 = c x y % 2

theorem matchings (s : TwoClocks.Statement) (p : Restriction) (t : Lift) (hyp : Facts) : Matchings := by
  have cert : ∀ i j : Fin 3, i ≠ j →
      (∀ x y, perm i j x = perm i j y → x = y) ∧
      ∀ m k, order i j (root (![0,1,2] m) (![i,-i-j,j] m)) k = axis m k := by decide +kernel
  intro i j h x hx R a f c
  let e := Equiv.ofBijective _ (_root_.Finite.injective_iff_bijective.mp
    (show Function.Injective (perm i j) from fun _ _ eq => (cert i j h).1 _ _ eq))
  have vis (u : Weight) (k : Fin 5) : a u (k.castAdd 3) = u (k.castAdd 3) := by
    fin_cases k <;> rfl
  have charge (u : Weight) : y6 (a u) = y6 u ∧ electric (a u) = electric u := by
    simp only [y6,electric,vis,and_self]
  have back (u v : Weight) (eq : a u = a v) : u = v :=
    funext fun k => by obtain ⟨n,rfl⟩ := e.surjective k; exact congrFun eq n
  have mem (w : Weight) : a w ∈ shell ↔ w ∈ shell := by
    rw [s.roots,s.roots]
    have l : TwoClocks.Lattice (a w) ↔ TwoClocks.Lattice w := by
      change ((∀ n, w (e n) % 2 = w 0 % 2) ∧ (∑ n, w (e n)) % 4 = 0) ↔ _
      rw [e.sum_comp]
      exact and_congr (e.surjective.forall (p:=fun n => w n % 2 = w 0 % 2)).symm Iff.rfl
    have sq : (∑ k, a w k ^ 2) = ∑ k, w k ^ 2 := e.sum_comp (fun k => w k ^ 2)
    rw [l,sq]
  have id3 (m : Fin 3) : ![0,1,2] m = m := by fin_cases m <;> rfl
  have r (m : Fin 3) : a (root m (![i,-i-j,j] m)) = axis m := by
    simpa only [id3] using funext ((cert i j h).2 m)
  have dot (w : Weight) (m : Fin 3) : (∑ k, a w k * axis m k) =
      ∑ k, w k * root m (![i,-i-j,j] m) k := by
    rw [← r]
    exact e.sum_comp (fun k => w k * root m (![i,-i-j,j] m) k)
  have swap (w : Weight) : a (R w) = exchange (a w) := by
    funext n
    change w (e n) - ∑ m, _ = a w n - ∑ m, ((∑ k, a w k * axis m k)/4)*axis m n
    congr 1
    apply Finset.sum_congr rfl
    intro m _
    rw [dot,← r]
    rfl
  have grade (w : Weight) : TwoClocks.K (a w) = TwoClocks.K w ∧
      TwoClocks.joint (a w) = TwoClocks.joint w := by
    have z : (∑ k, a w k) = ∑ k, w k := e.sum_comp w
    have v : a w 5 + a w 6 + a w 7 = w 5 + w 6 + w 7 := by
      simp only [Fin.sum_univ_succ] at z
      change w 0 + (w 1 + (w 2 + (w 3 + (w 4 + (a w 5 + (a w 6 + (a w 7 + 0))))))) = w 0 + (w 1 + (w 2 + (w 3 + (w 4 + (w 5 + (w 6 + (w 7 + 0))))))) at z
      omega
    simp only [TwoClocks.K,TwoClocks.joint,high,low]
    change (5*(w 0+w 1+w 2+a w 5+a w 6+a w 7)+3*(w 3+w 4))/4 = _ ∧
      (a w 5+a w 6+a w 7+3*(w 0%2))/2 = _
    omega
  have mx := (mem x).mpr hx
  obtain ⟨l,n,b,_,k,q⟩ := p.rotation _ mx
  have m : R x ∈ shell := (mem _).mp (by rw [swap];exact (s.roots _).mpr ⟨l,n⟩)
  rw [← swap,(grade _).1,(grade _).2] at k
  rw [← swap,(charge _).2,(charge _).2] at q
  refine ⟨mx,back _ _ (by rw [swap,swap,b]),m,swap x,by omega,?_,q,?_,?_⟩
  · have y : y6 (exchange (a x)) = y6 (a x)+6*height (a x) 1 := by
      obtain ⟨_,_,_,g,_,_⟩ := hyp.weights _ mx
      exact g
    rw [← swap,(charge _).1,(charge _).1,height,dot] at y
    exact y
  · change (phase (a x) + phase (a (R x))) % 2 = _
    rw [swap x]
    exact t.square _ mx
  · intro y hy
    dsimp only [c,f,Function.comp_apply]
    have add (u v : Weight) : a (u+v) = a u+a v := rfl
    rw [add,swap x,swap y]
    refine ⟨t.bracket _ mx _ ((mem y).mpr hy),?_⟩
    intro z hz d
    apply t.cubic _ mx _ ((mem y).mpr hy) _ ((mem z).mpr hz)
    rw [← add,← add,d]
    funext r
    fin_cases r <;> rfl

end
end Physics.Rotation

namespace Physics.Rotation
open TwoClocks
set_option maxHeartbeats 6000000

/-- The three cyclic orders of a root sum have the same Cartan sign.
Reversing two entries negates the coefficient. -/
def Alternates : Prop := ∀ x ∈ shell, ∀ y ∈ shell, ∀ z ∈ shell, x+y+z=0 →
  sign x y = sign y z ∧ sign x y + sign y x = -1

theorem alternates : Alternates := by
  have diag : ∀ x ∈ shell, sign x x = 1 := by decide +kernel
  intro x hx y hy z hz e
  have f : coord z = -(coord x + coord y) := by
    apply eq_neg_of_add_eq_zero_left
    rw [add_comm, add_assoc, ← coords y hy, ← coords x hx, ← add_assoc, e]
    funext i
    fin_cases i <;> simp [coord,raw]
  have a := diag x hx
  have b := diag y hy
  have c := diag z hz
  unfold sign at *
  rw [f] at c ⊢
  have cb (a b : Weight) :
      cocycle (-(a+b)) (-(a+b)) = cocycle a a + cocycle b b + cocycle a b + cocycle b a ∧
      cocycle b (-(a+b)) = -(cocycle b a + cocycle b b) := by
    constructor <;> simp [cocycle] <;> ring
  obtain ⟨u,v⟩ := cb (coord x) (coord y)
  rw [u] at c
  rw [v]
  omega
end Physics.Rotation

namespace Physics.Pairing
noncomputable section
open TwoClocks Rotation
set_option maxHeartbeats 4800000

def contraction (i j : Fin 3) (x y : Weight) : ℂ := by
  classical
  exact if x ∈ matter ∧ y ∈ matter ∧ (root 0 i + x + y = 0 ∨ root 2 j + x + y = 0)
    then (if Rotation.sign (order i j x) (order i j y) % 2 = 0 then 1 else -1) else 0

def SignedContraction : Prop := ∀ i j : Fin 3, i ≠ j →
  ∃ d : Addr → ℂ, (∀ u, d u ^ 2 = 1) ∧ ∀ u v,
    contraction i j (vertex i j u) (vertex i j v) = d u * skew (1-P) u v * d v

theorem actual (a : Rotation.Alternates) (t : Rotation.Matchings) (g : GraphFacts) :
    SignedContraction := by
  classical
  have rs : ∀ t k : Fin 3, root t k ∈ shell := by decide +kernel
  intro i j h
  apply g.signed i j h (contraction i j)
  · intro x y
    have eq (r : Weight) : r+y+x=r+x+y := add_right_comm r y x
    unfold contraction
    simp only [eq,and_left_comm (a := y ∈ matter) (b := x ∈ matter)]
    split
    · next m =>
      have mem (z) (hz : z ∈ shell) : order i j z ∈ shell := (t i j h z hz).1
      have pair (r) (hr : r ∈ shell) (e : r+x+y=0) :=
        (a _ (mem x (List.mem_filter.mp m.1).1) _ (mem y (List.mem_filter.mp m.2.1).1)
          _ (mem r hr) (by
            rw [add_comm _ (order i j r), ← add_assoc]
            exact congrArg (order i j) e)).2
      have f := m.2.2.elim (pair _ (rs 0 i)) (pair _ (rs 2 j))
      split <;> split <;> norm_num
      all_goals omega
    · simp
  · intro x hx y hy
    simp only [contraction, hx, hy, true_and]
    split
    case isFalse => rfl
    split <;> simp
end
end Physics.Pairing

/-! ## The four signed cubic channels -/
namespace Physics.Cubic
noncomputable section
open TwoClocks
set_option maxHeartbeats 6500000

/-- The clock orders the three entries. A records zero weak weight. -/
def freq (i : Fin 3) : ℤ := ![-5,1,4] i
def level (i : Fin 3) := Pairing.matter.filter fun x => K x == freq i
def A (x : Weight) := x 3 == x 4

/-- With the first two roots given, the third has to be their negative sum. -/
def partners (i : Fin 3) (x : Weight) :=
  (level (i+1)).filter fun y => (∑ m, (x m + y m)^2) == 8

abbrev Type3 := Bool × Bool × Bool
def kind (i : Fin 3) (x y z : Weight) : Type3 :=
  ![(A x,A y,A z),(A z,A x,A y),(A y,A z,A x)] i

def row (i : Fin 3) (x : Weight) :=
  (partners i x).map fun y => kind i x y (-(x+y))

def aaa : Type3 := (true,true,true)
def mixed (i : Fin 3) : Type3 := (i == 0,i == 1,i == 2)

/-- Read every incident edge in clock order, independent of the chosen leg. -/
def Rows : Prop := ∀ i, ∀ x ∈ level i, (row i x).Perm
  (if A x then List.replicate 6 aaa ++ List.replicate 4 (mixed i)
   else List.replicate 5 (mixed (i+1)) ++ List.replicate 5 (mixed (i+2)))

private theorem rows : Rows := by
  unfold Rows
  decide +kernel

def census := (level 0).flatMap (row 0)
private theorem totals :
    census.length = 270 ∧ census.count aaa = 90 ∧ ∀ i, census.count (mixed i) = 60 := by decide +kernel


def degree (w : Type3 → ℂ) (i : Fin 3) (x : Weight) :=
  ((partners i x).map fun y =>
    ‖(if Rotation.sign x y % 2 = 0 then (1:ℂ) else -1) * w (kind i x y (-(x+y)))‖^2).sum

private theorem complete (s : Statement) (i : Fin 3) (x : Weight) (hx : x ∈ level i) (y : Weight) :
    y ∈ partners i x ↔ y ∈ level (i+1) ∧ -(x+y) ∈ level (i+2) := by
  have mem (j : Fin 3) (z : Weight) : z ∈ level j ↔ z ∈ shell ∧ K z = freq j := by
    have f : freq j % 3 = 1 := by fin_cases j <;> decide
    simp only [level,Pairing.matter,List.mem_filter,beq_iff_eq]
    exact ⟨fun a => ⟨a.1.1,a.2⟩,fun a => ⟨⟨a.1,by rw [a.2,f]⟩,a.2⟩⟩
  rw [partners,List.mem_filter,beq_iff_eq,mem _ (-(x+y))]
  have eq : ∑ m, (x m + y m)^2 = ∑ m, (-(x+y)) m ^ 2 := by
    simp only [Pi.neg_apply,Pi.add_apply,neg_sq]
  constructor
  · rintro ⟨hy,n⟩
    obtain ⟨a,b⟩ := (mem _ _).mp hx
    obtain ⟨c,d⟩ := (mem _ _).mp hy
    have u := ((s.roots _).mp a).1
    have v := ((s.roots _).mp c).1
    have e : Lattice (-(x+y)) := by
      constructor
      · intro j
        simp only [Pi.neg_apply,Pi.add_apply]
        have := u.1 j
        have := v.1 j
        omega
      · simp only [Pi.neg_apply,Pi.add_apply,Finset.sum_neg_distrib,Finset.sum_add_distrib]
        have := u.2
        have := v.2
        omega
    have g := (s.conserved _ _ _ u v e (add_neg_cancel _)).1
    have f : freq i + freq (i+1) + freq (i+2) = 0 := by fin_cases i <;> decide
    exact ⟨hy,(s.roots _).mpr ⟨e,eq.symm.trans n⟩,by omega⟩
  · exact fun h => ⟨h.1,eq.trans ((s.roots _).mp h.2.1).2⟩

private theorem flat (r : Rows) (live : ∀ i b, ∃ x ∈ level i, A x = b) (w : Type3 → ℂ) (m : ℝ) :
    (∀ i, ∀ x ∈ level i, degree w i x = m) ↔
      (∀ i, ‖w (mixed i)‖ = ‖w aaa‖) ∧ m = 10 * ‖w aaa‖^2 := by
  let f (j : Type3) := ‖w j‖^2
  have val (i) (x) (hx : x ∈ level i) :
      degree w i x = if A x then 6*f aaa + 4*f (mixed i)
        else 5*f (mixed (i+1)) + 5*f (mixed (i+2)) := by
    have a : degree w i x = ((row i x).map f).sum := by
      simp only [degree,row,List.map_map]
      congr 1
      apply List.map_congr_left
      intro y _
      dsimp [Function.comp,f]
      split <;> simp
    rw [a,((r i x hx).map f).sum_eq]
    split <;> simp <;> ring
  constructor
  · intro h
    have e (i) : 6*f aaa + 4*f (mixed i) = m := by
      obtain ⟨x,hx,t⟩ := live i true
      simpa only [val i x hx,t,ite_true] using h i x hx
    obtain ⟨x,hx,t⟩ := live 0 false
    have u := h 0 x hx
    rw [val 0 x hx,t,ite_eq_right (by decide : ¬false = true)] at u
    have d : m = 10 * f aaa := by linarith [e (0+1),e (0+2)]
    refine ⟨fun i => ?_,d⟩
    have eq : f (mixed i) = f aaa := by linarith [e i]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp eq
  · rintro ⟨h,rfl⟩ i x hx
    rw [val i x hx]
    simp only [f,h]
    split <;> ring

structure Facts : Prop where
  split : ∀ i, (level i).length = 27 ∧ ((level i).filter A).length = 15
  complete : ∀ i, ∀ x ∈ level i, ∀ y, y ∈ partners i x ↔
    y ∈ level (i+1) ∧ -(x+y) ∈ level (i+2)
  rows : Rows
  counts : census.length = 270 ∧ census.count aaa = 90 ∧ ∀ i, census.count (mixed i) = 60
  equal : ∀ w : Type3 → ℂ, ∀ m : ℝ, (∀ i, ∀ x ∈ level i, degree w i x = m) ↔
    (∀ i, ‖w (mixed i)‖ = ‖w aaa‖) ∧ m = 10 * ‖w aaa‖^2

theorem facts (s : Statement) : Facts :=
  ⟨by decide +kernel,complete s,rows,totals,flat rows (by decide +kernel)⟩

end
end Physics.Cubic

namespace Physics.Pairing
noncomputable section
open TwoClocks Equilibrium.Anomaly
set_option maxHeartbeats 16000000

def labels (i j : Fin 3) (xs : List Weight) := xs.map (label ∘ transported i j)
def rest (i j : Fin 3) := lone i j ++ (centers i j 1).map (partner 0 i)
def paired (i j : Fin 3) := centers i j 0 ++ centers i j 1 ++ centers i j 2

private theorem splitLabels : ∀ i j : Fin 3, i ≠ j →
    let p := labels i j (paired i j)
    p.length = 15 ∧ (labels i j matter).Perm (labels i j (rest i j) ++ p ++ p.map Neg.neg) := by
  decide +kernel


abbrev Direction := ℂ × ℂ × ℂ × ℂ
def value (X : Direction) (a : Label) :=
  X.1*a.1.1 + X.2.1*a.1.2.1 + X.2.2.1*a.1.2.2 + X.2.2.2*a.2

def cartan (A : List Label) (X : Direction) : Matrix (Fin A.length) (Fin A.length) ℂ :=
  Matrix.diagonal fun i => value X (A.get i)

private theorem linear (X : Direction) (a : Label) : value X (-a) = -value X a := by
  simp [value]
  ring

private theorem oddTrace (i j : Fin 3) (h : i ≠ j) (f : Label → ℂ) (hf : ∀ a, f (-a) = - f a) :
    ((labels i j matter).map f).sum = ((labels i j (rest i j)).map f).sum := by
  rw [((splitLabels i j h).2.map f).sum_eq]
  have neg (A : List Label) : ((A.map Neg.neg).map f).sum = -(A.map f).sum := by
    induction A with
    | nil => simp
    | cons a A e => simp only [List.map_cons,List.sum_cons,e,hf,neg_add]
  rw [List.map_append,List.map_append,List.sum_append,List.sum_append,neg,add_assoc,add_neg_cancel,add_zero]

private theorem listSum (A : List Label) (f : Label → ℂ) :
    ∑ i, f (A.get i) = (A.map f).sum := by
  exact (Fin.sum_ofFn (f ∘ A.get)).symm.trans (by rw [← List.map_ofFn,List.ofFn_get])

private theorem triple (A : List Label) (X Y Z : Direction) :
    cubicTrace (cartan A X) (cartan A Y) (cartan A Z) =
      (A.map fun a => value X a * value Y a * value Z a).sum := by
  unfold cubicTrace cartan
  rw [Matrix.mul_add,Matrix.trace_add]
  simp only [Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal]
  rw [← listSum,← Finset.sum_add_distrib,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem cancellation (X Y Z : Direction) :
    (generation.map (value X)).sum = 0 ∧
    (generation.map fun a => value X a * value Y a * value Z a).sum = 0 := by
  have g : generation = [((0,1,0),-4),((1,-1,0),-4),((1,0,1),1),((1,0,-1),1),
    ((-1,0,0),-4),((-1,1,1),1),((-1,1,-1),1),((0,-1,1),1),((0,-1,-1),1),((0,0,0),6),
    ((-1,0,0),2),((1,-1,0),2),((0,1,0),2),((0,0,-1),-3),((0,0,1),-3),0,0] := by decide +kernel
  rw [g]
  norm_num [value]
  constructor <;> ring


/-- Anomaly cancellation on the matter charges: for each i ≠ j the labels split into 15 opposite
pairs and a rest, and on the full list and on the rest the trace and all cubic traces of the
diagonal colour, weak and hypercharge generators vanish. -/
def Anomaly : Prop := ∀ i j : Fin 3, i ≠ j →
    let all := labels i j matter
    let left := labels i j (rest i j)
    let p := labels i j (paired i j)
    p.length = 15 ∧ all.Perm (left ++ p ++ p.map Neg.neg) ∧
    (∀ f : Label → ℂ, (∀ a, f (-a) = -f a) → (all.map f).sum = (left.map f).sum) ∧
    ∀ X : Direction, ∀ A ∈ [all,left], (cartan A X).trace = 0 ∧ Decouples 4 (cartan A) X

theorem anomaly (h : Residual) : Anomaly := by
  intro i j ne all left p
  have rep : left.Perm (generation ++ generation ++ generation) := (h i j ne).2
  refine ⟨(splitLabels i j ne).1,(splitLabels i j ne).2,oddTrace i j ne,?_⟩
  intro X A ha
  have zero (f : Label → ℂ) (hf : ∀ a, f (-a) = -f a) (eq : (generation.map f).sum = 0) :
      (A.map f).sum = 0 := by
    have k : (left.map f).sum = 0 := by
      rw [(rep.map f).sum_eq]
      simp only [List.map_append,List.sum_append,eq,add_zero]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl
    · exact (oddTrace i j ne _ hf).trans k
    · exact k
  constructor
  · rw [cartan,Matrix.trace_diagonal,listSum A (value X)]
    exact zero _ (linear X) (cancellation X X X).1
  rw [at_four]
  intro Y Z
  rw [triple]
  exact zero _ (fun a => by simp only [linear]; ring) (cancellation X Y Z).2

end
end Physics.Pairing
