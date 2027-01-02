module

public import Solution
public import Mathlib.Tactic.NoncommRing
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

namespace Physics.VacuumBell
open FieldTheory.Vacuum FieldTheory.Vacuum.WeylOccupation FieldTheory.Vacuum.WeylBasis
open ComplexOrder
noncomputable section
local notation "A" => FieldAlgebra
universe u v w

/-! The CHSH value of four modes of the Weyl vacuum.

Each setting is an even observable of two mixed modes. Settings on opposite
wings commute. All outcomes contribute to the expectation. The same four
settings work in the vacuum of every public model at every positive scale. -/

def t : ℂ := ↑(Real.sqrt 2 / 2)
private theorem tt : t * t = 1/2 := by
  unfold t
  rw [← Complex.ofReal_mul]
  have h : (Real.sqrt 2 / 2)*(Real.sqrt 2 / 2) = 1/2 := by
    nlinarith [Real.sq_sqrt (show (2:ℝ) ≥ 0 by norm_num)]
  rw [h]; norm_num
private theorem ts : star t = t := by simp [t]
private theorem half (x : A) : (1/2 : ℂ) • (x + x) = x := by
  rw [← two_smul ℂ,smul_smul]
  norm_num

private structure Osc (a : A) : Prop where
  nil : a * a = 0
  swap : a * star a + star a * a = 1

private structure Apart (a b : A) : Prop where
  plain : a * b + b * a = 0
  mixed : a * star b + star b * a = 0

variable {a b c d : A}
private theorem Apart.rev (h : Apart a b) : Apart b a :=
  ⟨(add_comm ..).trans h.plain, by simpa using congrArg star h.mixed⟩
private theorem Apart.adj (h : Apart a b) : Apart (star a) b :=
  ⟨(add_comm ..).trans h.rev.mixed, by simpa using congrArg star h.rev.plain⟩

def plus (a b : A) : A := t • (a+b)
def minus (a b : A) : A := t • (a-b)

private theorem Apart.add (h : Apart a b) (k : Apart a c) : Apart a (plus b c) := by
  constructor
  · simp only [plus,mul_smul_comm,smul_mul_assoc,← smul_add]
    rw [show a*(b+c)+(b+c)*a = (a*b+b*a)+(a*c+c*a) by noncomm_ring,h.plain,k.plain]
    simp
  · simp only [plus,star_smul,ts,star_add,mul_smul_comm,smul_mul_assoc,← smul_add]
    rw [show a*(star b+star c)+(star b+star c)*a =
      (a*star b+star b*a)+(a*star c+star c*a) by noncomm_ring,h.mixed,k.mixed]
    simp

private theorem negApart (h : Apart a b) : Apart a (-b) :=
  ⟨by simp [← neg_add,h.plain],by simp [← neg_add,h.mixed]⟩
private theorem negOsc (h : Osc a) : Osc (-a) :=
  ⟨by simp [h.nil],by simp [h.swap]⟩
private theorem subeq (a b : A) : minus a b = plus a (-b) := by simp [minus,plus,sub_eq_add_neg]

private theorem combine (h : Osc a) (g : Osc b) (k : Apart a b) : Osc (plus a b) := by
  constructor
  · simp only [plus,smul_mul_assoc,mul_smul_comm]
    rw [show (a+b)*(a+b) = a*a+b*b+(a*b+b*a) by noncomm_ring,h.nil,g.nil,k.plain]; simp
  · simp only [plus,star_smul,ts,star_add,smul_mul_assoc,mul_smul_comm,smul_smul,tt,← smul_add]
    rw [show (a+b)*(star a+star b)+(star a+star b)*(a+b) =
      (a*star a+star a*a)+(b*star b+star b*b)+(a*star b+star b*a)+
      (b*star a+star a*b) by noncomm_ring,h.swap,g.swap,k.mixed,k.rev.mixed,add_zero,add_zero,half]

private theorem splitApart (h : Osc a) (g : Osc b) (k : Apart a b) :
    Apart (plus a b) (minus a b) := by
  constructor
  · simp only [plus,minus,smul_mul_assoc,mul_smul_comm,smul_smul,← smul_add]
    rw [show (a+b)*(a-b)+(a-b)*(a+b) = a*a+a*a-b*b-b*b by noncomm_ring,h.nil,g.nil]; simp
  · simp only [plus,minus,star_smul,ts,star_sub,smul_mul_assoc,mul_smul_comm,smul_smul,← smul_add]
    rw [show (a+b)*(star a-star b)+(star a-star b)*(a+b) =
      (a*star a+star a*a)-(b*star b+star b*b)-(a*star b+star b*a)+
        (b*star a+star a*b) by noncomm_ring,h.swap,g.swap,k.mixed,k.rev.mixed]; simp

def n (a : A) : A := star a*a
def hop (a b : A) : A := star a*b
def Z (a b : A) : A := n a - n b
def X (a b : A) : A := hop a b + hop b a
/-- Projection onto the empty and doubly occupied sectors on this wing. -/
def outside (a b : A) : A := 1 - Z a b * Z a b

private theorem evenComm (h : Apart a b) (k : Apart a c) : Commute a (hop b c) := by
  change a*(star b*c) = star b*c*a
  rw [← mul_assoc,add_eq_zero_iff_eq_neg.mp h.mixed,neg_mul,mul_assoc,
      add_eq_zero_iff_eq_neg.mp k.plain,mul_neg,neg_neg,mul_assoc]

private theorem nComm (h : Apart a b) : Commute (n a) (n b) :=
  ((evenComm h.adj h.adj).mul_left (evenComm h h))

private theorem Osc.sq (h : Osc a) : n a * n a = n a := by
  have e := eq_sub_of_add_eq h.swap
  unfold n
  rw [mul_assoc,← mul_assoc a,e,sub_mul,one_mul,mul_assoc (star a), h.nil,mul_zero,sub_zero]

private theorem hopSelf (h : Osc a) (k : Apart a b) : hop a b * hop a b = 0 := by
  have sn : star a * star a = 0 := by simpa using congrArg star h.nil
  unfold hop
  rw [mul_assoc,← mul_assoc b,add_eq_zero_iff_eq_neg.mp k.rev.mixed,neg_mul,mul_neg,
    ← mul_assoc,← mul_assoc,sn,zero_mul,zero_mul,neg_zero]

private theorem hopMul (h : Osc b) (k : Apart a b) : hop a b * hop b a = n a - n a*n b := by
  change star a*b*(star b*a) = star a*a - star a*a*n b
  rw [mul_assoc,← mul_assoc b,eq_sub_of_add_eq h.swap,sub_mul,one_mul,mul_sub,
    ← show a*(star b*b)=star b*b*a from evenComm k k,mul_assoc (star a) a (n b),n]

private theorem zhop (h : Osc a) (g : Osc b) (k : Apart a b) : Z a b * hop a b = hop a b := by
  have sn : star a * star a = 0 := by simpa using congrArg star h.nil
  have e : n a * star a = star a := by
    rw [n,mul_assoc,eq_sub_of_add_eq h.swap,mul_sub,mul_one,← mul_assoc,sn,zero_mul,sub_zero]
  have f : n b * hop a b = 0 := by
    rw [hop,← mul_assoc,← show star a*n b=n b*star a from evenComm k.adj k.adj,
      mul_assoc,n,mul_assoc, g.nil,mul_zero,mul_zero]
  rw [Z,sub_mul,f,sub_zero,hop,← mul_assoc,e]

private theorem starHop (a b : A) : star (hop a b) = hop b a := by simp [hop]
private theorem starZ (a b : A) : star (Z a b) = Z a b := by simp [Z,n]
private theorem starX (a b : A) : star (X a b) = X a b := by simp [X,starHop,add_comm]

private structure Spin (z x : A) : Prop where
  cube : z*z*x = x
  zz : z*z*z = z
  xx : x*x = z*z
  zx : z*x+x*z = 0
  sz : star z = z
  sx : star x = x

private theorem spin (h : Osc a) (g : Osc b) (k : Apart a b) : Spin (Z a b) (X a b) := by
  have u := zhop h g k
  have v : Z a b * hop b a = -hop b a := by
    rw [show Z a b = -Z b a by simp [Z],neg_mul,zhop g h k.rev]
  have w := congrArg star u
  have r := congrArg star v
  simp only [star_mul,starHop,starZ,star_neg] at w r
  have e : Z a b*Z a b = hop a b*hop b a + hop b a*hop a b := by
    rw [hopMul g k,hopMul h k.rev,Z,sub_mul,mul_sub,mul_sub,h.sq,g.sq]
    abel
  refine ⟨?_,?_,?_,?_,starZ ..,starX ..⟩
  · rw [mul_assoc,X,mul_add,u,v,mul_add,u,mul_neg,v,neg_neg]
  · rw [mul_assoc,e,mul_add,← mul_assoc,u,← mul_assoc (Z a b),v,neg_mul,
      hopMul g k,hopMul h k.rev,(nComm k).eq,Z]
    abel
  · rw [e,X,add_mul,mul_add,mul_add,hopSelf h k,hopSelf g k.rev,zero_add,add_zero]
  · rw [X,mul_add,add_mul,u,v,w,r]; abel

def first (a b : A) : A := outside a b + Z a b
def second (a b : A) : A := outside a b + X a b
def third (a b : A) : A := outside a b - plus (Z a b) (X a b)
def fourth (a b : A) : A := outside a b - minus (Z a b) (X a b)
def binary {B : Palomar.Algebra} (u : ↥B) := star u = u ∧ u*u = 1
def chsh {B : Palomar.Algebra} (u v w y : ↥B) : ↥B := u*(w+y) + v*(w-y)

private theorem extendSpin {z x : A} (s : Spin z x) :
    let o := 1-z*z
    o*o=o ∧ o*z=0 ∧ z*o=0 ∧ o*x=0 ∧ x*o=0 ∧ star o=o := by
  have e : z*z*x = x := by
    exact s.cube
  dsimp
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [sub_mul,one_mul,mul_sub,mul_one,← mul_assoc (z*z),s.zz,sub_self,sub_zero]
  · rw [sub_mul,one_mul,s.zz,sub_self]
  · rw [mul_sub,mul_one,← mul_assoc,s.zz,sub_self]
  · rw [sub_mul,one_mul,e,sub_self]
  · have g := congrArg star e
    simp only [star_mul,s.sz,s.sx] at g
    rw [mul_sub,mul_one,g,sub_self]
  · simp [s.sz]

set_option maxHeartbeats 450000 in
private theorem binaryAll (s : Spin (Z a b) (X a b)) :
    binary (first a b) ∧ binary (second a b) ∧ binary (third a b) ∧ binary (fourth a b) := by
  obtain ⟨oo,oz,zo,ox,xo,so⟩ := extendSpin s
  unfold binary first second third fourth outside
  have r : plus (Z a b) (X a b) * plus (Z a b) (X a b) = Z a b*Z a b := by
    simp only [plus,smul_mul_assoc,mul_smul_comm,smul_smul,tt]
    rw [add_mul,mul_add,mul_add,s.xx,add_eq_zero_iff_eq_neg.mp s.zx]
    convert half (Z a b * Z a b) using 2
    abel
  have l : minus (Z a b) (X a b) * minus (Z a b) (X a b) = Z a b*Z a b := by
    simp only [minus,smul_mul_assoc,mul_smul_comm,smul_smul,tt]
    rw [sub_mul,mul_sub,mul_sub,s.xx,add_eq_zero_iff_eq_neg.mp s.zx]
    convert half (Z a b * Z a b) using 2
    abel
  refine ⟨⟨by rw [star_add,so,s.sz],?_⟩,⟨by rw [star_add,so,s.sx],?_⟩,
    ⟨by rw [star_sub,so,plus,star_smul,ts,star_add,s.sz,s.sx],?_⟩,
    ⟨by rw [star_sub,so,minus,star_smul,ts,star_sub,s.sz,s.sx],?_⟩⟩
  · rw [add_mul,mul_add,mul_add,oo,oz,zo,add_zero,zero_add,sub_add_cancel]
  · rw [add_mul,mul_add,mul_add,oo,ox,xo,s.xx,add_zero,zero_add,sub_add_cancel]
  · rw [sub_mul,mul_sub,oo,mul_sub (plus ..) (1-_) (plus ..),r,plus,mul_smul_comm,smul_mul_assoc,mul_add,add_mul,
      oz,ox,zo,xo,add_zero,smul_zero,sub_zero,zero_sub,sub_neg_eq_add,sub_add_cancel]
  · rw [sub_mul,mul_sub,oo,mul_sub (minus ..) (1-_) (minus ..),l,minus,mul_smul_comm,smul_mul_assoc,mul_sub _ (Z ..) (X ..),sub_mul (Z ..) (X ..),
      oz,ox,zo,xo,sub_self,smul_zero,sub_zero,zero_sub,sub_neg_eq_add,sub_add_cancel]

private theorem comm {u : A} (h : Commute u a) (g : Commute u (star a))
    (j : Commute u b) (k : Commute u (star b)) :
    Commute u (first a b) ∧ Commute u (second a b) ∧ Commute u (third a b) ∧
    Commute u (fourth a b) := by
  have z : Commute u (Z a b) := (g.mul_right h).sub_right (k.mul_right j)
  have x : Commute u (X a b) := (g.mul_right j).add_right (k.mul_right h)
  have o : Commute u (outside a b) := (Commute.one_right _).sub_right (z.mul_right z)
  exact ⟨o.add_right z,o.add_right x,o.sub_right ((z.add_right x).smul_right t),
         o.sub_right ((z.sub_right x).smul_right t)⟩

private theorem both {u : A} (h : Apart u a) (k : Apart u b) :
    Commute u (first a b) ∧ Commute u (second a b) := by
  have z : Commute u (Z a b) := (evenComm h h).sub_right (evenComm k k)
  have x : Commute u (X a b) := (evenComm h k).add_right (evenComm k h)
  have o : Commute u (outside a b) := (Commute.one_right _).sub_right (z.mul_right z)
  exact ⟨o.add_right z,o.add_right x⟩

/-- The first mode is empty and the second filled in this choice of operators. -/
private structure Pair (φ : State A) (p m : A) : Prop where
  pOsc : Osc p
  mOsc : Osc m
  pm : Apart p m
  empty : φ (star p * p) = 0
  full : φ (m * star m) = 0

variable {φ : State A}

private theorem Pair.halfMean (h : Pair φ a b) (y : A) (k : Commute y (star a)) :
    φ (y * n (plus a b)) = (1/2) * φ y := by
  have e : φ (y*(star b*b)) = φ y := by
    have r := congrArg (fun M => φ (y*M)) h.mOsc.swap
    have f : φ (y*b*star b) = 0 :=
      null_right φ (star b) (by rw [star_star]; exact h.full) _
    simpa [mul_add,← mul_assoc,f] using r
  have p : φ (y * (star a*a)) = 0 := by rw [← mul_assoc,null_right φ a h.empty]
  have q : φ (y * (star b*a)) = 0 := by rw [← mul_assoc,null_right φ a h.empty]
  have f : φ (y * (star a*b)) = 0 := by
    rw [← mul_assoc,k.eq,mul_assoc,null_left φ a h.empty]
  simp only [n,plus,star_smul,ts,star_add,smul_mul_assoc,mul_smul_comm,smul_smul,tt,
    map_smul,smul_eq_mul]
  rw [add_mul,mul_add (star a),mul_add (star b)]
  simp only [mul_add y,map_add,p,q,f,e]
  ring

private theorem Pair.occupation (h : Pair φ a b) (y : A) :
    φ (y * n (minus a b)) = φ y - φ (y * n (plus a b)) := by
  have eq : n (plus a b) + n (minus a b) = star a*a + star b*b := by
    simp only [n,plus,minus,star_smul,ts,star_add,star_sub,smul_mul_assoc,mul_smul_comm,
      smul_smul,tt,← smul_add]
    convert half (star a*a + star b*b) using 2
    noncomm_ring
  have f : φ (y*b*star b) = 0 :=
    null_right φ (star b) (by rw [star_star]; exact h.full) _
  rw [eq_sub_iff_add_eq,add_comm,← map_add,← mul_add,eq,mul_add,map_add,
    ← mul_assoc,null_right φ a h.empty,zero_add]
  have r := congrArg (fun M => φ (y*M)) h.mOsc.swap
  simpa [mul_add,← mul_assoc,f] using r

private theorem moveHop (h : Pair φ a b) (g : Pair φ c d) (k : Apart b d) (y : A) :
    φ (y * hop (minus a b) (minus c d)) = -φ (y * hop (plus a b) (plus c d)) := by
  have eq : hop (plus a b) (plus c d) + hop (minus a b) (minus c d) = star a*c+star b*d := by
    simp only [hop,plus,minus,star_smul,ts,star_add,star_sub,smul_mul_assoc,mul_smul_comm,
      smul_smul,tt,← smul_add]
    convert half (star a*c + star b*d) using 2
    noncomm_ring
  rw [← add_eq_zero_iff_eq_neg,add_comm,← map_add,← mul_add,eq,mul_add,map_add,
      ← mul_assoc,null_right φ c g.empty,zero_add,add_eq_zero_iff_eq_neg.mp k.adj.plain,
      mul_neg,map_neg,← mul_assoc,null_right φ (star b) (by rw [star_star]; exact h.full),neg_zero]

/-- Move each right observable to the left in the vacuum expectation. The
outside sector contributes one unit to CHSH and the active sector contributes √2. -/
private theorem score (u : φ 1 = 1) (s : Spin (Z a b) (X a b))
    (p : φ (Z a b * Z a b) = 1/2)
    (z : ∀ y, φ (y * Z c d) = -φ (y * Z a b))
    (x : ∀ y, φ (y * X c d) = -φ (y * X a b))
    (commZ : Commute (Z a b) (Z c d)) :
    φ (chsh (first a b) (second a b) (third c d) (fourth c d)) = 1 + ↑(Real.sqrt 2) := by
  have os : ∀ y, φ (y * outside c d) = φ (y * outside a b) := by
    intro y
    unfold outside
    rw [mul_sub,mul_sub,map_sub,map_sub,← mul_assoc y,z,mul_assoc,← commZ.eq,
        ← mul_assoc y,z,neg_neg,mul_assoc]
  have sum : third c d + fourth c d =
      (outside c d + outside c d) - (t • Z c d + t • Z c d) := by
    rw [third,fourth,plus,minus,smul_add,smul_sub]; abel
  have diff : third c d - fourth c d = -(t • X c d + t • X c d) := by
    rw [third,fourth,plus,minus,smul_add,smul_sub]; abel
  obtain ⟨oo,oz,zo,ox,_,_⟩ := extendSpin s
  have m : first a b * outside a b = outside a b := by
    unfold first outside
    rw [add_mul,oo,zo,add_zero]
  have j : first a b * Z a b = Z a b * Z a b := by
    unfold first outside
    rw [add_mul,oz,zero_add]
  have k : second a b * X a b = Z a b * Z a b := by
    unfold second outside
    rw [add_mul,ox,zero_add,s.xx]
  rw [chsh,sum,diff]
  simp only [mul_add,mul_sub,mul_neg,mul_smul_comm,map_add,map_sub,map_neg,map_smul,smul_eq_mul,
    os,z,x,m,j,k,p]
  rw [outside,map_sub,u,p,t,Complex.ofReal_div,Complex.ofReal_ofNat]
  ring

/-- The classical CHSH bound, pointwise for each joint assignment. -/
theorem classical (i j k l : ℝ) (hi : i = 1 ∨ i = -1) (hj : j = 1 ∨ j = -1)
    (hk : k = 1 ∨ k = -1) (hl : l = 1 ∨ l = -1) :
    |i*(k+l)+j*(k-l)| = 2 := by
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;>
    rcases hk with rfl|rfl <;> rcases hl with rfl|rfl <;> norm_num

/-- The two choices on each wing are self-adjoint involutions and every
left setting commutes with every right setting. -/
structure Violation {B : Palomar.Algebra} (φ : Palomar.StateFor B) (i j k l : ↥B) : Prop where
  settings : binary i ∧ binary j ∧ binary k ∧ binary l
  compatible : Commute i k ∧ Commute i l ∧ Commute j k ∧ Commute j l
  value : φ (chsh i j k l) = 1 + ↑(Real.sqrt 2)
  violation : 2 < (φ (chsh i j k l)).re

/-- Balanced mixing gives one excitation on either wing with probability 1/2.
No conditioning on this event enters the score. -/
private theorem twoPairs (u : φ 1 = 1) (h : Pair φ a b) (g : Pair φ c d)
    (ac : Apart a c) (ad : Apart a d) (bc : Apart b c) (bd : Apart b d) :
    Violation φ (first (plus a b) (plus c d)) (second (plus a b) (plus c d))
      (third (minus a b) (minus c d)) (fourth (minus a b) (minus c d)) := by
  let i := plus a b
  let j := plus c d
  let k := minus a b
  let l := minus c d
  have oi : Osc i := combine h.pOsc h.mOsc h.pm
  have oj : Osc j := combine g.pOsc g.mOsc g.pm
  have ok : Osc k := by
    rw [show k = _ from subeq a b]
    exact combine h.pOsc (negOsc h.mOsc) (negApart h.pm)
  have ol : Osc l := by
    rw [show l = _ from subeq c d]
    exact combine g.pOsc (negOsc g.mOsc) (negApart g.pm)
  have ij : Apart i j := ((ac.add ad).rev.add (bc.add bd).rev).rev
  have ik : Apart i k := splitApart h.pOsc h.mOsc h.pm
  have il : Apart i l := by
    rw [show l = _ from subeq c d]
    exact ((ac.add (negApart ad)).rev.add (bc.add (negApart bd)).rev).rev
  have jk : Apart j k := by
    rw [show k = _ from subeq a b]
    exact (ac.add ad).rev.add (negApart (bc.add bd).rev)
  have jl : Apart j l := splitApart g.pOsc g.mOsc g.pm
  have kl : Apart k l := by
    rw [show k = _ from subeq a b,show l = _ from subeq c d]
    exact ((ac.add (negApart ad)).rev.add (negApart (bc.add (negApart bd)).rev)).rev
  have s := spin oi oj ij
  have b1 := binaryAll s
  have b2 := binaryAll (spin ok ol kl)
  have ck := both ik.rev jk.rev
  have dk := both ik.rev.adj jk.rev.adj
  have cl := both il.rev jl.rev
  have dl := both il.rev.adj jl.rev.adj
  have left := comm ck.1.symm dk.1.symm cl.1.symm dl.1.symm
  have right := comm ck.2.symm dk.2.symm cl.2.symm dl.2.symm
  have cz : Commute (Z i j) (Z k l) := ((nComm ik).sub_right (nComm il)).sub_left
    ((nComm jk).sub_right (nComm jl))
  have p : φ (Z i j * Z i j) = 1/2 := by
    have f : φ (n i) = 1/2 := by simpa only [one_mul,u,mul_one] using h.halfMean 1 (Commute.one_left _)
    have e : φ (n j) = 1/2 := by simpa only [one_mul,u,mul_one] using g.halfMean 1 (Commute.one_left _)
    have m : Commute (n i) (star c) := (evenComm (ac.rev.add bc.rev).adj (ac.rev.add bc.rev).adj).symm
    have r : φ (n i * n j) = 1/2 * φ (n i) := g.halfMean _ m
    rw [Z,sub_mul,mul_sub,mul_sub,oi.sq,oj.sq,← (nComm ij).eq,map_sub,map_sub,map_sub,r,e,f]
    norm_num
  have z (y : A) : φ (y * Z k l) = -φ (y * Z i j) := by
    have ea : φ (y * n k) = φ y - φ (y * n i) := h.occupation _
    have eb : φ (y * n l) = φ y - φ (y * n j) := g.occupation _
    rw [Z,Z,mul_sub,mul_sub,map_sub,map_sub,ea,eb]; ring
  have x (y : A) : φ (y * X k l) = -φ (y * X i j) := by
    have ea : φ (y * hop k l) = -φ (y * hop i j) := moveHop h g bd _
    have eb : φ (y * hop l k) = -φ (y * hop j i) := moveHop g h bd.rev _
    rw [X,X,mul_add,mul_add,map_add,map_add,ea,eb]; ring
  have v := score u s p z x cz
  refine ⟨⟨b1.1,b1.2.1,b2.2.2.1,b2.2.2.2⟩,
    ⟨left.2.2.1,left.2.2.2,right.2.2.1,right.2.2.2⟩,v,?_⟩
  rw [v,Complex.add_re,Complex.one_re,Complex.ofReal_re]
  nlinarith [Real.sq_sqrt (show (2:ℝ) ≥ 0 by norm_num),Real.sqrt_nonneg 2]

open Equilibrium.Heat (lower)

private theorem separated {i j : Mode} (ne : i ≠ j) : Apart (lower i) (lower j) :=
  ⟨eq_neg_iff_add_eq_zero.mp (Equilibrium.Heat.anticomm i j),
   eq_neg_iff_add_eq_zero.mp (Equilibrium.Heat.anticomm' ne)⟩

private theorem vacuumPair {i j : Mode} (ne : i ≠ j) :
    Pair completedWeylState (lower i) (star (lower j)) := by
  have empty (k : Mode) : completedWeylState (star (lower k)*lower k) = 0 := by
    simpa using Equilibrium.Heat.vacuumCyclic.2 k (star (lower k))
  have m : Osc (star (lower j)) := by
    constructor
    · simpa using congrArg star (Equilibrium.Heat.square j)
    · rw [star_star,add_comm]; exact Equilibrium.Heat.mixed j
  exact ⟨⟨Equilibrium.Heat.square i,Equilibrium.Heat.mixed i⟩,m,
    (separated ne).rev.adj.rev,empty i,by rw [star_star]; exact empty j⟩

/-- Any four distinct modes work. Pair each of the first two lowering operators
with the adjoint of one of the last two. Giving the value +1 off the
one-excitation sector retains every outcome. -/
theorem quantum (i j k l : Mode) (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l)
    (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l) :
    let a := plus (lower i) (star (lower k))
    let b := plus (lower j) (star (lower l))
    let c := minus (lower i) (star (lower k))
    let d := minus (lower j) (star (lower l))
    Violation completedWeylState (first a b) (second a b) (third c d) (fourth c d) :=
  twoPairs Equilibrium.Heat.vacuumCyclic.1 (vacuumPair ik) (vacuumPair jl)
    (separated ij) (separated il).rev.adj.rev (separated jk).rev.adj
    (separated kl).adj.rev.adj.rev

/-- Four distinct frequencies supply two binary settings per wing in the vacuum.
Each setting commutes with both settings on the other wing. -/
theorem fromVacuum : ∃ i j k l, Violation completedWeylState i j k l := by
  obtain ⟨i,hi⟩ := Frequency.attained 0
  obtain ⟨j,hj⟩ := Frequency.attained 1
  obtain ⟨k,hk⟩ := Frequency.attained 2
  obtain ⟨l,hl⟩ := Frequency.attained 3
  norm_num at hi hj hk hl
  refine ⟨_,_,_,_,quantum i j k l ?_ ?_ ?_ ?_ ?_ ?_⟩ <;> intro e <;> subst_vars <;> linarith

/-- The report of every solution on the full scale family has this vacuum. -/
theorem fromRun {L G : Type*} {S : Foundation.Root.Consequence L G}
    {y : (ℝ → Trial) × AllScales} (r : Entailment.run S y) (h : ℝ) :
    ∃ i j k l, Violation ((y.2.1 h).report.2.1) i j k l := by
  rw [((determination.entailment S).complete y |>.mp r).2]
  exact fromVacuum

open MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Conditional means of local ±1 responses. Values between the endpoints allow
randomness on each wing even after the common variable has been specified. -/
structure Response (μ : Measure Ω) where
  mean : Ω → ℝ
  measurable : AEStronglyMeasurable mean μ
  bound : ∀ᵐ x ∂μ, |mean x| ≤ 1

variable {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- With factorization conditional on x, the same measure is used at all settings. -/
def correlation (f g : Response μ) : ℝ := ∫ x, f.mean x * g.mean x ∂μ

private theorem productIntegrable (f g : Response μ) :
    Integrable (fun x => f.mean x * g.mean x) μ := by
  refine Integrable.of_bound (f.measurable.mul g.measurable) 1 ?_
  filter_upwards [f.bound,g.bound] with x hx hy
  rw [Real.norm_eq_abs,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hx).trans hy

private theorem boundedScore {i j k l : ℝ} (hi : |i| ≤ 1) (hj : |j| ≤ 1)
    (hk : |k| ≤ 1) (hl : |l| ≤ 1) :
    |i*k + i*l + (j*k - j*l)| ≤ 2 := by
  rw [← mul_add,← mul_sub]
  calc
    _ ≤ |i*(k+l)| + |j*(k-l)| := abs_add_le _ _
    _ ≤ |k+l| + |k-l| := by
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) hi)
        (mul_le_of_le_one_left (abs_nonneg _) hj)
    _ ≤ 2 := by
      obtain ⟨_,_⟩ := abs_le.mp hk
      obtain ⟨_,_⟩ := abs_le.mp hl
      rw [abs_eq_max_neg,abs_eq_max_neg]
      simp only [max_def]
      split_ifs <;> linarith

/-- The CHSH bound for arbitrary probability mixtures of factorized local responses. -/
theorem mixture (i j k l : Response μ) :
    |correlation i k + correlation i l + (correlation j k - correlation j l)| ≤ 2 := by
  unfold correlation
  have ik := productIntegrable i k
  have il := productIntegrable i l
  have jk := productIntegrable j k
  have jl := productIntegrable j l
  have sum : Integrable (fun x => i.mean x*k.mean x + i.mean x*l.mean x) μ := ik.add il
  have diff : Integrable (fun x => j.mean x*k.mean x - j.mean x*l.mean x) μ := jk.sub jl
  rw [← integral_add ik il,← integral_sub jk jl,← integral_add sum diff]
  refine abs_integral_le_integral_abs.trans ?_
  calc
    _ ≤ ∫ _x, (2:ℝ) ∂μ := by
      refine integral_mono_of_nonneg ?_ (integrable_const _) ?_
      · exact Filter.Eventually.of_forall fun _ => abs_nonneg _
      · filter_upwards [i.bound,j.bound,k.bound,l.bound] with x hi hj hk hl
        exact boundedScore hi hj hk hl
    _ = 2 := by simp

/-- Matching the four pair correlations requires one shared measure and the same
response for each setting regardless of the setting on the opposite wing. -/
def Reproduces {B : Palomar.Algebra} (φ : Palomar.StateFor B) (i j k l : ↥B) (a b c d : Response μ) : Prop :=
  (φ (i*k)).re = correlation a c ∧ (φ (i*l)).re = correlation a d ∧
  (φ (j*k)).re = correlation b c ∧ (φ (j*l)).re = correlation b d

theorem Violation.noReproduction {B : Palomar.Algebra} {φ : Palomar.StateFor B}
    {i j k l : ↥B} (q : Violation φ i j k l) (a b c d : Response μ) :
    ¬ Reproduces φ i j k l a b c d := by
  rintro ⟨ik,il,jk,jl⟩
  have h := q.violation
  rw [chsh,mul_add,mul_sub,map_add,map_add,map_sub,Complex.add_re,Complex.add_re,
      Complex.sub_re,ik,il,jk,jl] at h
  exact (not_lt_of_ge ((le_abs_self _).trans (mixture a b c d))) h

/-- The observable algebra and the field enter together, so transporting the
public algebra to the occupation representation also transports the reports. -/
private def common (d : Σ B : Palomar.Algebra, Palomar.FullSpinor → ↥B) : Prop :=
  ∃ i j k l : ↥d.1, ∀ (L : Type u) (G : Type v) (S : Palomar.Consequence L G)
    (z : Palomar.CandidateFor d.1), z ∈ Palomar.physicalModelsFor d.1 d.2 S →
      ∀ h, Violation ((z.1 h).report.2.1) i j k l

/-- The same four settings work for every system and every positive scale. -/
theorem commonSettings :
    ∃ i j k l : ↥Palomar.fieldAlgebra, ∀ (L : Type u) (G : Type v)
      (S : Palomar.Consequence L G) (z : Palomar.Candidate), z ∈ Palomar.physicalModels S →
        ∀ h, Violation ((z.1 h).report.2.1) i j k l := by
  change common.{u,v} ⟨Palomar.fieldAlgebra, Palomar.field⟩
  rw [Palomar.field_pair_eq]
  obtain ⟨i,j,k,l,q⟩ := fromVacuum
  refine ⟨i,j,k,l,fun L G S z hz h => ?_⟩
  obtain ⟨y,hy,rfl⟩ := (Palomar.models_iff S z).mp hz
  obtain ⟨_,rfl⟩ := (Physics.exact_answer S.stock y).mp hy
  exact q

/-- Consistent inference is equivalent to existence of the unique public law
with this CHSH value. Settings precede the inference system, the scale and
every common probability space for factorized responses. -/
theorem fromInference :
    ∃ i j k l : ↥Palomar.fieldAlgebra, ∀ (L : Type u) (G : Type v)
      (S : Palomar.Consequence L G), S.MU ↔
        ∃! z, z ∈ Palomar.physicalModels S ∧ ∀ h,
          Violation ((z.1 h).report.2.1) i j k l ∧
            ∀ {Ω : Type w} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
              (a b c d : Response μ), ¬ Reproduces ((z.1 h).report.2.1) i j k l a b c d := by
  obtain ⟨i,j,k,l,fixed⟩ := commonSettings.{u,v}
  obtain ⟨law,models,_⟩ := Physics.oneLaw.{u,v}
  refine ⟨i,j,k,l,fun L G S => ?_⟩
  constructor
  · rintro ⟨⟨g,s⟩,hg,hs⟩
    have hz := (models L G S law).mpr ⟨⟨g,s,hg,hs⟩,rfl⟩
    refine ⟨law,⟨hz,fun h => ?_⟩,fun z e => ((models L G S z).mp e.1).2⟩
    have q := fixed L G S law hz h
    refine ⟨q,?_⟩
    intro Ω _ μ _ a b c d
    exact q.noReproduction a b c d
  · rintro ⟨z,⟨hz,_⟩,_⟩
    obtain ⟨g,s,hg,hs⟩ := ((models L G S z).mp hz).1
    exact ⟨(g,s),hg,hs⟩

end
end Physics.VacuumBell
