module

public import Limits.Reflection.Consequences

@[expose] public section

/-! This file proves the identities for the root inner product and the cocycle that
Reflection/Stable.lean and Reflection/Neutral.lean use to pass from eight generators to all neutral
roots. The finite checks here cover at most two roots at a time. -/
namespace SignedWords
open Physics.TwoClocks Physics.Rotation
set_option maxHeartbeats 3300000
set_option maxRecDepth 4000

def neutral := shell.filter fun x => decide (joint x % 3 = 0)
def operators := quadratic.filter fun x => decide (joint x % 3 = 0)
theorem census : neutral.length = 78 ∧ operators.length = 46 := by decide +kernel

theorem rdata {r : Weight} (hr : r ∈ neutral) : r ∈ shell ∧ joint r % 3 = 0 := by
  simpa only [neutral,List.mem_filter,decide_eq_true_eq] using hr

theorem xdata {x : Weight} (hx : x ∈ wordList) : x ∈ shell ∧ joint x % 3 = 2 := by
  simpa only [wordList,List.mem_filter,decide_eq_true_eq] using hx

theorem magnitude : ∀ x ∈ shell, Physics.TwoClocks.Lattice x ∧ (∑ i, x i ^ 2) = 8 := by
  unfold Physics.TwoClocks.Lattice
  decide +kernel

theorem bounded : ∀ r ∈ neutral, ∀ x ∈ wordList, inner r x ∈ ([-1,0,1] : List ℤ) := by
  decide +kernel

theorem short {r x : Weight} (hr : r ∈ neutral) (hx : x ∈ wordList) :
    inner r x = -1 ∨ inner r x = 0 ∨ inner r x = 1 := by
  simpa using bounded r hr x hx

theorem four : ∀ z ∈ shell, 4 • coord z = Physics.Rotation.raw z := by
  have e : ∀ z ∈ shell, ∀ i, 4 * coord z i = Physics.Rotation.raw z i := by decide +kernel
  intro z hz
  funext i
  simpa using e z hz i

/-- For roots x and y in the shell, `sign x y + sign y x` is their inner product, the sum of x j * y
j divided by four. -/
theorem polar {x y : Weight} (hx : x ∈ shell) (hy : y ∈ shell) :
    4 * (sign x y + sign y x) = ∑ j, x j * y j := by
  have raw_id : cocycle (Physics.Rotation.raw x) (Physics.Rotation.raw y) + cocycle (Physics.Rotation.raw y) (Physics.Rotation.raw x) = 4*(∑ j, x j * y j) := by
    simp [cocycle,Physics.Rotation.raw,Fin.sum_univ_succ]
    ring
  have scale (a b : Weight) : cocycle (4 • a) (4 • b) = 16*cocycle a b := by
    simp [cocycle]
    ring
  rw [← four x hx,← four y hy,scale,scale] at raw_id
  unfold sign
  omega

theorem bilinear {x y : Weight} (hx : x ∈ shell) (hy : y ∈ shell) :
    inner x y = sign x y + sign y x := by
  unfold inner
  rw [← polar hx hy]
  omega

theorem unit {r : Weight} (hr : r ∈ shell) : sign r r = 1 := by
  have h := polar hr hr
  simp only [← sq,(magnitude _ hr).2] at h
  omega

theorem dot {r x : Weight} (hr : r ∈ shell) (hx : x ∈ shell) :
    ∑ i, r i * x i = 4 * inner r x := by rw [bilinear hr hx,polar hr hx]

theorem sum_coord {x y z : Weight} (hx : x ∈ shell) (hy : y ∈ shell)
    (h : x+y+z=0) : coord x + coord y + coord z = 0 := by
  have q : coord (x+(y+z)) = 0 := by
    rw [← add_assoc,h]
    funext i
    fin_cases i <;> simp [coord,Physics.Rotation.raw]
  rw [Physics.Rotation.coords x hx,Physics.Rotation.coords y hy,← add_assoc] at q
  exact q

theorem shifted {r : Weight} (hr : r ∈ shell) (x : Weight) :
    coord (mirror r x) = coord x - inner r x • coord r := by
  have v : ∀ i, Physics.Rotation.raw (mirror r x) i = Physics.Rotation.raw x i - inner r x * Physics.Rotation.raw r i := by
    intro i
    fin_cases i <;> simp [mirror,Physics.Rotation.raw,Finset.sum_sub_distrib,← Finset.mul_sum] <;> ring
  funext i
  change Physics.Rotation.raw (mirror r x) i / 4 = coord x i - inner r x • coord r i
  rw [v,← four r hr]
  simp only [Pi.smul_apply,nsmul_eq_mul,Nat.cast_ofNat,zsmul_eq_mul,Int.cast_id,coord]
  rw [show inner r x * (4 * _) = 4 * (inner r x * (Physics.Rotation.raw r i / 4)) from mul_left_comm _ _ _]
  omega
end SignedWords
