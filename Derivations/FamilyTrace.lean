module

public import Derivations.ElectroweakMass

@[expose] public section

/-!
# Neutral traces on the signed kernel

Use the labels of all 51 free coordinates of each signed matching. A weight
depending on integral hypercharge is constant on each colour and weak multiplet.
We compare these traces with the kinetic normalization on the fundamental five.
The choice to equate two coupled trace norms is an additional hypothesis.
-/

namespace Physics.FamilyTrace
noncomputable section
open Pairing (Label free label transported vertex generation)
open ElectroweakMass (equalTrace sinW)

abbrev Weight := ℤ → ℝ
def rows (i j : Fin 3) := free.map (label ∘ transported i j ∘ vertex i j)

/-- The weak difference is twice T₃. The final label is six times Y. -/
def charge (a b : ℝ) (x : Label) : ℝ := a * x.1.2.2 / 2 + b * x.2 / 6
def form (xs : List Label) (w : Weight) (a b : ℝ) :=
  (xs.map fun x => w x.2 * (charge a b x)^2).sum

def generator (xs : List Label) (a b : ℝ) :=
  Matrix.diagonal fun i => charge a b (xs.get i)
def metric (xs : List Label) (w : Weight) :=
  Matrix.diagonal fun i => w (xs.get i).2

theorem trace (xs : List Label) (w : Weight) (a b : ℝ) :
    (metric xs w * generator xs a b ^ 2).trace = form xs w a b := by
  rw [metric,generator,pow_two,Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal,
    Matrix.trace_diagonal]
  let f := fun x : Label => w x.2 * (charge a b x)^2
  have h : ∑ i, f (xs.get i) = (xs.map f).sum :=
    (Fin.sum_ofFn (f ∘ xs.get)).symm.trans (by rw [← List.map_ofFn,List.ofFn_get])
  simpa only [f,pow_two,form] using h

/-- Coefficients of the trace over the three copies together. -/
def weak (w : Weight) := (9*w 1 + 3*w (-3))/2
def hyper (w : Weight) := (w 1 + 8*w (-4) + 2*w 2 + 3*w (-3) + 6*w 6)/2

private theorem oneFamily (w : Weight) (a b : ℝ) :
    form generation w a b = (weak w * a^2 + hyper w * b^2)/3 := by
  have g : generation = [((0,1,0),-4),((1,-1,0),-4),((1,0,1),1),((1,0,-1),1),
    ((-1,0,0),-4),((-1,1,1),1),((-1,1,-1),1),((0,-1,1),1),((0,-1,-1),1),((0,0,0),6),
    ((-1,0,0),2),((1,-1,0),2),((0,1,0),2),((0,0,-1),-3),((0,0,1),-3),0,0] := by
    decide +kernel
  rw [g]
  norm_num [form,charge,weak,hyper]
  ring

/-- Evaluate on the free columns of the signed contraction. In particular
the mixed T₃,Y term vanishes for every weight in this class. -/
theorem kernel {i j : Fin 3} (ne : i ≠ j) (w : Weight) (a b : ℝ) :
    form (rows i j) w a b = weak w * a^2 + hyper w * b^2 := by
  obtain ⟨_,_,_,_,_,_,_,_,perm⟩ := determination.{0,0}.kernel i j ne
  have h : (rows i j).Perm (generation ++ generation ++ generation) := perm
  have t : form (rows i j) w a b =
      form generation w a b + form generation w a b + form generation w a b := by
    unfold form
    rw [(h.map _).sum_eq]
    simp only [List.map_append,List.sum_append]
  rw [t,oneFamily]
  ring

/-- Independent normalization of the ten and dual five. Singlets carry zero
charge, so their weight is immaterial. -/
def complete (w : Weight) := w (-4) = w 1 ∧ w 6 = w 1 ∧ w 2 = w (-3)

def balanced (xs : List Label) (w : Weight) (g g' : ℝ) :=
  form xs w g 0 = form xs w 0 g'

def fraction (xs : List Label) (w : Weight) :=
  form xs w 1 0 / form xs w 1 1

def positive (w : Weight) := ∀ n, 0 < w n

theorem coefficients {i j : Fin 3} (ne : i ≠ j) (w : Weight) (g g' : ℝ) :
    (balanced (rows i j) w g g' ↔ weak w*g^2 = hyper w*g'^2) ∧
    fraction (rows i j) w = weak w / (weak w + hyper w) := by
  simp [balanced,fraction,kernel ne]

private theorem pos {w : Weight} (p : positive w) : 0 < weak w ∧ 0 < hyper w := by
  have hq := p 1
  have hu := p (-4)
  have hd := p 2
  have hl := p (-3)
  have he := p 6
  unfold weak hyper
  constructor <;> positivity

/-- Exactly which weights reproduce the unweighted ratio. Complete multiplets
suffice, but cancellations between incomplete multiplets can also suffice. -/
theorem fraction_iff {i j : Fin 3} (ne : i ≠ j) {w : Weight} (p : positive w) :
    fraction (rows i j) w = 3/8 ↔
      4*w (-4) + w 2 + 3*w 6 = 7*w 1 + w (-3) := by
  obtain ⟨a,b⟩ := pos p
  rw [(coefficients ne w 0 0).2,div_eq_div_iff (by positivity) (by norm_num : (8:ℝ) ≠ 0)]
  unfold weak hyper
  constructor <;> intro h <;> linarith

theorem completeForm {i j : Fin 3} (ne : i ≠ j) {w : Weight} (h : complete w) (a b : ℝ) :
    form (rows i j) w a b = (3*w 1 + w (-3))/2 * (3*a^2 + 5*b^2) := by
  rw [kernel ne,weak,hyper,h.1,h.2.1,h.2.2]
  ring

/-- At complete multiplet weights, equality of the coupled traces on the
51-dimensional kernel is equivalent to the original five-dimensional test. -/
theorem complete_iff {i j : Fin 3} (ne : i ≠ j) {w : Weight} (h : complete w)
    (p : 0 < 3*w 1 + w (-3)) (g g' : ℝ) :
    balanced (rows i j) w g g' ↔ equalTrace g g' := by
  rw [balanced,completeForm ne h,completeForm ne h,ElectroweakMass.trace_iff,
    mul_right_inj' (by positivity : (3*w 1 + w (-3))/2 ≠ 0)]
  simp

theorem unweighted {i j : Fin 3} (ne : i ≠ j) {g : ℝ} (hg : 0 < g) (g' : ℝ) :
    (∀ a b, form (rows i j) (fun _ => 1) a b = 6*a^2 + 10*b^2) ∧
    fraction (rows i j) (fun _ => 1) = 3/8 ∧
    (balanced (rows i j) (fun _ => 1) g g' ↔ sinW g g'^2 = 3/8) := by
  refine ⟨fun a b => ?_,?_,?_⟩
  · rw [kernel ne,weak,hyper]
    ring
  · rw [(coefficients ne _ 0 0).2,weak,hyper]
    norm_num
  · rw [ElectroweakMass.calibrated_iff hg]
    exact complete_iff ne ⟨rfl,rfl,rfl⟩ (by norm_num) g g'

/-- For general positive multiplet weights the balanced angle is exactly
the ratio of the weighted traces of T₃² and Q². -/
theorem calibrated {i j : Fin 3} (ne : i ≠ j) {w : Weight} (p : positive w)
    {g : ℝ} (hg : 0 < g) (g' : ℝ) :
    balanced (rows i j) w g g' ↔ sinW g g'^2 = fraction (rows i j) w := by
  obtain ⟨a,b⟩ := pos p
  obtain ⟨eq,f⟩ := coefficients ne w g g'
  rw [eq,f,sinW,div_pow,ElectroweakMass.scale_sq,
    div_eq_div_iff (by positivity) (by positivity)]
  constructor <;> intro h <;> linarith

/-- At fixed weights positive balanced couplings always exist. -/
theorem attainable {i j : Fin 3} (ne : i ≠ j) {w : Weight} (p : positive w) :
    ∃ g g' : ℝ, 0 < g ∧ 0 < g' ∧ balanced (rows i j) w g g' := by
  obtain ⟨a,b⟩ := pos p
  refine ⟨Real.sqrt (hyper w),Real.sqrt (weak w),by positivity,by positivity,?_⟩
  rw [(coefficients ne _ _ _).1,Real.sq_sqrt a.le,Real.sq_sqrt b.le,mul_comm]

/-- Strictly positive weights on the gauge multiplets give exactly the open
interval (0, 9/10). The upper endpoint comes from the colour weak doublet. -/
theorem range_iff {i j : Fin 3} (ne : i ≠ j) (s : ℝ) :
    (∃ w, positive w ∧ fraction (rows i j) w = s) ↔ 0 < s ∧ s < 9/10 := by
  constructor
  · rintro ⟨w,p,rfl⟩
    obtain ⟨a,b⟩ := pos p
    rw [(coefficients ne _ 0 0).2]
    refine ⟨by positivity,?_⟩
    rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0:ℝ) < 10)]
    unfold weak hyper
    linarith [p (-4),p (-3),p 2,p 6]
  · rintro ⟨lo,hi⟩
    let t := (9-10*s)/16
    let e := t*(19-16*s)/(6*s)
    have ht : 0 < t := by unfold t; linarith
    have he : 0 < e := by
      have : 0 < 19-16*s := by linarith
      unfold e
      positivity
    let w : Weight := fun n => if n = 1 then 1 else if n = 6 then e else t
    have hw : positive w := by
      intro n
      unfold w
      split_ifs <;> positivity
    obtain ⟨a,b⟩ := pos hw
    refine ⟨w,hw,?_⟩
    rw [(coefficients ne w 0 0).2,div_eq_iff (by positivity)]
    norm_num [weak,hyper,w,e,t]
    field_simp
    ring

/-- A strictly positive counterexample using only a different weight on
the charged singlet with 6Y = 6. -/
def tilted : Weight := fun n => if n = 6 then 2 else 1

theorem counterexample {i j : Fin 3} (ne : i ≠ j) :
    positive tilted ∧ fraction (rows i j) tilted = 6/19 ∧
    ∃ g g' : ℝ, 0 < g ∧ 0 < g' ∧ balanced (rows i j) tilted g g' ∧
      sinW g g'^2 = 6/19 ∧ ¬ equalTrace g g' := by
  have p : positive tilted := by intro n; unfold tilted; split <;> norm_num
  have e : fraction (rows i j) tilted = 6/19 := by
    rw [(coefficients ne _ 0 0).2]
    norm_num [weak,hyper,tilted]
  obtain ⟨g,g',hg,hg',b⟩ := attainable ne p
  have h := ((calibrated ne p hg g').mp b).trans e
  refine ⟨p,e,g,g',hg,hg',b,h,?_⟩
  rw [← ElectroweakMass.calibrated_iff hg,h]
  norm_num

open scoped Matrix Kronecker ComplexOrder
open EightCurrent (Three)

/-- In the three-copy presentation of the kernel, weight the ten and dual
five by independent family Grams. No diagonality or common eigenbasis is
required. The two singlets per copy have zero neutral charge. -/
def ten : Weight := fun n => if n = 1 ∨ n = -4 ∨ n = 6 then 1 else 0
def dual : Weight := fun n => if n = 2 ∨ n = -3 then 1 else 0

def twist (Y : Three) (w : Weight) (a b : ℝ) :=
  ((Yᴴ * Y) ⊗ₖ ((metric generation w * generator generation a b ^ 2).map
    Complex.ofReal)).trace

def familyForm (Y Z : Three) (a b : ℝ) := twist Y ten a b + twist Z dual a b

private theorem twist_eq (Y : Three) (w : Weight) (a b : ℝ) :
    twist Y w a b = (Yᴴ * Y).trace * (form generation w a b : ℂ) := by
  rw [twist,Matrix.trace_kronecker,← trace]
  simp [Matrix.trace,Matrix.diag,Complex.ofReal_sum]

theorem familyFormula (Y Z : Three) (a b : ℝ) :
    familyForm Y Z a b =
      ((3*(Yᴴ*Y).trace + (Zᴴ*Z).trace)/6) * ((3*a^2 + 5*b^2 : ℝ) : ℂ) := by
  rw [familyForm,twist_eq,twist_eq,oneFamily,oneFamily]
  norm_num [weak,hyper,ten,dual]
  ring

/-- Family mixing cannot shift the ratio if the same Gram weights all
members of each complete representation. -/
theorem family_iff (Y Z : Three) (nz : Y ≠ 0 ∨ Z ≠ 0) (g g' : ℝ) :
    familyForm Y Z g 0 = familyForm Y Z 0 g' ↔ equalTrace g g' := by
  have a := (Matrix.posSemidef_conjTranspose_mul_self Y).trace_nonneg
  have b := (Matrix.posSemidef_conjTranspose_mul_self Z).trace_nonneg
  have posSum : 0 < 3*(Yᴴ*Y).trace + (Zᴴ*Z).trace := by
    rcases nz with y|z
    · have p := lt_of_le_of_ne a
        (Ne.symm (mt Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp y))
      exact add_pos_of_pos_of_nonneg (mul_pos (by norm_num) p) b
    · have p := lt_of_le_of_ne b
        (Ne.symm (mt Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp z))
      exact add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num) a) p
  rw [familyFormula,familyFormula,mul_right_inj' (div_ne_zero posSum.ne' (by norm_num)),
    Complex.ofReal_inj,ElectroweakMass.trace_iff]
  simp

end
end Physics.FamilyTrace
