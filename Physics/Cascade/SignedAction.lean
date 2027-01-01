module

public import Physics.Cascade.Roots

@[expose] public section

namespace Physics.OccupationSigns
open Physics Physics.TwoClocks
set_option maxHeartbeats 46000000

def bit (x : Weight) (i : Fin 8) := (x i+1)/2
def phase (x : Weight) : ℤ :=
  let b := bit x
  let k := b 1+b 2+b 3+b 4+b 6+b 7
  b 1+b 3+b 5+b 7 + b 5*(b 1+b 3+b 6) + b 6*b 7 + if k = 3 then 1 else 0

def twist (i j : Fin 8) (x : Weight) : ℤ :=
  let s := if x i = x j then 0 else 1
  if i = 0 then (if j = 5 then 1 else (j.val:ℤ)+s)
  else if i = 5 then s else if j = 5 then 1+s
  else (i.val:ℤ)+j.val+(if i=6 then 1 else 0)

def agreement (x : Weight) (i j : Fin 8) : Prop :=
  let r : Weight := fun k => if k = i ∨ k = j then -2*x k else 0
  let cross := ∑ k : Fin 8, if i ≤ k ∧ k < j then bit x k else 0
  (Rotation.sign r x + phase (x+r) - phase x - twist i j x - cross) % 2 = 0

def good (x : Weight) : Prop :=
    (phase x + phase (-x) + ∑ k : Fin 8, (7 - (k.val:ℤ))*bit x k) % 2 = 0 ∧
    ∀ i j : Fin 8, i < j → agreement x i j

def Agreement : Prop := ∀ x ∈ occupation, good x

def holds (l : List Weight) := ∀ x ∈ l, good x

private theorem join (l : List Weight) (a : holds (l.take 32)) (b : holds (l.drop 32)) :
    holds l := by
  intro x h
  rcases List.mem_append.mp (show x ∈ l.take 32 ++ l.drop 32 from by simpa) with h|h
  · exact a _ h
  · exact b _ h

private theorem first : holds (occupation.take 32) := by
  unfold holds good agreement
  decide +kernel

private theorem second : holds ((occupation.drop 32).take 32) := by
  unfold holds good agreement
  decide +kernel

private theorem third : holds ((occupation.drop 64).take 32) := by
  unfold holds good agreement
  decide +kernel

private theorem last : holds (occupation.drop 96) := by
  unfold holds good agreement
  decide +kernel

theorem proved : Agreement := by
  apply join occupation first
  apply join _ second
  rw [List.drop_drop]
  apply join _ third
  rw [List.drop_drop]
  exact last
end Physics.OccupationSigns

namespace Physics.SignedAction
open Physics Physics.TwoClocks Physics.Pairing
set_option maxHeartbeats 36000000

abbrev Col := List (Weight × ℤ)
def sgn (i j : Fin 3) (r x : Weight) : ℤ :=
  if Rotation.sign (Rotation.order i j r) (Rotation.order i j x) % 2 = 0 then 1 else -1
def neg (v : Col) := v.map fun (x,t) => (x,-t)
def cols (i j : Fin 3) : List Col :=
  (lone i j).map (fun x => [(x,1)]) ++ (centers i j 1).map fun x =>
    let a := partner 0 i x
    let b := partner 2 j x
    [(a,1),(b,-sgn i j x a * sgn i j x b)]

def act (i j : Fin 3) (k : Fin 4) (down : Bool) (v : Col) : Col :=
  let r := transported i j (five k.succ - five k.castSucc)
  v.flatMap fun (x,t) =>
    let y := if down then x+r else x-r
    if (∑ n, y n ^ 2) = 8 then [(y, t * sgn i j r (if down then x else y))] else []

def highest (i j : Fin 3) (w : Weight) :=
  (cols i j).filter fun v => label (transported i j (v.headD (0,0)).1) == label w

def doublets := (List.finRange 5).flatMap fun a =>
  ((List.finRange 5).filter (a < ·)).map fun b => (a,b)

def wedge (i j : Fin 3) (v : Col) (a b : Fin 5) : Col :=
  let walk (s t : Fin 5) (u : Col) :=
    ((List.finRange 4).filter fun k => s ≤ k.castSucc && k.castSucc < t).foldl
      (fun z k => act i j k true z) u
  walk 0 a (walk 1 b v)

def dual (i j : Fin 3) (v : Col) (a : Fin 5) : Col :=
  ((List.finRange 4).reverse.filter fun k => a ≤ k.castSucc).foldl
    (fun z k => neg (act i j k true z)) v

def normal (v : Col) := if (v.headD (0,0)).2 = -1 then neg v else v

def check (i j : Fin 3) : Bool :=
  let W := highest i j (five 0 + five 1)
  let D := highest i j (-five 4)
  let C := highest i j 0
  let basis := C ++ (D.flatMap fun v => (List.finRange 5).map (dual i j v)) ++
    W.flatMap fun v => doublets.map fun (a,b) => wedge i j v a b
  W.length == 3 && D.length == 3 && C.length == 6 &&
  decide ((basis.map normal).Perm (cols i j)) &&
  (List.finRange 4).all fun k => [true,false].all fun down =>
    let p := if down then k.castSucc else k.succ
    let q := if down then k.succ else k.castSucc
    (C.all fun v => (act i j k down v).isEmpty) &&
    (D.all fun v => (List.finRange 5).all fun a => decide (act i j k down (dual i j v a) =
      if a = q then neg (dual i j v p) else [])) &&
    (W.all fun v => doublets.all fun (a,b) =>
      decide (act i j k down (wedge i j v a b) =
        if a = p ∧ b ≠ q then wedge i j v q b else
        if b = p ∧ a ≠ q then wedge i j v a q else []))

def Agreement : Prop := ∀ i j : Fin 3, i ≠ j → check i j = true

private theorem left : ∀ j : Fin 3, 0 ≠ j → check 0 j = true := by decide +kernel
private theorem middle : ∀ j : Fin 3, 1 ≠ j → check 1 j = true := by decide +kernel
private theorem right : ∀ j : Fin 3, 2 ≠ j → check 2 j = true := by decide +kernel

theorem proved : Agreement := by
  intro i
  fin_cases i
  · exact left
  · exact middle
  · exact right
end Physics.SignedAction
