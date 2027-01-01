module

public import Physics.Cascade.Maxwell

@[expose] public section

namespace Physics.Radiation
noncomputable section
open Gauge
set_option maxHeartbeats 14000000

/-- Scalar coefficients in the basis 1, the three components of i z†γz,
and the real and imaginary parts of the two spinor entries. -/
abbrev Band := Fin 8 → ℂ
abbrev Vector := Fin 3 → Band
abbrev Source := Band × Vector

/-- Frame derivatives for Xᵢ z = −γᵢz and the relative clock z ↦ exp(it)z. -/
def dx (i : Fin 3) (f : Band) : Band :=
  ![![0,0,-2*f 3,2*f 2,-f 5,f 4,f 7,-f 6],
    ![0,2*f 3,0,-2*f 1,f 6,f 7,-f 4,-f 5],
    ![0,-2*f 2,2*f 1,0,-f 7,f 6,-f 5,f 4]] i
def dt (f : Band) : Band := ![0,0,0,0,f 5,-f 4,f 7,-f 6]
def dot (v : Vector) : Vector := fun i => dt (v i)
def div (v : Vector) := dx 0 (v 0) + dx 1 (v 1) + dx 2 (v 2)
def curl (v : Vector) : Vector := fun i =>
  dx (i+1) (v (i+2)) - dx (i+2) (v (i+1)) - (2:ℂ) • v i
def grad (f : Band) : Vector := fun i => dx i f
def mean (f : Band) : Band := ![f 0,0,0,0,0,0,0,0]
def slow (f : Band) : Band := ![f 0,f 1,f 2,f 3,0,0,0,0]
def weight (f : Band) := (3:ℂ) • f - (2:ℂ) • slow f

def electric (ρ : Band) (j : Vector) : Vector :=
  (-1/8:ℂ) • (grad (weight ρ) + dot j)
def magnetic (j : Vector) : Vector := fun i =>
  (1/8:ℂ) • (curl j i + (2:ℂ) • slow (j i) - (4:ℂ) • mean (j i))

def solves (q : Source) (F : Vector × Vector) : Prop :=
  div F.1 = q.1 ∧ div F.2 = 0 ∧ curl F.2 - dot F.1 = q.2 ∧ curl F.1 + dot F.2 = 0

private theorem inverse (E B : Vector) :
    electric (div E) (curl B - dot E) + magnetic (curl E + dot B) = E := by
  funext i k
  fin_cases i <;> fin_cases k <;>
    norm_num [electric,magnetic,div,curl,dot,grad,weight,dt,dx,slow,mean,
      show (1:Fin 3)+2=0 from rfl,show (2:Fin 3)+1=0 from rfl,show (2:Fin 3)+2=1 from rfl] <;>
      (try simp only [Matrix.vecHead,Matrix.vecTail,Function.comp_apply,Pi.smul_apply,smul_eq_mul,
        show (Fin.succ 0 : Fin 8) = 1 from rfl,show ((Fin.succ 0).succ : Fin 8) = 2 from rfl,
        show ((Fin.succ 0).succ.succ : Fin 8) = 3 from rfl,
        show ((Fin.succ 0).succ.succ.succ : Fin 8) = 4 from rfl,
        show ((Fin.succ 0).succ.succ.succ.succ : Fin 8) = 5 from rfl,
        show ((Fin.succ 0).succ.succ.succ.succ.succ : Fin 8) = 6 from rfl,
        show ((Fin.succ 0).succ.succ.succ.succ.succ.succ : Fin 8) = 7 from rfl]) <;> ring!

private theorem recover (ρ : Band) (j : Vector) :
    let E := electric ρ j
    let B := magnetic j
    let c := dt ρ + div j
    div E = ρ - mean ρ - (1/8:ℂ) • dt c ∧ div B = (1/4:ℂ) • slow c ∧
    curl B - dot E = j + (1/8:ℂ) • grad (weight c) ∧ curl E + dot B = 0 := by
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    try funext i k; fin_cases i; all_goals fin_cases k
    try funext k; fin_cases k
    all_goals norm_num [electric,magnetic,div,curl,dot,grad,weight,dt,dx,slow,mean,
      show (1:Fin 3)+2=0 from rfl,show (2:Fin 3)+1=0 from rfl,show (2:Fin 3)+2=1 from rfl]
    all_goals try simp only [Matrix.vecHead,Matrix.vecTail,Function.comp_apply,Pi.smul_apply,smul_eq_mul,
        show (Fin.succ 0 : Fin 8) = 1 from rfl,show ((Fin.succ 0).succ : Fin 8) = 2 from rfl,
        show ((Fin.succ 0).succ.succ : Fin 8) = 3 from rfl,
        show ((Fin.succ 0).succ.succ.succ : Fin 8) = 4 from rfl,
        show ((Fin.succ 0).succ.succ.succ.succ : Fin 8) = 5 from rfl,
        show ((Fin.succ 0).succ.succ.succ.succ.succ : Fin 8) = 6 from rfl,
        show ((Fin.succ 0).succ.succ.succ.succ.succ.succ : Fin 8) = 7 from rfl]
    all_goals ring!

private theorem criteria (q : Source) (F : Vector × Vector) :
    solves q F ↔ q.1 0 = 0 ∧ dt q.1 + div q.2 = 0 ∧ F = (electric q.1 q.2,magnetic q.2) := by
  obtain ⟨ρ,j⟩ := q
  obtain ⟨E,B⟩ := F
  simp only [solves,Prod.mk.injEq]
  constructor
  · rintro ⟨rfl,b,rfl,k⟩
    have e := inverse E B
    rw [k,show magnetic 0 = 0 by funext i x; fin_cases i <;> fin_cases x <;> norm_num [magnetic,curl,dx,slow,mean,
        show (1:Fin 3)+2=0 from rfl,show (2:Fin 3)+1=0 from rfl,show (2:Fin 3)+2=1 from rfl],add_zero] at e
    have f := inverse B (-E)
    have ce : curl (-E) = -curl E := by
      funext i
      have d (a : Fin 3) (w : Band) : dx a (-w) = -dx a w := by
        fin_cases a <;> funext x <;> fin_cases x <;> simp [dx]
      simp [curl,d]
      abel
    have de : dot (-E) = -dot E := by funext i x; fin_cases x <;> simp [dot,dt]
    rw [b,ce,de,sub_eq_add_neg,← neg_add,k,neg_zero,show electric 0 0 = 0 by
      funext i x; fin_cases i <;> fin_cases x <;> simp [electric,grad,dot,dt,dx,weight,slow],zero_add,← sub_eq_add_neg] at f
    refine ⟨by simp [div,dx],?_,e.symm,f.symm⟩
    funext x
    fin_cases x <;> norm_num [dt,div,curl,dot,dx,
      show (1:Fin 3)+2=0 from rfl,show (2:Fin 3)+1=0 from rfl,show (2:Fin 3)+2=1 from rfl] <;>
      (try simp only [Matrix.vecHead,Matrix.vecTail,Function.comp_apply,Pi.smul_apply,smul_eq_mul,
        show ((Fin.succ 0).succ : Fin 8) = 2 from rfl,
        show ((Fin.succ 0).succ.succ : Fin 8) = 3 from rfl,
        show ((Fin.succ 0).succ.succ.succ : Fin 8) = 4 from rfl,
        show ((Fin.succ 0).succ.succ.succ.succ : Fin 8) = 5 from rfl,
        show ((Fin.succ 0).succ.succ.succ.succ.succ : Fin 8) = 6 from rfl,
        show ((Fin.succ 0).succ.succ.succ.succ.succ.succ : Fin 8) = 7 from rfl]) <;> ring!
  · rintro ⟨r,c,rfl,rfl⟩
    have h := recover ρ j
    dsimp only at h
    rw [c,show mean ρ = 0 by funext k; fin_cases k <;> simp [mean,r],
      show dt 0 = 0 by funext k; fin_cases k <;> simp [dt],
      show slow 0 = 0 by funext k; fin_cases k <;> simp [slow],
      show grad (weight 0) = 0 by funext i x; fin_cases i <;> fin_cases x <;> simp [grad,dx,weight,slow]] at h
    simpa using h

open Gauge FieldTheory.Vacuum.Geometry FieldTheory.Vacuum.ConcreteWeyl
open Complex (I)
open scoped Matrix
set_option maxHeartbeats 18000000
/-- Density and current coefficients in the basis (1,t₀,t₁,t₂,a,b,c,d),
with z = (a+ib,c+id) and tᵢ = i z† Cᵢ z. -/
noncomputable def source (M : Gauge.Five) : (Fin 8 → ℂ) × (Fin 3 → Fin 8 → ℂ) :=
  (![M.trace,
    -I * M 1 2 + I * M 2 1,
    I * M 0 2 - I * M 2 0,
    -I * M 0 1 + I * M 1 0,
    I * M 0 3 - M 1 4 + I * M 2 4 - I * M 3 0 - M 4 1 - I * M 4 2,
    -M 0 3 - I * M 1 4 - M 2 4 - M 3 0 + I * M 4 1 - M 4 2,
    -I * M 0 4 + M 1 3 + I * M 2 3 + M 3 1 - I * M 3 2 + I * M 4 0,
    M 0 4 + I * M 1 3 - M 2 3 - I * M 3 1 - M 3 2 + M 4 0],
   ![![I * M 1 2 - I * M 2 1 - M 3 3 + M 4 4,
      M 0 0 - M 1 1 - M 2 2,
      M 0 1 + M 1 0,
      M 0 2 + M 2 0,
      -I * M 0 3 - M 1 4 + I * M 2 4 + I * M 3 0 - M 4 1 - I * M 4 2,
      M 0 3 - I * M 1 4 - M 2 4 + M 3 0 + I * M 4 1 - M 4 2,
      -I * M 0 4 - M 1 3 - I * M 2 3 - M 3 1 + I * M 3 2 + I * M 4 0,
      M 0 4 - I * M 1 3 + M 2 3 + I * M 3 1 + M 3 2 + M 4 0],
     ![-I * M 0 2 + I * M 2 0 - I * M 3 4 + I * M 4 3,
      M 0 1 + M 1 0,
      -M 0 0 + M 1 1 - M 2 2,
      M 1 2 + M 2 1,
      M 0 4 - I * M 1 3 - M 2 3 + I * M 3 1 - M 3 2 + M 4 0,
      I * M 0 4 + M 1 3 - I * M 2 3 + M 3 1 + I * M 3 2 - I * M 4 0,
      M 0 3 - I * M 1 4 + M 2 4 + M 3 0 + I * M 4 1 + M 4 2,
      I * M 0 3 + M 1 4 + I * M 2 4 - I * M 3 0 + M 4 1 - I * M 4 2],
     ![I * M 0 1 - I * M 1 0 - M 3 4 - M 4 3,
      M 0 2 + M 2 0,
      M 1 2 + M 2 1,
      -M 0 0 - M 1 1 + M 2 2,
      -I * M 0 4 + M 1 3 - I * M 2 3 + M 3 1 + I * M 3 2 + I * M 4 0,
      M 0 4 + I * M 1 3 + M 2 3 - I * M 3 1 + M 3 2 + M 4 0,
      I * M 0 3 - M 1 4 - I * M 2 4 - I * M 3 0 - M 4 1 + I * M 4 2,
      -M 0 3 - I * M 1 4 + M 2 4 - M 3 0 + I * M 4 1 + M 4 2]])

/-- The scalar polynomial with coefficients f evaluated at the spinor z. -/
def read (z : Pair) (f : Fin 8 → ℂ) : ℂ :=
  let u := z 0
  let v := z 1
  f 0 + (-u*star u + v*star v)*f 1 + I*(star u*v-star v*u)*f 2 -
    (star u*v+star v*u)*f 3 + (u+star u)*f 4/2 + I*(star u-u)*f 5/2 +
    (v+star v)*f 6/2 + I*(star v-v)*f 7/2

theorem evaluates (M : Five) (z : Pair) (h : unitPoint z) :
    read z (source M).1 = (T z * M * (T z)ᴴ).trace ∧
    ∀ i, read z ((source M).2 i) = I * (clifford i * (T z * M * (T z)ᴴ)).trace := by
  simp only [unitPoint,Fin.sum_univ_two,Complex.star_def] at h
  constructor
  · norm_num [source,read,T,clifford,spinA,spinB,spinC,Matrix.trace,Matrix.mul_apply,
      Matrix.one_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,Complex.star_def,Complex.conj_I]
    ring_nf
    simp only [Complex.I_sq]
    linear_combination -(M 0 0 + M 1 1 + M 2 2) * h
  · intro i
    fin_cases i <;> norm_num [source,read,T,clifford,spinA,spinB,spinC,Matrix.trace,Matrix.mul_apply,
      Matrix.one_apply,Matrix.vecMul,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,Complex.star_def,Complex.conj_I] <;>
      ring_nf <;> simp only [Complex.I_sq,show I^3 = -I by rw [pow_succ,Complex.I_sq,neg_one_mul],show I^4 = 1 by rw [show (4:ℕ) = 2*2 from rfl,pow_mul,Complex.I_sq]; norm_num]
    · linear_combination -(I*M 1 2 - I*M 2 1) * h
    · linear_combination -(-I*M 0 2 + I*M 2 0) * h
    · linear_combination -(I*M 0 1 - I*M 1 0) * h

def delta (z v : Pair) (f : Band) : ℂ :=
  let a := z 0
  let b := z 1
  let c := v 0
  let d := v 1
  (-c*star a + -a*star c + (d*star b + b*star d))*f 1 +
    I*((star c*b + star a*d) - (star d*a + star b*c))*f 2 -
    ((star c*b + star a*d) + (star d*a + star b*c))*f 3 +
    (c+star c)*f 4/2 + I*(star c-c)*f 5/2 +
    (d+star d)*f 6/2 + I*(star d-d)*f 7/2

private theorem differentiate (z : ℝ → Pair) (t : ℝ) (v : Pair)
    (d : HasDerivAt z v t) (f : Band) :
    HasDerivAt (fun u => read (z u) f) (delta (z t) v f) t := by
  have a := hasDerivAt_pi.mp d 0
  have b := hasDerivAt_pi.mp d 1
  have conjugate (j : Fin 2) : HasDerivAt (fun s => star (z s j)) (star (v j)) t :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.mp d j)
  have ca := conjugate 0
  have cb := conjugate 1
  have p := ca.fun_mul b
  have q := cb.fun_mul a
  have h₁ := ((a.fun_neg.fun_mul ca).fun_add (b.fun_mul cb)).mul_const (f 1)
  have h₂ := ((p.fun_sub q).const_mul I).mul_const (f 2)
  have h₃ := (p.fun_add q).mul_const (f 3)
  have h₄ := ((a.fun_add ca).mul_const (f 4)).div_const 2
  have h₅ := (((ca.fun_sub a).const_mul I).mul_const (f 5)).div_const 2
  have h₆ := ((b.fun_add cb).mul_const (f 6)).div_const 2
  have h₇ := (((cb.fun_sub b).const_mul I).mul_const (f 7)).div_const 2
  exact (((((((h₁.const_add (f 0)).fun_add h₂).fun_sub h₃).fun_add h₄).fun_add h₅).fun_add h₆).fun_add h₇)

def Derivatives : Prop := ∀ (z : ℝ → Pair) (t : ℝ) (f : Band),
  (∀ i, HasDerivAt z (-(clifford i *ᵥ z t)) t →
    HasDerivAt (fun u => read (z u) f) (read (z t) (dx i f)) t) ∧
  (HasDerivAt z (I • z t) t →
    HasDerivAt (fun u => read (z u) f) (read (z t) (dt f)) t)

private theorem derivatives : Derivatives := by
  intro z t f
  constructor
  · intro i hz
    have h := differentiate z t _ hz f
    convert h using 1
    fin_cases i <;> norm_num [read,dx,delta,clifford,spinA,spinB,spinC,
      Matrix.mulVec,dotProduct,Fin.sum_univ_two,Complex.star_def] <;>
      ring_nf <;> simp [Complex.I_sq] <;> ring
  · intro hz
    have h := differentiate z t _ hz f
    convert h using 1
    norm_num [read,dt,delta,Complex.star_def]
    ring_nf
    simp [Complex.I_sq]
    ring

def light (z : Pair) (E B : Vector) (i : Fin 3) :=
  read z (E i) + I * read z (B i)

def observed (q : Source) (F : Vector × Vector) (z : Pair) :=
  Maxwell.Equation (light z F.1 F.2) (light z (dot F.1) (dot F.2))
    (fun i => light z (fun j => dx i (F.1 j)) (fun j => dx i (F.2 j)))
    (read z q.1) (fun i => read z (q.2 i))

private theorem observed_of_solves (s : Maxwell.Facts) (q : Source) (F : Vector × Vector)
    (h : solves q F) (z : Pair) : observed q F z := by
  obtain ⟨e,b,u,v⟩ := h
  have add (f g : Band) : read z (f+g) = read z f + read z g := by simp [read]; ring
  have sub (f g : Band) : read z (f-g) = read z f - read z g := by simp [read]; ring
  have two (f : Band) : read z ((2:ℂ) • f) = 2*read z f := by rw [two_smul ℂ,add,two_mul]
  have zero : read z 0 = 0 := by simp [read]
  apply (s.source _ _ _ _ _).mpr
  constructor
  · have t := congrArg (read z) b
    rw [div,add,add,zero] at t
    rw [← e,div,add,add]
    simp only [Maxwell.div,light]
    linear_combination I * t
  · funext i
    have t := congrArg (read z) (congrFun v i)
    simp only [Pi.add_apply,curl,Pi.zero_apply,add,sub,two,zero] at t
    rw [← u]
    simp only [Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Maxwell.curl,light,curl,sub,two]
    ring_nf
    simp only [Complex.I_sq]
    linear_combination -t

theorem conserved (M : Five) : dt (source M).1 + div (source M).2 = 0 := by
  funext k
  fin_cases k <;> simp [dt,div,dx,source] <;> ring

/-- The electric and magnetic coefficients computed from the source of M. They solve the four
Maxwell equations with this source exactly when M has trace zero. -/
def response (M : Five) : Vector × Vector :=
  (electric (source M).1 (source M).2,magnetic (source M).2)

private theorem exact_field (M : Five) (F : Vector × Vector) :
    solves (source M) F ↔ M.trace = 0 ∧ F = response M := by
  rw [criteria, and_iff_right (conserved M)]
  rfl

private theorem unique (M : Five) :
    (∃! F, solves (source M) F) ↔ M.trace = 0 := by
  constructor
  · rintro ⟨F,h,-⟩
    exact ((exact_field M F).mp h).1
  · intro h
    exact ⟨response M,(exact_field _ _).mpr ⟨h,rfl⟩,fun F k => ((exact_field M F).mp k).2⟩

private theorem uniform (M : Five) : (∃ F, solves (source M) F) ↔ M.trace = 0 := by
  exact ⟨fun ⟨F,h⟩ => ((exact_field M F).mp h).1,fun t => ((unique M).mpr t).exists⟩

/-- Four unit spinors, in evaluation order. -/
def sample (p : Fin 4) : Pair :=
  ![![1,0],![0,1],![(1+I)/2,(-1+I)/2],![(1-I)/2,(-1+I)/2]] p

/-- Three electric and three magnetic measurements at a point. -/
def channels (z : Pair) (M : Five) : Fin 6 → ℂ :=
  let E := (response M).1
  let B := (response M).2
  fun i => read z (![E 0,E 1,E 2,B 0,B 1,B 2] i)

def readout (M : Five) (p : Fin 4) := channels (sample p) M

private theorem sample_read (p : Fin 4) (f : Band) :
    read (sample p) f = ![f 0 - f 1 + f 4,f 0 + f 1 + f 6,
      f 0 - f 2 + (f 4 + f 5 - f 6 + f 7)/2,
      f 0 + f 3 + (f 4 - f 5 - f 6 + f 7)/2] p := by
  fin_cases p <;> norm_num [read,sample,Complex.star_def,Complex.conj_I] <;>
    ring_nf <;> (try simp only [Complex.I_sq]) <;> ring

private theorem isolate (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 : ℂ)
    (_h0 : -2*x8 + x17 - x20 = 0)
    (_h1 : x5 - x11 - 2*x14 + x19 = 0)
    (_h2 : x7 + x10 - x15 - 2*x18 = 0)
    (_h3 : 2*x0 + 2*x3 - 2*x9 + 2*x13 + x16 + x21 - 2*x24 = 0)
    (_h4 : x4 - 2*x7 - x10 - 2*x15 + x18 - 2*x23 = 0)
    (_h5 : 2*x5 + x6 - x11 - x14 - 2*x19 + 2*x22 = 0)
    (_h6 : -2*x10 + x15 + x18 = 0)
    (_h7 : -x5 - x9 - 2*x16 - x21 = 0)
    (_h8 : -x7 - x8 + x17 - 2*x20 = 0)
    (_h9 : -2*x0 + 2*x3 - 2*x11 + 2*x13 + x14 - x19 - 2*x24 = 0)
    (_h10 : -x4 - 2*x7 - x8 - 2*x17 - x20 - 2*x23 = 0)
    (_h11 : 2*x5 - x6 + x9 + x16 - 2*x21 + 2*x22 = 0)
    (_h12 : -2*x5 - 2*x8 + 2*x9 + 2*x10 + 2*x11 + x14 - x15 + x16 + x17 - x18 - x19 - x20 + x21 = 0)
    (_h13 : -x8 + x9 - x10 - x11 - 2*x14 + 2*x15 + 2*x16 + 2*x17 + x18 + x19 - x20 + x21 = 0)
    (_h14 : x8 + x9 + x10 - x11 + 2*x13 - x14 - x15 + x16 - x17 - 2*x18 + 2*x19 + 2*x20 + 2*x21 = 0)
    (_h15 : 4*x3 + 2*x4 - 2*x8 - 2*x9 - 2*x10 + 2*x11 + 4*x13 - x14 - x15 + x16 - x17 - x18 + x19 + x20 + x21 - 4*x24 = 0)
    (_h16 : 4*x1 - 4*x7 + x8 + x9 - x10 + x11 - 2*x14 - 2*x15 - 2*x16 + 2*x17 + x18 - x19 + x20 + x21 - 4*x23 = 0)
    (_h17 : 4*x5 + x8 - x9 - x10 - x11 + 2*x12 - x14 + x15 - x16 - x17 - 2*x18 - 2*x19 - 2*x20 + 2*x21 + 4*x22 = 0)
    (_h18 : 2*x7 - 2*x8 - 2*x9 + 2*x10 + 2*x11 + x14 - x15 - x16 + x17 - x18 - x19 - x20 - x21 = 0)
    (_h19 : -x8 + x9 + x10 - x11 + 2*x13 - 2*x14 - 2*x15 + 2*x16 + 2*x17 - x18 + x19 - x20 + x21 = 0)
    (_h20 : x8 + x9 + x10 + x11 + x14 - x15 + x16 - x17 - 2*x18 - 2*x19 + 2*x20 + 2*x21 = 0)
    (_h21 : 4*x3 - 2*x6 + 2*x8 - 2*x9 - 2*x10 + 2*x11 + 4*x13 - x14 - x15 + x16 + x17 - x18 + x19 - x20 + x21 - 4*x24 = 0)
    (_h22 : -4*x7 + x8 + x9 - x10 - x11 - 2*x12 + 2*x14 - 2*x15 - 2*x16 + 2*x17 + x18 + x19 + x20 + x21 - 4*x23 = 0)
    (_h23 : -4*x2 + 4*x5 + x8 - x9 + x10 - x11 - x14 - x15 - x16 - x17 + 2*x18 - 2*x19 - 2*x20 + 2*x21 + 4*x22 = 0)
    (_h24 : x0 + x1 + x2 + x3 + x24 = 0)
    : x0=0 ∧ x1=0 ∧ x2=0 ∧ x3=0 ∧ x4=0 ∧ x5=0 ∧ x6=0 ∧ x7=0 ∧ x8=0 ∧ x9=0 ∧ x10=0 ∧ x11=0 ∧ x12=0 ∧ x13=0 ∧ x14=0 ∧ x15=0 ∧ x16=0 ∧ x17=0 ∧ x18=0 ∧ x19=0 ∧ x20=0 ∧ x21=0 ∧ x22=0 ∧ x23=0 ∧ x24=0 := by
  grind (splits := 32) only

private theorem reconstruct (M : Five) (tr : M.trace = 0)
    (h : ∀ p i, readout M p i = 0) : M = 0 := by
  norm_num [Matrix.trace, Fin.sum_univ_succ] at tr
  have a0 := h 0 0
  have a1 := h 0 1
  have a2 := h 0 2
  have a3 := h 0 3
  have a4 := h 0 4
  have a5 := h 0 5
  have a6 := h 1 0
  have a7 := h 1 1
  have a8 := h 1 2
  have a9 := h 1 3
  have a10 := h 1 4
  have a11 := h 1 5
  have a12 := h 2 0
  have a13 := h 2 1
  have a14 := h 2 2
  have a15 := h 2 3
  have a16 := h 2 4
  have a17 := h 2 5
  have a18 := h 3 0
  have a19 := h 3 1
  have a20 := h 3 2
  have a21 := h 3 3
  have a22 := h 3 4
  have a23 := h 3 5
  simp [-neg_eq_zero,-mul_eq_zero,readout,channels,response,sample_read] at a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23
  norm_num [-neg_eq_zero,-mul_eq_zero,electric,magnetic,curl,dot,grad,weight,dt,dx,slow,mean,
    show (1:Fin 3)+2=0 from rfl,show (2:Fin 3)+1=0 from rfl,show (2:Fin 3)+2=1 from rfl] at a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23
  simp [-neg_eq_zero,-mul_eq_zero, source, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, smul_eq_mul] at a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23
  have hz : M 0 0 = 0 ∧ M 1 1 = 0 ∧ M 2 2 = 0 ∧ M 3 3 = 0 ∧ (M 0 1+M 1 0) = 0 ∧ (I*M 1 0-I*M 0 1) = 0 ∧ (M 0 2+M 2 0) = 0 ∧ (I*M 2 0-I*M 0 2) = 0 ∧ (M 0 3+M 3 0) = 0 ∧ (I*M 3 0-I*M 0 3) = 0 ∧ (M 0 4+M 4 0) = 0 ∧ (I*M 4 0-I*M 0 4) = 0 ∧ (M 1 2+M 2 1) = 0 ∧ (I*M 2 1-I*M 1 2) = 0 ∧ (M 1 3+M 3 1) = 0 ∧ (I*M 3 1-I*M 1 3) = 0 ∧ (M 1 4+M 4 1) = 0 ∧ (I*M 4 1-I*M 1 4) = 0 ∧ (M 2 3+M 3 2) = 0 ∧ (I*M 3 2-I*M 2 3) = 0 ∧ (M 2 4+M 4 2) = 0 ∧ (I*M 4 2-I*M 2 4) = 0 ∧ (M 3 4+M 4 3) = 0 ∧ (I*M 4 3-I*M 3 4) = 0 ∧ M 4 4 = 0 := by
    apply isolate
    · linear_combination 4 * a0
    · linear_combination 4 * a1
    · linear_combination 4 * a2
    · linear_combination 4 * a3
    · linear_combination 4 * a4
    · linear_combination 4 * a5
    · linear_combination 4 * a6
    · linear_combination 4 * a7
    · linear_combination 4 * a8
    · linear_combination 4 * a9
    · linear_combination 4 * a10
    · linear_combination 4 * a11
    · linear_combination 8 * a12
    · linear_combination 4 * a13
    · linear_combination 8 * a14
    · linear_combination 8 * a15
    · linear_combination 8 * a16
    · linear_combination 8 * a17
    · linear_combination 8 * a18
    · linear_combination 8 * a19
    · linear_combination 4 * a20
    · linear_combination 8 * a21
    · linear_combination 8 * a22
    · linear_combination 8 * a23
    · linear_combination tr
  clear a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 h tr
  rcases hz with ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,b17,b18,b19,b20,b21,b22,b23,b24⟩
  have z0 : M 1 0 - M 0 1 = 0 := mul_left_cancel₀ Complex.I_ne_zero (by linear_combination b5)
  have z1 : M 2 0 - M 0 2 = 0 := mul_left_cancel₀ Complex.I_ne_zero (by linear_combination b7)
  have z2 : M 3 0 - M 0 3 = 0 := mul_left_cancel₀ Complex.I_ne_zero (by linear_combination b9)
  have z3 : M 4 0 - M 0 4 = 0 := mul_left_cancel₀ Complex.I_ne_zero (by linear_combination b11)
  have z4 : M 2 1 - M 1 2 = 0 := mul_left_cancel₀ Complex.I_ne_zero (by linear_combination b13)
  have z5 : M 3 1 - M 1 3 = 0 := mul_left_cancel₀ Complex.I_ne_zero (by linear_combination b15)
  have z6 : M 4 1 - M 1 4 = 0 := mul_left_cancel₀ Complex.I_ne_zero (by linear_combination b17)
  have z7 : M 3 2 - M 2 3 = 0 := mul_left_cancel₀ Complex.I_ne_zero (by linear_combination b19)
  have z8 : M 4 2 - M 2 4 = 0 := mul_left_cancel₀ Complex.I_ne_zero (by linear_combination b21)
  have z9 : M 4 3 - M 3 4 = 0 := mul_left_cancel₀ Complex.I_ne_zero (by linear_combination b23)
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [Matrix.zero_apply] <;> grind only

namespace Inverse

private theorem source_affine (a : ℂ) (M N : Five) :
    source (a • M + N) = a • source M + source N := by
  apply Prod.ext
  · funext j
    fin_cases j <;> simp [source,Matrix.trace_add,Matrix.trace_smul] <;> ring
  · funext j k
    fin_cases j <;> fin_cases k <;> simp [source] <;> ring

private theorem dx_affine (i : Fin 3) (a : ℂ) (f g : Band) :
    dx i (a • f + g) = a • dx i f + dx i g := by
  fin_cases i <;> funext j <;> fin_cases j <;> simp [dx] <;> ring

private theorem dt_affine (a : ℂ) (f g : Band) :
    dt (a • f + g) = a • dt f + dt g := by
  funext j; fin_cases j <;> simp [dt] <;> ring

private theorem curl_affine (a : ℂ) (v w : Vector) :
    curl (a • v + w) = a • curl v + curl w := by
  funext i
  simp only [curl, Pi.add_apply, Pi.smul_apply, dx_affine]
  module

private theorem response_affine (a : ℂ) (M N : Five) :
    response (a • M + N) = a • response M + response N := by
  have s (f g : Band) : slow (a • f + g) = a • slow f + slow g := by
    funext k; fin_cases k <;> simp [slow]
  have m (f g : Band) : mean (a • f + g) = a • mean f + mean g := by
    funext k; fin_cases k <;> simp [mean]
  have w (f g : Band) : weight (a • f + g) = a • weight f + weight g := by
    rw [weight,weight,weight,s]; module
  simp only [response,source_affine,Prod.smul_fst,Prod.fst_add,Prod.smul_snd,Prod.snd_add]
  apply Prod.ext
  · funext i
    simp only [electric,Pi.smul_apply,Pi.add_apply,grad,dot,w,dx_affine,dt_affine,
      Prod.smul_fst,Prod.fst_add]
    module
  · funext i
    simp only [magnetic,curl_affine,Pi.smul_apply,Pi.add_apply,s,m,Prod.smul_snd,Prod.snd_add]
    module

end Inverse

theorem channels_affine (z : Pair) (a : ℂ) (M N : Five) :
    channels z (a • M + N) = a • channels z M + channels z N := by
  have h (f g : Band) : read z (a • f + g) = a * read z f + read z g := by
    simp [read]; ring
  simp only [channels,Inverse.response_affine,Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add]
  funext i
  fin_cases i <;> exact h _ _

variable {n : ℕ}

/-- Evaluate both fields at an arbitrary list of points. -/
def sampled (z : Fin n → Pair) : Five →ₗ[ℂ] (Fin n → Fin 6 → ℂ) where
  toFun M p := channels (z p) M
  map_add' M N := by
    funext p
    simpa using channels_affine (z p) 1 M N
  map_smul' a M := by
    funext p
    have hz : channels (z p) 0 = 0 := by
      simpa using (channels_affine (z p) 1 0 0).symm
    simpa [hz] using channels_affine (z p) a M 0

private theorem field_sub (M N : Five) (p : Fin 4) (i : Fin 6) :
    readout (M-N) p i = readout M p i - readout N p i :=
  congrFun (congrFun (map_sub (sampled sample) M N) p) i

theorem source_injective : Function.Injective source := by
  intro M N h
  have tr : M.trace = N.trace := congrArg (fun q : Source => q.1 0) h
  have eq : response M = response N := by rw [response,response,h]
  apply sub_eq_zero.mp
  apply reconstruct _ (by rw [Matrix.trace_sub,tr,sub_self])
  intro p i
  rw [field_sub]
  unfold readout channels
  rw [eq,sub_self]

structure Facts : Prop where
  derivatives : Derivatives
  evaluation : ∀ M z, unitPoint z → read z (source M).1 = MaxCurrent.density M z ∧
    ∀ i, read z ((source M).2 i) = MaxCurrent.flux M z i
  classification : ∀ q F, solves q F ↔ q.1 0 = 0 ∧ dt q.1 + div q.2 = 0 ∧
    F = (electric q.1 q.2,magnetic q.2)
  clifford : ∀ q F, solves q F → ∀ z, observed q F z
  current : ∀ M F, solves (source M) F ↔ M.trace = 0 ∧ F = response M
  unique : ∀ M, (∃! F, solves (source M) F) ↔ M.trace = 0
  pairing : ∀ M, (∃ F, solves (source M) F) ↔ MaxCurrent.preserves 3 M
  net : ∀ M t z, unitPoint z →
    ((∃ F, solves (source M) F) ↔ MaxCurrent.average (MaxCurrent.evolve M t) z = 0)
  samples : ∀ p, unitPoint (sample p)
  reconstruction : ∀ M N : Five, M.trace = 0 → N.trace = 0 → readout M = readout N → M = N

theorem facts (s : Maxwell.Facts) (c : MaxCurrent.Facts) (l : Closure.GaugeLift 3) :
    Facts where
  derivatives := derivatives
  evaluation := evaluates
  classification := criteria
  clifford := observed_of_solves s
  current := exact_field
  unique := unique
  pairing := fun M => (uniform M).trans (l M).2.1.symm
  net := by
    intro M t z h
    rw [(c.net M t z h).1]
    exact uniform M
  samples := by
    intro p
    fin_cases p <;> norm_num [unitPoint,sample,Fin.sum_univ_two,Complex.star_def,Complex.conj_I] <;>
      ring_nf <;> norm_num [Complex.I_sq,show starRingEnd ℂ 2 = 2 by
        rw [show (2:ℂ) = 1+1 by norm_num,map_add,map_one]]
  reconstruction := by
    intro M N m n h
    apply sub_eq_zero.mp
    apply reconstruct _ (by rw [Matrix.trace_sub,m,n,sub_zero])
    intro p i
    rw [field_sub,h,sub_self]

/-- Arbitrary complex values of the 24 channels at the four specified points
give exactly one traceless generator. Fewer points always leave a nonzero kernel. -/
structure Sampling : Prop where
  complete : ∀ y, ∃! M : Five, M.trace = 0 ∧ readout M = y
  minimal : ∀ {n : ℕ}, n < 4 → ∀ z : Fin n → Pair,
    ∃ M : Five, M ≠ 0 ∧ M.trace = 0 ∧ (fun p => channels (z p) M) = 0

open Module in
theorem sampling (r : Facts) : Sampling := by
  let data {n : ℕ} (z : Fin n → Pair) := (Matrix.traceLinearMap (Fin 5) ℂ ℂ).prod (sampled z)
  have dim : finrank ℂ Five = 25 := by
    simp [Five,finrank_matrix]
  have size (n : ℕ) : finrank ℂ (ℂ × (Fin n → Fin 6 → ℂ)) = 1 + n*6 := by
    simp [finrank_pi_fintype]
  constructor
  · intro y
    have inj : Function.Injective (data sample) := by
      intro M N eq
      have h : (M.trace,readout M) = (N.trace,readout N) := eq
      have t : (M - N).trace = 0 := by rw [Matrix.trace_sub,sub_eq_zero]; exact congrArg Prod.fst h
      have e : readout (M-N) = readout 0 := by
        change sampled sample (M-N) = sampled sample 0
        rw [map_sub,map_zero,sub_eq_zero]
        exact congrArg Prod.snd h
      exact sub_eq_zero.mp (r.reconstruction _ _ t (Matrix.trace_zero _ _) e)
    have onto := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := data sample) (by rw [dim,size])).mp inj
    obtain ⟨M,h⟩ := onto (0,y)
    exact ⟨M,⟨congrArg Prod.fst h,congrArg Prod.snd h⟩,
      fun N k => inj ((Prod.ext k.1 k.2).trans h.symm)⟩
  · intro n hn z
    by_contra no
    have inj : Function.Injective (data z) := by
      intro M N h
      by_contra ne
      have eq : data z (M-N) = 0 := by rw [map_sub,h,sub_self]
      exact no ⟨M-N,sub_ne_zero.mpr ne,congrArg Prod.fst eq,congrArg Prod.snd eq⟩
    have bad := LinearMap.finrank_le_finrank_of_injective (f := data z) inj
    rw [dim,size] at bad
    omega

namespace Inverse

/-- The combined complex field in the eight harmonics. -/
def lightField (q : Source) := electric q.1 q.2 + I • magnetic q.2

/-- The trace restores the uniform part of the density. -/
def decode (a : ℂ) (Z : Vector) : Source :=
  (div Z + ![a,0,0,0,0,0,0,0], -I • curl Z - dot Z)

theorem linear (a : ℂ) (M N : Five) :
    lightField (source (a • M + N)) =
      a • lightField (source M) + lightField (source N) := by
  change (response (a • M + N)).1 + I • (response (a • M + N)).2 =
    a • ((response M).1 + I • (response M).2) + ((response N).1 + I • (response N).2)
  rw [response_affine]
  simp only [Prod.smul_fst,Prod.fst_add,Prod.smul_snd,Prod.snd_add]
  module

/-- A conserved source in the eight harmonics is recovered from its mean density and its field. -/
private theorem recovers (h : Radiation.Facts) (q : Source)
    (c : dt q.1 + div q.2 = 0) : decode (q.1 0) (lightField q) = q := by
  obtain ⟨ρ,j⟩ := q
  let E := electric ρ j
  let B := magnetic j
  have e : grad (weight (ρ - mean ρ)) = grad (weight ρ) := by
    funext i k
    fin_cases i <;> fin_cases k <;> simp [grad,weight,dx,mean,slow] <;> rfl
  have s : solves (ρ - mean ρ,j) (E,B) := by
    apply (h.classification _ _).mpr
    refine ⟨by simp [mean], ?_, ?_⟩
    · change dt (ρ - mean ρ) + div j = 0
      rw [show dt (ρ - mean ρ) = dt ρ by simp [dt,mean]]
      exact c
    · simp only [E,B,electric,e]
  obtain ⟨b,d,f,g⟩ := s
  change div E = ρ - mean ρ at b
  change div B = 0 at d
  change curl B - dot E = j at f
  change curl E + dot B = 0 at g
  change decode (ρ 0) (E + I • B) = (ρ,j)
  rw [add_comm E]
  apply Prod.ext
  · have D : div (I • B + E) = I • div B + div E := by
      simp only [div,Pi.add_apply,Pi.smul_apply,dx_affine]
      module
    change div (I • B + E) + mean ρ = ρ
    rw [D,b,d,smul_zero,zero_add,sub_add_cancel]
  · have D : dot (I • B + E) = I • dot B + dot E := funext fun i => dt_affine I _ _
    change -I • curl (I • B + E) - dot (I • B + E) = j
    rw [curl_affine,D,smul_add,smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul,
      eq_neg_of_add_eq_zero_left g,← f]
    module

def coordinates : Five →ₗ[ℂ] ℂ × Vector where
  toFun M := (M.trace, lightField (source M))
  map_add' M N := by
    have l := linear 1 M N
    rw [one_smul,one_smul] at l
    exact Prod.ext (Matrix.trace_add M N) l
  map_smul' a M := by
    have z : lightField (source (0 : Five)) = 0 := by
      have b := linear 1 0 0
      rw [smul_zero,zero_add,one_smul] at b
      exact (add_left_cancel (b.symm.trans (add_zero _).symm))
    have l := linear a M 0
    rw [add_zero,z,add_zero] at l
    exact Prod.ext (Matrix.trace_smul a M) l

private theorem injective (h : Radiation.Facts) : Function.Injective coordinates := by
  suffices ∀ M, coordinates M = 0 → M = 0 from
    fun M N eq => sub_eq_zero.mp (this (M - N) (by rw [map_sub,eq,sub_self]))
  intro M m
  have r (N : Five) : decode (coordinates N).1 (coordinates N).2 = source N :=
    recovers h _ (conserved N)
  have e : source M = source 0 := by rw [← r M, ← r 0, m, map_zero]
  apply h.reconstruction M 0 (congrArg Prod.fst m) (by simp)
  funext p i
  simp only [readout,channels,response,e]

private theorem bijective (h : Radiation.Facts) : Function.Bijective coordinates := by
  have d : Module.finrank ℂ Five = Module.finrank ℂ (ℂ × Vector) := by
    simp [Five,Vector,Band,Module.finrank_matrix,Module.finrank_prod,
      Module.finrank_pi_fintype]
  exact ⟨injective h,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank d).mp (injective h)⟩

structure Facts : Prop where
  bijection : Function.Bijective coordinates
  conserved_iff : ∀ q : Source, (∃! M, source M = q) ↔ dt q.1 + div q.2 = 0
  recover : ∀ q : Source, dt q.1 + div q.2 = 0 → decode (q.1 0) (lightField q) = q
  arbitrary : ∀ a Z,
    let q := decode a Z
    dt q.1 + div q.2 = 0 ∧ q.1 0 = a ∧ lightField q = Z
  kernel : ∀ M : Five, lightField (source M) = 0 ↔ M = (M.trace / 2) • W

theorem facts (h : Radiation.Facts) : Facts := by
  obtain ⟨inj,onto⟩ := bijective h
  have r (M : Five) : decode (coordinates M).1 (coordinates M).2 = source M :=
    recovers h _ (conserved M)
  have s : Function.Injective source := by
    intro M N e
    apply inj
    change ((source M).1 0,lightField (source M)) = ((source N).1 0,lightField (source N))
    rw [e]
  have any (a : ℂ) (Z : Vector) :
      let q := decode a Z
      dt q.1 + div q.2 = 0 ∧ q.1 0 = a ∧ lightField q = Z := by
    obtain ⟨M,m⟩ := onto (a,Z)
    have e : decode a Z = source M := by simpa only [m] using r M
    dsimp only
    rw [e]
    exact ⟨conserved M,congrArg Prod.fst m,congrArg Prod.snd m⟩
  refine ⟨⟨inj,onto⟩,?_,recovers h,any,?_⟩
  · intro q
    constructor
    · rintro ⟨M,rfl,-⟩
      exact conserved M
    · intro c
      obtain ⟨M,m⟩ := onto (q.1 0,lightField q)
      have e := r M
      rw [m] at e
      have eq := e.symm.trans (recovers h q c)
      exact ⟨M,eq,fun N n => s (n.trans eq.symm)⟩
  · intro M
    have wEq (a : ℂ) : decode a 0 = source ((a / 2) • W) := by
      rw [Physics.Gauge.fixed]
      apply Prod.ext
      · funext j
        fin_cases j <;> norm_num [decode,div,dx,source,w,Matrix.trace,
          Matrix.diagonal_apply,Fin.sum_univ_succ]
      · funext i j
        fin_cases i <;> fin_cases j <;> norm_num [decode,curl,dx,dot,dt,source,
          w,Matrix.diagonal_apply]
    constructor
    · intro e
      apply s
      change (coordinates M).2 = 0 at e
      rw [← r M,e]
      exact wEq _
    · intro e
      rw [e,← wEq]
      exact (any _ _).2.2

end Inverse
end
end Physics.Radiation
