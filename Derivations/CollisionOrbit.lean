module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Derivations.ResolvedTransport

@[expose] public section

/-! The existing thermal pulse on a quartic transition. This is a controlled
operation in the field algebra. The unforced time flow fixes each occupation.
No kinetic equation, collision rate, or factorization axiom is imposed.
-/
namespace Physics.CollisionOrbit
noncomputable section
open FieldTheory.Vacuum FieldTheory.Vacuum.WeylBasis FieldTheory.Vacuum.WeylOccupation
open Equilibrium.Heat Foundation.Root Filter Topology NormedSpace
open ResolvedTransport (transition defect pauli)
local notation "A" => FieldAlgebra
local notation "St" => State FieldAlgebra
local notation "N" => Equilibrium.Heat.number
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 180000
variable {i j k l : Mode}

structure Four (i j k l : Mode) : Prop where
  ij : i ≠ j
  ik : i ≠ k
  il : i ≠ l
  jk : j ≠ k
  jl : j ≠ l
  kl : k ≠ l

private theorem other' (d : i ≠ j) (b : Bool) : Commute (star (lower i)) (click j b) := by
  have a := congrArg star (other d b).eq
  rw [star_mul,star_mul,(click_proj _ _).isSelfAdjoint.star_eq] at a
  exact a.symm

private theorem link (x y : A) (p : A) (h : star x * x = p) (c : Commute y p) :
    star (x*y) * (x*y) = star y*y*p := by
  rw [star_mul,mul_assoc,← mul_assoc (star x),h,← c.eq,mul_assoc]

private theorem initial (d : Four i j k l) :
    star (transition i j k l) * transition i j k l =
      (1-N k)*(1-N l)*N i*N j := by
  have a : star (star (lower k)) * star (lower k) = 1-N k := by
    rw [star_star,eq_sub_of_add_eq (mixed k)]
  have b := link _ _ _ a (other' d.kl.symm false)
  change star (star (lower k) * star (lower l)) * _ = _ * _ * (1-N k) at b
  rw [star_star,eq_sub_of_add_eq (mixed l)] at b
  have c := link _ _ _ b ((other d.il false).mul_right (other d.ik false))
  have e := link _ _ _ c ((other d.ij.symm true).mul_right
    ((other d.jl false).mul_right (other d.jk false)))
  change star (transition i j k l) * transition i j k l = N j * (N i * ((1-N l)*(1-N k))) at e
  rw [e]
  have u := event_comm (click_proj l false) false (other d.kl false)
  have v := event_comm ((click_proj l false).mul (click_proj k false) u)
    true ((other d.il false).mul_right (other d.ik false))
  have w := event_comm ((number_proj i).mul
    ((click_proj l false).mul (click_proj k false) u) v.symm)
    true ((other d.ij.symm true).mul_right ((other d.jl false).mul_right (other d.jk false)))
  exact w.eq.symm.trans (congrArg (· * N j) (v.eq.symm.trans (congrArg (· * N i) u.eq)))

private theorem inverse (i j k l : Mode) : star (transition i j k l) = transition k l i j := by
  have a := congrArg star (anticomm i j)
  rw [star_mul,star_neg,star_mul] at a
  rw [transition,transition,star_mul,star_mul,star_mul,star_star,star_star,
    ← mul_assoc,a,anticomm l k,neg_mul,mul_neg,neg_neg]
  simp only [mul_assoc]

private theorem left (d : Four i j k l) :
    N i * transition i j k l = 0 ∧ transition i j k l * N i = transition i j k l := by
  have m : N i * lower i = 0 := by rw [Equilibrium.Heat.number,mul_assoc,square,mul_zero]
  have p : lower i * N i = lower i := by
    rw [Equilibrium.Heat.number,← mul_assoc,eq_sub_of_add_eq (mixed i),sub_mul,one_mul,m,sub_zero]
  have a : Commute (N i) (star (lower k)*star (lower l)) :=
    ((other' d.ik.symm true).mul_left (other' d.il.symm true)).symm
  have b : Commute (lower j) (N i) := other d.ij.symm true
  constructor
  · rw [transition,← mul_assoc,← mul_assoc,a.eq,mul_assoc _ (N i),m,mul_zero,zero_mul]
  rw [transition,mul_assoc _ (lower j),b.eq,← mul_assoc, mul_assoc _ (lower i),p]

private theorem right (d : Four i j k l) :
    N k * transition i j k l = transition i j k l ∧ transition i j k l * N k = 0 := by
  have h := left (i:=k) (j:=l) (k:=i) (l:=j)
    ⟨d.kl,d.ik.symm,d.jk.symm,d.il.symm,d.jl.symm,d.ij⟩
  constructor
  · simpa only [star_mul,inverse,(number_proj k).isSelfAdjoint.star_eq] using congrArg star h.2
  simpa only [star_mul,inverse,(number_proj k).isSelfAdjoint.star_eq,star_zero] using congrArg star h.1

private theorem swap (i j k l : Mode) : transition j i k l = -transition i j k l := by
  rw [transition,transition,mul_assoc _ (lower j),anticomm j i,mul_neg,← mul_assoc]

private theorem swap' (i j k l : Mode) : transition i j l k = -transition i j k l := by
  rw [← inverse,swap,star_neg,inverse]

private theorem partialIso (d : Four i j k l) :
    transition i j k l * transition i j k l = 0 ∧
    transition i j k l * (star (transition i j k l) * transition i j k l) = transition i j k l := by
  let X := transition i j k l
  obtain ⟨m,n⟩ := left d
  have u := (left (i:=j) (j:=i) (k:=k) (l:=l)
    ⟨d.ij.symm,d.jk,d.jl,d.ik,d.il,d.kl⟩).2
  rw [swap,neg_mul,neg_inj] at u
  have v := (right (i:=i) (j:=j) (k:=l) (l:=k)
    ⟨d.ij,d.il,d.ik,d.jl,d.jk,d.kl.symm⟩).2
  rw [swap',neg_mul,neg_eq_zero] at v
  constructor
  · exact calc
      X * X = (X * N i) * X := by rw [show X * N i = X from n]
      _ = 0 := by rw [mul_assoc,m,mul_zero]
  rw [initial d,← mul_assoc,← mul_assoc,← mul_assoc,mul_sub _ _ (N k),mul_one,(right d).2,sub_zero,
    mul_sub,mul_one,v,sub_zero,n,u]

def drive (X : A) := Complex.I • (X-star X)
def D (X : A) := X*star X - star X*X
def C (X : A) := X + star X
def G (X : A) := star X-X

theorem drive_star (X : A) : star (drive X) = drive X := by
  simp [drive,star_smul,← smul_neg]

private theorem brackets {X Y : A} (h0 : X*X = 0) (hp : X*(star X*X) = X)
    (hy : star Y = Y) (a : Y*X = 0) (b : X*Y = X) :
    G X * Y - Y * G X = -C X ∧
    G X * C X - C X * G X = -(2:ℝ) • D X ∧
    G X * D X - D X * G X = (2:ℝ) • C X := by
  have e := congrArg star a
  have f := congrArg star b
  rw [star_mul,hy,star_zero] at e
  rw [star_mul,hy] at f
  have e0 := congrArg star h0
  rw [star_mul,star_zero] at e0
  have p := congrArg star hp
  rw [star_mul,star_mul,star_star,mul_assoc] at p
  refine ⟨?_,?_,?_⟩
  · rw [G,C,sub_mul,mul_sub,a,b,e,f]; abel
  · simp only [G,C,D,sub_mul,mul_sub,add_mul,mul_add,neg_smul,two_smul]
    abel
  simp only [G,D,C,sub_mul,mul_sub,two_smul,mul_assoc,h0,e0,p,hp,mul_zero]
  rw [← mul_assoc (star X) (star X),e0,zero_mul,← mul_assoc X X,h0,zero_mul]
  abel

def orbit (X Y : A) (s : ℝ) :=
  Y + (Real.sin s)^2 • D X - (Real.sin s * Real.cos s) • C X

private theorem orbit_derivative {X Y : A} (h0 : X*X = 0) (hp : X*(star X*X) = X)
    (hy : star Y = Y) (a : Y*X = 0) (b : X*Y = X) (s : ℝ) :
    HasDerivAt (orbit X Y) (G X * orbit X Y s - orbit X Y s * G X) s := by
  obtain ⟨p,q,r⟩ := brackets h0 hp hy a b
  have u := ((((Real.hasDerivAt_sin s).pow 2).smul_const (D X)).const_add Y).sub
    (((Real.hasDerivAt_sin s).mul (Real.hasDerivAt_cos s)).smul_const (C X))
  have eq : G X * orbit X Y s - orbit X Y s * G X =
      -(C X) + (Real.sin s)^2 • ((2:ℝ) • C X) -
        (Real.sin s * Real.cos s) • (-(2:ℝ) • D X) := by
    rw [← p,← q,← r]
    simp only [orbit,mul_add,add_mul,sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,smul_sub]
    abel
  rw [eq]
  convert u using 1
  · rfl
  simp only [pow_one,Nat.cast_ofNat,show 2 - 1 = (1:ℕ) by decide]
  rw [show Real.cos s * Real.cos s = 1 - Real.sin s ^ 2 by
    nlinarith [Real.sin_sq_add_cos_sq s]]
  module

theorem pulse_eq {X Y : A} (h0 : X*X = 0) (hp : X*(star X*X) = X)
    (hy : star Y = Y) (a : Y*X = 0) (b : X*Y = X) (s : ℝ) :
    pulse (drive X) Y s = orbit X Y s := by
  let f := fun t : ℝ => exp (t • (-G X)) * orbit X Y t * exp (t • G X)
  have d (t : ℝ) : HasDerivAt f 0 t := by
    have h := orbit_derivative h0 hp hy a b t
    have k := ((hasDerivAt_exp_smul_const (-G X) t).fun_mul h).fun_mul
      (hasDerivAt_exp_smul_const' (G X) t)
    simpa only [f,mul_neg,neg_mul,mul_add,mul_assoc,sub_eq_add_neg,neg_add_cancel_left,neg_add_cancel] using k
  have e := is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) 0 s
  have z : orbit X Y 0 = Y := by simp [orbit]
  have u : exp (s • G X) * exp (s • (-G X)) = 1 := by
    have ball (x : A) : x ∈ Metric.eball 0 (expSeries ℝ A).radius :=
      (expSeries_radius_eq_top ℝ A).symm ▸ edist_lt_top _ _
    rw [smul_neg, ← exp_add_of_commute_of_mem_ball (Commute.refl _).neg_right (ball _) (ball _),
      add_neg_cancel, exp_zero]
  simp only [f,zero_smul,exp_zero,z,one_mul,mul_one] at e
  have w : Complex.I • drive X = G X := by
    rw [drive,smul_smul,Complex.I_mul_I,neg_one_smul,neg_sub,G]
  conv => lhs; rw [pulse,w,e,← mul_assoc,← mul_assoc,u,one_mul,mul_assoc,u,mul_one]

def population (q : Mode → ℝ) (i : Mode) := q i / (1 + q i)

variable {q : Mode → ℝ} {φ : St}

private theorem factor (h : Fits q φ) (pos : ∀ m, 0 ≤ q m)
    {Y : A} (comm : Commute (lower i) Y) :
    φ (Y * N i) = (population q i:ℂ) * φ Y := by
  have u := h.2 i (Y * star (lower i))
  rw [mul_assoc,← mul_assoc (lower i),comm.eq,mul_assoc,eq_sub_of_add_eq (mixed i),
    mul_sub,mul_one,map_sub] at u
  change φ (Y * N i) = (q i : ℂ) * (φ Y - φ (Y * N i)) at u
  rw [population,Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_one,div_mul_eq_mul_div]
  apply (eq_div_iff (by exact_mod_cast
    (show 1 + q i ≠ 0 from ne_of_gt (by linarith [pos i])))).mpr
  linear_combination u

private theorem single (h : Fits q φ) (pos : ∀ m, 0 ≤ q m) (i : Mode) :
    φ (N i) = (population q i:ℂ) := by
  simpa only [one_mul,h.1,mul_one] using factor h pos (Commute.one_right (lower i))

private theorem pair (h : Fits q φ) (pos : ∀ m, 0 ≤ q m) (d : i ≠ j) :
    φ (N i * N j) = (population q i:ℂ) * (population q j:ℂ) := by
  rw [factor (i:=j) (Y:=N i) h pos (other d.symm true),single h pos,mul_comm]

private theorem weight (h : Fits q φ) (pos : ∀ m, 0 ≤ q m) (d : Four i j k l) :
    φ (star (transition i j k l) * transition i j k l) =
      ((population q i * population q j * (1-population q k) * (1-population q l):ℝ):ℂ) := by
  have u : Commute (lower j) ((1-N k)*(1-N l)*N i) :=
    ((other d.jk false).mul_right (other d.jl false)).mul_right (other d.ij.symm true)
  have v : Commute (lower i) ((1-N k)*(1-N l)) :=
    (other d.ik false).mul_right (other d.il false)
  rw [initial d, factor h pos u, factor h pos v, sub_mul,one_mul,mul_sub,mul_one,
    map_sub,map_sub,map_sub,h.1,single h pos,single h pos,pair h pos d.kl]
  push_cast
  ring

private theorem diagonal (h : Fits q φ) (d : Four i j k l) :
    φ (C (transition i j k l)) = 0 := by
  obtain ⟨a,b⟩ := left d
  have t := (h.2 i).central (transition i j k l)
  rw [a,b,map_zero] at t
  have e := congrArg star a
  have f := congrArg star b
  rw [star_mul,(number_proj i).isSelfAdjoint.star_eq,star_zero] at e
  rw [star_mul,(number_proj i).isSelfAdjoint.star_eq] at f
  have u := (h.2 i).central (star (transition i j k l))
  rw [e,f,map_zero] at u
  rw [C,map_add,← t,u,zero_add]

private theorem gain (h : Fits q φ) (pos : ∀ m, 0 ≤ q m) (d : Four i j k l) :
    φ (D (transition i j k l)) = (pauli (population q) i j k l : ℂ) := by
  have u := weight h pos (i:=k) (j:=l) (k:=i) (l:=j)
    ⟨d.kl,d.ik.symm,d.jk.symm,d.il.symm,d.jl.symm,d.ij⟩
  rw [inverse] at u
  rw [D,map_sub,weight h pos d,inverse,u,pauli,Complex.ofReal_sub]

def observed (φ : St) (X Y : A) (s : ℝ) := (φ (pulse (drive X) Y s)).re

def changeOf (q : Mode → ℝ) (i j k l : Mode) (s : ℝ) :=
  Real.sin s ^ 2 * pauli (population q) i j k l

private theorem reading (h : Fits q φ) (pos : ∀ m, 0 ≤ q m) (d : Four i j k l)
    {Y : A} (sy : star Y = Y) (a : Y*transition i j k l = 0)
    (b : transition i j k l * Y = transition i j k l) (s : ℝ) :
    observed φ (transition i j k l) Y s = (φ Y).re + changeOf q i j k l s := by
  obtain ⟨h0,hp⟩ := partialIso d
  rw [observed,pulse_eq h0 hp sy a b,orbit,← Complex.coe_smul,← Complex.coe_smul,
    map_sub,map_add,map_smul,map_smul,diagonal h d,gain h pos d]
  rw [smul_zero,sub_zero,smul_eq_mul,← Complex.ofReal_mul,Complex.add_re,Complex.ofReal_re]
  rfl

private theorem arriving (h : Fits q φ) (pos : ∀ m, 0 ≤ q m) (d : Four i j k l)
    {m : Mode} (a : N m*transition i j k l = transition i j k l)
    (b : transition i j k l * N m = 0) (s : ℝ) :
    observed φ (transition i j k l) (N m) s = population q m - changeOf q i j k l s := by
  have e := reading h pos d (Y:=1-N m)
    (by rw [star_sub,star_one,(number_proj m).isSelfAdjoint.star_eq])
    (by rw [sub_mul,one_mul,a,sub_self]) (by rw [mul_sub,mul_one,b,sub_zero]) s
  have u (B : A) : exp (s • B) * exp (s • (-B)) = 1 := by
    have ball (x : A) : x ∈ Metric.eball 0 (expSeries ℝ A).radius :=
      (expSeries_radius_eq_top ℝ A).symm ▸ edist_lt_top _ _
    rw [smul_neg, ← exp_add_of_commute_of_mem_ball (Commute.refl _).neg_right (ball _) (ball _),
      add_neg_cancel, exp_zero]
  rw [observed,pulse,mul_sub,mul_one,sub_mul,u,map_sub,map_sub,h.1,single h pos,Complex.sub_re,
    Complex.sub_re,Complex.ofReal_re] at e
  unfold observed pulse
  linarith

/-- The first four entries give the occupations after the pulse. The fifth gives the two-point
function of `i` and `j` after the pulse minus the product of the first two occupations, which is the
correlation that the occupations alone discard. -/
def Measurements (φ : St) (q : Mode → ℝ) (i j k l : Mode) (s : ℝ) : Prop :=
  let X := transition i j k l
  let f := population q
  let z := changeOf q i j k l s
  observed φ X (N i) s = f i + z ∧ observed φ X (N j) s = f j + z ∧
  observed φ X (N k) s = f k - z ∧ observed φ X (N l) s = f l - z ∧
  observed φ X (N i * N j) s - observed φ X (N i) s * observed φ X (N j) s =
    z * (1 - f i - f j - z)

theorem finite_pulse (h : Fits q φ) (pos : ∀ m, 0 ≤ q m) (d : Four i j k l)
    (s : ℝ) : Measurements φ q i j k l s := by
  obtain ⟨a,b⟩ := left d
  obtain ⟨c,e⟩ := right d
  obtain ⟨a',b'⟩ := left (i:=j) (j:=i) (k:=k) (l:=l)
    ⟨d.ij.symm,d.jk,d.jl,d.ik,d.il,d.kl⟩
  rw [swap,mul_neg,neg_eq_zero] at a'
  rw [swap,neg_mul,neg_inj] at b'
  obtain ⟨c',e'⟩ := right (i:=i) (j:=j) (k:=l) (l:=k)
    ⟨d.ij,d.il,d.ik,d.jl,d.jk,d.kl.symm⟩
  rw [swap',mul_neg,neg_inj] at c'
  rw [swap',neg_mul,neg_eq_zero] at e'
  have first := reading h pos d (number_proj i).isSelfAdjoint.star_eq a b s
  have second := reading h pos d (number_proj j).isSelfAdjoint.star_eq a' b' s
  rw [single h pos,Complex.ofReal_re] at first second
  have comm : Commute (N i) (N j) := event_comm (number_proj i) true (other d.ij.symm true)
  have joint := reading h pos d ((number_proj i).mul (number_proj j) comm).isSelfAdjoint.star_eq
    (by rw [mul_assoc,a',mul_zero]) (by rw [← mul_assoc,b,b']) s
  refine ⟨first,second,arriving h pos d c e s,arriving h pos d c' e' s,?_⟩
  rw [joint,first,second,pair h pos d.ij,← Complex.ofReal_mul,Complex.ofReal_re]
  ring

/-- The kinetic derivative at the supplied state, with squared impulse as the variable. -/
theorem kinetic (h : Fits q φ) (pos : ∀ m, 0 ≤ q m) (d : Four i j k l) :
    Tendsto (fun t : ℝ => (observed φ (transition i j k l) (N i) (Real.sqrt t) -
      population q i)/t) (𝓝[>] 0) (𝓝 (pauli (population q) i j k l)) := by
  have v : Tendsto (fun t : ℝ => Real.sinc (Real.sqrt t)) (𝓝[>] 0) (𝓝 1) := by
    simpa [Function.comp_def] using
      (Real.continuous_sinc.tendsto _).comp (Real.continuous_sqrt.continuousWithinAt
        (x:= (0:ℝ)) (s:=Set.Ioi 0))
  have m := (v.pow 2).mul_const (pauli (population q) i j k l)
  rw [one_pow,one_mul] at m
  apply m.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  rw [(finite_pulse h pos d _).1,add_sub_cancel_left,changeOf,Real.sinc_of_ne_zero
    (Real.sqrt_pos.2 ht').ne',div_pow,Real.sq_sqrt ht'.le]
  ring

private theorem even_readout (h : Fits q φ) {X Y : A} {m : Mode}
    (a : N m * X + X * N m = X) (b : Commute Y (N m)) (s : ℝ) :
    φ (pulse (drive X) Y s) = φ (pulse (drive X) Y (-s)) := by
  let : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  let U := reflection m
  have anti : U * X = -(X * U) := by
    change (1 - (N m+N m)) * X = -(X * (1 - (N m+N m)))
    rw [sub_mul,mul_sub,one_mul,mul_one,add_mul,mul_add,eq_sub_of_add_eq a]
    abel
  have u : star U = U := by
    simp only [U,reflection,star_sub,star_one,star_add,(number_proj m).isSelfAdjoint.star_eq]
  have c := congrArg star anti
  rw [star_mul,star_neg,star_mul,u] at c
  have cg : U * G X = -(G X * U) := by
    rw [G,mul_sub,sub_mul,anti,c]
    abel
  have cy : U * Y = Y * U :=
    ((Commute.one_right Y).sub_right (b.add_right b)).symm.eq
  have e : SemiconjBy U (s • G X) ((-s) • G X) := by
    rw [SemiconjBy,mul_smul_comm,smul_mul_assoc,cg,neg_smul,smul_neg]
  have e' : SemiconjBy U (s • (-G X)) ((-s) • (-G X)) := by
    rw [SemiconjBy,mul_smul_comm,smul_mul_assoc,mul_neg,neg_mul,cg,neg_smul,smul_neg]
  have eq : U * pulse (drive X) Y s = pulse (drive X) Y (-s) * U := by
    have w : Complex.I • drive X = G X := by
      rw [drive,smul_smul,Complex.I_mul_I,neg_one_smul,neg_sub,G]
    rw [pulse,pulse,w,← mul_assoc,← mul_assoc,e.exp_right.eq,mul_assoc _ U,cy,
      ← mul_assoc,mul_assoc _ U,e'.exp_right.eq,← mul_assoc]
  have cent (Z : A) : φ (U * Z) = φ (Z * U) := by
    simp only [U,reflection,sub_mul,mul_sub,add_mul,mul_add,one_mul,mul_one,map_sub,map_add,
      (h.2 m).central]
  have inv : U * U = 1 := involution m
  have z := cent (pulse (drive X) Y s * U)
  rw [← mul_assoc,eq,mul_assoc,mul_assoc,inv,mul_one,mul_one] at z
  exact z.symm

/-- Equality of the complete quadratic one-body data at opposite angles.
A mode absent from the requested matrix entry flips the generator, commutes
with the entry, and leaves the input state invariant. -/
theorem one_body (h : Fits q φ) (d : Four i j k l) (s : ℝ) (u v : Mode) :
    let X := transition i j k l
    let Y := star (lower u) * lower v
    φ (pulse (drive X) Y s) = φ (pulse (drive X) Y (-s)) := by
  have a : ∃ m : Mode, u ≠ m ∧ v ≠ m ∧
      N m * transition i j k l + transition i j k l * N m = transition i j k l := by
    have alt : (u ≠ i ∧ v ≠ i) ∨ (u ≠ j ∧ v ≠ j) ∨ (u ≠ k ∧ v ≠ k) := by
      obtain ⟨_,_,_,_,_,_⟩ := d
      grind
    rcases alt with ⟨x,y⟩|⟨x,y⟩|⟨x,y⟩
    · exact ⟨i,x,y,by rw [(left d).1,(left d).2,zero_add]⟩
    · obtain ⟨a,b⟩ := left (i:=j) (j:=i) (k:=k) (l:=l)
        ⟨d.ij.symm,d.jk,d.jl,d.ik,d.il,d.kl⟩
      rw [swap,mul_neg,neg_eq_zero] at a
      rw [swap,neg_mul,neg_inj] at b
      exact ⟨j,x,y,by rw [a,b,zero_add]⟩
    exact ⟨k,x,y,by rw [(right d).1,(right d).2,add_zero]⟩
  obtain ⟨m,x,y,z⟩ := a
  exact even_readout h z ((other' x true).mul_left (other y true)) s

/-- The derivative of the observed occupation of `i` in the pulse angle `s` is `sin (2*s)` times the
gain/loss term `pauli`. It changes sign when `s` is replaced by `-s`. -/
theorem velocity (h : Fits q φ) (pos : ∀ m, 0 ≤ q m) (d : Four i j k l) (s : ℝ) :
    HasDerivAt (observed φ (transition i j k l) (N i))
      (Real.sin (2*s) * pauli (population q) i j k l) s := by
  have z := funext fun t => (finite_pulse h pos d t).1
  rw [z]
  have u := (((Real.hasDerivAt_sin s).pow 2).mul_const (pauli (population q) i j k l)).const_add
    (population q i)
  simpa only [Real.sin_two_mul,changeOf,show 2 - 1 = (1:ℕ) by decide,pow_one,Nat.cast_ofNat]
    using! u

universe u v
variable {L : Type u} {T : Type v} {S : Consequence L T}
    {y : (ℝ → Trial) × AllScales}

private theorem base (r : Entailment.run S y) : Consequences y.2 := by
  rw [((determination.entailment S).complete y |>.mp r).2]
  exact determination.{0,0}.direct.physics _ ((determination.{0,0}.direct.answer _).mpr rfl)

/-- The 0+3 ↔ 1+2 shell channel is resonant. Every solution supplies such modes. -/
theorem resonant (r : Entailment.run S y) :
    ∃ i j k l : Mode, Four i j k l ∧ defect i j k l = 0 := by
  have avail (n : ℕ) : ∃ k : Mode, gap k = (n:ℝ)+3/2 := by
    obtain ⟨m,hm⟩ := (base r).realized n
    exact ⟨m, by rw [gap,hm,abs_neg,abs_of_nonneg (by positivity)]⟩
  obtain ⟨i,hi⟩ := avail 0
  obtain ⟨j,hj⟩ := avail 3
  obtain ⟨k,hk⟩ := avail 1
  obtain ⟨l,hl⟩ := avail 2
  norm_num at hi hj hk hl
  refine ⟨i,j,k,l,?_,?_⟩
  · constructor <;> intro h <;> linarith [congrArg gap h]
  unfold defect
  linarith

/-- A normalized state and a self-adjoint observable selected entirely inside the same solution.
Thermal populations balance, but other schedules need not. The pulse commutes with free evolution on
resonance. -/
theorem fromRun (r : Entailment.run S y) (H : ℝ) (b : Temp) :
    ∃ i j k l : Mode, Four i j k l ∧ defect i j k l = 0 ∧
      (∀ t, (y.2.2 H).flow t (drive (transition i j k l)) = drive (transition i j k l)) ∧
      pauli (ResolvedTransport.occupation y.2 H b) i j k l = 0 ∧
      ∀ q : Mode → ℝ, (∀ m, 0 ≤ q m) → ∃! φ : St, Fits q φ ∧
        (∀ s, Measurements φ q i j k l s) ∧
        Tendsto (fun t : ℝ => (observed φ (transition i j k l) (N i) (Real.sqrt t) -
          population q i)/t) (𝓝[>] 0) (𝓝 (pauli (population q) i j k l)) := by
  obtain ⟨i,j,k,l,d,w⟩ := resonant r
  obtain ⟨e,z⟩ := ResolvedTransport.binary r H b i j k l
  refine ⟨i,j,k,l,d,w,?_,z.mpr w,?_⟩
  · intro t
    have eq := e t
    rw [w] at eq
    simp only [Evolution.phase,mul_zero,neg_zero,Complex.ofReal_zero,zero_mul,
      Complex.exp_zero,one_smul] at eq
    rw [drive,map_smul,map_sub,map_star,eq]
  · intro p pos
    obtain ⟨ψ,h,one⟩ := (base r).schedules p pos
    exact ⟨ψ,⟨h,finite_pulse h pos d,kinetic h pos d⟩,fun _ u => one _ u.1⟩

def matrix (φ : St) (X : A) (s : ℝ) (u v : Mode) :=
  φ (pulse (drive X) (star (lower u) * lower v) s)

/-- The one-body matrices at pulse angles π/4 and −π/4
coincide. The derivatives of one occupation at those angles
are −1/4 and 1/4 respectively. Thus neither the one-body
matrix nor a projection of it determines that derivative. -/
theorem loss (r : Entailment.run S y) :
    ∃ i j k l : Mode, Four i j k l ∧ defect i j k l = 0 ∧ ∃ φ : St, φ 1 = 1 ∧
      let X := transition i j k l
      let t := Real.pi / 4
      matrix φ X t = matrix φ X (-t) ∧
      HasDerivAt (observed φ X (N i)) (-1/4) t ∧
      HasDerivAt (observed φ X (N i)) (1/4) (-t) ∧
      ¬ ∃ F : (Mode → Mode → ℂ) → ℝ, ∀ s,
        HasDerivAt (observed φ X (N i)) (F (matrix φ X s)) s := by
  classical
  obtain ⟨i,j,k,l,d,w⟩ := resonant r
  let p : Mode → ℝ := fun x => if x = i ∨ x = j then 1 else 0
  have pos : ∀ m, 0 ≤ p m := by intro m; unfold p; split <;> norm_num
  obtain ⟨ψ,h,_⟩ := (base r).schedules p pos
  let t := Real.pi/4
  let X := transition i j k l
  have v : pauli (population p) i j k l = -1/4 := by
    norm_num [pauli,population,p,d.ik.symm,d.il.symm,d.jk.symm,d.jl.symm]
  have u := velocity h pos d t
  have z := velocity h pos d (-t)
  rw [v,show 2*t = Real.pi/2 by unfold t; ring,Real.sin_pi_div_two,one_mul] at u
  rw [v,mul_neg,show 2*t = Real.pi/2 by unfold t; ring,Real.sin_neg,Real.sin_pi_div_two,
    show -1 * (-1/4:ℝ) = 1/4 by norm_num] at z
  have eq : matrix ψ X t = matrix ψ X (-t) := funext fun a => funext fun b => one_body h d t a b
  refine ⟨i,j,k,l,d,w,ψ,h.1,eq,u,z,?_⟩
  rintro ⟨F,g⟩
  have up := (g t).unique u
  have dn := (g (-t)).unique z
  change F (matrix ψ X t) = _ at up
  rw [eq] at up
  exact (by norm_num : (-1/4:ℝ) ≠ 1/4) (up.symm.trans dn)

/-! ### Entropy of the four one-body measurements

Positive odds are parametrized by arbitrary real log odds. We differentiate
the entropy of the marginals with respect to the transfer probability sin²(s).
The joint state retains correlations. -/

def binaryEntropy (x : ℝ) := -(x * Real.log x + (1-x) * Real.log (1-x))

def oddsOf (u : Mode → ℝ) (i : Mode) := Real.exp (u i)

private theorem slope (a : ℝ) :
    HasDerivAt binaryEntropy (-a) (Real.exp a / (1 + Real.exp a)) := by
  let x := Real.exp a / (1+Real.exp a)
  have p : 0 < x := by unfold x; positivity
  have h : 1-x = 1/(1+Real.exp a) := by unfold x; field_simp; ring
  have v : 0 < 1-x := by rw [h]; positivity
  have f := hasDerivAt_id' x
  have g := f.const_sub 1
  have k := ((f.mul (f.log p.ne')).add (g.mul (g.log v.ne'))).neg
  convert k using 1
  · rfl
  rw [mul_div_cancel₀ _ p.ne',mul_div_cancel₀ _ v.ne',h,Real.log_div one_ne_zero (by positivity),
    show Real.log x = a - Real.log (1+Real.exp a) by
      unfold x; rw [Real.log_div (Real.exp_pos _).ne' (by positivity),Real.log_exp],Real.log_one]
  ring

def reduced (u : Mode → ℝ) (i j k l : Mode) (t : ℝ) :=
  let f := population (oddsOf u)
  let v := t * pauli f i j k l
  binaryEntropy (f i + v) + binaryEntropy (f j + v) +
    binaryEntropy (f k - v) + binaryEntropy (f l - v)

theorem entropy_rate (u : Mode → ℝ) (i j k l : Mode) :
    let f := population (oddsOf u)
    let B := pauli f i j k l
    let R := (u k + u l - (u i + u j))*B
    HasDerivAt (reduced u i j k l) R 0 ∧ 0 ≤ R ∧ (0 < R ↔ B ≠ 0) := by
  let f := population (oddsOf u)
  let B := pauli f i j k l
  let den := (1 + Real.exp (u i))*(1 + Real.exp (u j))*(1 + Real.exp (u k))*(1 + Real.exp (u l))
  have dp : 0 < den := by unfold den; positivity
  have e : B = (Real.exp (u k + u l) - Real.exp (u i + u j))/den := by
    unfold B f pauli population oddsOf den
    rw [Real.exp_add,Real.exp_add]
    field_simp
    ring
  have x := (hasDerivAt_id' (0:ℝ)).mul_const B
  rw [one_mul] at x
  have a (n : Mode) : HasDerivAt (fun t => binaryEntropy (f n + t*B)) (-(u n)*B) 0 := by
    have temp := (show HasDerivAt binaryEntropy (-(u n)) (f n+0*B) by
      rw [zero_mul,add_zero]; exact slope (u n)).comp 0 (x.const_add (f n))
    exact temp
  have b (n : Mode) : HasDerivAt (fun t => binaryEntropy (f n - t*B)) (-(u n)*(-B)) 0 := by
    have temp := (show HasDerivAt binaryEntropy (-(u n)) (f n-0*B) by
      rw [zero_mul,sub_zero]; exact slope (u n)).comp 0 (x.const_sub (f n))
    exact temp
  refine ⟨?_,?_⟩
  · convert (((a i).add (a j)).add (b k)).add (b l) using 1
    · rfl
    ring
  change 0 ≤ (u k + u l - (u i + u j)) * B ∧ (0 < (u k + u l - (u i + u j)) * B ↔ B ≠ 0)
  rcases lt_trichotomy (u k + u l) (u i + u j) with h|h|h
  · have v : B < 0 := by rw [e]; exact div_neg_of_neg_of_pos (sub_neg.mpr (Real.exp_lt_exp.mpr h)) dp
    have d := mul_pos_of_neg_of_neg (sub_neg.mpr h) v
    exact ⟨d.le,iff_of_true d v.ne⟩
  · rw [e,h]
    simp
  · have v : 0 < B := by rw [e]; exact div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr h)) dp
    have d := mul_pos (sub_pos.mpr h) v
    exact ⟨d.le,iff_of_true d v.ne'⟩

end
end Physics.CollisionOrbit
