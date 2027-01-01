module

public import Physics.Cascade.EightLinear

@[expose] public section

namespace Physics.EightMaxwell
noncomputable section
open Radiation (Band)
open Complex (I)
open Module
set_option maxHeartbeats 1800000

/-- One scalar band of eight coefficients, two further triplets and one further quartet. The band
contains a constant, a triplet and a quartet. The three triplets have frequency zero and each
quartet contains two doublets at frequencies +1 and −1. -/
abbrev Hist := Band × (Fin 3 → ℂ) × (Fin 3 → ℂ) × (Fin 4 → ℂ)
abbrev Vector := Fin 3 → Hist
abbrev Source := Hist × Vector
abbrev Data := ℂ × Vector

def cut (p : Fin 4) (f : Hist) : Band :=
  let tri (g : Fin 3 → ℂ) : Band := ![0,g 0,g 1,g 2,0,0,0,0]
  let l := f.2.2.2
  ![f.1,tri f.2.1,tri f.2.2.1,![0,0,0,0,l 0,l 1,l 2,l 3]] p

def pack (g : Fin 4 → Band) : Hist :=
  (g 0,![g 1 1,g 1 2,g 1 3],![g 2 1,g 2 2,g 2 3],![g 3 4,g 3 5,g 3 6,g 3 7])

def part (p : Fin 4) (V : Vector) : Radiation.Vector := fun i => cut p (V i)
def slice (p : Fin 4) (q : Source) : Radiation.Source := (cut p q.1,part p q.2)
def dx (k : Fin 3) (f : Hist) := pack fun p => Radiation.dx k (cut p f)
def dt (f : Hist) := pack fun p => Radiation.dt (cut p f)
def div (V : Vector) := dx 0 (V 0) + dx 1 (V 1) + dx 2 (V 2)
def dot (V : Vector) : Vector := fun k => dt (V k)
def curl (V : Vector) : Vector := fun k =>
  dx (k+1) (V (k+2)) - dx (k+2) (V (k+1)) - (2:ℂ) • V k
def net (q : Source) := q.1.1 0
def conserved (q : Source) := dt q.1 + div q.2 = 0
def uniform (a : ℂ) : Hist := (![a,0,0,0,0,0,0,0],0,0,0)
def decode (a : ℂ) (Z : Vector) : Source := (div Z + uniform a,-I • curl Z - dot Z)
def slow (f : Hist) : Hist := (Radiation.slow f.1,f.2.1,f.2.2.1,0)
def weight (f : Hist) := (3:ℂ) • f - (2:ℂ) • slow f
def electric (q : Source) : Vector := fun k =>
  (-1/8:ℂ) • (dx k (weight q.1) + dt (q.2 k))
def magnetic (q : Source) : Vector := fun k =>
  (1/8:ℂ) • (curl q.2 k + (2:ℂ) • slow (q.2 k) - (4:ℂ) • uniform ((q.2 k).1 0))
def light (q : Source) := electric q + I • magnetic q
def maxwell (q : Source) (F : Vector × Vector) : Prop :=
  div F.1 = q.1 ∧ div F.2 = 0 ∧ curl F.2 - dot F.1 = q.2 ∧ curl F.1 + dot F.2 = 0
def solves (q : Source) (Z : Vector) : Prop :=
  div Z = q.1 ∧ I • dot Z = curl Z - I • q.2

private theorem ext {f g : Hist} (h : ∀ p, cut p f = cut p g) : f = g := by
  have id (x : Hist) : pack (cut · x) = x := by
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_))
    all_goals funext k; fin_cases k <;> rfl
  exact (id f).symm.trans ((congrArg pack (funext h)).trans (id g))

private theorem extV {V W : Vector} (h : ∀ p, part p V = part p W) : V = W :=
  funext fun k => ext fun p => congrFun (h p) k

private theorem extQ {q r : Source} (h : ∀ p, slice p q = slice p r) : q = r :=
  Prod.ext (ext fun p => congrArg Prod.fst (h p)) (extV fun p => congrArg Prod.snd (h p))

private theorem cut_zero (p) : cut p 0 = 0 := by
  fin_cases p <;> funext k <;> fin_cases k <;> rfl
theorem cut_add (p f g) : cut p (f+g) = cut p f + cut p g := by
  fin_cases p <;> funext k <;> fin_cases k <;> simp [cut]
private theorem cut_sub (p f g) : cut p (f-g) = cut p f - cut p g := by
  fin_cases p <;> funext k <;> fin_cases k <;> simp [cut]
theorem cut_smul (p) (a : ℂ) (f) : cut p (a • f) = a • cut p f := by
  fin_cases p <;> funext k <;> fin_cases k <;> simp [cut]
private theorem cut_dx (p k f) : cut p (dx k f) = Radiation.dx k (cut p f) := by
  fin_cases p <;> fin_cases k <;> funext j <;> fin_cases j <;> simp [cut,pack,dx,Radiation.dx]
private theorem cut_dt (p f) : cut p (dt f) = Radiation.dt (cut p f) := by
  fin_cases p <;> funext k <;> fin_cases k <;> simp [cut,pack,dt,Radiation.dt]
theorem part_add (p V W) : part p (V+W) = part p V + part p W :=
  funext fun _ => cut_add _ _ _
theorem part_smul (p) (a : ℂ) (V) : part p (a • V) = a • part p V :=
  funext fun _ => cut_smul _ _ _

private theorem pieceCurl (p V k) : cut p (curl V k) = Radiation.curl (part p V) k := by
  simp only [curl,cut_sub,cut_dx,cut_smul]; rfl

private theorem cut_slow (p f) : cut p (slow f) = Radiation.slow (cut p f) := by
  fin_cases p <;> rfl
private theorem cut_mean (p) (f : Hist) : cut p (uniform (f.1 0)) = Radiation.mean (cut p f) := by
  fin_cases p <;> rfl
private theorem pieceE (p q) : part p (electric q) =
    Radiation.electric (slice p q).1 (slice p q).2 := by
  funext k
  simp only [part,electric,weight,cut_smul,cut_add,cut_dx,cut_dt,cut_sub,cut_slow]; rfl
private theorem pieceB (p q) : part p (magnetic q) = Radiation.magnetic (slice p q).2 := by
  funext k
  simp only [part,magnetic,cut_smul,cut_add,cut_sub,cut_slow,cut_mean,pieceCurl]; rfl
private theorem pieceLight (p q) :
    part p (light q) = Radiation.Inverse.lightField (slice p q) := by
  rw [light,part_add,part_smul,pieceE,pieceB]; rfl

def mass (p : Fin 4) (a : ℂ) := if p = 0 then a else 0

private theorem pieceNet (p q) : (slice p q).1 0 = mass p (net q) := by
  fin_cases p <;> rfl

private theorem pieceDecode (p : Fin 4) (a : ℂ) (Z : Vector) :
    slice p (decode a Z) = Radiation.Inverse.decode (mass p a) (part p Z) := by
  have m : cut p (uniform a) = ![mass p a,0,0,0,0,0,0,0] := by
    fin_cases p <;> rfl
  refine Prod.ext ?_ ?_
  · simp only [slice,decode,div,cut_add,cut_dx,m]; rfl
  · funext k
    simp only [slice,decode,part,Pi.sub_apply,Pi.smul_apply,curl,dot,cut_sub,cut_smul,
      cut_dx,cut_dt]; rfl

private theorem pieces (q) : conserved q ↔
    ∀ p, Radiation.dt (slice p q).1 + Radiation.div (slice p q).2 = 0 := by
  have h (p) : Radiation.dt (slice p q).1 + Radiation.div (slice p q).2 =
      cut p (dt q.1 + div q.2) := by
    rw [div,cut_add,cut_dt,cut_add,cut_add,cut_dx,cut_dx,cut_dx]
    rfl
  simp only [h,conserved]
  exact ⟨fun e p => by rw [e,cut_zero],fun e => ext fun p => (e p).trans (cut_zero p).symm⟩

private theorem maxwell_iff (h : Radiation.Facts) (q : Source) (F : Vector × Vector) :
    maxwell q F ↔ net q = 0 ∧ conserved q ∧ F = (electric q,magnetic q) := by
  have d (p V) : cut p (div V) = Radiation.div (part p V) := by
    simp only [div,cut_add,cut_dx]; rfl
  have v (p V) : part p (curl V) = Radiation.curl (part p V) :=
    funext fun k => pieceCurl p V k
  have t (p V) : part p (dot V) = Radiation.dot (part p V) :=
    funext fun _ => cut_dt _ _
  have b (p V W) : part p (V-W) = part p V - part p W :=
    funext fun _ => cut_sub _ _ _
  have z (p) : part p 0 = 0 := funext fun _ => cut_zero _
  have eq : maxwell q F ↔ ∀ p, Radiation.solves (slice p q) (part p F.1,part p F.2) := by
    simp only [Radiation.solves,slice,← d,← v,← t,← b,← part_add]
    constructor
    · rintro ⟨a,e,f,g⟩ p
      rw [a,e,f,g,cut_zero,z]
      exact ⟨rfl,rfl,rfl,rfl⟩
    intro a
    exact ⟨ext (fun p => (a p).1),ext (fun p => ((a p).2.1).trans (cut_zero p).symm),
      extV (fun p => (a p).2.2.1),extV (fun p => ((a p).2.2.2).trans (z p).symm)⟩
  rw [eq,pieces]
  simp only [h.classification,pieceNet,← pieceE,← pieceB,Prod.mk.injEq]
  constructor
  · intro a
    exact ⟨(a 0).1,fun p => (a p).2.1,Prod.ext (extV (fun p => (a p).2.2.1))
      (extV (fun p => (a p).2.2.2))⟩
  rintro ⟨m,c,rfl⟩ p
  exact ⟨by simp [mass,m],c p,rfl,rfl⟩

private theorem back (i : Radiation.Inverse.Facts) (q : Source) (c : conserved q) :
    decode (net q) (light q) = q := by
  apply extQ
  intro p
  rw [pieceDecode,pieceLight,← pieceNet]
  exact i.recover _ ((pieces q).mp c p)

private theorem forward (i : Radiation.Inverse.Facts) (a : ℂ) (Z : Vector) :
    conserved (decode a Z) ∧ net (decode a Z) = a ∧ light (decode a Z) = Z := by
  have d (p : Fin 4) := i.arbitrary (mass p a) (part p Z)
  refine ⟨(pieces _).mpr ?_,?_,extV ?_⟩
  · intro p
    rw [pieceDecode]
    exact (d p).1
  · change (slice 0 (decode a Z)).1 0 = a
    rw [pieceDecode]
    exact (d 0).2.1
  · intro p
    rw [pieceLight,pieceDecode]
    exact (d p).2.2

private theorem equations (i : Radiation.Inverse.Facts) (q Z) :
    solves q Z ↔ conserved q ∧ net q = 0 ∧ Z = light q := by
  have k : uniform 0 = 0 := by
    refine Prod.ext ?_ rfl
    funext j; fin_cases j <;> rfl
  have e : solves q Z ↔ decode 0 Z = q := by
    rw [solves,decode,k,add_zero]
    conv_rhs => rw [Prod.ext_iff]
    change div Z = q.1 ∧ _ ↔ div Z = q.1 ∧ (-I • curl Z - dot Z) = q.2
    apply and_congr_right
    intro _
    constructor
    · intro p
      apply smul_right_injective Vector Complex.I_ne_zero
      change I • (-I • curl Z - dot Z) = I • q.2
      rw [smul_sub,smul_smul,mul_neg,Complex.I_mul_I,p]
      module
    intro p
    rw [← p,smul_sub,smul_smul,mul_neg,Complex.I_mul_I]
    module
  rw [e]
  constructor
  · rintro rfl
    exact ⟨(forward i 0 Z).1,(forward i 0 Z).2.1,(forward i 0 Z).2.2.symm⟩
  rintro ⟨c,n,rfl⟩
  simpa only [n] using back i q c

structure Facts : Prop where
  dimensions : finrank ℂ Hist = 18 ∧ finrank ℂ Vector = 54 ∧ finrank ℂ Data = 55
  recover : ∀ q, conserved q → decode (net q) (light q) = q
  arbitrary : ∀ a Z, conserved (decode a Z) ∧ net (decode a Z) = a ∧ light (decode a Z) = Z
  maxwell : ∀ q Z, solves q Z ↔ conserved q ∧ net q = 0 ∧ Z = light q
  unique : ∀ q, (∃! Z, solves q Z) ↔ conserved q ∧ net q = 0
  fields : ∀ q F, EightMaxwell.maxwell q F ↔ net q = 0 ∧ conserved q ∧ F = (electric q,magnetic q)

theorem facts (h : Radiation.Facts) (i : Radiation.Inverse.Facts) : Facts where
  dimensions := by simp [Data,Vector,Hist,Band,finrank_pi_fintype]
  recover := back i
  arbitrary := forward i
  maxwell := equations i
  unique := by
    intro q
    constructor
    · rintro ⟨Z,e,-⟩
      have b := (equations i q Z).mp e
      exact ⟨b.1,b.2.1⟩
    rintro ⟨c,n⟩
    exact ⟨_,(equations i _ _).mpr ⟨c,n,rfl⟩,fun Z e => ((equations i q Z).mp e).2.2⟩
  fields := maxwell_iff h

end
end Physics.EightMaxwell

namespace Physics.EightMaxwell
noncomputable section
open Gauge EightCurrent FieldTheory.Vacuum.ConcreteWeyl
open Complex (I)
open scoped Matrix
open Module
set_option maxHeartbeats 2400000

/-- A basis of the three adjoint triplets can be obtained by varying the
unit column in the two-dimensional multiplicity space. The final column
supplies the second quartet of degree-one functions. -/
def a : Fin 4 → ℂ := ![1,3/5,3/5,0]
def b : Fin 4 → ℂ := ![0,4/5,4*I/5,1]

def column (p : Fin 4) (r : ℂ) (z : Pair) : Pair :=
  r • (a p • z + b p • Affine.mate z)

def read (r : ℂ) (z : Pair) (f : Hist) : ℂ :=
  ∑ p, Radiation.read (column p r z) (cut p f)

/-- The source q evaluates to the density and the three current components of M at every unit phase
and every unit spinor. -/
def records (M : Eight) (q : Source) : Prop :=
  ∀ r : ℂ, r * star r = 1 → ∀ z, unitPoint z →
    read r z q.1 = (observe M r z).trace ∧
    ∀ j, read r z (q.2 j) = I * (clifford j * observe M r z).trace

private theorem unit (p) : star (a p) * a p + star (b p) * b p = 1 := by
  fin_cases p <;> norm_num [a,b,Complex.star_def,Complex.conj_I]
  ring_nf
  norm_num [Complex.I_sq]

private theorem point (p : Fin 4) (r : ℂ) (hr : r * star r = 1) (z : Pair) (hz : unitPoint z) :
    unitPoint (column p r z) := by
  have h := unit p
  rw [unitPoint,Fin.sum_univ_two] at hz ⊢
  simp only [column,Pi.smul_apply,Pi.add_apply,smul_eq_mul,Affine.mate,
    Matrix.cons_val_zero,Matrix.cons_val_one,star_add,star_mul,star_neg,star_star]
  calc
    _ = (r * star r) * (star (a p) * a p + star (b p) * b p) *
        (z 0 * star (z 0) + z 1 * star (z 1)) := by ring
    _ = 1 := by rw [hr,h,hz,one_mul,one_mul]

def index : Fin 8 → Fin 5 := ![0,1,2,3,4,0,1,2]
def factor (p : Fin 4) : Fin 8 → ℂ := ![a p,a p,a p,1,1,b p,b p,b p]

def basis (p : Fin 4) : Matrix (Fin 8) (Fin 5) ℂ :=
  fun j k => if index j = k then factor p j else 0

private theorem isometry (p) : (basis p)ᴴ * basis p = 1 := by
  ext j k
  fin_cases j <;> fin_cases k <;>
    simp [basis,index,factor,Matrix.mul_apply,Fin.sum_univ_succ]
  all_goals exact unit p

private theorem columns (p r z) :
    EightCurrent.T r z * basis p = Gauge.T (column p r z) := by
  ext j k
  fin_cases j <;> fin_cases k <;>
    simp [EightCurrent.T,Gauge.T,column,basis,index,factor,Matrix.mul_apply,Fin.sum_univ_succ,
      Matrix.mulVec,dotProduct] <;> first | rfl | ring

def put (p : Fin 4) : Five →ₗ[ℂ] Eight where
  toFun M := basis p * M * (basis p)ᴴ
  map_add' M N := by rw [Matrix.mul_add,Matrix.add_mul]
  map_smul' c M := by rw [Matrix.mul_smul,Matrix.smul_mul]; rfl

private theorem put_entry (p) (M : Five) (j k) :
    put p M j k = factor p j * M (index j) (index k) * star (factor p k) := by
  change (basis p * M * (basis p)ᴴ) j k = _
  simp [basis,Matrix.mul_apply,ite_mul,mul_ite,apply_ite (starRingEnd ℂ)]

private theorem put_trace (p) (M : Five) : (put p M).trace = M.trace := by
  change (basis p * M * (basis p)ᴴ).trace = _
  rw [Matrix.trace_mul_cycle,isometry,Matrix.one_mul]

private theorem put_observe (p) (M : Five) (r z) :
    observe (put p M) r z = MaxCurrent.lifted M (column p r z) := by
  change EightCurrent.T r z * (basis p * M * (basis p)ᴴ) * _ = _
  simp only [MaxCurrent.lifted,← columns p r z,Matrix.conjTranspose_mul,Matrix.mul_assoc]

/-- Part p of the charge and of the field, written in the eight coefficients of a scalar band. The
whole charge belongs to part zero. -/
def slot (p : Fin 4) : Data →ₗ[ℂ] ℂ × Radiation.Vector where
  toFun x := (mass p x.1, part p x.2)
  map_add' x y := Prod.ext (by by_cases h : p = 0 <;> simp [mass,h]) (part_add _ _ _)
  map_smul' c x := Prod.ext (by by_cases h : p = 0 <;> simp [mass,h]) (part_smul _ _ _)

def piece (i : Radiation.Inverse.Facts) (p : Fin 4) : Data →ₗ[ℂ] Five :=
  (LinearEquiv.ofBijective _ i.bijection).symm.toLinearMap.comp (slot p)

private theorem local_eq (i : Radiation.Inverse.Facts) (x p) :
    Radiation.Inverse.coordinates (piece i p x) = slot p x :=
  (LinearEquiv.ofBijective _ i.bijection).apply_symm_apply (slot p x)

private theorem currents (i : Radiation.Inverse.Facts) (x : Data) (p) :
    Radiation.source (piece i p x) = slice p (decode x.1 x.2) := by
  have h (M : Five) : Radiation.Inverse.decode (Radiation.Inverse.coordinates M).1
      (Radiation.Inverse.coordinates M).2 = Radiation.source M :=
    i.recover _ (Physics.Radiation.conserved M)
  rw [← h,local_eq,pieceDecode]
  rfl

def lift (i : Radiation.Inverse.Facts) : Data →ₗ[ℂ] Eight :=
  ∑ p : Fin 4, (put p).comp (piece i p)

private theorem expanded (i : Radiation.Inverse.Facts) (x) :
    lift i x = ∑ p, put p (piece i p x) := by simp [lift,LinearMap.sum_apply]

private theorem total (h : Radiation.Facts) (i : Radiation.Inverse.Facts) (x : Data) :
    (lift i x).trace = x.1 ∧ records (lift i x) (decode x.1 x.2) := by
  rw [expanded]
  constructor
  · have tr (p) : (piece i p x).trace = mass p x.1 := congrArg Prod.fst (local_eq i x p)
    rw [Matrix.trace_sum]
    simp only [put_trace,tr]
    simp [mass]
  intro r hr z hz
  have eval (p : Fin 4) := h.evaluation (piece i p x) _ (point p r hr z hz)
  have value :
      observe (∑ p, put p (piece i p x)) r z =
        ∑ p, MaxCurrent.lifted (piece i p x) (column p r z) := by
    simp only [observe,Matrix.mul_sum,Matrix.sum_mul]
    exact Finset.sum_congr rfl fun p _ => put_observe _ _ _ _
  rw [value,Matrix.trace_sum]
  constructor
  · apply Finset.sum_congr rfl
    intro p _
    have e := (eval p).1
    rw [currents] at e
    exact e
  intro j
  rw [Matrix.mul_sum,Matrix.trace_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  have e := (eval p).2 j
  rw [currents] at e
  exact e

private theorem lift_entry (i : Radiation.Inverse.Facts) (x j k) :
    lift i x j k = ∑ p, factor p j * piece i p x (index j) (index k) * star (factor p k) := by
  rw [expanded,Matrix.sum_apply]
  exact Finset.sum_congr rfl fun _ _ => put_entry _ _ _ _

private theorem ixV (j : Fin 5) : index (j.castAdd 3) = j := by fin_cases j <;> rfl
private theorem ixF (j : Fin 3) : index (j.natAdd 5) = j.castAdd 2 := by fin_cases j <;> rfl
private theorem fv (p) (j : Fin 3) : factor p ((j.castAdd 2).castAdd 3) = a p := by
  fin_cases j <;> rfl
private theorem fw (p) (j : Fin 2) : factor p ((j.natAdd 3).castAdd 3) = 1 := by
  fin_cases j <;> rfl
private theorem ff (p) (j : Fin 3) : factor p (j.natAdd 5) = b p := by
  fin_cases j <;> rfl
private theorem visible (j : Fin 5) : factor 0 (j.castAdd 3) = 1 := by
  fin_cases j <;> rfl

private theorem upper (M : Five)
    (h : ∀ j k : Fin 3, M (j.castAdd 2) (k.castAdd 2) = 0) (u v : Fin 3) :
    (Radiation.Inverse.coordinates M).2 u (![1,2,3] v) = 0 := by
  have zero : M 0 0 = 0 ∧ M 0 1 = 0 ∧ M 0 2 = 0 ∧ M 1 0 = 0 ∧ M 1 1 = 0 ∧
      M 1 2 = 0 ∧ M 2 0 = 0 ∧ M 2 1 = 0 ∧ M 2 2 = 0 :=
    ⟨h 0 0,h 0 1,h 0 2,h 1 0,h 1 1,h 1 2,h 2 0,h 2 1,h 2 2⟩
  fin_cases u <;> fin_cases v <;>
    norm_num [Radiation.Inverse.coordinates,Radiation.Inverse.lightField,Radiation.electric,
      Radiation.magnetic,Radiation.weight,Radiation.grad,Radiation.slow,Radiation.dot,
      Radiation.curl,Radiation.dx,Radiation.dt,Radiation.mean,Radiation.source,zero,
      show (1:Fin 3)+2 = 0 from rfl,show (2:Fin 3)+1 = 0 from rfl,show (2:Fin 3)+2 = 1 from rfl]

private theorem across (M : Five) (h : ∀ (j : Fin 3) (k : Fin 2),
    M (j.castAdd 2) (k.natAdd 3) = 0 ∧ M (k.natAdd 3) (j.castAdd 2) = 0)
    (u : Fin 3) (v : Fin 4) : (Radiation.Inverse.coordinates M).2 u (v.natAdd 4) = 0 := by
  have zero : (M 0 3 = 0 ∧ M 3 0 = 0) ∧ (M 0 4 = 0 ∧ M 4 0 = 0) ∧
      (M 1 3 = 0 ∧ M 3 1 = 0) ∧ (M 1 4 = 0 ∧ M 4 1 = 0) ∧
      (M 2 3 = 0 ∧ M 3 2 = 0) ∧ (M 2 4 = 0 ∧ M 4 2 = 0) :=
    ⟨h 0 0,h 0 1,h 1 0,h 1 1,h 2 0,h 2 1⟩
  fin_cases u <;> fin_cases v <;>
    norm_num [Radiation.Inverse.coordinates,Radiation.Inverse.lightField,Radiation.electric,
      Radiation.magnetic,Radiation.weight,Radiation.grad,Radiation.slow,Radiation.dot,
      Radiation.curl,Radiation.dx,Radiation.dt,Radiation.mean,Radiation.source,zero,
      show (1:Fin 3)+2 = 0 from rfl,show (2:Fin 3)+1 = 0 from rfl,show (2:Fin 3)+2 = 1 from rfl]

private theorem noTri (i : Radiation.Inverse.Facts) (x : Data) (p : Fin 4)
    (hp : p = 1 ∨ p = 2) (h : ∀ j k : Fin 3, piece i p x (j.castAdd 2) (k.castAdd 2) = 0) :
    piece i p x = 0 := by
  have van (j) (k : Fin 3) : (slot p x).2 j (![1,2,3] k) = 0 := by
    rw [← local_eq i]
    exact upper _ h j k
  apply i.bijection.1
  rw [map_zero,local_eq]
  refine Prod.ext (by rcases hp with rfl|rfl <;> rfl) ?_
  funext j k
  fin_cases k
  · rcases hp with rfl|rfl <;> rfl
  · exact van j 0
  · exact van j 1
  · exact van j 2
  all_goals rcases hp with rfl|rfl <;> rfl

private theorem noLinear (i : Radiation.Inverse.Facts) (x : Data)
    (h : ∀ (j : Fin 3) (k : Fin 2), piece i 3 x (j.castAdd 2) (k.natAdd 3) = 0 ∧
      piece i 3 x (k.natAdd 3) (j.castAdd 2) = 0) : piece i 3 x = 0 := by
  have van (j) (k : Fin 4) : (slot 3 x).2 j (k.natAdd 4) = 0 := by
    rw [← local_eq i]
    exact across _ h j k
  apply i.bijection.1
  rw [map_zero,local_eq]
  refine Prod.ext rfl ?_
  funext j k
  fin_cases k
  · rfl
  · rfl
  · rfl
  · rfl
  · exact van j 0
  · exact van j 1
  · exact van j 2
  · exact van j 3

def representatives (i : Radiation.Inverse.Facts) : Data →ₗ[ℂ] Blocks :=
  EightCurrent.normalize.comp (lift i)

/-- The normalized blocks determine the charge and the field. The proof separates the two further
triplets by the opposite phases of the two mixed projections, then treats the further quartet and
the band. -/
private theorem independent (k : Kernel) (i : Radiation.Inverse.Facts) :
    Function.Injective (representatives i) := by
  suffices ∀ x, representatives i x = 0 → x = 0 from
    fun x y h => sub_eq_zero.mp (this (x-y) (by rw [map_sub,h,sub_self]))
  intro x hx
  change EightCurrent.normalize (lift i x) = 0 at hx
  have e : lift i x = K (spare (lift i x)) :=
    sub_eq_zero.mp ((k.assemble_blocks _).symm.trans (by rw [hx,map_zero]))
  have upperRight (j : Fin 5) (l : Fin 3) : lift i x (j.castAdd 3) (l.natAdd 5) = 0 := by
    rw [e]; fin_cases j <;> fin_cases l <;> rfl
  have lowerLeft (l : Fin 3) (j : Fin 5) : lift i x (l.natAdd 5) (j.castAdd 3) = 0 := by
    rw [e]; fin_cases j <;> fin_cases l <;> rfl
  have sep (j l : Fin 3) : piece i 1 x (j.castAdd 2) (l.castAdd 2) = 0 ∧
      piece i 2 x (j.castAdd 2) (l.castAdd 2) = 0 := by
    have m := upperRight (j.castAdd 2) l
    have n := lowerLeft j (l.castAdd 2)
    simp only [lift_entry,ixV,ixF,fv,ff] at m n
    norm_num [a,b,Fin.sum_univ_succ,Complex.star_def,Complex.conj_I,map_ofNat] at m n
    constructor
    · linear_combination 25/24*m + 25/24*n
    apply mul_left_cancel₀ Complex.I_ne_zero
    linear_combination 25/24*n - 25/24*m
  have e₁ := noTri i x 1 (.inl rfl) (fun j l => (sep j l).1)
  have e₂ := noTri i x 2 (.inr rfl) (fun j l => (sep j l).2)
  have e₃ : piece i 3 x = 0 := by
    apply noLinear
    intro j l
    have m := lowerLeft j (l.natAdd 3)
    have n := upperRight (l.natAdd 3) j
    simp only [lift_entry,ixV,ixF,fw,ff] at m n
    norm_num [b,Fin.sum_univ_succ,e₁,e₂] at m n
    exact ⟨m,n⟩
  have bot : spare (lift i x) = 0 := by
    ext j l
    simp only [spare,lift_entry,ff]
    norm_num [b,Fin.sum_univ_succ,e₁,e₂,e₃]
  have cz : K 0 = 0 := map_zero invisibleMap
  rw [bot,cz] at e
  have e₀ : piece i 0 x = 0 := by
    ext j l
    have m : lift i x (j.castAdd 3) (l.castAdd 3) = 0 := by rw [e]; rfl
    rw [lift_entry] at m
    simpa [Fin.sum_univ_succ,e₁,e₂,e₃,ixV,visible] using m
  have zero (p) : slot p x = 0 := by
    rw [← local_eq i]
    fin_cases p <;> simp [e₀,e₁,e₂,e₃]
  have first := congrArg Prod.fst (zero 0)
  exact Prod.ext first
    (extV fun p => (congrArg Prod.snd (zero p)).trans (funext fun _ => (cut_zero p).symm))

private theorem blocksEquiv (k : Kernel) (i : Radiation.Inverse.Facts) :
    Function.Bijective (representatives i) := by
  have d : finrank ℂ Data = finrank ℂ Blocks := by
    simp [Data,Hist,Vector,Radiation.Band,Blocks,Five,finrank_matrix,finrank_pi_fintype]
  exact ⟨independent k i,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank d).mp
    (independent k i)⟩


private theorem null (k : Kernel) (M : Eight) :
    Invisible M ↔ EightCurrent.normalize M = 0 := by
  constructor
  · intro m
    obtain ⟨D,rfl,-⟩ := (k.kernel M).mp m
    exact k.injective (by rw [k.assemble_blocks,k.spare_K,sub_self,map_zero])
  intro e
  have w : M = K (spare M) :=
    sub_eq_zero.mp ((k.assemble_blocks M).symm.trans (by rw [e,map_zero]))
  exact (k.kernel M).mpr ⟨_,w,fun d t => (k.spare_K d).symm.trans (congrArg spare t.symm)⟩

private theorem separate {P Q : Two} (t : P.trace = Q.trace)
    (u : ∀ j, I * (clifford j * P).trace = I * (clifford j * Q).trace) : P = Q := by
  have s (j) := mul_left_cancel₀ Complex.I_ne_zero (u j)
  have a := s 0
  have b := s 1
  have c := s 2
  simp [Matrix.trace,Matrix.vecMul,dotProduct,Fin.sum_univ_two,clifford,
    FieldTheory.Vacuum.Geometry.spinA,FieldTheory.Vacuum.Geometry.spinB,
    FieldTheory.Vacuum.Geometry.spinC] at t a b c
  ext j l
  fin_cases j <;> fin_cases l <;> apply mul_left_cancel₀ Complex.I_ne_zero
  · linear_combination (norm := ring!) (I/2)*t + (1/2)*a
  · linear_combination (norm := ring!) (1/2)*c - (I/2)*b
  · linear_combination (norm := ring!) (1/2)*c + (I/2)*b
  · linear_combination (norm := ring!) (I/2)*t - (1/2)*a

private theorem equal_records (k : Kernel) (M N : Eight) (q : Source) (h : records N q) :
    records M q ↔ EightCurrent.normalize M = EightCurrent.normalize N := by
  rw [← sub_eq_zero,← map_sub,← null k]
  have eq (r z) : observe (M-N) r z = observe M r z - observe N r z := by
    simp [observe,Matrix.mul_sub,Matrix.sub_mul]
  constructor
  · intro m r hr z hz
    rw [eq,sub_eq_zero]
    have u := m r hr z hz
    have v := h r hr z hz
    exact separate (u.1.symm.trans v.1) fun j => (u.2 j).symm.trans (v.2 j)
  intro d r hr z hz
  have w : observe M r z = observe N r z := sub_eq_zero.mp ((eq r z).symm.trans (d r hr z hz))
  rw [w]
  exact h r hr z hz

private theorem section_normal (k : Kernel) (x : Blocks) : EightCurrent.normalize (assemble x) = x :=
  k.injective (by rw [k.assemble_blocks,k.spare_assemble,show K 0 = 0 from map_zero invisibleMap,sub_zero])

abbrev Visible := LinearMap.ker (Matrix.traceLinearMap (Fin 5) ℂ ℂ)
abbrev Into := Matrix (Fin 5) (Fin 3) ℂ
abbrev Out := Matrix (Fin 3) (Fin 5) ℂ
abbrev Split := Visible × Into × Out

def blocksOf (x : Split) : Blocks := (x.1.val,x.2)

theorem blocksOf_inj : Function.Injective blocksOf :=
  fun _ _ h => Prod.ext (Subtype.ext (congrArg Prod.fst h)) (by have p := congrArg Prod.snd h; exact p)

def restrict (f : Data ≃ₗ[ℂ] Blocks) (t : ∀ x, (f x).1.trace = x.1) :
    Vector ≃ₗ[ℂ] Split where
  toFun Z := (⟨(f (0,Z)).1,t (0,Z)⟩,(f (0,Z)).2)
  invFun y := (f.symm (blocksOf y)).2
  left_inv Z := congrArg Prod.snd (f.symm_apply_apply (0,Z))
  right_inv y := by
    apply blocksOf_inj
    have h := t (f.symm (blocksOf y))
    rw [f.apply_symm_apply] at h
    have z : (f.symm (blocksOf y)).1 = 0 := h.symm.trans y.1.property
    change f (0,(f.symm (blocksOf y)).2) = blocksOf y
    rw [← z,Prod.mk.eta,f.apply_symm_apply]
  map_add' Z W := by
    apply blocksOf_inj
    change f (0,Z+W) = f (0,Z) + f (0,W)
    rw [← map_add]
    simp
  map_smul' c Z := by
    apply blocksOf_inj
    change f (0,c • Z) = c • f (0,Z)
    rw [← map_smul]
    simp

private theorem split_dims (i : Radiation.Inverse.Facts) :
    finrank ℂ Visible = 24 ∧ finrank ℂ Into = 15 ∧ finrank ℂ Out = 15 := by
  let tr := Matrix.traceLinearMap (Fin 5) ℂ ℂ
  have onto : Function.Surjective tr := by
    intro a
    obtain ⟨M,e⟩ := i.bijection.2 (a,0)
    exact ⟨M,congrArg Prod.fst e⟩
  refine ⟨?_,by simp [Into,finrank_matrix],by simp [Out,finrank_matrix]⟩
  have d := tr.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_self] at d
  change finrank ℂ (LinearMap.ker tr) = 24
  simp only [finrank_matrix,Fintype.card_fin,finrank_self] at d
  omega


/-- Unit-speed phase and the three great circles in the marked frame. -/
def phase (r : ℂ) (s : ℝ) := (Real.cos s + I * Real.sin s) * r
def move (j : Fin 3) (z : Pair) (s : ℝ) :=
  (Real.cos s : ℂ) • z - (Real.sin s : ℂ) • (clifford j *ᵥ z)

private theorem phase_unit (r : ℂ) (h : r * star r = 1) (s : ℝ) :
    phase r s * star (phase r s) = 1 := by
  have trig : (Real.cos s : ℂ)^2 + (Real.sin s : ℂ)^2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq s
  simp [phase,-Complex.ofReal_cos,-Complex.ofReal_sin] at h ⊢
  ring_nf
  rw [Complex.I_sq]
  linear_combination ((Real.cos s : ℂ)^2 + (Real.sin s : ℂ)^2) * h + trig

private theorem move_unit (j : Fin 3) (z : Pair) (h : unitPoint z) (s : ℝ) :
    unitPoint (move j z s) := by
  have trig : (Real.cos s : ℂ)^2 + (Real.sin s : ℂ)^2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq s
  simp only [unitPoint,Fin.sum_univ_two,Complex.star_def] at h ⊢
  fin_cases j <;>
    simp [move,clifford,FieldTheory.Vacuum.Geometry.spinA,FieldTheory.Vacuum.Geometry.spinB,
      FieldTheory.Vacuum.Geometry.spinC,dotProduct,Fin.sum_univ_two, -Complex.ofReal_cos, -Complex.ofReal_sin] <;>
    ring_nf <;> (try simp only [Complex.I_sq]) <;>
    linear_combination ((Real.cos s : ℂ)^2 + (Real.sin s : ℂ)^2) * h + trig

private theorem move_column (j p r z s) :
    column p r (move j z s) = move j (column p r z) s := by
  funext k
  fin_cases j <;> fin_cases k <;>
    simp [move,column,Affine.mate,clifford,FieldTheory.Vacuum.Geometry.spinA,
      FieldTheory.Vacuum.Geometry.spinB,FieldTheory.Vacuum.Geometry.spinC,
      dotProduct,Fin.sum_univ_two,-Complex.ofReal_cos,-Complex.ofReal_sin,Matrix.vecHead, Matrix.vecTail] <;> ring!

def Derivatives : Prop := ∀ (r : ℂ) (z : Pair) (f : Hist),
  HasDerivAt (fun s => read (phase r s) z f) (read r z (dt f)) 0 ∧
  ∀ j, HasDerivAt (fun s => read r (move j z s) f) (read r z (dx j f)) 0

private theorem paths (h : Radiation.Facts) : Derivatives := by
  have cs := (Real.hasDerivAt_cos 0).ofReal_comp
  have sn := (Real.hasDerivAt_sin 0).ofReal_comp
  have t (w : Pair) (f : Radiation.Band) :
      HasDerivAt (fun s => Radiation.read (phase 1 s • w) f)
        (Radiation.read w (Radiation.dt f)) 0 := by
    have e : phase 1 0 • w = w := by simp [phase]
    have p : HasDerivAt (fun s => phase 1 s • w) (I • (phase 1 0 • w)) 0 := by
      rw [e]
      simpa [phase] using (cs.fun_add (sn.const_mul I)).smul_const w
    have a := (h.derivatives _ _ f).2 p
    simpa only [e] using a
  have d (j) (w : Pair) (f : Radiation.Band) :
      HasDerivAt (fun s => Radiation.read (move j w s) f)
        (Radiation.read w (Radiation.dx j f)) 0 := by
    have e : move j w 0 = w := by simp [move]
    have p : HasDerivAt (move j w) (-(clifford j *ᵥ move j w 0)) 0 := by
      rw [e]
      unfold move
      simpa only [Real.sin_zero,Real.cos_zero,Complex.ofReal_one,Complex.ofReal_zero,
        neg_zero,zero_smul,one_smul,zero_sub] using!
        (cs.smul_const w).fun_sub (sn.smul_const (clifford j *ᵥ w))
    have a := (h.derivatives _ _ f).1 j p
    simpa only [e] using a
  intro r z f
  constructor
  · have e (p s) : column p (phase r s) z = phase 1 s • column p r z := by
      simp [column,phase,smul_smul,mul_assoc]
    simp only [read,cut_dt,e]
    exact HasDerivAt.fun_sum fun p _ => t (column p r z) (cut p f)
  intro j
  simp only [read,cut_dx,move_column]
  exact HasDerivAt.fun_sum fun p _ => d j (column p r z) (cut p f)

def evaluation (r : ℂ) (z : Pair) : Hist →ₗ[ℂ] ℂ where
  toFun := read r z
  map_add' f g := by
    simp only [read,cut_add,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    simp [Radiation.read]; ring
  map_smul' a f := by
    simp only [read,cut_smul,Finset.smul_sum,RingHom.id_apply]
    apply Finset.sum_congr rfl
    intro p _
    simp [Radiation.read]; ring

/-- Vanishing on all unit phases and all unit spinors forces every coefficient to vanish. -/
def Faithful : Prop := ∀ f : Hist, (∀ r : ℂ, r * star r = 1 → ∀ z, unitPoint z →
    read r z f = 0) → f = 0

private theorem faithful (h : Derivatives) (i : Radiation.Inverse.Facts)
    (c : ∀ M, ∃! q, conserved q ∧ records M q) : Faithful := by
  have van (f : Hist) (q : ∀ r : ℂ, r * star r = 1 → ∀ z, unitPoint z → read r z f = 0) :
      records 0 (decode 0 (fun _ => f)) := by
    intro r hr z hz
    have t : evaluation r z (dt f) = 0 := by
      have a := (h r z f).1
      rw [show (fun s => read (phase r s) z f) = fun _ => 0 from
        funext fun s => q _ (phase_unit _ hr s) z hz] at a
      exact a.unique (hasDerivAt_const _ _)
    have d (j) : evaluation r z (dx j f) = 0 := by
      have a := (h r z f).2 j
      rw [show (fun s => read r (move j z s) f) = fun _ => 0 from
        funext fun s => q r hr _ (move_unit j z hz s)] at a
      exact a.unique (hasDerivAt_const _ _)
    have e : evaluation r z f = 0 := q r hr z hz
    have u : uniform 0 = 0 := by
      refine Prod.ext ?_ rfl
      funext j; fin_cases j <;> rfl
    change evaluation r z _ = _ ∧ ∀ j, evaluation r z _ = _
    simp [decode,div,curl,dot,observe,u,e,t,d]
  intro f zero
  have z : ∀ r : ℂ, r * star r = 1 → ∀ z, unitPoint z → read r z 0 = 0 :=
    fun r _ z _ => map_zero (evaluation r z)
  have e := (c 0).unique ⟨(forward i _ _).1,van f zero⟩ ⟨(forward i _ _).1,van 0 z⟩
  have v := (forward i 0 (fun _ => f)).2.2.symm.trans
    ((congrArg light e).trans (forward i 0 (fun _ => 0)).2.2)
  exact congrFun v 0

def observed (q : Source) (Z : Vector) (r : ℂ) (z : Pair) : Prop :=
  Maxwell.Equation (fun j => read r z (Z j))
    (fun j => _root_.deriv (fun s => read (phase r s) z (Z j)) 0)
    (fun k j => _root_.deriv (fun s => read r (move k z s) (Z j)) 0)
    (read r z q.1) (fun j => read r z (q.2 j))

private theorem pointwise (m : Maxwell.Facts) (h : Derivatives) (f : Faithful) (q Z) :
    solves q Z ↔ ∀ r : ℂ, r * star r = 1 → ∀ z, unitPoint z → observed q Z r z := by
  have e (r z) : observed q Z r z ↔
      evaluation r z (div Z - q.1) = 0 ∧
      ∀ j, evaluation r z ((I • dot Z - (curl Z - I • q.2)) j) = 0 := by
    have t (j) := (h r z (Z j)).1.deriv
    have d (k j) := ((h r z (Z j)).2 k).deriv
    simp only [observed,m.source,Maxwell.div,Maxwell.curl,Pi.smul_apply,Pi.sub_apply,
      div,curl,dot,map_add,map_sub,map_smul,smul_eq_mul,t,d,sub_eq_zero,funext_iff]
    rfl
  simp only [e]
  constructor
  · rintro ⟨a,b⟩ r _ z _
    rw [a,b,sub_self,sub_self]
    simp
  intro s
  exact ⟨sub_eq_zero.mp (f _ fun r hr z hz => (s r hr z hz).1),
    sub_eq_zero.mp (funext fun j => f _ fun r hr z hz => (s r hr z hz).2 j)⟩

/-- Setting the three-by-three block to zero removes the directions hidden from the currents. The
other three blocks vary freely. -/
structure Transport : Prop where
  derivatives : Derivatives
  faithful : Faithful
  equation : ∀ q Z, solves q Z ↔ ∀ r : ℂ, r * star r = 1 → ∀ z, unitPoint z → observed q Z r z
  coordinates : ∃ f : Data ≃ₗ[ℂ] Blocks, ∀ M x,
    records M (decode x.1 x.2) ↔ EightCurrent.normalize M = f x
  currents : ∀ M, ∃! q, conserved q ∧ records M q
  representative : ∀ q, conserved q → ∃! M, spare M = 0 ∧ records M q
  charge : ∀ M q, conserved q → records M q → net q = M.trace
  netZero : ∀ M, (∃ q Z, records M q ∧ solves q Z) ↔ M.trace = 0
  split : ∃ f : Vector ≃ₗ[ℂ] Split, ∀ Z y,
    records (assemble (blocksOf y)) (decode 0 Z) ↔ y = f Z
  dimensions : finrank ℂ Visible = 24 ∧ finrank ℂ Into = 15 ∧ finrank ℂ Out = 15

theorem transport (k : Kernel) (m : Maxwell.Facts) (h : Radiation.Facts) (i : Radiation.Inverse.Facts) :
    Transport := by
  let f := LinearEquiv.ofBijective (representatives i) (blocksEquiv k i)
  have equiv (M) (x : Data) :
      records M (decode x.1 x.2) ↔ EightCurrent.normalize M = f x :=
    equal_records k M _ _ (total h i x).2
  have trN (M : Eight) : (EightCurrent.normalize M).1.trace = M.trace := by
    rw [← k.trace_assemble, k.assemble_blocks, Matrix.trace_sub,k.trace_K,sub_zero]
  have tr (x : Data) : (f x).1.trace = x.1 :=
    (trN (lift i x)).trans (total h i x).1
  have nt (M q) (c : conserved q) (r : records M q) : net q = M.trace := by
    have e := (equiv M (net q,light q)).mp
      (by change records M (decode (net q) (light q)); rw [back i q c]; exact r)
    rw [← trN M,e,tr]
  have exactC (M) : ∃! q, conserved q ∧ records M q := by
    let x := f.symm (EightCurrent.normalize M)
    have e : EightCurrent.normalize M = f x := (f.apply_symm_apply _).symm
    refine ⟨decode x.1 x.2,⟨(forward i _ _).1,(equiv M x).mpr e⟩,?_⟩
    rintro q ⟨c,r⟩
    have w := (equiv M (net q,light q)).mp (by change records M (decode (net q) (light q)); rw [back i q c]; exact r)
    have y := f.injective (w.symm.trans e)
    rw [← y]
    exact (back i q c).symm
  have d := paths h
  have u := faithful d i exactC
  refine ⟨d,u,pointwise m d u,⟨f,equiv⟩,exactC,?_,nt,?_,?_,split_dims i⟩
  · intro q c
    let x : Data := (net q,light q)
    have e (M) : records M q ↔ EightCurrent.normalize M = f x := by
      simpa only [x,back i q c] using equiv M (net q,light q)
    refine ⟨assemble (f x),⟨k.spare_assemble _,(e _).mpr (section_normal k _)⟩,?_⟩
    rintro M ⟨u,r⟩
    rw [← (e M).mp r,k.assemble_blocks,u,show K 0 = 0 from map_zero invisibleMap,sub_zero]
  · intro M
    constructor
    · rintro ⟨q,Z,r,e⟩
      have eq := (equations i q Z).mp e
      exact (nt M q eq.1 r).symm.trans eq.2.1
    intro m
    obtain ⟨q,⟨u,v⟩,-⟩ := exactC M
    exact ⟨q,light q,v,(equations i _ _).mpr ⟨u,(nt M q u v).trans m,rfl⟩⟩
  · refine ⟨restrict f tr,fun Z y => ?_⟩
    change records (assemble (blocksOf y)) (decode ((0,Z) : Data).1 ((0,Z) : Data).2) ↔ _
    rw [equiv,section_normal k]
    exact (blocksOf_inj.eq_iff (a := y) (b := restrict f tr Z))

end
end Physics.EightMaxwell
