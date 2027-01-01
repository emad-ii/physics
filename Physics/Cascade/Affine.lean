module

public import Physics.Cascade.Spectrum

@[expose] public section

/-! ## The signed expectation on the complex-affine Weyl sector -/
namespace Physics.Affine
noncomputable section
open FrameBoost FieldTheory.Vacuum.ConcreteWeyl FieldTheory.Vacuum.WeylBasis
open FieldTheory.Vacuum.Geometry FieldTheory.Vacuum.PolynomialDensity FieldTheory.Vacuum.PolynomialSymmetry
open FieldTheory.Vacuum.WeylOccupation FieldTheory.Vacuum.ModeReadings
open scoped Matrix
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 160000

abbrev Fibre := Fin 2 → ℂ
abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ
def chart (x : Fin 4 → ℝ) : Fibre :=
  ![(x 0 : ℂ) - Complex.I*x 1, (x 2 : ℂ) - Complex.I*x 3]
def triplet (u : Fin 3 → ℂ) : Mat :=
  u 0 • clifford 0 + u 1 • clifford 1 + u 2 • clifford 2

private theorem unit (x : S) : ∑ j, chart x.val j * star (chart x.val j) = (1:ℂ) := by
  have h := congrArg Complex.ofReal (sphere_coord x)
  simp [dot,Fin.sum_univ_succ] at h
  simp [chart,Fin.sum_univ_two]
  linear_combination h - ((x.val 1:ℂ)^2 + (x.val 3:ℂ)^2) * Complex.I_sq

/-- Point evaluation is well defined on the polynomial core, by full support. -/
def read (x : S) (f : Scalar) : ℂ := valP (scalar_covered f).choose x

theorem read_ev (x : S) (p : P) : read x (ev p) = valP p x := by
  have e : valP (scalar_covered (ev p)).choose = valP p :=
    (ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ) μ)
      (congrArg Subtype.val (scalar_covered (ev p)).choose_spec.symm)
  exact congrArg (fun f => f x) e

def point (x : S) : Scalar →ₗ[ℂ] ℂ where
  toFun := read x
  map_add' f g := by
    obtain ⟨p,rfl⟩ := scalar_covered f
    obtain ⟨q,rfl⟩ := scalar_covered g
    rw [← map_add,read_ev,read_ev,read_ev,map_add]
    rfl
  map_smul' c f := by
    obtain ⟨p,rfl⟩ := scalar_covered f
    rw [← map_smul,read_ev,read_ev,map_smul]
    rfl

def atPoint (x : S) : Spinor →ₗ[ℂ] Fibre where
  toFun f := ![point x (unpack f).1, point x (unpack f).2]
  map_add' f g := by ext i; fin_cases i <;> simp
  map_smul' c f := by ext i; fin_cases i <;> simp

private theorem at_pair (x : S) (p q : P) :
    atPoint x (FrameBoost.pair p q) = ![valP p x,valP q x] := by
  change ![read x (unpack (FrameBoost.pair p q)).1,read x (unpack (FrameBoost.pair p q)).2] = _
  rw [FrameBoost.pair,unpack.apply_symm_apply]
  simp only [read_ev]

private theorem ext {f g : Spinor} (h : ∀ x, atPoint x f = atPoint x g) : f = g := by
  have scalar {p q : Scalar} (e : ∀ x, point x p = point x q) : p = q := by
    obtain ⟨a,rfl⟩ := scalar_covered p
    obtain ⟨b,rfl⟩ := scalar_covered q
    exact lift_eq (ContinuousMap.ext fun x => (read_ev x a).symm.trans ((e x).trans (read_ev x b)))
  exact unpack.injective (Prod.ext (scalar (fun x => congrFun (h x) 0))
    (scalar (fun x => congrFun (h x) 1)))

def row (a : Fibre) (B : Mat) (i : Fin 2) : P :=
  a i • (1:P) + (B i 0 • (coord 0 - Complex.I • coord 1) +
    B i 1 • (coord 2 - Complex.I • coord 3))

def spin (a : Fibre) (B : Mat) : Spinor := FrameBoost.pair (row a B 0) (row a B 1)

private theorem evaluate (x : S) (a : Fibre) (B : Mat) :
    atPoint x (spin a B) = a + B *ᵥ chart x.val := by
  rw [spin,at_pair]
  funext i
  fin_cases i <;> simp [row,value_X,chart,Matrix.mulVec,dotProduct,Fin.sum_univ_two]

private theorem derivative (x : S) (a : Fibre) (B : Mat) (j : Fin 3) :
    atPoint x (deriv j (spin a B)) = B *ᵥ chart (axis j x.val) := by
  let L := linearField (ambientCoeffs (axis j))
  have e : deriv j (spin a B) = FrameBoost.pair (L (row a B 0)) (L (row a B 1)) := by
    apply unpack.injective
    simp [unpack_deriv,spin,FrameBoost.pair,axisD,roundGenerator_eval,L]
  have one : L 1 = 0 := by
    simp [L,linearField,coordDeriv]
  have d (i : Fin 4) : valP (L (coord i)) x = ((axis j x.val) i : ℂ) := value_axis j i x
  rw [e,at_pair]
  funext i
  fin_cases i <;> simp [row,one,d,chart,Matrix.mulVec,dotProduct,Fin.sum_univ_two]

private theorem symbol (x : S) (B : Mat) (f : Spinor) :
    atPoint x (pauli B f) = B *ᵥ atPoint x f := by
  funext i
  fin_cases i <;> simp [atPoint,Matrix.mulVec,dotProduct,Fin.sum_univ_two]

private theorem action (a : Fibre) (B : Mat) : dirac (spin a B) =
    (-3/2:ℂ) • spin a 0 + (-5/2:ℂ) • spin 0 B + (2*B.trace) • spin 0 1 := by
  apply ext
  intro x
  simp only [dirac,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.smul_apply,
    LinearMap.id_apply,principal,LinearMap.comp_apply,map_add,map_sub,map_smul,
    symbol,derivative,evaluate]
  funext i
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  fin_cases i <;> simp [Matrix.trace_fin_two,Matrix.one_apply,
    chart,axis_apply,axisTable,roundX,roundY,roundZ,clifford,spinA,spinB,spinC] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

theorem traceless (B : Mat) : B.trace = 0 ↔ ∃! u, triplet u = B := by
  let inv (A : Mat) : Fin 3 → ℂ :=
    ![-Complex.I*A 0 0,(A 0 1 - A 1 0)/2,-Complex.I*(A 0 1 + A 1 0)/2]
  have left (u : Fin 3 → ℂ) : inv (triplet u) = u := by
    funext i
    fin_cases i <;> simp [inv,triplet,clifford,spinA,spinB,spinC] <;>
      ring_nf <;> simp [Complex.I_sq]
  constructor
  · intro h
    refine ⟨inv B,?_,fun u e => by rw [← e,left]⟩
    have d : B 1 1 = -B 0 0 := eq_neg_of_add_eq_zero_right (Matrix.trace_fin_two B ▸ h)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [inv,triplet,clifford,spinA,spinB,spinC,d] <;>
      ring_nf <;> simp [Complex.I_sq] <;> ring
  · rintro ⟨u,rfl,_⟩
    simp [Matrix.trace_fin_two,triplet,clifford,spinA,spinB,spinC]

private theorem origin : spin 0 0 = 0 := by
  apply ext
  intro x
  simp [evaluate]

private theorem constants (a : Fibre) : dirac (spin a 0) = (-3/2:ℂ) • spin a 0 := by
  rw [action,origin]
  simp only [Matrix.trace_zero, mul_zero]
  module

private theorem triples (B : Mat) (h : B.trace = 0) :
    dirac (spin 0 B) = (-5/2:ℂ) • spin 0 B := by
  rw [action,origin,h]
  module

private theorem singlet : dirac (spin 0 1) = (3/2:ℂ) • spin 0 1 := by
  rw [action,origin]
  norm_num [Matrix.trace_fin_two]
  module

theorem orth (k : Mode) {f : Spinor} {w : ℝ} (h : dirac f = (w:ℂ) • f)
    (ne : omega k ≠ w) : inner ℂ (completedBasis k) (embed f) = 0 := by
  rw [completedBasis_apply]
  change inner ℂ (coreMode k) f = 0
  have t := dirac_symmetric (coreMode k) f
  rw [coreMode_frequency,h,inner_smul_left (𝕜:=ℂ) (E:=Spinor),inner_smul_right (𝕜:=ℂ) (E:=Spinor),Complex.conj_ofReal] at t
  exact (mul_eq_zero.mp ((sub_mul _ _ _).trans (sub_eq_zero.mpr t))).resolve_left
    (sub_ne_zero.mpr (Complex.ofReal_injective.ne ne))

def reading (f : Spinor) :=
  completedWeylState (field (embed f) * star (field (embed f)))

/-- Parseval on the positive frequencies retains precisely the positive summand. -/
private theorem project (a : Fibre) (u v : Spinor)
    (low : dirac u = (-5/2:ℂ) • u) (high : dirac v = (3/2:ℂ) • v) :
    reading (spin a 0 + u + v) = inner ℂ v v := by
  have plus : dirac v = ((3/2:ℝ):ℂ) • v := by push_cast; exact high
  have neg3 : dirac (spin a 0) = ((-3/2:ℝ):ℂ) • spin a 0 := by push_cast; exact constants a
  have neg5 : dirac u = ((-5/2:ℝ):ℂ) • u := by push_cast; exact low
  rw [reading,Observables.SignedOccupation.completed_reading,← embed_inner,
    ← completedBasis.tsum_inner_mul_inner]
  refine tsum_congr fun k => ?_
  rw [HilbertBasis.repr_apply_apply]
  split
  · next pos =>
      rw [map_add,map_add,inner_add_right,inner_add_right,orth k neg3 (by linarith),
        orth k neg5 (by linarith),zero_add,zero_add]
      rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,inner_conj_symm,mul_comm]
  · next npos => rw [orth k plus (by linarith),mul_zero]

def mate (z : Fibre) : Fibre := ![-star (z 1),star (z 0)]

private theorem opposite (t : ℝ) (z : Fibre) :
    mate (Complex.exp (t * Complex.I) • z) = Complex.exp (-(t:ℂ) * Complex.I) • mate z := by
  funext i
  fin_cases i <;> simp [mate,← Complex.exp_conj,neg_mul]

def barRow (B : Mat) (i : Fin 2) : P :=
  B i 0 • -(coord 2 + Complex.I • coord 3) + B i 1 • (coord 0 + Complex.I • coord 1)

def partner (B : Mat) : Spinor := FrameBoost.pair (barRow B 0) (barRow B 1)

private theorem companion (x : S) (B : Mat) :
    atPoint x (partner B) = B *ᵥ mate (chart x.val) := by
  rw [partner,at_pair]
  funext i
  fin_cases i <;> simp [barRow,value_X,mate,chart,Matrix.mulVec,dotProduct,Fin.sum_univ_two] <;> ring

private theorem otherD (x : S) (B : Mat) (j : Fin 3) :
    atPoint x (deriv j (partner B)) = B *ᵥ mate (chart (axis j x.val)) := by
  let L := linearField (ambientCoeffs (axis j))
  have e : deriv j (partner B) = FrameBoost.pair (L (barRow B 0)) (L (barRow B 1)) := by
    apply unpack.injective
    simp [unpack_deriv,partner,FrameBoost.pair,axisD,roundGenerator_eval,L]
  have d (i : Fin 4) : valP (L (coord i)) x = ((axis j x.val) i : ℂ) := value_axis j i x
  rw [e,at_pair]
  funext i
  fin_cases i <;> simp [barRow,d,mate,chart,Matrix.mulVec,dotProduct,Fin.sum_univ_two] <;> ring

private theorem partner_action (B : Mat) :
    dirac (partner B) = (-5/2:ℂ) • partner B + (2*B.trace) • partner 1 := by
    apply ext
    intro x
    simp only [dirac,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.smul_apply,
      LinearMap.id_apply,principal,LinearMap.comp_apply,map_add,map_sub,map_smul,
      symbol,otherD,companion]
    funext i
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
    fin_cases i <;> simp [Matrix.trace_fin_two,Matrix.one_apply,mate,chart,axis_apply,axisTable,roundX,roundY,roundZ,clifford,
      spinA,spinB,spinC] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

def value (a : Fibre) (A C : Mat) (z : Fibre) := a + A *ᵥ z + C *ᵥ mate z

/-- Three measurements suffice for the five modes, four for the traceless pair and five in general. -/
def Interpolation : Prop := ∀ (a b : Fibre) (A B C D : Mat),
  let same := fun z => value a A C z = value b B D z
  same ![1,0] → same ![-1,0] → same ![0,1] →
  (C = D ∨ same ![-Complex.I,0] ∧ (A.trace = B.trace ∧ C.trace = D.trace ∨ same ![0,-Complex.I])) →
  a = b ∧ A = B ∧ C = D

private theorem interpolate : Interpolation := by
  intro a b A B C D same p q r s
  simp [same,value,mate,Matrix.mulVec,dotProduct,Fin.sum_univ_two,
    funext_iff,Matrix.trace_fin_two,-Fin.forall_fin_two] at p q r s
  have h (i : Fin 2) : a i = b i := by linear_combination (p i + q i)/2
  have j (i : Fin 2) : A i 0 = B i 0 ∧ C i 1 = D i 1 := by
    rcases s with e | ⟨e,_⟩
    · subst D; exact ⟨by linear_combination p i - h i,rfl⟩
    have l : -A i 0 + C i 1 = -B i 0 + D i 1 := by
      apply mul_right_cancel₀ Complex.I_ne_zero
      linear_combination e i - h i
    exact ⟨by linear_combination (p i - h i - l)/2,by linear_combination (p i - h i + l)/2⟩
  have c : C = D := by
    have col (i : Fin 2) : C i 0 = D i 0 := by
      rcases s with e | ⟨_,⟨t,u⟩ | e⟩
      · rw [e]
      · fin_cases i
        · change C 0 0 = D 0 0; linear_combination u - (j 1).2
        · change C 1 0 = D 1 0; linear_combination t - (j 0).1 - r 1 + h 1
      · apply mul_right_cancel₀ Complex.I_ne_zero
        linear_combination ((h i - e i) - Complex.I * (r i - h i))/2
    ext i k
    fin_cases k
    · exact col i
    · exact (j i).2
  refine ⟨funext h,?_,c⟩
  subst D
  ext i k
  fin_cases k
  · exact (j i).1
  · change A i 1 = B i 1; linear_combination r i - h i

private theorem independent (a b : Fibre) (A B C D : Mat)
    (h : spin a A + partner C = spin b B + partner D) : a = b ∧ A = B ∧ C = D := by
  have e (j : Fin 4) (c : ℝ) (u : ‖c‖ = 1) :
      let z := chart (EuclideanSpace.single j c)
      value a A C z = value b B D z := by
    let x : S := ⟨EuclideanSpace.single j c, mem_sphere_zero_iff_norm.mpr (by simpa using u)⟩
    simpa only [map_add,evaluate,companion,value,x] using congrArg (atPoint x) h
  refine interpolate a b A B C D ?_ ?_ ?_ (.inr ⟨?_,.inr ?_⟩)
  · simpa [chart,PiLp.single_apply] using e 0 1 (by simp)
  · simpa [chart,PiLp.single_apply] using e 0 (-1) (by simp)
  · simpa [chart,PiLp.single_apply] using e 2 1 (by simp)
  · simpa [chart,PiLp.single_apply] using e 1 1 (by simp)
  · simpa [chart,PiLp.single_apply] using e 3 1 (by simp)

private theorem unique (a b : Fibre) (A B : Mat) (h : spin a A = spin b B) :
    a = b ∧ A = B := by
  obtain ⟨u,v,_⟩ := independent a b A B 0 0 (by rw [h])
  exact ⟨u,v⟩

private theorem full (a : Fibre) (A B : Mat) :
    reading (spin a A + partner B) = 0 ↔ A.trace = 0 ∧ B.trace = 0 := by
  let L (M : Mat) := M - (M.trace/2) • (1:Mat)
  have t (M : Mat) : (L M).trace = 0 := by simp [L,Matrix.trace_fin_two]
  let u := spin 0 (L A) + partner (L B)
  let v := (A.trace/2) • spin 0 1 + (B.trace/2) • partner 1
  have e : spin a A + partner B = spin a 0 + u + v := by
    apply ext; intro x
    simp [u,v,evaluate,companion,L,Matrix.sub_mulVec,Matrix.smul_mulVec]
    abel
  have lo : dirac u = (-5/2:ℂ) • u := by
    unfold u
    rw [map_add,triples _ (t A),partner_action,t B]
    module
  have hi : dirac v = (3/2:ℂ) • v := by
    unfold v
    rw [map_add,map_smul,map_smul,singlet,partner_action]
    norm_num [Matrix.trace_fin_two]
    module
  rw [e,project a u v lo hi,inner_self_eq_zero (𝕜:=ℂ) (E:=Spinor)]
  constructor
  · intro h
    have z : spin 0 ((A.trace/2) • (1:Mat)) + partner ((B.trace/2) • (1:Mat)) =
        spin 0 0 + partner 0 := by
      apply ext; intro x
      simpa [v,evaluate,companion,Matrix.smul_mulVec] using congrArg (atPoint x) h
    obtain ⟨_,p,q⟩ := independent _ _ _ _ _ _ z
    simpa [Matrix.one_apply] using And.intro (congrFun (congrFun p 0) 0) (congrFun (congrFun q 0) 0)
  · rintro ⟨p,q⟩
    unfold v
    rw [p,q]
    module

private theorem vacuum (a : Fibre) (B : Mat) : reading (spin a B) = 0 ↔ B.trace = 0 := by
  have z : partner 0 = 0 := by apply ext; intro x; simp [companion]
  simpa only [z,add_zero,Matrix.trace_zero,and_true] using full a B 0

private theorem other (B : Mat) (h : B.trace = 0) :
    dirac (partner B) = (-5/2:ℂ) • partner B ∧ reading (partner B) = 0 := by
  refine ⟨?_,?_⟩
  · rw [partner_action,h]
    module
  · simpa only [origin,zero_add] using (full 0 0 B).mpr ⟨Matrix.trace_zero _ _,h⟩

/-- The traceless columns followed by the two constants, before common normalization. -/
def mode : Fin 5 → Spinor :=
  Fin.addCases (m:=3) (n:=2) (fun i => spin 0 (clifford i)) (fun j => spin ((1:Mat) j) 0)

private theorem columns (x : S) (j : Fin 5) :
    atPoint x (mode j) = ![clifford 0 *ᵥ chart x.val,clifford 1 *ᵥ chart x.val,
      clifford 2 *ᵥ chart x.val,(1:Mat) 0,(1:Mat) 1] j := by
  cases j using Fin.addCases (m:=3) (n:=2) with
  | left i => rw [mode,Fin.addCases_left,evaluate,zero_add]; fin_cases i <;> rfl
  | right i => rw [mode,Fin.addCases_right,evaluate,Matrix.zero_mulVec,add_zero]; fin_cases i <;> rfl

private theorem eigen (i : Fin 5) : dirac (mode i) =
    -( ![5/2,5/2,5/2,3/2,3/2] i : ℂ) • mode i ∧ reading (mode i) = 0 := by
  cases i using Fin.addCases (m:=3) (n:=2) with
  | left k =>
    have t : (clifford k).trace = 0 := by
      fin_cases k <;> simp [clifford,spinA,spinB,spinC,Matrix.trace_fin_two]
    rw [mode,Fin.addCases_left,triples _ t,vacuum]
    refine ⟨?_,t⟩
    rw [neg_div]
    fin_cases k <;> rfl
  | right k =>
    rw [mode,Fin.addCases_right,constants,vacuum]
    refine ⟨?_,Matrix.trace_zero _ _⟩
    rw [neg_div]
    fin_cases k <;> rfl

open MeasureTheory

private theorem common : inner ℂ (spin 0 1) (spin 0 1) = inner ℂ (ev 1) (ev 1) := by
  let f (p : P) (x : S) := valP p x * star (valP p x)
  have e (p : P) : inner ℂ (ev p) (ev p) = ∫ x, f p x ∂μ :=
    ContinuousMap.inner_toLp μ (valP p) (valP p)
  have g (p : P) : Integrable (f p) μ := by
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    unfold f
    fun_prop
  rw [spinor_inner,spin,FrameBoost.pair,unpack.apply_symm_apply]
  simp only [e]
  rw [← integral_add (g _) (g _)]
  apply integral_congr_ae
  filter_upwards with x
  simpa [f,row,Matrix.one_apply,value_X,chart,Fin.sum_univ_two] using unit x

private theorem basis_inner (i j : Fin 3) :
    inner ℂ (spin 0 (clifford i)) (spin 0 (clifford j)) =
      if i=j then inner ℂ (ev 1) (ev 1) else 0 := by
  have p (B : Mat) : spin 0 B = pauli B (spin 0 1) := by
    apply ext
    intro x
    simp [symbol,evaluate]
  have h (B : Mat) : inner ℂ (spin 0 1) (spin 0 B) = B.trace / 2 * inner ℂ (ev 1) (ev 1) := by
    have r := dirac_symmetric (spin 0 1) (spin 0 B)
    rw [singlet,action 0 B,origin] at r
    simp only [inner_smul_left (𝕜:=ℂ) (E:=Spinor),inner_smul_right (𝕜:=ℂ) (E:=Spinor),
      inner_add_right,inner_zero_right,common,map_div₀,map_ofNat] at r
    linear_combination r / 4
  have t : (clifford i * clifford j).trace = if i=j then -2 else 0 := by
    fin_cases i <;> fin_cases j <;>
      simp [clifford,spinA,spinB,spinC,Matrix.trace_fin_two] <;> ring
  rw [p (clifford i),p (clifford j),pauli_skew _ (clifford_skew i)]
  change -(inner ℂ _ ((pauli (clifford i) * pauli (clifford j)) (spin 0 1))) = _
  rw [← pauli_mul,← p,h,t]
  split <;> ring

private theorem gram (i j : Fin 5) :
    inner ℂ (mode i) (mode j) = if i=j then inner ℂ (ev 1) (ev 1) else 0 := by
  have cross (a : Fibre) (k : Fin 3) : inner ℂ (spin a 0) (spin 0 (clifford k)) = 0 := by
    have t : (clifford k).trace = 0 := by
      fin_cases k <;> simp [clifford,spinA,spinB,spinC,Matrix.trace_fin_two]
    have r := dirac_symmetric (spin a 0) (spin 0 (clifford k))
    rw [constants,triples _ t] at r
    simp only [inner_smul_left (𝕜:=ℂ) (E:=Spinor),inner_smul_right (𝕜:=ℂ) (E:=Spinor),
      map_div₀,map_neg,map_ofNat] at r
    linear_combination r
  have rev (a : Fibre) (k : Fin 3) : inner ℂ (spin 0 (clifford k)) (spin a 0) = 0 := by
    rw [← inner_conj_symm (𝕜:=ℂ) (E:=Spinor),cross,map_zero]
  have c (a b : Fin 2) : inner ℂ (spin ((1:Mat) a) 0) (spin ((1:Mat) b) 0) =
      if a=b then inner ℂ (ev 1) (ev 1) else 0 := by
    simp only [spinor_inner,spin,FrameBoost.pair,unpack.apply_symm_apply]
    fin_cases a <;> fin_cases b <;> simp [row,Matrix.one_apply]
  cases i using Fin.addCases (m:=3) (n:=2) <;> cases j using Fin.addCases (m:=3) (n:=2) <;>
    simp only [mode,Fin.addCases_left,Fin.addCases_right,basis_inner,c,cross,rev,
      Fin.ext_iff,Fin.val_castAdd,Fin.val_natAdd] <;>
    split_ifs <;> first | rfl | omega

/-- The five modes followed by the partners of the three Clifford matrices. `Facts.eightGram` proves
that all eight are orthogonal and have the same norm. -/
def eight : Fin 8 → Spinor := Fin.addCases (m:=5) (n:=3) mode (fun k => partner (clifford k))

private theorem mates :
    inner ℂ (partner 1) (partner 1) = inner ℂ (ev 1) (ev 1) ∧
    inner ℂ (spin 0 1) (partner 1) = 0 := by
  let f (p q : P) (x : S) := valP q x * star (valP p x)
  have e (p q : P) : inner ℂ (ev p) (ev q) = ∫ x, f p q x ∂μ :=
    ContinuousMap.inner_toLp μ (valP p) (valP q)
  have g (p q : P) : Integrable (f p q) μ := by
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    unfold f
    fun_prop
  simp only [spinor_inner,spin,partner,FrameBoost.pair,unpack.apply_symm_apply,e]
  rw [← integral_add (g _ _) (g _ _),← integral_add (g _ _) (g _ _)]
  constructor
  · apply integral_congr_ae
    filter_upwards with x
    have h := unit x
    simp [chart,Fin.sum_univ_two] at h
    simp [f,barRow,value_X]
    linear_combination h
  · apply integral_eq_zero_of_ae
    filter_upwards with x
    simp [f,row,barRow,value_X]
    ring

private theorem eightGram (i j : Fin 8) :
    inner ℂ (eight i) (eight j) = if i=j then inner ℂ (ev 1) (ev 1) else 0 := by
  have pa (B : Mat) : partner B = pauli B (partner 1) := by
    apply ext; intro x
    simp [symbol,companion]
  have hi : dirac (partner 1) = (3/2:ℂ) • partner 1 := by
    rw [partner_action]; norm_num [Matrix.trace_fin_two]; module
  have h (u : Spinor) (d : dirac u = (3/2:ℂ) • u) (B : Mat) :
      inner ℂ u (partner B) = B.trace/2 * inner ℂ u (partner 1) := by
    have r := dirac_symmetric u (partner B)
    rw [d,partner_action] at r
    simp only [inner_smul_left (𝕜:=ℂ) (E:=Spinor),inner_smul_right (𝕜:=ℂ) (E:=Spinor),
      inner_add_right,map_div₀,map_ofNat] at r
    linear_combination r / 4
  have tr (r s : Fin 3) : (clifford r * clifford s).trace = if r=s then -2 else 0 := by
    fin_cases r <;> fin_cases s <;> simp [clifford,spinA,spinB,spinC,Matrix.trace_fin_two] <;> ring
  have pair (r s : Fin 3) : inner ℂ (partner (clifford r)) (partner (clifford s)) =
      if r=s then inner ℂ (ev 1) (ev 1) else 0 := by
    rw [pa (clifford r),pa (clifford s),pauli_skew _ (clifford_skew r)]
    change -(inner ℂ _ ((pauli (clifford r) * pauli (clifford s)) (partner 1))) = _
    rw [← pauli_mul,← pa,h _ hi,tr,mates.1]
    split <;> ring
  have cross (r : Fin 5) (s : Fin 3) : inner ℂ (mode r) (partner (clifford s)) = 0 := by
    cases r using Fin.addCases (m:=3) (n:=2) with
    | left k =>
      have p : spin 0 (clifford k) = pauli (clifford k) (spin 0 1) := by
        apply ext; intro x; simp [symbol,evaluate]
      rw [mode,Fin.addCases_left,p,pa (clifford s),pauli_skew _ (clifford_skew k)]
      change -(inner ℂ _ ((pauli (clifford k) * pauli (clifford s)) (partner 1))) = _
      rw [← pauli_mul,← pa,h _ singlet,mates.2,mul_zero,neg_zero]
    | right k =>
      have t : (clifford s).trace = 0 := by
        fin_cases s <;> simp [clifford,spinA,spinB,spinC,Matrix.trace_fin_two]
      rw [mode,Fin.addCases_right]
      have r := dirac_symmetric (spin ((1:Mat) k) 0) (partner (clifford s))
      rw [constants,(other _ t).1] at r
      simp only [inner_smul_left (𝕜:=ℂ) (E:=Spinor),inner_smul_right (𝕜:=ℂ) (E:=Spinor),
        map_div₀,map_neg,map_ofNat] at r
      linear_combination r
  have rev (r : Fin 5) (s : Fin 3) : inner ℂ (partner (clifford s)) (mode r) = 0 := by
    rw [← inner_conj_symm (𝕜:=ℂ) (E:=Spinor),cross,map_zero]
  cases i using Fin.addCases (m:=5) (n:=3) <;> cases j using Fin.addCases (m:=5) (n:=3) <;>
    simp only [eight,Fin.addCases_left,Fin.addCases_right,gram,pair,cross,rev,
      Fin.ext_iff,Fin.val_castAdd,Fin.val_natAdd] <;>
    split_ifs <;> first | rfl | omega

def allModes (i : Fin 8) := field (embed ((‖ev 1‖:ℂ)⁻¹ • eight i))

private theorem exchange8 (i j : Fin 8) :
    allModes i * allModes j + allModes j * allModes i = 0 ∧
    allModes i * star (allModes j) + star (allModes j) * allModes i =
      if i=j then 1 else 0 := by
  have ne : ev 1 ≠ 0 := by
    intro h
    rw [← map_zero ev] at h
    have e := (read_ev (⟨EuclideanSpace.single (0:Fin 4) 1,mem_sphere_zero_iff_norm.mpr (by simp)⟩ : S) 1)
    rw [h,read_ev,map_one,map_zero] at e
    exact zero_ne_one (α:=ℂ) e
  have nz : (‖ev 1‖:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ne)
  refine ⟨Observables.SmearedCAR.ordinary _ _,?_⟩
  rw [allModes,allModes,Observables.SmearedCAR.mixed,embed_inner,inner_smul_left (𝕜:=ℂ) (E:=Spinor),
    inner_smul_right (𝕜:=ℂ) (E:=Spinor),eightGram,inner_self_eq_norm_sq_to_K (𝕜:=ℂ) (E:=Scalar),
    map_inv₀,Complex.conj_ofReal]
  by_cases e : i=j
  · subst j
    simp only [ite_true]
    change ((‖ev 1‖:ℂ)⁻¹*((‖ev 1‖:ℂ)⁻¹*(‖ev 1‖:ℂ)^2)) • (1:FieldAlgebra) = 1
    rw [show (‖ev 1‖:ℂ)⁻¹*((‖ev 1‖:ℂ)⁻¹*(‖ev 1‖:ℂ)^2) = 1 by field_simp,one_smul]
  · simp [e,Ne.symm e]

def lower (i : Fin 8) := star (allModes i)

private theorem fermions : FieldTheory.Vacuum.FermionExchange lower := by
  rintro ⟨b,i⟩ ⟨d,j⟩
  cases b <;> cases d <;> simp [FieldTheory.Vacuum.letter,lower]
  · simpa [star_mul,add_comm] using congrArg star (exchange8 i j).1
  · simpa [add_comm,eq_comm] using (exchange8 j i).2
  · exact (exchange8 i j).2
  · exact (exchange8 i j).1

def normalized (i : Fin 5) := field (embed ((‖ev 1‖:ℂ)⁻¹ • mode i))

private theorem car (i j : Fin 5) :
    normalized i * normalized j + normalized j * normalized i = 0 ∧
    normalized i * star (normalized j) + star (normalized j) * normalized i =
      if i=j then 1 else 0 := by
  simpa only [allModes,eight,normalized,Fin.addCases_left,Fin.ext_iff,Fin.val_castAdd] using exchange8 (i.castAdd 3) (j.castAdd 3)

private theorem span (f : Spinor) :
    (∃ a B, f = spin a B ∧ reading f = 0) ↔
    ∃! c : Fin 5 → ℂ, f = ∑ i, c i • mode i := by
  let T (c : Fin 5 → ℂ) := ![c 0,c 1,c 2]
  let W (c : Fin 5 → ℂ) := ![c 3,c 4]
  have combo (c : Fin 5 → ℂ) : (∑ i, c i • mode i) = spin (W c) (triplet (T c)) := by
    apply ext; intro x
    rw [map_sum,evaluate]
    simp only [map_smul,columns,triplet,Matrix.add_mulVec,Matrix.smul_mulVec,Fin.sum_univ_succ]
    funext i
    fin_cases i <;> simp [W,T] <;> ring
  constructor
  · rintro ⟨a,B,rfl,r⟩
    obtain ⟨u,rfl,one⟩ := (traceless B).mp ((vacuum a B).mp r)
    refine ⟨![u 0,u 1,u 2,a 0,a 1],?_,?_⟩
    · simp only [combo]
      congr 2 <;> funext i <;> fin_cases i <;> rfl
    · intro c e
      rw [combo] at e
      obtain ⟨p,q⟩ := unique _ _ _ _ e.symm
      have t := one _ q
      funext i
      fin_cases i <;> first
        | exact congrFun t 0 | exact congrFun t 1 | exact congrFun t 2
        | exact congrFun p 0 | exact congrFun p 1
  · rintro ⟨c,rfl,_⟩
    rw [combo]
    refine ⟨_,_,rfl,(vacuum _ _).mpr ?_⟩
    simp [Matrix.trace_fin_two,triplet,clifford,spinA,spinB,spinC]

section
open Matrix
set_option maxHeartbeats 1800000
abbrev Trio := Fin 3 → ℂ
abbrev Six := Fin 6 → ℂ
def sparse (x y z w : Trio) : Matrix (Fin 6) (Fin 6) ℂ :=
  !![x 0,y 0,z 0,w 0,0,0; x 1,y 1,z 1,w 1,0,0; x 2,y 2,z 2,w 2,0,0;
     0,0,-y 0,-x 0,z 0,w 0; 0,0,-y 1,-x 1,z 1,w 1; 0,0,-y 2,-x 2,z 2,w 2]
def products (x y z w : Trio) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of (fun i j => x i*z j+z i*x j-y i*w j-w i*y j)

private theorem formula (x y z w : Trio) :
    2 * (sparse x y z w).det = (products x y z w).det := by
  norm_num [sparse,products,det_succ_column_zero (n:=5),det_succ_column_zero (n:=4),
    det_succ_row_zero (n:=3),det_fin_three, Fin.sum_univ_succ,submatrix_apply,Fin.succAbove]
  ring
open Complex (I)
open FieldTheory.Vacuum.Geometry FieldTheory.Vacuum.ConcreteWeyl
def coef : Matrix (Fin 6) (Fin 6) ℂ :=
  !![0,0,0,1,0,I;0,0,1,0,I,0;I,0,0,0,0,0;0,I,0,0,0,0;0,0,-1,0,I,0;0,0,0,-1,0,I]

private theorem coef_det : coef.det = -4 := by
  norm_num [coef,det_succ_column_zero (n:=5),det_succ_column_zero (n:=4),
    det_succ_row_zero (n:=3),det_fin_three,Fin.sum_univ_succ,submatrix_apply,Fin.succAbove]
  ring_nf
  norm_num [Complex.I_sq,show Complex.I^4=1 by rw [show 4=2*2 by decide,pow_mul,Complex.I_sq]; norm_num]

def design (v : Fin 3 → Fibre) :=
  sparse (fun i => star (v i 0)) (fun i => v i 1) (fun i => v i 0)
    (fun i => -star (v i 1)) * coef

abbrev RealFour := Fin 4 → ℝ

private theorem design_det (d : Fin 3 → RealFour) :
    let D : Matrix (Fin 4) (Fin 3) ℝ := Matrix.of (fun i j => d j i)
    (design (chart ∘ d)).det = -16 * ((Dᵀ * D).det : ℂ) := by
  intro D
  let v := chart ∘ d
  let G := (Dᵀ * D).map Complex.ofReal
  have e : products (fun i => star (v i 0)) (fun i => v i 1) (fun i => v i 0)
      (fun i => -star (v i 1)) = (2:ℂ) • G := by
    ext i j
    norm_num [products,v,chart,G,D,Matrix.mul_apply,Fin.sum_univ_succ]
    linear_combination -2 * ((d i 1:ℂ)*d j 1 + (d i 3:ℂ)*d j 3) * Complex.I_sq
  have h := formula (fun i => star (v i 0)) (fun i => v i 1) (fun i => v i 0)
      (fun i => -star (v i 1))
  rw [e,Matrix.det_smul,Fintype.card_fin,show G.det = ((Dᵀ*D).det:ℂ) from
    (Complex.ofRealHom.map_det _).symm] at h
  rw [design,Matrix.det_mul,coef_det]
  unfold v at h
  linear_combination -2*h

def first (u : Six) : Mat := triplet ![u 0,u 2,u 4]
def second (u : Six) : Mat := triplet ![u 1,u 3,u 5]
def pack (v : Fin 3 → Fibre) : Six := ![v 0 0,v 1 0,v 2 0,v 0 1,v 1 1,v 2 1]

private theorem design_apply (v : Fin 3 → Fibre) (u : Six) :
    design v *ᵥ u = pack (fun i => value 0 (first u) (second u) (v i)) := by
  rw [design,← Matrix.mulVec_mulVec]
  funext i
  fin_cases i <;>
    simp [pack,first,second,value,triplet,clifford,spinA,spinB,spinC,mate,coef,sparse,
      Matrix.mulVec,dotProduct,Fin.sum_univ_succ] <;> ring
/-- Evaluation at a base point and its n translates. -/
def samples {α : Type} {n : ℕ} (A C : α → Mat) (x : Fibre) (v : Fin n → Fibre)
    (p : Fibre × α) :=
  (value p.1 (A p.2) (C p.2) x,fun i => value p.1 (A p.2) (C p.2) (x + v i))

private theorem difference {α : Type} {n : ℕ} (A C : α → Mat) (x : Fibre) (v : Fin n → Fibre) :
    Function.Injective (samples A C x v) ↔ Function.Injective
      (fun u i => value 0 (A u) (C u) (v i)) := by
  have add (a : Fibre) (u : α) (i) :
      value a (A u) (C u) (x + v i) =
        value a (A u) (C u) x + value 0 (A u) (C u) (v i) := by
    have m : mate (x+v i) = mate x + mate (v i) := by
      funext j
      fin_cases j <;> simp [mate]
      abel
    rw [value,m,Matrix.mulVec_add,Matrix.mulVec_add,value,value]
    abel
  constructor
  · intro h u w e
    let b (u) := -(A u *ᵥ x) - C u *ᵥ mate x
    have z (u) : value (b u) (A u) (C u) x = 0 := by unfold b value; abel
    have f : samples A C x v (b u,u) = samples A C x v (b w,w) := by
      simp only [samples,add,z,zero_add]
      exact congrArg (Prod.mk (0:Fibre)) e
    exact congrArg Prod.snd (h f)
  · rintro h ⟨a,u⟩ ⟨b,w⟩ e
    obtain ⟨p,q⟩ := Prod.mk.inj e
    have f (i) := congrFun q i
    simp only [add,p,add_right_inj] at f
    obtain rfl := h (funext f)
    simp [value] at p
    rw [p]

abbrev Traceless := {A : Mat // A.trace = 0}

private theorem visible (x : Fibre) (v : Fin 2 → Fibre) :
    Function.Injective (samples (fun A : Traceless => A.val) (fun _ => 0) x v) ↔
      LinearIndependent ℂ v := by
  let M : Mat := Matrix.of (fun i j => v i j)
  change _ ↔ LinearIndependent ℂ M.row
  rw [difference,Matrix.linearIndependent_row_iff_isUnit]
  simp only [value,Matrix.zero_mulVec,zero_add,add_zero]
  constructor
  · intro h
    rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
    intro e
    obtain ⟨w,ne,k⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr e
    let a : Fibre := ![-w 1,w 0]
    let B : Mat := Matrix.of (fun i j => a i * w j)
    have t : B.trace = 0 := by simp [B,a,Matrix.trace_fin_two,mul_comm]
    have eq : (⟨B,t⟩ : Traceless) = ⟨0,Matrix.trace_zero _ _⟩ := by
      apply h
      funext i j
      have l : v i ⬝ᵥ w = 0 := congrFun k i
      change (B *ᵥ v i) j = ((0:Mat) *ᵥ v i) j
      rw [Matrix.zero_mulVec,Matrix.mulVec,show B j = a j • w by rfl,smul_dotProduct,
        dotProduct_comm w,l,smul_zero]
      rfl
    have zero : B = 0 := congrArg Subtype.val eq
    apply ne
    funext i
    have q (j k) := congrFun (congrFun zero j) k
    fin_cases i
    · exact sq_eq_zero_iff.mp (by simpa [B,a,sq] using q 1 0)
    · exact sq_eq_zero_iff.mp (by simpa [B,a,sq] using q 0 1)
  · intro h A C eq
    apply Subtype.ext
    ext i j
    apply congrFun _ j
    apply Matrix.mulVec_injective_iff_isUnit.mpr h
    funext k
    exact (dotProduct_comm (v k) (A.val i)).trans
      ((congrFun (congrFun eq k) i).trans (dotProduct_comm (C.val i) (v k)))

private theorem gram_test (d : Fin 3 → RealFour) :
    let D : Matrix (Fin 4) (Fin 3) ℝ := Matrix.of (fun i j => d j i)
    (Dᵀ*D).det ≠ 0 ↔ LinearIndependent ℝ d := by
  intro D
  change _ ↔ LinearIndependent ℝ D.col
  rw [← Matrix.mulVec_injective_iff,← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.mulVec_injective_iff_isUnit]
  have e : Dᴴ = Dᵀ := by ext; simp
  simp only [← Matrix.coe_mulVecLin,← LinearMap.ker_eq_bot,Matrix.ker_mulVecLin_eq_bot_iff,
    ← e]
  simp only [Matrix.mulVecLin_apply, Matrix.conjTranspose_mul_self_mulVec_eq_zero]
private theorem pack_injective : Function.Injective pack := by
  intro a b h
  funext i j
  fin_cases j
  · fin_cases i
    · exact congrFun h 0
    · exact congrFun h 1
    · exact congrFun h 2
  · fin_cases i
    · exact congrFun h 3
    · exact congrFun h 4
    · exact congrFun h 5


/-- Three samples of the five modes depend on complex rank. Four samples on the two triplets depend
on real rank. The triplet coordinates alternate. -/
def Sampling : Prop :=
  (∀ x (v : Fin 2 → Fibre),
    Function.Injective (samples (fun A : Traceless => A.val) (fun _ => 0) x v) ↔
      LinearIndependent ℂ v) ∧
  (∀ v u, design v *ᵥ u = pack (fun i => value 0 (first u) (second u) (v i))) ∧
  ∀ d : Fin 3 → RealFour,
    let D : Matrix (Fin 4) (Fin 3) ℝ := Matrix.of (fun i j => d j i)
    (design (chart ∘ d)).det = -16 * ((Dᵀ * D).det : ℂ) ∧
    ∀ x, Function.Injective (samples first second x (chart ∘ d)) ↔ LinearIndependent ℝ d

private theorem sampling : Sampling := by
  refine ⟨visible,design_apply,fun d => ⟨design_det d,?_⟩⟩
  intro x
  rw [difference]
  have k : Function.Injective (design (chart ∘ d)).mulVec ↔ LinearIndependent ℝ d := by
    have g := gram_test d
    dsimp only at g
    rw [Matrix.mulVec_injective_iff_isUnit,Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero,
      design_det,← g]
    norm_num
  rw [← k]
  exact ⟨fun h u v e => h (pack_injective (by simpa only [design_apply] using e)),
    fun h u v e => h (by rw [design_apply,design_apply]; exact congrArg pack e)⟩

/-- The value and three real directional derivatives of the negative affine modes. -/
def jet (x : Fibre) (v : Fin 3 → Fibre) (p : Fibre × Six) :=
  let f := value p.1 (first p.2) (second p.2)
  (f x, fun i => deriv (fun t : ℝ => f (x + t • v i)) 0)

def Jets : Prop :=
  (∀ a A C x v, HasDerivAt (fun t : ℝ => value a A C (x + t • v)) (value 0 A C v) 0) ∧
  ∀ d : Fin 3 → RealFour,
    let D : Matrix (Fin 4) (Fin 3) ℝ := Matrix.of (fun i j => d j i)
    Dᵀ * D = 1 → (design (chart ∘ d)).det = -16 ∧
      ∀ x, Function.Bijective (jet x (chart ∘ d))

private theorem jets : Jets := by
  have rate (a : Fibre) (A C : Mat) (x v : Fibre) :
      HasDerivAt (fun t : ℝ => value a A C (x + t • v)) (value 0 A C v) 0 := by
    have e (t : ℝ) : value a A C (x + t • v) = value a A C x + t • value 0 A C v := by
      have m : mate (x + t • v) = mate x + t • mate v := by
        funext i
        fin_cases i <;> simp [mate,Complex.real_smul]
        abel
      rw [value,m,Matrix.mulVec_add,Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul,
        value,value,zero_add,smul_add]
      abel
    simp_rw [e]
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const
      (value 0 A C v)).const_add (value a A C x))
  refine ⟨rate,?_⟩
  intro d D h
  have det : (design (chart ∘ d)).det = -16 := by rw [design_det,h,Matrix.det_one]; simp
  have unit : IsUnit (design (chart ∘ d)) := by
    rw [Matrix.isUnit_iff_isUnit_det,det]
    norm_num
  refine ⟨det,?_⟩
  intro x
  have dir (p : Fibre × Six) :
      pack (jet x (chart ∘ d) p).2 = design (chart ∘ d) *ᵥ p.2 := by
    simp only [jet, (rate _ _ _ _ _).deriv,design_apply]
  constructor
  · rintro ⟨a,u⟩ ⟨b,w⟩ e
    have r := congrArg Prod.fst e
    have eq := congrArg (fun q => pack q.2) e
    change pack (jet _ _ _).2 = pack (jet _ _ _).2 at eq
    rw [dir,dir] at eq
    obtain rfl : u = w := Matrix.mulVec_injective_iff_isUnit.mpr unit eq
    simp [jet,value] at r
    rw [r]
  · rintro ⟨b,f⟩
    obtain ⟨u,e⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr unit (pack f)
    refine ⟨(b - second u *ᵥ mate x - first u *ᵥ x,u),Prod.ext ?_ ?_⟩
    · simp [jet,value]
    · apply pack_injective
      rw [dir]
      exact e
end

/-- The affine spinors spin a A + partner B whose signed expectation vanishes. -/
def negativeAffine : Set Spinor :=
  { f | (∃ a A B, f = spin a A + partner B) ∧ reading f = 0 }

def frameJet (x : S) (f : Spinor) :=
  (atPoint x f,fun i => atPoint x (deriv i f))

def Segments : Prop := ∀ (x : S) (E : Set Spinor),
  E ⊆ negativeAffine ∨ negativeAffine ⊆ E →
  (Set.BijOn (frameJet x) E Set.univ ↔ E = negativeAffine)

private theorem segments : Segments := by
  intro x E nested
  let b (p : Fibre × Six) := spin p.1 (first p.2) + partner (second p.2)
  have range : negativeAffine = Set.range b := by
    ext f
    constructor
    · rintro ⟨⟨a,A,B,rfl⟩,h⟩
      obtain ⟨ta,tb⟩ := (full a A B).mp h
      obtain ⟨u,rfl,_⟩ := (traceless A).mp ta
      obtain ⟨v,rfl,_⟩ := (traceless B).mp tb
      refine ⟨(a,![u 0,v 0,u 1,v 1,u 2,v 2]),?_⟩
      simp [b,first,second,triplet]
    · rintro ⟨⟨a,w⟩,rfl⟩
      refine ⟨⟨a,first w,second w,rfl⟩,(full _ _ _).mpr ?_⟩
      simp [first,second,triplet,Matrix.trace_fin_two,clifford,spinA,spinB,spinC]
  let d : Fin 3 → RealFour := fun i j => axis i x.val j
  let D : Matrix (Fin 4) (Fin 3) ℝ := Matrix.of (fun i j => d j i)
  have orth : Dᵀ * D = 1 := by
    have h := sphere_coord x
    simp [dot,Fin.sum_univ_succ] at h
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [D,d,Matrix.mul_apply,Fin.sum_univ_succ,axis_apply,axisTable,roundX,roundY,roundZ]
        <;> first | ring1 | linear_combination h
  have h : Function.Bijective (frameJet x ∘ b) := by
    have eq : frameJet x ∘ b = jet (chart x.val) (chart ∘ d) := by
      funext p
      simp only [Function.comp_apply,b,frameJet,map_add,evaluate,companion,derivative,otherD,
        jet,(jets.1 _ _ _ _ _).deriv,d]
      simp only [value,zero_add]
    rw [eq]
    exact (jets.2 d orth).2 _
  have ref : Set.BijOn (frameJet x) negativeAffine Set.univ := by
    rw [range,← Set.image_univ,← Set.bijOn_comp_iff (Function.Injective.of_comp h.1).injOn,
      Set.bijOn_univ]
    exact h
  refine ⟨fun r => ?_,fun e => e.symm ▸ ref⟩
  have eq := r.image_eq.trans ref.image_eq.symm
  exact nested.elim (fun s => (ref.injOn.image_eq_image_iff s (Set.Subset.refl _)).mp eq)
    (fun s => (r.injOn.image_eq_image_iff (Set.Subset.refl _) s).mp eq)

private theorem piece_one (f : Spinor) :
    f ∈ piece 1 ↔ ∃ a A B, f = spin a A + partner B := by
  let U := MvPolynomial.restrictTotalDegree (Fin 4) ℂ 1
  have rep (p : P) (hp : p ∈ U) :
      p = p.coeff 0 • (1:P) + ∑ i, p.coeff (.single i 1) • coord i := by
    apply MvPolynomial.ext
    intro d
    by_cases z : d = 0
    · subst d
      simp [coord,MvPolynomial.coeff_X]
    by_cases s : ∃ i, d = .single i 1
    · obtain ⟨i,rfl⟩ := s
      simp [MvPolynomial.coeff_one,
        coord,MvPolynomial.coeff_X,Finsupp.single_eq_single_iff,Ne.symm z]
    have e : p.coeff d = 0 := by
      by_contra ne
      have le : d.sum (fun _ n => n) ≤ 1 := hp (MvPolynomial.mem_support_iff.mpr ne)
      have h := mt (Finsupp.sum_eq_one_iff d).mp s
      have q : d.sum (fun _ n => n) = 0 := by omega
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl),Finset.sum_eq_zero_iff_of_nonneg
        (fun _ _ => Nat.zero_le _)] at q
      exact z (Finsupp.ext fun i => q i (Finset.mem_univ _))
    push Not at s
    simp [e,MvPolynomial.coeff_one,
      coord,MvPolynomial.coeff_X,Ne.symm z,fun i => Ne.symm (s i)]
  constructor
  · intro hf
    obtain ⟨hp,hq⟩ := (mem_piece _ _).mp hf
    obtain ⟨p,hp,ep⟩ := hp
    obtain ⟨q,hq,eq⟩ := hq
    have pair : f = FrameBoost.pair p q := by
      apply unpack.injective
      rw [FrameBoost.pair,unpack.apply_symm_apply]
      exact Prod.ext (Subtype.ext ep.symm) (Subtype.ext eq.symm)
    let u (i : Fin 2) (j : Fin 4) := (![p,q] i).coeff (.single j 1)
    let A : Mat := Matrix.of (fun i j => ![(u i 0 + Complex.I*u i 1)/2,
      (u i 2 + Complex.I*u i 3)/2] j)
    let B : Mat := Matrix.of (fun i j => ![(-u i 2 + Complex.I*u i 3)/2,
      (u i 0 - Complex.I*u i 1)/2] j)
    refine ⟨![p.coeff 0,q.coeff 0],A,B,?_⟩
    apply ext
    intro x
    rw [pair,at_pair,map_add,evaluate,companion]
    conv_lhs => rw [rep p hp,rep q hq]
    unfold Matrix.mulVec dotProduct
    funext i
    simp only [Pi.add_apply]
    fin_cases i <;>
      simp [A,B,u,Fin.sum_univ_succ,chart,mate,value_X] <;>
        ring_nf <;> simp [Complex.I_sq]
  · rintro ⟨a,A,B,rfl⟩
    have c (i) : coord i ∈ U := by
      rw [MvPolynomial.mem_restrictTotalDegree]
      simp [coord]
    have one : (1 : P) ∈ U := by rw [MvPolynomial.mem_restrictTotalDegree]; simp
    have r (i) : row a A i + barRow B i ∈ U :=
      U.add_mem (U.add_mem (U.smul_mem _ one) (U.add_mem
        (U.smul_mem _ (U.sub_mem (c 0) (U.smul_mem _ (c 1))))
        (U.smul_mem _ (U.sub_mem (c 2) (U.smul_mem _ (c 3))))))
        (U.add_mem (U.smul_mem _ (U.neg_mem (U.add_mem (c 2) (U.smul_mem _ (c 3)))))
          (U.smul_mem _ (U.add_mem (c 0) (U.smul_mem _ (c 1)))))
    simp only [mem_piece,spin,partner,FrameBoost.pair,map_add,unpack.apply_symm_apply,
      Prod.fst_add,Prod.snd_add]
    rw [← map_add,← map_add]
    exact ⟨⟨_,r 0,rfl⟩,⟨_,r 1,rfl⟩⟩

/-- Initial segments of the negative modes in the polynomial filtration. -/
def segment (n : ℕ) : Set Spinor := { f | f ∈ piece n ∧ reading f = 0 }

def Cutoff : Prop := segment 1 = negativeAffine ∧ StrictMono segment ∧
  ∀ (x : S) (n : ℕ), Set.BijOn (frameJet x) (segment n) Set.univ ↔ n = 1

private theorem cutoff : Cutoff := by
  have e : segment 1 = negativeAffine := by
    ext f
    simp only [segment,negativeAffine,Set.mem_ofPred_eq,piece_one]
  have mono : Monotone segment := fun _ _ h _ hf => ⟨piece_mono h hf.1,hf.2⟩
  have strict : StrictMono segment := by
    apply strictMono_nat_of_lt_succ
    intro n
    refine lt_of_le_not_ge (mono (Nat.le_succ n)) ?_
    obtain ⟨k,hk⟩ := Physics.Frequency.attained (n+1)
    have idx : k.1 = n+1 := by
      rcases Physics.Frequency.roots k with w | w
      · exact_mod_cast (show (k.1:ℝ) = ((n+1:ℕ):ℝ) by linarith)
      · linarith
    have layer := Physics.Frequency.inLayer k
    rw [idx] at layer
    have zero : reading (coreMode k) = 0 := by
      rw [reading,Observables.SignedOccupation.completed_reading]
      refine (tsum_congr (g:=fun _ : Mode => (0:ℂ)) (fun i => ?_)).trans (by simp)
      rw [HilbertBasis.repr_apply_apply]
      split
      · rw [orth i (coreMode_frequency k) (by linarith)]
        simp
      · rfl
    intro sub
    have old := (sub (show coreMode k ∈ segment (n+1) from ⟨layer.1,zero⟩)).1
    apply orthonormal_coreMode.ne_zero k
    exact inner_self_eq_zero.mp (((piece n).mem_orthogonal _).mp layer.2 _ old)
  refine ⟨e,strict,?_⟩
  intro x n
  rw [← strict.injective.eq_iff,e]
  apply segments
  rw [← e]
  exact (le_total n 1).imp (fun h => mono h) (fun h => mono h)

structure Facts : Prop where
  interpolation : Interpolation
  sampling : Sampling
  jets : Jets
  segments : Segments
  cutoff : Cutoff
  full : ∀ a A B, reading (spin a A + partner B) = 0 ↔ A.trace = 0 ∧ B.trace = 0
  companion : ∀ x B, atPoint x (partner B) = B *ᵥ mate (chart x.val)
  opposite : ∀ (t : ℝ) (z : Fibre),
    mate (Complex.exp (t * Complex.I) • z) = Complex.exp (-(t:ℂ) * Complex.I) • mate z
  other : ∀ B : Mat, B.trace = 0 →
    dirac (partner B) = (-5/2:ℂ) • partner B ∧ reading (partner B) = 0
  independent : ∀ a b A B C D, spin a A + partner C = spin b B + partner D →
    a = b ∧ A = B ∧ C = D
  span : ∀ f, (∃ a B, f = spin a B ∧ reading f = 0) ↔
    ∃! c : Fin 5 → ℂ, f = ∑ i, c i • mode i
  columns : ∀ x j, atPoint x (mode j) = ![clifford 0 *ᵥ chart x.val,clifford 1 *ᵥ chart x.val,
    clifford 2 *ᵥ chart x.val,(1:Mat) 0,(1:Mat) 1] j
  eigen : ∀ i, dirac (mode i) = -(![5/2,5/2,5/2,3/2,3/2] i : ℂ) • mode i ∧
    reading (mode i) = 0
  eightGram : ∀ i j, inner ℂ (eight i) (eight j) = if i=j then inner ℂ (ev 1) (ev 1) else 0
  fermions : FieldTheory.Vacuum.FermionExchange lower
  gram : ∀ i j, inner ℂ (mode i) (mode j) = if i=j then inner ℂ (ev 1) (ev 1) else 0
  car : ∀ i j, normalized i * normalized j + normalized j * normalized i = 0 ∧
    normalized i * star (normalized j) + star (normalized j) * normalized i =
      if i=j then 1 else 0
  unit : ∀ x : S, ∑ j, chart x.val j * star (chart x.val j) = (1:ℂ)
  evaluate : ∀ x a B, atPoint x (spin a B) = a + B *ᵥ chart x.val
  unique : ∀ a b A B, spin a A = spin b B → a = b ∧ A = B
  action : ∀ a B, dirac (spin a B) =
    (-3/2:ℂ) • spin a 0 + (-5/2:ℂ) • spin 0 B + (2*B.trace) • spin 0 1
  constants : ∀ a, dirac (spin a 0) = (-3/2:ℂ) • spin a 0
  triples : ∀ B : Mat, B.trace = 0 → dirac (spin 0 B) = (-5/2:ℂ) • spin 0 B
  singlet : dirac (spin 0 1) = (3/2:ℂ) • spin 0 1
  vacuum : ∀ a B, reading (spin a B) = 0 ↔ B.trace = 0
  traceless : ∀ B : Mat, B.trace = 0 ↔ ∃! u, triplet u = B

theorem facts : Facts :=
  ⟨interpolate,sampling,jets,segments,cutoff,full,companion,opposite,other,independent,
    span,columns,eigen,eightGram,fermions,gram,car,unit,evaluate,unique,action,constants,triples,singlet,vacuum,traceless⟩

end
end Physics.Affine
