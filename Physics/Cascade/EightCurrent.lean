module

public import Physics.Cascade.EightLinear

@[expose] public section

namespace Physics.EightCurrent
noncomputable section
open Gauge FieldTheory.Vacuum.ConcreteWeyl FieldTheory.Vacuum.Geometry
open Complex (I)
open scoped Matrix
set_option maxHeartbeats 3000000

private theorem lowFormula (D : Three) :
    low D = -(∑ i, ∑ j, D i j • (clifford i * (clifford j)ᴴ)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [low,Matrix.trace,Fin.sum_univ_succ,Matrix.mul_apply,Matrix.vecMul,
      dotProduct,clifford,spinA,spinB,spinC,Complex.star_def] <;>
    ring

private theorem gram (r : ℂ) (hr : r * star r = 1) (z : Pair) (hz : unitPoint z) :
    T r z * (T r z)ᴴ = (4:ℂ) • (1:Two) := by
  have e : (1 + 3*(r*star r)*(∑ i, z i * star (z i)) : ℂ) = 4 := by rw [hr,hz]; norm_num
  rw [← e]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [T,Matrix.mul_apply,Matrix.one_apply,Matrix.mulVec,
    dotProduct,Fin.sum_univ_succ,Affine.mate,clifford,spinA,spinB,spinC,Complex.star_def] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

private theorem invisible (D : Three) : Invisible (K D) := by
  intro r hr z hz
  have e : observe (K D) r z = (1-r*star r*(∑ i, z i * star (z i))) • low D := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [observe,K,T,low,Matrix.trace,Matrix.mul_apply,
      Matrix.one_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,Affine.mate,clifford,
      spinA,spinB,spinC,Complex.star_def] <;>
      ring_nf <;> simp [Complex.I_sq] <;> ring
  rw [e,hr,hz,one_mul,sub_self,zero_smul]

private theorem spare_K (D : Three) : spare (K D) = D := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private theorem trace_K (D : Three) : (K D).trace = 0 := by
  simp [Matrix.trace,K,low,Fin.sum_univ_succ]
  ring

private theorem spare_assemble (x : Blocks) : spare (assemble x) = 0 := by
  ext i j
  simp [spare,assemble]

private theorem sum8 (f : Fin 8 → ℂ) :
    (∑ k, f k) = ∑ k : Fin 5, f (k.castAdd 3) + ∑ k : Fin 3, f (k.natAdd 5) := by
  rw [← (finSumFinEquiv : Fin 5 ⊕ Fin 3 ≃ Fin 8).sum_comp f]
  rw [Fintype.sum_sum_type]
  rfl

private theorem trace_assemble (x : Blocks) : (assemble x).trace = x.1.trace := by
  change (∑ i : Fin 8, assemble x i i) = ∑ i : Fin 5, x.1 i i
  rw [sum8]
  simp [assemble]

private theorem blocks_assemble (x : Blocks) : blocks (assemble x) = x := by
  ext i j <;> simp [blocks,assemble]

private theorem assemble_blocks (M : Eight) : assemble (normalize M) = M - K (spare M) := by
  let N := M - K (spare M)
  have d : spare N = 0 := by
    change spare M - spare (K (spare M)) = 0
    rw [spare_K,sub_self]
  change assemble (blocks N) = N
  ext i j
  cases i using Fin.addCases (m:=5) (n:=3) <;>
    cases j using Fin.addCases (m:=5) (n:=3) <;> simp [blocks,assemble]
  exact (congrFun (congrFun d _ ) _).symm

private theorem split (A : Columns) (x : Blocks) :
    let V : Gauge.Rows := A.submatrix id (Fin.castAdd 3)
    let C : Matrix (Fin 2) (Fin 3) ℂ := A.submatrix id (Fin.natAdd 5)
    A * assemble x * Aᴴ = V * x.1 * Vᴴ + V * x.2.1 * Cᴴ + C * x.2.2 * Vᴴ := by
  ext i j
  simp only [Matrix.mul_apply,sum8,Matrix.conjTranspose_apply,Matrix.add_apply,
    Matrix.submatrix_apply,id_eq]
  simp [assemble,add_mul,Finset.sum_add_distrib]
  abel

def C (z : Pair) : Matrix (Fin 2) (Fin 3) ℂ :=
  fun i j => (clifford j *ᵥ Affine.mate z) i

/-- Keep rz fixed. The first five columns stay put and the last three
pick up the square of the phase. -/
private theorem rotate (r : ℂ) (hr : r * star r = 1) (z : Pair) :
    (T r (star r • z)).submatrix id (Fin.castAdd 3) = Gauge.T z ∧
    (T r (star r • z)).submatrix id (Fin.natAdd 5) = (r*r) • C z := by
  constructor
  · ext i j
    have a (k : Fin 3) : r * (clifford k *ᵥ (star r • z)) i = (clifford k *ᵥ z) i := by
      rw [Matrix.mulVec_smul,Pi.smul_apply,smul_eq_mul,← mul_assoc,hr,one_mul]
    fin_cases j
    · exact a 0
    · exact a 1
    · exact a 2
    · rfl
    · rfl
  · have m : Affine.mate (star r • z) = r • Affine.mate z := by
      funext i
      fin_cases i <;> simp [Affine.mate]
    ext i j
    have b (k : Fin 3) : r * (clifford k *ᵥ Affine.mate (star r • z)) i =
        (r*r)*(clifford k *ᵥ Affine.mate z) i := by
      rw [m,Matrix.mulVec_smul,Pi.smul_apply,smul_eq_mul,mul_assoc]
    fin_cases j
    · exact b 0
    · exact b 1
    · exact b 2

private theorem separate (A B D : Two)
    (h : ∀ r : ℂ, r * star r = 1 → A + star (r*r) • B + (r*r) • D = 0) :
    A = 0 ∧ B = 0 ∧ D = 0 := by
  have p := h 1 (by simp)
  have n := h I (by simp)
  simp only [one_mul,star_one,one_smul] at p
  simp only [Complex.I_mul_I,star_neg,star_one,neg_one_smul] at n
  have s : B + D = 0 := by
    have k : (2:ℂ) • (B+D) = 0 := by
      calc
        _ = (A + B + D) - (A + -B + -D) := by module
        _ = 0 := by rw [p,n,sub_self]
    exact (smul_eq_zero.mp k).resolve_left (by norm_num)
  rw [add_assoc,s,add_zero] at p
  let u : ℂ := (3+4*I)/5
  have v : u * star u = 1 := by
    norm_num [u,Complex.star_def]
    ring_nf
    norm_num [Complex.I_sq]
  have ne : star (u*u) - u*u ≠ 0 := by
    intro y
    have t := congrArg Complex.im y
    norm_num [u,Complex.div_re,Complex.div_im,Complex.normSq_apply,Complex.star_def] at t
  have y := h u v
  rw [p,zero_add,eq_neg_of_add_eq_zero_right s,smul_neg,← sub_eq_add_neg,← sub_smul] at y
  have b := (smul_eq_zero.mp y).resolve_left ne
  exact ⟨p,b,by simpa [b] using s⟩

private theorem vanish (x : Blocks) (h : Invisible (assemble x)) (z : Pair) (hz : unitPoint z) :
    Gauge.T z * x.1 * (Gauge.T z)ᴴ = 0 ∧
    Gauge.T z * x.2.1 * (C z)ᴴ = 0 ∧ C z * x.2.2 * (Gauge.T z)ᴴ = 0 := by
  apply separate
  intro r hr
  have u : unitPoint (star r • z) := by
    change ∑ i, (star r • z) i * star ((star r • z) i) = (1:ℂ)
    calc
      _ = (r*star r) * ∑ i, z i * star (z i) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        simp
        ring
      _ = 1 := by rw [hr,hz,one_mul]
  have e := h r hr (star r • z) u
  rw [observe,split] at e
  obtain ⟨a,b⟩ := rotate r hr z
  rw [a,b,Matrix.conjTranspose_smul] at e
  simpa only [Matrix.mul_smul,Matrix.smul_mul] using e

/-- Enough points to distinguish the eight scalar coefficients in the five-mode block and either of
the two mixed blocks. -/
def pole : Fin 8 → Pair :=
  ![![1,0],![-1,0],![0,1],![0,-1],![3/5,4/5],![I,0],![0,I],![3/5,4*I/5]]

private theorem unit_pole (k : Fin 8) : unitPoint (pole k) := by
  fin_cases k <;> norm_num [pole,unitPoint,Fin.sum_univ_two,Complex.star_def] <;>
    ring_nf <;> norm_num [Complex.I_sq,Complex.conj_ofNat]

private theorem read_zero (f : Radiation.Band)
    (h : ∀ z, unitPoint z → Radiation.read z f = 0) : f = 0 := by
  have a := h _ (unit_pole 0)
  have b := h _ (unit_pole 1)
  have c := h _ (unit_pole 2)
  have d := h _ (unit_pole 3)
  have e := h _ (unit_pole 4)
  have g := h _ (unit_pole 5)
  have k := h _ (unit_pole 6)
  have p := h _ (unit_pole 7)
  norm_num [-neg_eq_zero,-mul_eq_zero,Radiation.read,pole,Complex.star_def] at a b c d e g k p
  ring_nf at g k p
  simp only [Complex.I_sq] at g k p
  have x : f 0 = 0 := by linear_combination (a+b+c+d)/4
  have y : f 1 = 0 := by linear_combination (c+d-a-b)/4
  have v : f 4 = 0 := by linear_combination (a-b)/2
  have w : f 5 = 0 := by linear_combination g-x+y
  have r : f 6 = 0 := by linear_combination (c-d)/2
  have s : f 7 = 0 := by linear_combination k-x-y
  have m : f 2 = 0 := by linear_combination (25*x+7*y+15*v+20*s-25*p)/24
  have n : f 3 = 0 := by linear_combination (25*x+7*y+15*v+20*r-25*e)/24
  funext i
  fin_cases i <;> assumption

private def FaithfulFive : Prop :=
  ∀ M : Five, (∀ z, unitPoint z → Gauge.T z * M * (Gauge.T z)ᴴ = 0) → M = 0

private theorem visible_zero
    (readings : ∀ M z, unitPoint z → Radiation.read z (Radiation.source M).1 = MaxCurrent.density M z ∧
      ∀ i, Radiation.read z ((Radiation.source M).2 i) = MaxCurrent.flux M z i)
    (inj : Function.Injective Radiation.source) : FaithfulFive := by
  intro M h
  have zero (N : Five) (n : ∀ z, unitPoint z → Gauge.T z * N * (Gauge.T z)ᴴ = 0) :
      Radiation.source N = 0 := by
    apply Prod.ext
    · apply read_zero
      intro z hz
      rw [(readings N z hz).1,MaxCurrent.density,MaxCurrent.lifted,n z hz]
      simp
    · funext i
      apply read_zero
      intro z hz
      rw [(readings N z hz).2 i,MaxCurrent.flux,MaxCurrent.lifted,n z hz]
      simp
  exact inj ((zero M h).trans (zero 0 (by intros; simp)).symm)

/-- Fifteen independent entries evaluated at five real unit spinors.
Absorb the factors of i from the two imaginary Clifford matrices. -/
private theorem isolated (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : ℂ)
    (_h0 : x1 + x10 - x11 + x2 = 0)
    (_h1 : -x0 + x9 = 0)
    (_h2 : x13 - x14 - x4 + x5 + x7 + x8 = 0)
    (_h3 : x12 - x3 - x6 = 0)
    (_h4 : x1 - x10 + x11 + x2 = 0)
    (_h5 : -x0 - x9 = 0)
    (_h6 : -x13 + x14 - x4 + x5 + x7 + x8 = 0)
    (_h7 : -x12 - x3 - x6 = 0)
    (_h8 : x3 - x6 + x9 = 0)
    (_h9 : x10 + x11 + x4 + x5 + x7 - x8 = 0)
    (_h10 : -x1 + x13 + x14 + x2 = 0)
    (_h11 : -x10 - x11 + x4 + x5 + x7 - x8 = 0)
    (_h12 : -x1 - x13 - x14 + x2 = 0)
    (_h13 : -12*x0 + 9*x1 + 15*x10 - 15*x11 + 9*x2 + 16*x3 + 12*x4 - 12*x5 - 16*x6 + 12*x7 + 12*x8 + 20*x9 = 0)
    (_h14 : 12*x0 - 16*x1 + 15*x12 + 20*x13 + 20*x14 + 16*x2 - 9*x3 - 12*x4 - 12*x5 - 9*x6 + 12*x7 - 12*x8 = 0)
    : x0 = 0 ∧ x1 = 0 ∧ x2 = 0 ∧ x3 = 0 ∧ x4 = 0 ∧ x5 = 0 ∧ x6 = 0 ∧ x7 = 0 ∧
      x8 = 0 ∧ x9 = 0 ∧ x10 = 0 ∧ x11 = 0 ∧ x12 = 0 ∧ x13 = 0 ∧ x14 = 0 := by
  grind (splits := 24) only

private theorem mixed (X : Matrix (Fin 5) (Fin 3) ℂ)
    (h : ∀ z, unitPoint z → Gauge.T z * X * (C z)ᴴ = 0) : X = 0 := by
  have a (k : Fin 8) (i j : Fin 2) : (Gauge.T (pole k) * X * (C (pole k))ᴴ) i j = 0 :=
    congrFun (congrFun (h _ (unit_pole k)) i) j
  have b0 := a 0 0 0
  have b1 := a 0 0 1
  have b2 := a 0 1 0
  have b3 := a 0 1 1
  have b4 := a 1 0 0
  have b5 := a 1 0 1
  have b6 := a 1 1 0
  have b7 := a 1 1 1
  have b8 := a 2 0 0
  have b9 := a 2 0 1
  have b10 := a 2 1 1
  have b11 := a 3 0 1
  have b12 := a 3 1 1
  have b13 := a 4 0 0
  have b14 := a 4 1 1
  norm_num [-neg_eq_zero,-mul_eq_zero,pole,C,Gauge.T,Affine.mate,Matrix.mul_apply,
    Matrix.mulVec,dotProduct,Fin.sum_univ_succ,Matrix.one_apply,clifford,spinA,spinB,spinC,
    Complex.star_def] at b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14
  ring_nf at b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14
  simp only [Complex.I_sq] at b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14
  have v : X 0 0 = 0 ∧ I * X 0 1 = 0 ∧ X 0 2 = 0 ∧
      I * X 1 0 = 0 ∧ X 1 1 = 0 ∧ I * X 1 2 = 0 ∧
      X 2 0 = 0 ∧ I * X 2 1 = 0 ∧ X 2 2 = 0 ∧
      I * X 3 0 = 0 ∧ X 3 1 = 0 ∧ I * X 3 2 = 0 ∧
      I * X 4 0 = 0 ∧ X 4 1 = 0 ∧ I * X 4 2 = 0 := by
    apply isolated
    · linear_combination b0
    · linear_combination b1
    · linear_combination b2
    · linear_combination b3
    · linear_combination b4
    · linear_combination b5
    · linear_combination b6
    · linear_combination b7
    · linear_combination b8
    · linear_combination b9
    · linear_combination b10
    · linear_combination b11
    · linear_combination b12
    · linear_combination 25 * b13
    · linear_combination 25 * b14
  simp only [mul_eq_zero,Complex.I_ne_zero,false_or] at v
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [Matrix.zero_apply] <;> grind only


private theorem assemble_zero (faithful : FaithfulFive)
    (x : Blocks) (h : Invisible (assemble x)) : x = 0 := by
  have v := vanish x h
  apply Prod.ext
  · exact faithful x.1 (fun z u => (v z u).1)
  apply Prod.ext
  · exact mixed x.2.1 (fun z u => (v z u).2.1)
  · have e : x.2.2ᴴ = 0 := by
      apply mixed
      intro z u
      simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
        Matrix.conjTranspose_zero,Matrix.mul_assoc] using congrArg Matrix.conjTranspose (v z u).2.2
    simpa using congrArg Matrix.conjTranspose e

private theorem injectiveK : Function.Injective K :=
  fun A B e => (spare_K A).symm.trans ((congrArg spare e).trans (spare_K B))

private theorem reduction (faithful : FaithfulFive) : Kernel := by
  refine ⟨?_,spare_K,trace_K,spare_assemble,trace_assemble,blocks_assemble,
    Function.LeftInverse.injective blocks_assemble,assemble_blocks⟩
  intro M
  constructor
  · intro h
    have u : Invisible (assemble (normalize M)) := by
      rw [assemble_blocks]
      intro t ht z hz
      rw [observe,Matrix.mul_sub,Matrix.sub_mul]
      exact sub_eq_zero.mpr ((h t ht z hz).trans (invisible _ t ht z hz).symm)
    have e := assemble_blocks M
    rw [assemble_zero faithful (normalize M) u,map_zero] at e
    exact ⟨_,sub_eq_zero.mp e.symm,fun D d => injectiveK (d.symm.trans (sub_eq_zero.mp e.symm))⟩
  · rintro ⟨D,rfl,-⟩
    exact invisible D

def history : Eight →ₗ[ℂ] ({r : ℂ // r * star r = 1} → {z : Pair // unitPoint z} → Two) where
  toFun M r z := observe M r z
  map_add' M N := by
    funext r z
    simp [observe,Matrix.mul_add,Matrix.add_mul]
  map_smul' a M := by
    funext r z
    simp [observe,Matrix.mul_smul,Matrix.smul_mul]

private theorem rank (k : Kernel) : Module.finrank ℂ (LinearMap.range history) = 55 := by
  have e : LinearMap.ker history = LinearMap.range invisibleMap := by
    ext M
    rw [LinearMap.mem_ker,LinearMap.mem_range]
    have eq : history M = 0 ↔ Invisible M := by
      exact ⟨fun h r hr z hz => congrFun (congrFun h ⟨r,hr⟩) ⟨z,hz⟩,
        fun h => funext fun r => funext fun z => h r r.2 z z.2⟩
    rw [eq,k.kernel]
    exact ⟨fun ⟨D,h,_⟩ => ⟨D,h.symm⟩,fun ⟨D,h⟩ => ⟨D,h.symm,fun E g => injectiveK (g.symm.trans h.symm)⟩⟩
  have hr := history.finrank_range_add_finrank_ker
  rw [e,LinearMap.finrank_range_of_inj (f:=invisibleMap) injectiveK] at hr
  have hs : Module.finrank ℂ Three = 9 := by simp [Three,Module.finrank_matrix]
  have he : Module.finrank ℂ Eight = 64 := by simp [Eight,Module.finrank_matrix]
  rw [hs,he] at hr
  exact Nat.add_right_cancel (show Module.finrank ℂ (LinearMap.range history) + 9 = 55 + 9 from hr)


open FieldTheory.Vacuum

/-- Frequencies of the two negative Weyl levels in the order of Affine.eight. -/
def frequency : Fin 8 → ℝ := ![-5/2,-5/2,-5/2,-3/2,-3/2,-5/2,-5/2,-5/2]

def waves (t : ℝ) (x : FrameBoost.S) : Columns := fun i j =>
  Evolution.phase (frequency j) t * Affine.atPoint x (Affine.eight j) i

def silent (M : Eight) : Prop := ∀ (t : ℝ) (x : FrameBoost.S),
  let A := waves t x * M * (waves t x)ᴴ
  A.trace = 0 ∧ ∀ i, I * (clifford i * A).trace = 0

private theorem eigen (a : Affine.Facts) (j : Fin 8) : dirac (Affine.eight j) =
    (frequency j : ℂ) • Affine.eight j := by
  cases j using Fin.addCases (m:=5) (n:=3) with
  | left k =>
    rw [Affine.eight,Fin.addCases_left,(a.eigen k).1]
    fin_cases k <;> norm_num [frequency]
  | right k =>
    have e : (clifford k).trace = 0 := by
      fin_cases k <;> simp [clifford,spinA,spinB,spinC,Matrix.trace_fin_two]
    rw [Affine.eight,Fin.addCases_right,(a.other _ e).1]
    fin_cases k <;> norm_num [frequency]

private theorem wave_eq (a : Affine.Facts) (t : ℝ) (x : FrameBoost.S) :
    waves t x = Evolution.phase (-3/2) t • T (Complex.exp (t*I)) (Affine.chart x.val) := by
  have e : Evolution.phase (-5/2) t = Evolution.phase (-3/2) t * Complex.exp (t*I) := by
    rw [Evolution.phase,Evolution.phase,← Complex.exp_add]
    congr 1
    push_cast
    ring
  have linear (v : ℂ) : Evolution.phase (-5/2) t * v =
      Evolution.phase (-3/2) t * (Complex.exp (t*I) * v) := by rw [e,mul_assoc]
  ext i j
  cases j using Fin.addCases (m:=5) (n:=3) with
  | left k =>
    simp only [waves,Affine.eight,Fin.addCases_left,a.columns,Matrix.smul_apply,smul_eq_mul]
    fin_cases i <;> fin_cases k <;> first | rfl | exact linear _
  | right k =>
    simp only [waves,Affine.eight,Fin.addCases_right,a.companion,Matrix.smul_apply,smul_eq_mul]
    fin_cases k <;> exact linear _

private theorem chart_onto (z : Pair) (hz : unitPoint z) :
    ∃ x : FrameBoost.S, Affine.chart x.val = z := by
  let y : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![(z 0).re,-(z 0).im,(z 1).re,-(z 1).im]
  have n : ‖y‖ ^ 2 = 1 := by
    have h := congrArg Complex.re hz
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [y,Fin.sum_univ_succ] at h ⊢
    nlinarith
  have u : ‖y‖ = 1 := by nlinarith [norm_nonneg y]
  refine ⟨⟨y,mem_sphere_zero_iff_norm.mpr u⟩,?_⟩
  funext i
  fin_cases i <;> apply Complex.ext <;> simp [Affine.chart,y]

private theorem current_zero (A : Two) :
    (A.trace = 0 ∧ ∀ i, I * (clifford i * A).trace = 0) ↔ A = 0 := by
  constructor
  · rintro ⟨t,f⟩
    have e (i) := (mul_eq_zero.mp (f i)).resolve_left Complex.I_ne_zero
    have a := e 0
    have b := e 1
    have c := e 2
    norm_num [Matrix.trace_fin_two,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two,clifford,spinA,spinB,spinC] at t a b c
    have x : A 0 0 - A 1 1 = 0 := mul_left_cancel₀ Complex.I_ne_zero (by linear_combination a)
    have y : A 1 0 + A 0 1 = 0 := mul_left_cancel₀ Complex.I_ne_zero (by linear_combination c)
    ext i j
    fin_cases i <;> fin_cases j <;> simp only [Matrix.zero_apply] <;> grind only
  · rintro rfl; simp

private theorem actual (a : Affine.Facts) (M : Eight) : silent M ↔ Invisible M := by
  have v (t : ℝ) (x : FrameBoost.S) : waves t x * M * (waves t x)ᴴ =
      observe M (Complex.exp (t*I)) (Affine.chart x.val) := by
    rw [wave_eq a,Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.smul_mul,
      Matrix.mul_smul,smul_smul,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,
      Evolution.norm_phase,one_pow,Complex.ofReal_one,one_smul]
    rfl
  unfold silent
  simp only [current_zero,v]
  constructor
  · intro h r hr z hz
    have e := congrArg norm hr
    rw [norm_mul,norm_star,norm_one] at e
    obtain ⟨t,rfl⟩ := (Complex.norm_eq_one_iff r).mp (by nlinarith [norm_nonneg r])
    obtain ⟨x,rfl⟩ := chart_onto z hz
    exact h t x
  · intro h t x
    exact h _ (by rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,
      Complex.norm_exp_ofReal_mul_I,one_pow,Complex.ofReal_one]) _ (a.unit x)

theorem silent_iff (M : Eight) : silent M ↔ ∃! D, M = K D :=
  (actual Affine.facts M).trans
    ((reduction (visible_zero Radiation.evaluates Radiation.source_injective)).kernel M)

structure Facts : Prop where
  reduction : Kernel
  gram : ∀ r : ℂ, r * star r = 1 → ∀ z, unitPoint z → T r z * (T r z)ᴴ = (4:ℂ) • (1:Two)
  lowFormula : ∀ D, low D = -(∑ i, ∑ j, D i j • (clifford i * (clifford j)ᴴ))
  injectiveK : Function.Injective K
  rank : Module.finrank ℂ (LinearMap.range history) = 55
  eigen : ∀ j, dirac (Affine.eight j) = (frequency j : ℂ) • Affine.eight j
  waves : ∀ t x, EightCurrent.waves t x =
    Evolution.phase (-3/2) t • T (Complex.exp (t*I)) (Affine.chart x.val)
  physical : ∀ M, silent M ↔ Invisible M

theorem facts (a : Affine.Facts) (r : Radiation.Facts) (inv : Radiation.Inverse.Facts) :
    Facts :=
  let f := fun q : Radiation.Source => (q.1 0,Radiation.Inverse.lightField q)
  let k := reduction (visible_zero r.evaluation (fun _ _ e => inv.bijection.1 (congrArg f e)))
  ⟨k,gram,lowFormula,injectiveK,rank k,eigen a,wave_eq a,actual a⟩

/-! The inverse radiation map also gives the kernel directly. This route keeps the
inverse hypotheses explicit at each stage of the block calculation. -/
namespace FromInverse

private theorem visible_zero (r : Radiation.Facts) (inv : Radiation.Inverse.Facts)
    (M : Five) (h : ∀ z, unitPoint z → Gauge.T z * M * (Gauge.T z)ᴴ = 0) : M = 0 := by
  have zero (N : Five) (n : ∀ z, unitPoint z → Gauge.T z * N * (Gauge.T z)ᴴ = 0) :
      Radiation.source N = 0 := by
    apply Prod.ext
    · apply read_zero
      intro z hz
      rw [(r.evaluation N z hz).1,MaxCurrent.density,MaxCurrent.lifted,n z hz]
      simp
    · funext i
      apply read_zero
      intro z hz
      rw [(r.evaluation N z hz).2 i,MaxCurrent.flux,MaxCurrent.lifted,n z hz]
      simp
  apply inv.bijection.1
  let f := fun q : Radiation.Source => (q.1 0,Radiation.Inverse.lightField q)
  change f (Radiation.source M) = f (Radiation.source 0)
  rw [zero M h,zero 0 (by intros; simp)]

private theorem assemble_zero (r : Radiation.Facts) (inv : Radiation.Inverse.Facts)
    (x : Blocks) (h : Invisible (assemble x)) : x = 0 := by
  have v := vanish x h
  apply Prod.ext
  · exact visible_zero r inv x.1 (fun z u => (v z u).1)
  apply Prod.ext
  · exact mixed x.2.1 (fun z u => (v z u).2.1)
  · have e : x.2.2ᴴ = 0 := by
      apply mixed
      intro z u
      simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
        Matrix.conjTranspose_zero,Matrix.mul_assoc] using congrArg Matrix.conjTranspose (v z u).2.2
    simpa using congrArg Matrix.conjTranspose e

private theorem reduction (r : Radiation.Facts) (inv : Radiation.Inverse.Facts) : Kernel := by
  refine ⟨?_,spare_K,trace_K,spare_assemble,trace_assemble,blocks_assemble,
    Function.LeftInverse.injective blocks_assemble,assemble_blocks⟩
  intro M
  constructor
  · intro h
    have u : Invisible (assemble (normalize M)) := by
      rw [assemble_blocks]
      intro t ht z hz
      rw [observe,Matrix.mul_sub,Matrix.sub_mul]
      exact sub_eq_zero.mpr ((h t ht z hz).trans (invisible _ t ht z hz).symm)
    have e := assemble_blocks M
    rw [assemble_zero r inv (normalize M) u,map_zero] at e
    exact ⟨_,sub_eq_zero.mp e.symm,fun D d => injectiveK (d.symm.trans (sub_eq_zero.mp e.symm))⟩
  · rintro ⟨D,rfl,-⟩
    exact invisible D

theorem facts (a : Affine.Facts) (r : Radiation.Facts) (inv : Radiation.Inverse.Facts) :
    Facts :=
  let k := reduction r inv
  ⟨k,gram,lowFormula,injectiveK,rank k,eigen a,wave_eq a,actual a⟩

end FromInverse

end
end Physics.EightCurrent
