module

public import Derivations.EventMoments
import Batteries.Tactic.OpenPrivate
import all Derivations.EventMoments
import all Physics.Cascade.Maxwell

@[expose] public section

/-! Differentiate each argument of the two-point kernel of the eight waves once before bringing them
together. The spatial block alone distinguishes the nine coefficients hidden from the currents. For
every complex coefficient the Lorentz contraction with the spin connection factors through eight
equal-time samples of the scalar density. -/
open private Physics.EventMoments.rotate_space Physics.EventMoments.rotate_time Physics.EventMoments.rotate_waves Physics.EventMoments.rotate_frame Physics.EventMoments.rotate_value Physics.EventMoments.fix Physics.EventMoments.turn_unit Physics.EventMoments.phase_unit from Derivations.EventMoments
open private Physics.MaxCurrent.axes from Physics.Cascade.Maxwell

namespace Physics.SecondTrace
noncomputable section
open EightCurrent Moments EventMoments
open FieldTheory.Vacuum FieldTheory.Vacuum.ConcreteWeyl FieldTheory.Vacuum.Geometry
open scoped Matrix
open Metric
open Complex (I)
set_option maxHeartbeats 6000000

def gradient (t : ℝ) (x : FrameBoost.S) (i : Fin 3) : Columns :=
  spatialJet t x i + RoundGauge.spin i * waves t x

def density (M : Eight) (t : ℝ) (x : FrameBoost.S) : ℂ :=
  (waves t x * M * (waves t x)ᴴ).trace

def spatial (M : Eight) (t : ℝ) (x : FrameBoost.S) : Three := fun i j =>
  (gradient t x i * M * (gradient t x j)ᴴ).trace

/-- The factors −i and +i from the two time derivatives cancel. -/
def scalar (M : Eight) (t : ℝ) (x : FrameBoost.S) : ℂ :=
  (spatial M t x).trace - (timeJet t x * M * (timeJet t x)ᴴ).trace

def opposite (x : FrameBoost.S) : FrameBoost.S :=
  ⟨-x.val, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_neg]
    exact mem_sphere_zero_iff_norm.mp x.property)⟩

def quarter (x : FrameBoost.S) (i : Fin 3) : FrameBoost.S :=
  ⟨PolynomialSymmetry.axis i x.val, mem_sphere_zero_iff_norm.mpr (by
    rw [PolynomialSymmetry.axis_norm]
    exact mem_sphere_zero_iff_norm.mp x.property)⟩

def B (i : Fin 3) := frame i + RoundGauge.spin i * value
def base := T 0 Moments.pole
def gram (A : Columns) := Aᴴ * A

def J (i : Fin 3) := clifford i * frame i

private theorem principal_sum :
    J 0 + J 1 + J 2 = base - value := by
  ext a b
  simp only [J,Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_two]
  fin_cases a <;> fin_cases b <;>
    norm_num [base,frame,value,Moments.pole,T,Affine.mate,clifford,spinA,spinB,spinC,
      Matrix.mulVec,dotProduct,Matrix.one_apply,Fin.sum_univ_succ]

private theorem signed : weighted = base - (5/2:ℂ) • value := by
  ext a b
  fin_cases b <;> norm_num [base,weighted,frequency,value,T] <;> ring

private theorem square (i : Fin 3) :
    gram (B i) = gram (frame i) + (1/4:ℂ) • gram value -
      (1/2:ℂ) • ((J i)ᴴ * value + valueᴴ * J i) := by
  have sk : (clifford i)ᴴ = -clifford i := by
    ext a b
    exact clifford_skew i b a
  have sq : clifford i * clifford i = -1 := by
    obtain ⟨a,b,c,_⟩ := spin_clifford_table
    fin_cases i <;> simp [clifford,a,b,c]
  have u : (clifford i)ᴴ * clifford i = 1 := by rw [sk,Matrix.neg_mul,sq,neg_neg]
  have g (A : Columns) : gram (clifford i * A) = gram A := by
    rw [gram,Matrix.conjTranspose_mul,Matrix.mul_assoc,
      ← Matrix.mul_assoc (clifford i)ᴴ,u,Matrix.one_mul,gram]
  have e : clifford i * B i = J i - (1/2:ℂ) • value := by
    rw [J,B,RoundGauge.actual,RoundGauge.frame,Matrix.mul_add,Matrix.smul_mul,
      Matrix.mul_smul,← Matrix.mul_assoc,sq,Matrix.neg_mul,Matrix.one_mul,smul_neg,
      sub_eq_add_neg]
  have j : (J i)ᴴ * J i = gram (frame i) := g _
  rw [← g (B i),e,gram,Matrix.conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,
    Matrix.mul_sub,j,gram]
  simp [gram,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  module

private theorem rule :
    (2:ℂ) • ((∑ i, gram (B i)) - gram weighted) =
      (∑ i, (gram (base + frame i) + gram (base - frame i))) -
      (7:ℂ) • gram value - (2:ℂ) • gram ((2:ℂ) • base - value) := by
  have h := principal_sum
  have l : (J 0)ᴴ * value + (J 1)ᴴ * value + (J 2)ᴴ * value =
      (base-value)ᴴ * value := by rw [← h]; simp [Matrix.add_mul]
  have r : valueᴴ * J 0 + valueᴴ * J 1 + valueᴴ * J 2 =
      valueᴴ * (base-value) := by rw [← h]; simp [Matrix.mul_add]
  simp only [Fin.sum_univ_three,square,signed]
  simp only [gram,Matrix.conjTranspose_sub,
    Matrix.conjTranspose_add,Matrix.conjTranspose_smul,Matrix.add_mul,Matrix.mul_add,
    Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul]
  simp only [Matrix.conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub] at l r
  simp
  linear_combination (norm := module) -l - r

private theorem rotate (d : EightCurrent.Facts) (t : ℝ) (x : FrameBoost.S) (i : Fin 3) :
    gradient t x i = B i * path x t := by
  rw [gradient,B,Physics.EventMoments.rotate_waves d,Physics.EventMoments.rotate_space,
    Matrix.add_mul,Matrix.mul_assoc]

private theorem constant (z : Gauge.Pair) :
    base * turn z = T 0 z := by
  ext i j
  fin_cases j <;> simp [base,turn,T,Matrix.mul_apply,Fin.sum_univ_succ]

private theorem reflected (z : Gauge.Pair) :
    T 1 (-z) = (2:ℂ) • T 0 z - T 1 z := by
  have m : Affine.mate (-z) = -Affine.mate z := by
    funext i
    fin_cases i <;> simp [Affine.mate]
  ext i j
  fin_cases j <;> simp [T,m,Matrix.mulVec_neg] <;> ring

private theorem chart_neg (x : FrameBoost.S) :
    Affine.chart (opposite x).val = -Affine.chart x.val := by
  funext i
  fin_cases i <;> simp [opposite,Affine.chart] <;> ring

private theorem other (d : EightCurrent.Facts) (t : ℝ) (x : FrameBoost.S) :
    waves t (opposite x) = ((2:ℂ) • base - value) * path x t := by
  rw [Physics.EventMoments.rotate_waves d,path,path,← Matrix.mul_assoc,← Matrix.mul_assoc,
    Physics.EventMoments.rotate_value,chart_neg,reflected]
  apply congrArg (fun Y : Columns => Y * phases t)
  rw [Matrix.sub_mul,Matrix.smul_mul,
    constant,Physics.EventMoments.rotate_value]

private theorem sides (d : EightCurrent.Facts) (t : ℝ) (x : FrameBoost.S) (i : Fin 3) :
    waves t (quarter x i) = (base + frame i) * path x t ∧
    waves t (opposite (quarter x i)) = (base - frame i) * path x t := by
  have h : Affine.chart (quarter x i).val = -(clifford i *ᵥ Affine.chart x.val) :=
    Physics.MaxCurrent.axes x i
  simp only [Physics.EventMoments.rotate_waves d,path,← Matrix.mul_assoc,
    Physics.EventMoments.rotate_value,chart_neg,h,reflected,Matrix.add_mul,Matrix.sub_mul,
    constant,Physics.EventMoments.rotate_frame,Matrix.smul_mul]
  have e (z : Gauge.Pair) : T 0 z = base := by
    ext a j
    fin_cases j <;> simp [base,T]
  simp only [e]
  constructor <;> module

private theorem pull (A : Columns) (P M : Eight) :
    (A * P * M * (A * P)ᴴ).trace = (gram A * (P * M * Pᴴ)).trace := by
  rw [gram,Matrix.conjTranspose_mul,← Matrix.mul_assoc,Matrix.trace_mul_cycle]
  simp only [Matrix.mul_assoc]

/-- All coefficients and all events. No Hermiticity or invisibility premise. -/
theorem eight_samples (d : EightCurrent.Facts) (M : Eight) (t : ℝ) (x : FrameBoost.S) :
    2 * scalar M t x =
      (∑ i, (density M t (quarter x i) + density M t (opposite (quarter x i)))) -
      7 * density M t x - 2 * density M t (opposite x) := by
  have p (i : Fin 3) := (sides d t x i).1
  have n (i : Fin 3) := (sides d t x i).2
  have r := congrArg (fun A : Eight => (A * (path x t * M * (path x t)ᴴ)).trace) rule
  change 2 * ((∑ i, (gradient t x i * M * (gradient t x i)ᴴ).trace) -
    (timeJet t x * M * (timeJet t x)ᴴ).trace) = _
  simp only [density,p,n,other d t x]
  simp only [Physics.EventMoments.rotate_waves d,
    Physics.EventMoments.rotate_time d,rotate d,pull]
  simpa only [Matrix.smul_mul,Matrix.sub_mul,Finset.sum_mul,Matrix.add_mul,Matrix.trace_smul,
    Matrix.trace_add,Matrix.trace_sub,Matrix.trace_sum,smul_eq_mul] using r

/-- Only the measured density at one time is needed. -/
theorem determined (d : EightCurrent.Facts) {M N : Eight} (t : ℝ)
    (h : ∀ y, density M t y = density N t y) (x : FrameBoost.S) :
    scalar M t x = scalar N t x := by
  apply mul_left_cancel₀ (two_ne_zero : (2:ℂ) ≠ 0)
  simp only [eight_samples d,h]

theorem vanishes (d : EightCurrent.Facts) {M : Eight} (s : silent M)
    (t : ℝ) (x : FrameBoost.S) : scalar M t x = 0 := by
  have e (y : FrameBoost.S) : density M t y = 0 := (s t y).1
  apply mul_left_cancel₀ (two_ne_zero : (2:ℂ) ≠ 0)
  simp [eight_samples d,e]

private theorem spatial_pole (D : Three) (i j : Fin 3) :
    (B i * K D * (B j)ᴴ).trace =
      4 * ((if i = j then D.trace else 0) - D j i) := by
  simp only [B,RoundGauge.actual,RoundGauge.frame,Matrix.smul_mul]
  fin_cases i <;> fin_cases j <;>
    norm_num [frame,value,Moments.pole,T,Affine.mate,
      clifford,spinA,spinB,spinC,K,low,Matrix.mulVec,dotProduct,Matrix.trace,
      Matrix.mul_apply,Matrix.vecMul,Fin.sum_univ_succ,Matrix.one_apply,map_ofNat] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

theorem spatial_formula (a : Affine.Facts) (d : EightCurrent.Facts) (D : Three)
    (t : ℝ) (x : FrameBoost.S) (i j : Fin 3) :
    spatial (K D) t x i j = 4 * ((if i = j then D.trace else 0) - D j i) := by
  rw [spatial,rotate d,rotate d,Matrix.conjTranspose_mul,Matrix.mul_assoc (B i) (path x t),
    Matrix.mul_assoc (B i),← Matrix.mul_assoc (path x t * K D),Physics.EventMoments.fix a,
    ← Matrix.mul_assoc,spatial_pole]

theorem spatial_trace (a : Affine.Facts) (d : EightCurrent.Facts) (D : Three)
    (t : ℝ) (x : FrameBoost.S) :
    (spatial (K D) t x).trace = 8 * D.trace := by
  simp [Matrix.trace,Matrix.diag,Fin.sum_univ_three,spatial_formula a d]
  ring

/-- Inverse of the spatial mixed moment on the space hidden from the currents. -/
def inverse (G : Three) : Three :=
  fun i j => (if i = j then G.trace / 8 else 0) - G j i / 4

theorem recover (a : Affine.Facts) (d : EightCurrent.Facts) (D : Three)
    (t : ℝ) (x : FrameBoost.S) : inverse (spatial (K D) t x) = D := by
  ext i j
  rw [inverse,spatial_trace a d,spatial_formula a d]
  by_cases e : i = j
  · subst j
    simp
  · simp [e,Ne.symm e]
    ring

/-- A single event's spatial block distinguishes the full current kernel. -/
theorem complete (a : Affine.Facts) (d : EightCurrent.Facts) {M N : Eight}
    (h : silent (M-N)) (t : ℝ) (x : FrameBoost.S) :
    spatial M t x = spatial N t x ↔ M = N := by
  constructor
  · intro e
    obtain ⟨D,k,_⟩ := (d.reduction.kernel _).mp ((d.physical _).mp h)
    have z : spatial (K D) t x = 0 := by
      rw [← k]
      ext i j
      have q := congrFun (congrFun e i) j
      simp only [spatial,Matrix.mul_sub,Matrix.sub_mul,Matrix.trace_sub,Matrix.zero_apply]
      exact sub_eq_zero.mpr q
    have v := (recover a d D t x).symm
    rw [z] at v
    have u : inverse 0 = 0 := by ext; simp [inverse]
    apply sub_eq_zero.mp
    rw [k,v,u]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [K,low]
  · rintro rfl
    rfl

private theorem resolution :
    gram (value - base) + (∑ i, gram (frame i)) + (4:ℂ) • gram base =
      (4:ℂ) • (1:Eight) := by
  ext i j
  simp only [gram,Fin.sum_univ_three,Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_two,
    Matrix.conjTranspose_apply,Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul]
  fin_cases i <;> fin_cases j <;>
    norm_num [base,frame,value,Moments.pole,T,Affine.mate,clifford,spinA,spinB,spinC,Matrix.one_apply,
      Matrix.mulVec,dotProduct,Fin.sum_univ_two]

private theorem octet :
    (∑ i, (gram (base + frame i) + gram (base - frame i))) +
      gram value + gram ((2:ℂ) • base - value) = (8:ℂ) • (1:Eight) := by
  have h := resolution
  simp only [Fin.sum_univ_three,gram,Matrix.conjTranspose_sub,
    Matrix.conjTranspose_add,Matrix.conjTranspose_smul,Matrix.add_mul,Matrix.mul_add,
    Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul] at h ⊢
  simp
  linear_combination (norm := module) (2:ℂ) • h

/-- The eight density samples sum to eight times the coefficient trace. -/
theorem total (a : Affine.Facts) (d : EightCurrent.Facts) (M : Eight)
    (t : ℝ) (x : FrameBoost.S) :
    (∑ i, (density M t (quarter x i) + density M t (opposite (quarter x i)))) +
      density M t x + density M t (opposite x) = 8 * M.trace := by
  have p (i : Fin 3) := (sides d t x i).1
  have n (i : Fin 3) := (sides d t x i).2
  have u : path x t * (path x t)ᴴ = 1 := by
    rw [path,Matrix.conjTranspose_mul,Matrix.mul_assoc,
      ← Matrix.mul_assoc (phases t),Physics.EventMoments.phase_unit,
      Matrix.one_mul,Physics.EventMoments.turn_unit (a.unit x)]
  have v : (path x t * M * (path x t)ᴴ).trace = M.trace := by
    rw [Matrix.trace_mul_cycle,mul_eq_one_comm.mp u,Matrix.one_mul]
  have r := congrArg (fun A : Eight => (A * (path x t * M * (path x t)ᴴ)).trace) octet
  simp only [density,p,n,other d t x]
  simp only [Physics.EventMoments.rotate_waves d,pull]
  simpa only [Matrix.smul_mul,Matrix.one_mul,Finset.sum_mul,Matrix.add_mul,Matrix.trace_smul,
    Matrix.trace_add,Matrix.trace_sum,smul_eq_mul,v] using r

/-- The scalar in antipodal form depends on a global trace and two local densities. It can therefore
be nonzero on coefficients detected by the currents. -/
theorem antipodal (a : Affine.Facts) (d : EightCurrent.Facts) (M : Eight)
    (t : ℝ) (x : FrameBoost.S) :
    2 * scalar M t x = 8 * M.trace - 8 * density M t x - 3 * density M t (opposite x) := by
  rw [eight_samples d]
  linear_combination total a d M t x

private theorem twice (x : FrameBoost.S) : opposite (opposite x) = x := by
  apply Subtype.ext
  exact neg_neg _

def sumScalar (M : Eight) (t : ℝ) (x : FrameBoost.S) : ℂ :=
  (∑ i, (scalar M t (quarter x i) + scalar M t (opposite (quarter x i)))) +
    scalar M t x + scalar M t (opposite x)

theorem scalar_total (a : Affine.Facts) (d : EightCurrent.Facts)
    (M : Eight) (t : ℝ) (x : FrameBoost.S) :
    sumScalar M t x = -12 * M.trace := by
  have h := total a d M t x
  simp only [Fin.sum_univ_three] at h
  apply mul_left_cancel₀ (two_ne_zero : (2:ℂ) ≠ 0)
  simp only [sumScalar,Fin.sum_univ_three,mul_add,antipodal a d,twice]
  linear_combination -11 * h

/-- The converse sampling identity. The mixed scalar and density encode
exactly the same function at each time. -/
theorem density_from_scalar (a : Affine.Facts) (d : EightCurrent.Facts)
    (M : Eight) (t : ℝ) (x : FrameBoost.S) :
    165 * density M t x = -48 * scalar M t x + 18 * scalar M t (opposite x)
      - 10 * sumScalar M t x := by
  have h := antipodal a d M t (opposite x)
  rw [twice] at h
  rw [scalar_total a d]
  linear_combination 24 * antipodal a d M t x - 9 * h

theorem equivalent (a : Affine.Facts) (d : EightCurrent.Facts) (M N : Eight) (t : ℝ) :
    scalar M t = scalar N t ↔ density M t = density N t := by
  constructor
  · intro h
    funext x
    apply mul_left_cancel₀ (by norm_num : (165:ℂ) ≠ 0)
    rw [density_from_scalar a d,density_from_scalar a d]
    simp only [sumScalar,h]
  · intro h
    exact funext (determined d t (congrFun h))

theorem identity (a : Affine.Facts) (d : EightCurrent.Facts) (t : ℝ) (x : FrameBoost.S) :
    scalar 1 t x = -12 := by
  have c (y : FrameBoost.S) : density 1 t y = 8 := by
    rw [density,Matrix.mul_one,d.waves,Matrix.conjTranspose_smul,
      Matrix.smul_mul,Matrix.mul_smul,smul_smul,Complex.star_def,
      Complex.mul_conj,Complex.normSq_eq_norm_sq,Evolution.norm_phase,one_pow,
      Complex.ofReal_one,one_smul,d.gram _ _ _ (a.unit y)]
    · norm_num [Matrix.trace_fin_two]
    · rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,
        Complex.norm_exp_ofReal_mul_I]
      norm_num
  apply mul_left_cancel₀ (two_ne_zero : (2:ℂ) ≠ 0)
  norm_num [eight_samples d,c,Fin.sum_univ_three]

open Evolution

def upper (x : FrameBoost.S) := T 1 (Affine.chart x.val) - base

def even (M : Eight) (x : FrameBoost.S) : ℂ :=
  (base * M * baseᴴ).trace + (upper x * M * (upper x)ᴴ).trace

def forward (M : Eight) (x : FrameBoost.S) : ℂ :=
  (upper x * M * baseᴴ).trace

def backward (M : Eight) (x : FrameBoost.S) : ℂ :=
  (base * M * (upper x)ᴴ).trace

def beat (M : Eight) (t : ℝ) (x : FrameBoost.S) : ℂ :=
  phase (-1) t * forward M x + phase 1 t * backward M x

private theorem decompose (d : EightCurrent.Facts) (M : Eight) (t : ℝ) (x : FrameBoost.S) :
    density M t x = even M x + beat M t x := by
  have v : T (Complex.exp (t * I)) (Affine.chart x.val) = base + phase (-1) t • upper x := by
    ext a j
    fin_cases j <;> simp [base,upper,T,phase]
  have e : phase (-1) t * star (phase (-1) t) = 1 := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_phase,one_pow,
      Complex.ofReal_one]
  rw [density,d.waves,Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.smul_mul,
    Matrix.mul_smul,smul_smul,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    norm_phase,one_pow,Complex.ofReal_one,one_smul,v]
  simp only [Matrix.conjTranspose_add,Matrix.conjTranspose_smul,Matrix.add_mul,Matrix.mul_add,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.trace_add,Matrix.trace_smul,
    smul_eq_mul,even,beat,forward,backward]
  rw [mul_add,← mul_assoc (star (phase (-1) t)) (phase (-1) t),
    mul_comm (star (phase (-1) t)) (phase (-1) t),e,Single.star_phase,neg_neg]
  ring

private theorem opposite_upper (x : FrameBoost.S) : upper (opposite x) = -upper x := by
  have e : T 0 (Affine.chart x.val) = base := by
    ext a j
    fin_cases j <;> simp [T,base]
  rw [upper,upper,chart_neg,reflected,e]
  module

/-- The even part is stationary. The odd part has only the two signed
frequencies ±1 coming from interference between the two levels. -/
theorem evolution (a : Affine.Facts) (d : EightCurrent.Facts) (M : Eight)
    (t : ℝ) (x : FrameBoost.S) :
    2 * scalar M t x = 8 * M.trace - 11 * even M x - 5 * beat M t x := by
  rw [antipodal a d,decompose d,decompose d]
  simp only [even,beat,forward,backward,opposite_upper,Matrix.neg_mul,
    Matrix.conjTranspose_neg,Matrix.mul_neg,neg_neg,Matrix.trace_neg]
  ring

def velocity (M : Eight) (t : ℝ) (x : FrameBoost.S) : ℂ :=
  -(5/2:ℂ) * I * (phase (-1) t * forward M x - phase 1 t * backward M x)

/-- Exact scalar dynamics before restricting the coefficient. -/
theorem dynamics (a : Affine.Facts) (d : EightCurrent.Facts) (M : Eight)
    (t : ℝ) (x : FrameBoost.S) :
    HasDerivAt (fun s => scalar M s x) (velocity M t x) t ∧
    HasDerivAt (fun s => velocity M s x)
      ((scalar M t (opposite x) - scalar M t x) / 2) t := by
  have p := mode_derivative (-1) t (forward M x)
  have n := mode_derivative 1 t (backward M x)
  have h (s : ℝ) : scalar M s x =
      ((8 * M.trace - 11 * even M x) - 5 * beat M s x) / 2 := by
    linear_combination evolution a d M s x / 2
  constructor
  · simp_rw [h]
    unfold beat
    convert ((((p.add n).const_mul 5).const_sub
      (8 * M.trace - 11 * even M x)).div_const 2) using 1
    norm_num [velocity]
    ring
  · have e := evolution a d M t (opposite x)
    have f := evolution a d M t x
    simp only [even,beat,forward,backward,opposite_upper,Matrix.neg_mul,
      Matrix.conjTranspose_neg,Matrix.mul_neg,neg_neg,Matrix.trace_neg] at e
    unfold velocity
    convert (p.sub n).const_mul (-(5/2:ℂ) * I) using 1
    simp only [even,beat,forward,backward] at f ⊢
    norm_num
    ring_nf
    simp [Complex.I_sq]
    linear_combination e / 4 - f / 4

end
end Physics.SecondTrace
