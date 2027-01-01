module

public import Derivations.DoubletFlow

@[expose] public section

/-!
# Gauge masses for the neutral cascade doublet

The five-mode correlation fixes the integral hypercharge operator. For the
last two slots we test an extra choice of kinetic term, one half the real
squared norm of the covariant derivative, with canonically normalized gauge
coordinates and independent couplings g and g'. The Hermitian generators
below omit the common factor i, which does not change the squared norm.

We diagonalize its quadratic form at a neutral vector of length v. The scalar
balance in the fixed spin background is a separate test. No joint vacuum of
a dynamical gauge and scalar theory or numerical gauge coupling is assumed
to follow from these tests.
-/

namespace Physics.ElectroweakMass
noncomputable section
open Gauge Matrix
open Complex (I)

abbrev Y6 : Five := diagonal fun i => (hypercharge i : ℂ)
abbrev Q : Five := diagonal fun i => (charge i : ℂ) / 3

/-- Pauli generators on the last two slots of the five, with the factor
one half applied in `generator`. -/
def weak (x y w : ℝ) : Five :=
  diagonal ![0, 0, 0, (w : ℂ), -w] +
  Matrix.single 3 4 ((x : ℂ) - I*y) + Matrix.single 4 3 ((x : ℂ) + I*y)

/-- The input Y is in integral hypercharge units. -/
def generator (Y : Five) (g g' x y w b : ℝ) : Five :=
  ((g : ℂ) / 2) • weak x y w + ((g' : ℂ)*b / 6) • Y

def doublet (M : Five) : Two := fun i j => M (i.natAdd 3) (j.natAdd 3)

/-- Twice the scalar kinetic energy contributed by a gauge direction at
a constant neutral field. Thus the diagonal coefficients are squared masses. -/
def form (Y : Five) (v g g' x y w b : ℝ) : ℝ :=
  Higgs.size (doublet (generator Y g g' x y w b) *ᵥ Higgs.neutral v)

theorem action (v g g' x y w b : ℝ) :
    doublet (generator Y6 g g' x y w b) *ᵥ Higgs.neutral v =
      ![((g : ℂ)*v/2)*(x-I*y), ((v : ℂ)/2)*(g'*b - (g : ℂ)*w)] := by
  funext i
  fin_cases i <;>
    norm_num [doublet,generator,weak,Higgs.neutral,Matrix.mulVec,dotProduct,
      Fin.sum_univ_two,Y6,hypercharge,Matrix.diagonal,Matrix.single_apply,Fin.natAdd] <;> ring

theorem quadratic (v g g' x y w b : ℝ) :
    form Y6 v g g' x y w b =
      v^2/4 * (g^2*(x^2+y^2) + (g*w-g'*b)^2) := by
  rw [form,action]
  norm_num [Higgs.size,Complex.normSq_apply,div_eq_mul_inv]
  ring

/-- The line with gauge coordinates (0,0,g',g) acts by the electric charge
on the whole five, including the colour block. -/
theorem photon (g g' t : ℝ) :
    generator Y6 g g' 0 0 (g'*t) (g*t) = ((g*g'*t : ℝ) : ℂ) • Q := by
  ext i j
  simp only [generator,weak,Complex.ofReal_zero,mul_zero,sub_zero,
    Matrix.single_zero,add_zero,Y6,Q,← Matrix.diagonal_smul]
  by_cases e : i = j
  · subst j
    fin_cases i <;>
      norm_num [hypercharge,charge,Matrix.diagonal] <;> ring
  · simp [Matrix.diagonal,e]

/-- For a nonzero neutral field and positive weak coupling the photon
line exhausts the kernel. All four real gauge coordinates are tested. -/
theorem kernel {v g : ℝ} (hv : v ≠ 0) (hg : 0 < g) (g' x y w b : ℝ) :
    form Y6 v g g' x y w b = 0 ↔
    ∃! t : ℝ, x = 0 ∧ y = 0 ∧ w = g'*t ∧ b = g*t := by
  rw [quadratic]
  constructor
  · intro h
    have eq := (mul_eq_zero.mp h).resolve_left (by positivity)
    have a : g^2*(x^2+y^2) = 0 := by
      have nonneg : 0 ≤ g^2*(x^2+y^2) := by positivity
      nlinarith [sq_nonneg (g*w-g'*b)]
    have q := (mul_eq_zero.mp a).resolve_left (by positivity)
    have p : g*w = g'*b := by nlinarith [sq_nonneg (g*w-g'*b)]
    refine ⟨b/g, ⟨?_,?_,?_,?_⟩,?_⟩
    · nlinarith [sq_nonneg y]
    · nlinarith [sq_nonneg x]
    · field_simp
      exact (mul_comm w g).trans p
    · field_simp
    · rintro t ⟨_,_,_,e⟩
      rw [e]
      field_simp
  · rintro ⟨t,⟨rfl,rfl,rfl,rfl⟩,_⟩
    ring

def scale (g g' : ℝ) : ℝ := Real.sqrt (g^2+g'^2)
def cosW (g g' : ℝ) : ℝ := g / scale g g'
def sinW (g g' : ℝ) : ℝ := g' / scale g g'

def mW2 (v g : ℝ) : ℝ := v^2*g^2 / 4
def mZ2 (v g g' : ℝ) : ℝ := v^2*(g^2+g'^2) / 4

theorem scale_sq (g g' : ℝ) : scale g g' ^ 2 = g^2 + g'^2 :=
  Real.sq_sqrt (by positivity)

theorem circle {g : ℝ} (hg : 0 < g) (g' : ℝ) :
    cosW g g' ^ 2 + sinW g g' ^ 2 = 1 := by
  unfold cosW sinW
  rw [div_pow,div_pow,← add_div,scale_sq,div_self (by positivity)]

/-- The change from (Z, photon) to (W₃, B) preserves canonical lengths. -/
theorem orthogonal {g : ℝ} (hg : 0 < g) (g' z a : ℝ) :
    (cosW g g'*z + sinW g g'*a)^2 + (-sinW g g'*z + cosW g g'*a)^2 = z^2+a^2 := by
  linear_combination (z^2+a^2) * circle hg g'

/-- Diagonal form in the orthonormal basis W₁, W₂, Z, photon. -/
theorem diagonalize (v g g' x y z a : ℝ) :
    form Y6 v g g' x y (cosW g g'*z + sinW g g'*a) (-sinW g g'*z + cosW g g'*a) =
      mW2 v g*(x^2+y^2) + mZ2 v g g'*z^2 := by
  have mix : g*(cosW g g'*z + sinW g g'*a) - g'*(-sinW g g'*z + cosW g g'*a) =
      scale g g'*z := by
    unfold cosW sinW
    by_cases h : scale g g' = 0
    · simp [h]
    field_simp
    linear_combination -z * scale_sq g g'
  rw [quadratic,mix,mul_pow,scale_sq]
  unfold mW2 mZ2
  ring

/-- The tree-level mass relation and strict splitting with both couplings nonzero. -/
theorem mass_relation {g g' v : ℝ} (hg : 0 < g) (hk : 0 < g') (hv : v ≠ 0) :
    mW2 v g = mZ2 v g g' * cosW g g'^2 ∧ 0 < mW2 v g ∧ mW2 v g < mZ2 v g g' := by
  unfold mW2 mZ2 cosW
  refine ⟨?_,by positivity,?_⟩
  · rw [div_pow,scale_sq]
    have h : 0 < g^2 + g'^2 := by positivity
    field_simp
  · nlinarith [show 0 < v^2 * g'^2 by positivity]

/-- At fixed overall coupling, varying the split attains every mixing fraction
strictly between zero and one. -/
theorem mixing_free {s : ℝ} (lo : 0 < s) (hi : s < 1) :
    ∃ g g' : ℝ, 0 < g ∧ 0 < g' ∧ g^2 + g'^2 = 1 ∧ sinW g g'^2 = s := by
  have p : 0 < 1-s := by linarith
  refine ⟨Real.sqrt (1-s),Real.sqrt s,by positivity,by positivity,?_,?_⟩
  · rw [Real.sq_sqrt p.le,Real.sq_sqrt lo.le]
    ring
  · rw [sinW,div_pow,scale_sq,Real.sq_sqrt p.le,Real.sq_sqrt lo.le]
    ring

/-- Extra kinetic normalization on the ambient five. The weak and hypercharge
directions then have the same squared trace norm after multiplying by their
respective couplings. -/
def equalTrace (g g' : ℝ) : Prop :=
  ((generator Y6 g g' 0 0 1 0)^2).trace = ((generator Y6 g g' 0 0 0 1)^2).trace

theorem trace_iff (g g' : ℝ) :
    equalTrace g g' ↔ 3*g^2 = 5*g'^2 := by
  have W : generator Y6 g g' 0 0 1 0 =
      diagonal ![0,0,0,(g:ℂ)/2,-(g:ℂ)/2] := by
    simp [generator,weak,← diagonal_smul]
    intro i
    fin_cases i <;> simp [neg_div]
  have B : generator Y6 g g' 0 0 0 1 =
      diagonal fun i => (g':ℂ)/6 * (hypercharge i:ℂ) := by
    ext i j
    by_cases e : i = j
    · subst j
      fin_cases i <;> simp [generator,weak,Y6]
    · simp [generator,weak,Y6,diagonal,e]
  rw [equalTrace,W,B]
  norm_num [pow_two,diagonal_mul_diagonal,trace,diag,Fin.sum_univ_succ,hypercharge]
  rw [← Complex.ofReal_inj]
  push_cast
  constructor <;> intro h
  · linear_combination 6*h
  · linear_combination h/6

theorem calibrated_iff {g : ℝ} (hg : 0 < g) (g' : ℝ) :
    sinW g g'^2 = 3/8 ↔ equalTrace g g' := by
  rw [trace_iff,sinW,div_pow,scale_sq,div_eq_div_iff (by positivity) (by norm_num : (8:ℝ) ≠ 0)]
  constructor <;> intro h <;> linarith

/-- In the determinant-one block group, the exact stabilizer of a nonzero
neutral field is the graph of the inverse colour determinant on the upper
component of the weak doublet. -/
theorem stabilizer_iff (p : ThermalGauge.Blocks) {v : ℝ} (hv : v ≠ 0) :
    p ∈ ThermalGauge.S32 ∧ p.2.val *ᵥ Higgs.neutral v = Higgs.neutral v ↔
      p.2.val = diagonal ![p.1.val.det⁻¹,1] := by
  rw [ThermalGauge.mem_S32]
  have hv' : (v:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv
  have col : p.2.val *ᵥ Higgs.neutral v = Higgs.neutral v ↔
      p.2.val 0 1 = 0 ∧ p.2.val 1 1 = 1 := by
    simp only [funext_iff,Fin.forall_fin_two,Higgs.neutral,mulVec,dotProduct,Fin.sum_univ_two]
    simp [hv',mul_eq_right₀ hv']
  rw [col]
  constructor
  · rintro ⟨d,a,b⟩
    have c := congrArg (fun M : Gauge.Two => M 1 0)
      (Matrix.mem_unitaryGroup_iff'.mp p.2.property)
    simp [Matrix.mul_apply,Fin.sum_univ_two,a,b] at c
    rw [det_fin_two,a,b] at d
    simp only [mul_one,zero_mul,sub_zero] at d
    have e : p.2.val 0 0 = p.1.val.det⁻¹ := eq_inv_of_mul_eq_one_right d
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a,b,c,e]
  · intro h
    have d : p.1.val.det ≠ 0 := by
      have e := congrArg Matrix.det (Matrix.mem_unitaryGroup_iff.mp p.1.property)
      rw [Matrix.det_mul,Matrix.det_one] at e
      exact left_ne_zero_of_mul_eq_one e
    rw [h]
    simp [d]

/-- Every colour transformation lifts uniquely to a transformation of the
determinant-one block group preserving the neutral field. -/
theorem lift_unique (u : ThermalGauge.U 3) {v : ℝ} (hv : v ≠ 0) :
    ∃! U : ThermalGauge.U 2, (u,U) ∈ ThermalGauge.S32 ∧
      U.val *ᵥ Higgs.neutral v = Higgs.neutral v := by
  have inv : u.val.det * star u.val.det = 1 := by
    have d := congrArg Matrix.det (Matrix.mem_unitaryGroup_iff.mp u.property)
    rw [Matrix.det_mul,Matrix.det_one,Matrix.star_eq_conjTranspose,det_conjTranspose] at d
    exact d
  let D : Gauge.Two := diagonal ![u.val.det⁻¹,1]
  have unit : D ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    unfold D
    rw [Matrix.star_eq_conjTranspose,Matrix.diagonal_conjTranspose,diagonal_mul_diagonal]
    have t : u.val.det⁻¹ * star (u.val.det⁻¹) = 1 := by
      rw [star_inv₀,← mul_inv,inv,inv_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    rw [star_inv₀] at t
    exact t
  refine ⟨⟨D,unit⟩,(stabilizer_iff _ hv).mpr rfl,?_⟩
  exact fun U h => Subtype.ext ((stabilizer_iff (u,U) hv).mp h)

/-- The charged and neutral mass coefficients are intrinsic to the form in
the rotated coordinates. -/
theorem coefficients (v g g' A B : ℝ) :
    (∀ x y z a : ℝ, form Y6 v g g' x y (cosW g g'*z + sinW g g'*a)
      (-sinW g g'*z + cosW g g'*a) = A*(x^2+y^2) + B*z^2) ↔
      A = mW2 v g ∧ B = mZ2 v g g' := by
  simp only [diagonalize]
  constructor
  · intro h
    exact ⟨by simpa using (h 1 0 0 0).symm, by simpa using (h 0 0 1 0).symm⟩
  · rintro ⟨rfl,rfl⟩
    exact fun _ _ _ _ => rfl

/-- At the static spin-background radius every strictly ordered positive
pair of squared masses occurs for unique positive couplings. -/
theorem mass_free {a b : ℝ} (ha : 0 < a) (hb : a < b) :
    ∃! p : ℝ × ℝ, 0 < p.1 ∧ 0 < p.2 ∧
      mW2 (1/2) p.1 = a ∧ mZ2 (1/2) p.1 p.2 = b := by
  have h : 0 < b-a := by linarith
  refine ⟨(Real.sqrt (16*a),Real.sqrt (16*(b-a))),?_,?_⟩
  · dsimp [mW2,mZ2]
    rw [Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    exact ⟨by positivity,by positivity,by ring,by ring⟩
  · rintro ⟨g,k⟩ ⟨hg,hk,e,f⟩
    dsimp [mW2,mZ2] at *
    apply Prod.ext
    · exact (Real.sqrt_eq_iff_mul_self_eq_of_pos hg).mpr (by nlinarith) |>.symm
    · exact (Real.sqrt_eq_iff_mul_self_eq_of_pos hk).mpr (by nlinarith) |>.symm

/-- The fixed-spin scalar balance selects the positive radius one half.
The unit event radius would fail this test. -/
theorem static_iff {v : ℝ} (hv : 0 < v) :
    Higgs.balance BeforeProjection.energy (Higgs.neutral v) 0 ↔ v = 1/2 := by
  have nz : Higgs.neutral v ≠ 0 := by
    intro e
    have q := congrFun e 1
    simp [Higgs.neutral,hv.ne'] at q
  rw [DoubletFlow.stationary,or_iff_left nz]
  have rad : Higgs.size (Higgs.neutral v) = v^2 := by
    simp [Higgs.neutral,Higgs.size,Complex.normSq_apply,pow_two]
  rw [rad]
  constructor
  · intro h
    nlinarith
  · rintro rfl
    norm_num

/-- The mass test at a stationary scalar. All conditions on the gauge fields
refer to the quadratic form of the specified kinetic term. -/
structure Spectrum (Y : Five) (v g g' : ℝ) : Prop where
  stationary : Higgs.balance BeforeProjection.energy (Higgs.neutral v) 0
  neutral : ∀ x y w b, form Y v g g' x y w b = 0 ↔
    ∃! t : ℝ, x = 0 ∧ y = 0 ∧ w = g'*t ∧ b = g*t
  electric : ∀ t, generator Y g g' 0 0 (g'*t) (g*t) = ((g*g'*t : ℝ) : ℂ) • Q
  rotation : ∀ z a, (cosW g g'*z + sinW g g'*a)^2 +
    (-sinW g g'*z + cosW g g'*a)^2 = z^2+a^2
  masses : ∀ x y z a, form Y v g g' x y (cosW g g'*z + sinW g g'*a)
    (-sinW g g'*z + cosW g g'*a) = mW2 v g*(x^2+y^2) + mZ2 v g g'*z^2
  relation : mW2 v g = mZ2 v g g' * cosW g g'^2 ∧
    0 < mW2 v g ∧ mW2 v g < mZ2 v g g'
  calibration : sinW g g'^2 = 3/8 ↔ equalTrace g g'

open Foundation.Root Single Equilibrium.Heat
universe u v
variable {L : Type u} {G : Type v} {S : Consequence L G}
  {y : (ℝ → Trial) × AllScales}

/-- Recover the hypercharge generator from the solution at any scale and
temperature. Both couplings remain arbitrary positive real numbers. -/
theorem fromRun (r : Entailment.run S y) (h : ℝ) (b : Temp)
    {g g' : ℝ} (hg : 0 < g) (hk : 0 < g') :
    Spectrum (ThermalGauge.chargeMatrix (ThermalGauge.correlation (y.2.2 h) b)) (1/2) g g' := by
  have recovery := ThermalGauge.fromSolution ((Comparison.run_iff S y).mpr r) h b
  rw [recovery.charge]
  exact ⟨(static_iff (by norm_num : (0:ℝ) < 1/2)).mpr rfl,
    kernel (by norm_num : (1/2:ℝ) ≠ 0) hg g', photon g g', orthogonal hg g',
    diagonalize (1/2) g g', mass_relation hg hk (by norm_num), calibrated_iff hg g'⟩

/-- Fix the entire run, scale and temperature. Every mixing fraction strictly
between zero and one still occurs even at fixed total squared coupling. -/
theorem freedom (r : Entailment.run S y) (h : ℝ) (b : Temp)
    {s : ℝ} (lo : 0 < s) (hi : s < 1) :
    ∃ g g' : ℝ, 0 < g ∧ 0 < g' ∧ g^2+g'^2 = 1 ∧ sinW g g'^2 = s ∧
      Spectrum (ThermalGauge.chargeMatrix (ThermalGauge.correlation (y.2.2 h) b)) (1/2) g g' := by
  obtain ⟨g,g',hg,hk,unit,angle⟩ := mixing_free lo hi
  exact ⟨g,g',hg,hk,unit,angle,fromRun r h b hg hk⟩

end
end Physics.ElectroweakMass
