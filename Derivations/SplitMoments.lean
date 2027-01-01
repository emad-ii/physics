module

public import Derivations.EventMoments
import Batteries.Tactic.OpenPrivate
import all Derivations.Stress
import all Derivations.EventMoments
import all Physics.Cascade.Maxwell

@[expose] public section

/-! An explicit signed two-point representation of pointwise stress. We average
the two endpoint coefficients to enforce Hermitian symmetry. The coefficient
derivative drops out on the diagonal. This constructs a kernel with the
specified first moments, without imposing a wave equation in both arguments. -/
open private Physics.Stress.hermitian from Derivations.Stress
open private Physics.EventMoments.rotate_waves Physics.EventMoments.rotate_space Physics.EventMoments.rotate_value Physics.EventMoments.rotate_frame from Derivations.EventMoments

namespace Physics.SplitMoments
noncomputable section
open EightCurrent EventMoments
open FieldTheory.Vacuum FieldTheory.Vacuum.ConcreteWeyl
open scoped Matrix Topology
open Complex (I)
set_option maxHeartbeats 1500000

def midpoint (M N : Eight) : Eight := (1/2:ℂ) • (M+N)

theorem same (M : Eight) : midpoint M M = M := by
  unfold midpoint
  module

private theorem vanish {f g : ℝ → ℂ} {t : ℝ} {u : ℂ}
    (h : HasDerivAt f u t) (c : ContinuousAt g t) :
    HasDerivAt (fun s => (f s - f t) * g s) (u*g t) t := by
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply (h.tendsto_slope.mul (c.tendsto.mono_left nhdsWithin_le_nhds)).congr'
  refine Filter.Eventually.of_forall fun s => ?_
  simp [slope_def_module,Complex.real_smul,mul_assoc]

/-- A moving coefficient hidden from the currents need only be continuous. Its variation is
multiplied by a vanishing difference of columns. -/
theorem derivative {A : ℝ → Columns} {B : ℝ → Eight} {U : Columns} {t : ℝ}
    (dA : ∀ a j, HasDerivAt (fun s => A s a j) (U a j) t)
    (c : ∀ j k, ContinuousAt (fun s => B s j k) t)
    (hidden : ∀ s, A t * B s * (A t)ᴴ = 0) (a b : Fin 2) :
    HasDerivAt (fun s => (A s * B s * (A t)ᴴ) a b)
      ((U * B t * (A t)ᴴ) a b) t := by
  have e (s) : A s * B s * (A t)ᴴ = (A s - A t)*B s*(A t)ᴴ := by
    rw [Matrix.sub_mul,Matrix.sub_mul,hidden,sub_zero]
  simp_rw [e]
  simp only [Matrix.mul_apply,Matrix.sub_apply]
  apply HasDerivAt.fun_sum
  intro k _
  apply HasDerivAt.mul_const
  exact HasDerivAt.fun_sum fun j _ => vanish (dA a j) (c j k)


def coeff (F : FrameBoost.S → Stress.Form) (x : FrameBoost.S) :=
  K (Stress.encode (F x))

def kernel (F : FrameBoost.S → Stress.Form) (s : ℝ) (y : FrameBoost.S)
    (t : ℝ) (x : FrameBoost.S) : Gauge.Two :=
  waves s y * midpoint (coeff F y) (coeff F x) * (waves t x)ᴴ

theorem hermitian {F : FrameBoost.S → Stress.Form}
    (sym : ∀ x i j, F x i j = F x j i) (s : ℝ) (y : FrameBoost.S) (t : ℝ) (x : FrameBoost.S) :
    (kernel F s y t x)ᴴ = kernel F t x s y := by
  have h (x) : (coeff F x)ᴴ = coeff F x := Physics.Stress.hermitian _ (sym x)
  simp [kernel,midpoint,Matrix.conjTranspose_smul,h,add_comm,Matrix.mul_assoc]

private theorem hidden (a : Affine.Facts) (d : EightCurrent.Facts) (M : Eight)
    (h : silent M) (t : ℝ) (x : FrameBoost.S) :
    waves t x * M * (waves t x)ᴴ = 0 := by
  have b := (d.physical M).mp h (Complex.exp (t*I))
    (by rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,
      Complex.norm_exp_ofReal_mul_I,one_pow,Complex.ofReal_one]) _ (a.unit x)
  unfold observe at b
  rw [d.waves,Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,
    b,smul_zero,smul_zero]

theorem zero (a : Affine.Facts) (d : EightCurrent.Facts) (F : FrameBoost.S → Stress.Form)
    (t : ℝ) (x : FrameBoost.S) : kernel F t x t x = 0 := by
  rw [kernel,same]
  exact hidden a d _ (Stress.hidden d _) t x

theorem temporal (a : Affine.Facts) (d : EightCurrent.Facts) (F : FrameBoost.S → Stress.Form)
    (t : ℝ) (x : FrameBoost.S) (i j : Fin 2) :
    HasDerivAt (fun s => kernel F s x t x i j)
      (-I * timeMatrix (coeff F x) t x i j) t := by
  simp only [kernel,same]
  have h := derivative (A := fun s => waves s x) (U := -I • timeJet t x)
    (B := fun _ => coeff F x) (t := t)
    (fun a b => time_derivative t x a b) (fun _ _ => continuousAt_const)
    (fun _ => hidden a d _ (Stress.hidden d _) t x) i j
  simpa only [Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul,timeMatrix] using h

private theorem orbit_zero (x : FrameBoost.S) (i : Fin 3) : Maxwell.orbit x i 0 = x := by
  apply Subtype.ext
  change Real.cos 0 • x.val + Real.sin 0 • PolynomialSymmetry.axis i x.val = x.val
  simp

private theorem orbit_continuous (x : FrameBoost.S) (i : Fin 3) :
    Continuous (Maxwell.orbit x i) := by
  apply continuous_induced_rng.mpr
  change Continuous (fun s => Real.cos s • x.val + Real.sin s • PolynomialSymmetry.axis i x.val)
  fun_prop

open private Physics.MaxCurrent.axes from Physics.Cascade.Maxwell

private theorem chart (x : FrameBoost.S) (i : Fin 3) (s : ℝ) :
    Affine.chart (Maxwell.orbit x i s).val =
      (Real.cos s:ℂ) • Affine.chart x.val + (Real.sin s:ℂ) • -(clifford i *ᵥ Affine.chart x.val) := by
  rw [← Physics.MaxCurrent.axes]
  change Affine.chart (Real.cos s • x.val + Real.sin s • PolynomialSymmetry.axis i x.val :
    EuclideanSpace ℝ (Fin 4)) = _
  funext j
  fin_cases j <;> simp [Affine.chart] <;> ring


private theorem along (d : EightCurrent.Facts) (t : ℝ) (x : FrameBoost.S)
    (i : Fin 3) (a : Fin 2) (j : Fin 8) :
    HasDerivAt (fun s => waves t (Maxwell.orbit x i s) a j) (spatialJet t x i a j) 0 := by
  simp only [Physics.EventMoments.rotate_waves d,Physics.EventMoments.rotate_space,
    path,← Matrix.mul_assoc,Physics.EventMoments.rotate_frame,
    Physics.EventMoments.rotate_value,phases,Matrix.mul_diagonal,chart]
  apply HasDerivAt.mul_const
  generalize Affine.chart x.val = z
  generalize -(clifford i *ᵥ z) = v
  have f (s : ℝ) :
      T 1 ((Real.cos s:ℂ) • z + (Real.sin s:ℂ) • v) =
        T 0 z + (Real.cos s:ℂ) • (T 1 z - T 0 z) + (Real.sin s:ℂ) • (T 1 v - T 0 z) := by
    have m : Affine.mate ((Real.cos s:ℂ) • z + (Real.sin s:ℂ) • v) =
        (Real.cos s:ℂ) • Affine.mate z + (Real.sin s:ℂ) • Affine.mate v := by
      funext k
      fin_cases k <;> simp [Affine.mate,-Complex.ofReal_cos,-Complex.ofReal_sin]
      ring
    ext p q
    fin_cases q <;> simp [T,m,-Complex.coe_smul,-Complex.ofReal_cos,-Complex.ofReal_sin,Matrix.mulVec_add,Matrix.mulVec_smul]
  simp_rw [f]
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  have u := (hasDerivAt_id' (0:ℝ)).cos.ofReal_comp
  have w := (hasDerivAt_id' (0:ℝ)).sin.ofReal_comp
  simpa using! (((u.mul_const ((T 1 z-T 0 z) a j)).const_add (T 0 z a j)).add
    (w.mul_const ((T 1 v-T 0 z) a j)))

theorem spatial (a : Affine.Facts) (d : EightCurrent.Facts) (F : FrameBoost.S → Stress.Form)
    (c : ∀ j k, Continuous (fun x => coeff F x j k))
    (t : ℝ) (x : FrameBoost.S) (i : Fin 3) (u v : Fin 2) :
    HasDerivAt (fun s => kernel F t (Maxwell.orbit x i s) t x u v)
      (spaceMatrix (coeff F x) t x i u v) 0 := by
  let B := fun s => midpoint (coeff F (Maxwell.orbit x i s)) (coeff F x)
  have cont (j k) : ContinuousAt (fun s => B s j k) 0 := by
    have e := ((c j k).comp (orbit_continuous x i)).continuousAt (x := 0)
    exact (e.add continuousAt_const).const_mul _
  have zero' (s) : waves t (Maxwell.orbit x i 0) * B s * (waves t (Maxwell.orbit x i 0))ᴴ = 0 := by
    rw [orbit_zero]
    unfold B midpoint coeff
    rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_add,Matrix.add_mul,
      hidden a d _ (Stress.hidden d _) t x,hidden a d _ (Stress.hidden d _) t x,add_zero,smul_zero]
  have h := derivative (A := fun s => waves t (Maxwell.orbit x i s))
    (U := spatialJet t x i) (along d t x i) cont zero' u v
  simpa only [B,orbit_zero,same,spaceMatrix,kernel] using h


theorem hopf_continuous (i j : Fin 8) :
    Continuous (fun x => coeff field x i j) := by
  have c (k : Fin 3) :
      Continuous (fun x : FrameBoost.S => SpinProjection.magnetic (Affine.chart x.val) k) := by
    fin_cases k <;>
      simp [SpinProjection.magnetic,SpinProjection.n,SpinProjection.hopf,
        Radiation.read,Affine.chart] <;> fun_prop
  have m : Continuous (fun x => Stress.encode (field x)) := by
    apply continuous_matrix
    intro u v
    simp only [field,(Stress.magnetic _).2.2]
    exact ((Complex.continuous_ofReal.comp (c u)).mul (Complex.continuous_ofReal.comp (c v))).neg.div_const _
  exact (invisibleMap.continuous_of_finiteDimensional.comp m).matrix_elem i j

/-- For the Hopf field the symmetric endpoint prescription has zero
diagonal and realizes the desired spatial and time derivatives everywhere. -/
theorem hopf (a : Affine.Facts) (d : EightCurrent.Facts) :
    (∀ s y t x, (kernel field s y t x)ᴴ = kernel field t x s y) ∧
    ∀ t x, kernel field t x t x = 0 ∧
      ReadsAt (coeff field x) t x (field x) ∧
      ∀ i j, HasDerivAt (fun s => kernel field s x t x i j)
        (-I * timeMatrix (coeff field x) t x i j) t ∧
      ∀ k, HasDerivAt (fun s => kernel field t (Maxwell.orbit x k s) t x i j)
        (spaceMatrix (coeff field x) t x k i j) 0 := by
  have h (x : FrameBoost.S) := Stress.magnetic (SpinProjection.magnetic (Affine.chart x.val))
  exact ⟨hermitian (F := field) (fun x => (h x).1),
    fun t x => ⟨zero a d field t x, (reads_iff a d _ t x _).mpr
      (Stress.decode d _ (h x).1 (h x).2.1),
      fun i j => ⟨temporal a d field t x i j,
        fun k => spatial a d field hopf_continuous t x k i j⟩⟩⟩


/-- A signed kernel, even though Hermitian. It violates the two-point Cauchy–Schwarz bound necessary
for a positive covariance kernel. -/
theorem signed (a : Affine.Facts) (d : EightCurrent.Facts) (x : FrameBoost.S) (t : ℝ) :
    ¬ ∀ s i, ‖kernel field s x t x i i‖^2 ≤
      (kernel field s x s x i i).re * (kernel field t x t x i i).re := by
  intro cs
  have z (i : Fin 2) : (fun s => kernel field s x t x i i) = fun _ => 0 := by
    funext s
    have h := cs s i
    rw [zero a d,zero a d] at h
    simpa using h
  have h := (hopf a d).2 t x
  have e (i : Fin 2) : timeMatrix (coeff field x) t x i i = 0 := by
    have f := (h.2.2 i i).1
    rw [z] at f
    exact (mul_eq_zero.mp (f.unique (hasDerivAt_const t (0:ℂ)))).resolve_left
      (neg_ne_zero.mpr Complex.I_ne_zero)
  have tr := h.2.1.2.1
  have energy : field x 0 0 = 1/2 := SpinProjection.energy_fixed (a.unit x)
  rw [Matrix.trace_fin_two,e,e,energy] at tr
  norm_num at tr

end
end Physics.SplitMoments
