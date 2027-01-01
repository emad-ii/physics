module

public import Derivations.SignedEvolution

@[expose] public section

/-! Project the limiting packet onto each paired coordinate. Arbitrary
complex initial amplitudes are allowed. A stationary flux of one forces
a spectral sign, its frequency and the interference of the two chiralities. -/
namespace Physics.Precession
noncomputable section
open SignedLimit
open DoubletMap (Square)
open Complex (I)
open scoped Matrix
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000

def upper (l : In) : Space →ₗ[ℂ] ℂ where
  toFun v := v.1 l
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def lower (Y : DoubletMap.Map) (m : ℝ) (l : In) : Space →ₗ[ℂ] ℂ where
  toFun v := (Yᴴ *ᵥ v.2) l / m
  map_add' _ _ := by simp [Matrix.mulVec_add,add_div]
  map_smul' _ _ := by simp [Matrix.mulVec_smul,mul_div_assoc]

def Moves (m : ℝ) (a b : ℝ → ℂ) :=
  ∀ t, HasDerivAt a (-I * (a t + m * b t)) t ∧ HasDerivAt b (-I * (m * a t - b t)) t

theorem compress {Y : DoubletMap.Map} (g : Yᴴ * Y = (2:ℂ) • (1:Square))
    {m : ℝ} (s : m^2 = 2) (l : In) (v : Space) :
    Moves m ((upper l) ∘ evolution Y v) ((lower Y m l) ∘ evolution Y v) := by
  have r : (m:ℂ)^2 = 2 := by exact_mod_cast s
  have n : (m:ℂ) ≠ 0 := by intro e; rw [e] at r; norm_num at r
  have f (x : Space) : upper l (generator Y x) = upper l x + m * lower Y m l x := by
    simp [generator,upper,lower,n,mul_div_cancel₀]
  have k (x : Space) : lower Y m l (generator Y x) = m * upper l x - lower Y m l x := by
    simp only [lower,upper,generator,LinearMap.coe_mk,AddHom.coe_mk,Matrix.mulVec_sub,
      Matrix.mulVec_mulVec,g,Matrix.smul_mulVec,Matrix.one_mulVec,Pi.sub_apply,Pi.smul_apply,
      smul_eq_mul]
    field_simp
    linear_combination -x.1 l*r
  intro t
  have j (M : Space →ₗ[ℂ] ℂ) : HasDerivAt (M ∘ evolution Y v)
      (-I * M (generator Y (evolution Y v t))) t := by
    have c : HasDerivAt (M ∘ evolution Y v) (M (-I • generator Y (evolution Y v t))) t :=
      (M.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
        ((packet_limit g v).2.1 t)
    rwa [map_smul,smul_eq_mul] at c
  exact ⟨by simpa only [f,Function.comp_apply] using j (upper l),
    by simpa only [k,Function.comp_apply] using j (lower Y m l)⟩

def flux (a b : ℂ) := a * star a - b * star b
def mass (a b : ℂ) := a * star b + b * star a
def quadrature (a b : ℂ) := I * (a * star b - b * star a)
def density (a b : ℂ) := Complex.normSq a + Complex.normSq b

theorem motion {a b : ℝ → ℂ} {m : ℝ} (d : Moves m a b) (t : ℝ) :
    HasDerivAt (fun s => flux (a s) (b s)) (2*m*quadrature (a t) (b t)) t ∧
    HasDerivAt (fun s => mass (a s) (b s)) (-2*quadrature (a t) (b t)) t ∧
    HasDerivAt (fun s => quadrature (a s) (b s)) (2*(mass (a t) (b t)-m*flux (a t) (b t))) t := by
  obtain ⟨u,v⟩ := d t
  have conj {f : ℝ → ℂ} {p : ℂ} (k : HasDerivAt f p t) :
      HasDerivAt (fun s => star (f s)) (star p) t :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t k
  refine ⟨?_,?_,?_⟩
  · convert ((u.mul (conj u)).sub (v.mul (conj v))) using 1
    · rfl
    simp [quadrature,star_mul']
    ring
  · convert ((u.mul (conj v)).add (v.mul (conj u))) using 1
    · rfl
    simp [quadrature,star_mul']
    ring
  · convert (((u.mul (conj v)).sub (v.mul (conj u))).const_mul I) using 1
    · rfl
    simp [mass,flux,star_mul']
    linear_combination (2*(a t*starRingEnd ℂ (b t)+b t*starRingEnd ℂ (a t))-2*m*(a t*starRingEnd ℂ (a t)-b t*starRingEnd ℂ (b t))) * Complex.I_sq

theorem sphere (a b : ℂ) :
    (density a b:ℂ)^2 = flux a b ^ 2 + mass a b ^ 2 + quadrature a b ^ 2 := by
  unfold density quadrature flux mass
  rw [Complex.ofReal_add,← Complex.mul_conj,← Complex.mul_conj,mul_pow I,Complex.I_sq]
  simp only [Complex.star_def]
  ring

theorem locked {a b : ℝ → ℂ} {m : ℝ} (s : m^2 = 2) (d : Moves m a b)
    (j : ∀ t, flux (a t) (b t) = 1) (t : ℝ) :
    quadrature (a t) (b t) = 0 ∧ mass (a t) (b t) = m ∧ density (a t) (b t) = Real.sqrt 3 ∧
    ↑(Real.sqrt 3) * a t = a t + m * b t ∧ ↑(Real.sqrt 3) * b t = m * a t - b t := by
  have n : (m:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by intro z; rw [z] at s; norm_num at s)
  have q (x : ℝ) : quadrature (a x) (b x) = 0 := by
    have u := (motion d x).1
    simp_rw [j] at u
    exact (mul_eq_zero.mp (u.unique (hasDerivAt_const x _))).resolve_left (by exact mul_ne_zero two_ne_zero n)
  have k : mass (a t) (b t) = m := by
    have v := (motion d t).2.2
    simp_rw [q,j,mul_one] at v
    exact sub_eq_zero.mp ((mul_eq_zero.mp (v.unique (hasDerivAt_const t _))).resolve_left two_ne_zero)
  have w : density (a t) (b t) = Real.sqrt 3 := by
    have z := sphere (a t) (b t)
    rw [q,j,k,← Complex.ofReal_pow m,s] at z
    have x : density (a t) (b t) ^ 2 = 3 := by
      apply Complex.ofReal_injective
      push_cast
      rw [z]
      norm_num
    rw [← x,Real.sqrt_sq (by unfold density; exact add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))]
  refine ⟨q t,k,w,?_,?_⟩
  all_goals
    rw [← w,← k]
    have f := j t
    have l := (mul_eq_zero.mp (q t)).resolve_left Complex.I_ne_zero
    simp only [density,flux,mass,Complex.ofReal_add,← Complex.mul_conj,Complex.star_def] at *
  · linear_combination a t*f + b t*l
  · linear_combination -(b t)*f - a t*l


open FieldTheory.Vacuum.Evolution (phase phase_zero norm_phase)

/-- Let the two amplitudes move by `Moves` with m² = 2. Their flux is 1 at every time exactly when
it is 1 at time zero and both amplitudes turn with the one common phase of frequency √3. -/
theorem fixed_iff {a b : ℝ → ℂ} {m : ℝ} (s : m^2 = 2) (d : Moves m a b) :
    (∀ t, flux (a t) (b t) = 1) ↔ flux (a 0) (b 0) = 1 ∧
      ∀ t, a t = phase (Real.sqrt 3) t * a 0 ∧ b t = phase (Real.sqrt 3) t * b 0 := by
  let e := Real.sqrt 3
  have solve (u : ℝ → ℂ) (j : ∀ t, HasDerivAt u (-I * (e * u t)) t) (t : ℝ) :
      u t = phase e t * u 0 := by
    have nz (x : ℝ) : phase e x ≠ 0 := Complex.exp_ne_zero _
    have du (x : ℝ) : HasDerivAt (fun s => u s / phase e s) 0 x := by
      convert (j x).div (Coherence.rate e x) (nz x) using 1
      ring_nf
    have eq := is_const_of_deriv_eq_zero (fun x => (du x).differentiableAt)
      (fun x => (du x).deriv) t 0
    rw [phase_zero,div_one,div_eq_iff (nz t),mul_comm] at eq
    exact eq
  constructor
  · intro j
    refine ⟨j 0,fun t => ⟨solve a (fun x => ?_) t,solve b (fun x => ?_) t⟩⟩
    · rw [show (e:ℂ) * a x = _ from (locked s d j x).2.2.2.1]
      exact (d x).1
    · rw [show (e:ℂ) * b x = _ from (locked s d j x).2.2.2.2]
      exact (d x).2
  rintro ⟨q,h⟩ t
  have u : phase (Real.sqrt 3) t * star (phase (Real.sqrt 3) t) = 1 := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_phase]
    norm_num
  rw [(h t).1,(h t).2,flux,star_mul',star_mul']
  unfold flux at q
  linear_combination (a 0*star (a 0)-b 0*star (b 0))*u + q

end
end Physics.Precession
