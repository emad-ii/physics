module

public import Physics.Cascade.Spectrum
public import Physics.Cascade.Equations

@[expose] public section

/-! ## From the fermion vacuum to the scalar field correlations -/
namespace Physics.Zonal
noncomputable section
open Filter Topology Real
set_option maxHeartbeats 1000000
open scoped ComplexConjugate
/-- The degree n character on the two phases z, conjugate z. -/
def character (n : ℕ) (z : ℂ) := ∑ k ∈ Finset.range (n+1), z^k * conj z^(n-k)

def weight (n : ℕ) : ℝ := 1 / (2 * (n+1:ℝ))

def projected (n : ℕ) (z : ℂ) : ℂ := (n+1 : ℂ) * character n z / (2*(π:ℂ)^2)

private theorem generate {z : ℂ} (hz : ‖z‖ = 1) {r : ℝ} (hr : |r| < 1) :
    HasSum (fun n => (r:ℂ)^n * weight n * projected n z)
      ((1/(4*π^2*(1-2*r*z.re+r^2)) : ℝ) : ℂ) := by
  have g (w : ℂ) (h : ‖w‖ = 1) : HasSum (fun n : ℕ => ((r:ℂ)*w)^n) (1 - (r:ℂ)*w)⁻¹ :=
    hasSum_geometric_of_norm_lt_one (by simpa [norm_mul,h] using hr)
  have p := g z hz
  have q := g (conj z) (by simpa)
  have c := hasSum_sum_range_mul_of_summable_norm p.summable.norm q.summable.norm
  have d : (1-(r:ℂ)*z) * (1-(r:ℂ)*conj z) = ((1-2*r*z.re+r^2:ℝ):ℂ) := by
    have l : z * conj z = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq,hz]; norm_num
    have e := Complex.add_conj z
    push_cast at e ⊢
    linear_combination (r:ℂ)^2 * l - r * e
  rw [p.tsum_eq,q.tsum_eq,← mul_inv,d] at c
  convert! (c.div_const (4 * (π:ℂ)^2)) using 1
  · funext n
    have a : (∑ k ∈ Finset.range (n+1), ((r:ℂ)*z)^k * ((r:ℂ)*conj z)^(n-k)) =
        (r:ℂ)^n * character n z := by
      rw [character,Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have le := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      rw [mul_pow,mul_pow,mul_mul_mul_comm,← pow_add,Nat.add_sub_of_le le]
    rw [a, weight,projected]
    push_cast
    have h : (n:ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    field_simp
    ring
  · push_cast
    rw [one_div,div_eq_mul_inv,← mul_inv,mul_comm (4*(π:ℂ)^2)]

def G (u : ℝ) := 1 / (8*π^2*(1-u))

/-- Radial form of the Laplacian on the unit four-sphere, in the inner product variable. -/
def radial (g : ℝ → ℝ) (u : ℝ) := (1-u^2) * deriv (deriv g) u - 4*u * deriv g u

private theorem shifted {u : ℝ} (hu : u < 1) (s : ℝ) :
    -radial G u + s * G u = (s-2) * G u := by
  let c := 8 * π ^ 2
  have pos : 0 < c := by unfold c; positivity
  have d {x : ℝ} (hx : x < 1) (n : ℕ) : HasDerivAt (fun v => 1/(c*(1-v)^n))
      ((n:ℝ)/(c*(1-x)^(n+1))) x := by
    have p : 0 < 1 - x := by linarith
    convert! (hasDerivAt_const x (1:ℝ)).div ((((hasDerivAt_id' x).const_sub 1).pow n).const_mul c)
      (by dsimp; positivity) using 1
    rcases n with _|n
    · simp
    · simp only [Pi.pow_apply,Nat.succ_sub_one,Nat.cast_succ,pow_succ]
      field_simp
      ring
  have eq : deriv G =ᶠ[𝓝 u] (fun v => 1/(c*(1-v)^2)) := by
    filter_upwards [gt_mem_nhds hu] with v hv
    unfold G
    simpa only [c,pow_one,Nat.cast_one] using (d hv 1).deriv
  rw [radial,eq.deriv_eq,(d hu 2).deriv,eq.eq_of_nhds]
  have k : 0 < 1-u := by linarith
  unfold G
  dsimp [c]
  norm_num
  field_simp
  ring

private theorem boundary {z : ℂ} (hz : ‖z‖ = 1) (hu : z.re < 1) :
    Tendsto (fun r : ℝ => ∑' n, (r:ℂ)^n * weight n * projected n z) (𝓝[<] 1) (𝓝 (G z.re : ℂ)) := by
  let f := fun r : ℝ => ((1/(4*π^2*(1-2*r*z.re+r^2)) : ℝ) : ℂ)
  have d : 1 - 2*1*z.re+(1:ℝ)^2 ≠ 0 := by linarith
  have h : ContinuousAt f 1 := by
    unfold f
    fun_prop (disch := exact mul_ne_zero (by positivity) d)
  have ht : f 1 = G z.re := by
    unfold f G
    congr 2
    ring
  rw [← ht]
  refine h.continuousWithinAt.congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds (zero_lt_one : (0:ℝ)<1))] with r hr hp
  exact (generate hz (r := r) (by rwa [abs_of_pos hp])).tsum_eq.symm

private theorem mode (n : ℕ) (s : ℝ) (hs : 0 < s) :
    4*weight n*weight (n+1) = 1/((n:ℝ)*(n+3)+s) ↔ s = 2 := by
  unfold weight
  push_cast
  field_simp
  constructor <;> intro h <;> linarith

/-- Zonal profiles are compared off the diagonal, including antipodal pairs. -/
def Extends (g : ℝ → ℝ) : Prop := ∀ z : ℂ, ‖z‖ = 1 → z.re < 1 →
    Tendsto (fun r : ℝ => ∑' n, (r:ℂ)^n * weight n * projected n z) (𝓝[<] 1) (𝓝 (g z.re : ℂ))

private theorem extend (g : ℝ → ℝ) :
    Extends g ↔ Set.EqOn g G (Set.Ico (-1) 1) := by
  constructor
  · intro f u h
    let z : ℂ := ⟨u, √(1-u^2)⟩
    have b : 0 ≤ 1-u^2 := by nlinarith [h.1,h.2]
    have hz : ‖z‖ = 1 := by
      rw [Complex.norm_def]
      have e : Complex.normSq z = 1 := by
        simp only [Complex.normSq_apply,z,← sq,sq_sqrt b]
        ring
      rw [e,sqrt_one]
    exact Complex.ofReal_inj.mp (tendsto_nhds_unique (f z hz h.2) (boundary hz h.2))
  · intro e z hz h
    have t : -1 ≤ z.re := by
      have a := Complex.abs_re_le_norm z
      rw [hz] at a
      exact (abs_le.mp a).1
    rw [e ⟨t,h⟩]
    exact boundary hz h

private theorem detect {u : ℝ} (hu : u < 1) (s : ℝ) :
    -radial G u + s * G u = 0 ↔ s = 2 := by
  have a : 0 < G u := by
    unfold G
    have : 0 < 1-u := sub_pos.mpr hu
    positivity
  rw [shifted hu,mul_eq_zero,or_iff_left a.ne',sub_eq_zero]

open Submodule
open scoped RealInnerProductSpace

abbrev Point := EuclideanSpace ℝ (Fin 5)

/-- If an orthogonally invariant two-point kernel on the four-sphere equals G of the inner product
at all pairs of distinct points of one equator, then it does so at all pairs of distinct points. -/
def Equator : Prop := ∀ (n : Point), ‖n‖ = 1 → ∀ K : Point → Point → ℝ,
  (∀ R : Point ≃ₗᵢ[ℝ] Point, ∀ x y, K (R x) (R y) = K x y) →
  (∀ x y, ‖x‖ = 1 → ‖y‖ = 1 → x ≠ y → ⟪n,x⟫ = 0 → ⟪n,y⟫ = 0 →
    K x y = G ⟪x,y⟫) →
  ∀ x y, ‖x‖ = 1 → ‖y‖ = 1 → x ≠ y → K x y = G ⟪x,y⟫

private theorem equator : Equator := by
  classical
  intro n hn K inv given x y hx hy ne
  let V := span ℝ ({x,y} : Set Point)
  have dim : Module.finrank ℝ V ≤ 2 := by
    have a := finrank_span_le_card (R := ℝ) ({x,y} : Set Point)
    simpa [V,ne] using a
  have pos : 0 < Module.finrank ℝ Vᗮ := by
    have a := finrank_add_finrank_orthogonal V
    rw [show Module.finrank ℝ Point = 5 by simp [Point]] at a
    omega
  have := Module.nontrivial_of_finrank_pos pos
  obtain ⟨v,hv⟩ := exists_ne (0:Vᗮ)
  let u : Vᗮ := ‖v‖⁻¹ • v
  have unit : ‖(u:Point)‖ = ‖n‖ := by
    change ‖u‖ = ‖n‖
    rw [hn]
    simp [u,norm_smul,hv]
  let R := (ℝ ∙ ((u:Point)-n))ᗮ.reflection
  have on (z : Point) (hz : z ∈ V) : ⟪n,R z⟫ = 0 := by
    have turn : R u = n := reflection_sub unit
    rw [← turn,R.inner_map_map]
    exact inner_left_of_mem_orthogonal hz u.property
  rw [← inv R x y, given (R x) (R y) ((R.norm_map _).trans hx) ((R.norm_map _).trans hy)
    (R.injective.ne ne) (on x (subset_span (by simp))) (on y (subset_span (by simp))), R.inner_map_map]

/-- The pole has unit mass for the radial four-sphere volume. -/
def Identity (g : ℝ → ℝ) (s : ℝ) : Prop := ∀ f : ℝ → ℝ, ContDiff ℝ 2 f →
  (∫ u in (-1:ℝ)..1, 2*π^2*(1-u^2)*g u*(-radial f u + s*f u)) = f 1

private theorem weak : Identity G 2 := by
  intro f hf
  let P := fun u : ℝ => (1+u)^2 * (f u - (1-u) * deriv f u)/4
  let L := fun u : ℝ => (1+u)/4 * (-radial f u + 2*f u)
  obtain ⟨d,_,c⟩ := (contDiff_succ_iff_deriv (n:=1)).mp hf
  have l : Continuous L := by
    have a := hf.continuous
    have b := c.continuous
    have b' := c.continuous_deriv le_rfl
    unfold L radial
    fun_prop
  have eq (u : ℝ) : HasDerivAt P (L u) u := by
    have a := hasDerivAt_id' u
    have b := (d u).hasDerivAt
    have e := (c.differentiable one_ne_zero u).hasDerivAt
    convert! ((((a.const_add 1).pow 2).mul (b.sub ((a.const_sub 1).mul e))).div_const 4) using 1
    simp only [L,radial,Pi.pow_apply,Pi.sub_apply,Pi.mul_apply]
    ring
  calc
    _ = ∫ u in (-1:ℝ)..1, L u := by
      apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
      intro u h
      have ne : 0 < 1-u := sub_pos.mpr h.2
      unfold L G
      field_simp
      ring
    _ = P 1 - P (-1) := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ => eq u) (l.intervalIntegrable _ _)
    _ = f 1 := by simp [P]; ring

private theorem normalized {g : ℝ → ℝ} (h : Extends g) (s : ℝ) : Identity g s ↔ s = 2 := by
  have id : Identity g 2 := by
    intro f hf
    rw [← weak f hf]
    apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
    intro u hu
    simp only [(extend g).mp h ⟨hu.1.le,hu.2⟩]
  constructor
  · intro a
    have q := id (fun _ => 1) contDiff_const
    have p := a (fun _ => 1) contDiff_const
    simp [radial,intervalIntegral.integral_mul_const] at q p
    linear_combination 2 * p - s * q
  · rintro rfl
    exact id

/-- For every n there is a zonal function with value one at the pole on which minus the radial
Laplacian acts as n(n+3). -/
private theorem zonalModes (n : ℕ) :
    ∃ p : ℝ → ℝ, ContDiff ℝ 2 p ∧ p 1 = 1 ∧
      ∀ u, -radial p u = (n:ℝ)*(n+3)*p u := by
  induction n with
  | zero => exact ⟨fun _ => 1,contDiff_const,rfl,by simp [radial]⟩
  | succ n h =>
    obtain ⟨p,s,v,e⟩ := h
    have dp : ContDiff ℝ 1 (deriv p) := s.deriv'
    let q := fun u : ℝ => u*p u - (1-u^2)*deriv p u/(n+3)
    let a := fun u : ℝ => ((n:ℝ)+1)*p u + ((n:ℝ)+1)/(n+3)*u*deriv p u
    have h3 : (n:ℝ)+3 ≠ 0 := by positivity
    have d (u : ℝ) : HasDerivAt q (a u) u := by
      have j := hasDerivAt_id' u
      convert (j.mul ((s.differentiable (by norm_num) u).hasDerivAt)).sub
        ((((j.pow 2).const_sub 1).mul ((s.differentiable_deriv_two u).hasDerivAt)).div_const (n+3)) using 1
      have op := e u
      unfold radial at op
      unfold a
      simp only [Pi.pow_apply]
      field_simp
      linear_combination -op
    have da : deriv q = a := funext fun u => (d u).deriv
    refine ⟨q,?_,by simp [q,v],?_⟩
    · apply (contDiff_succ_iff_deriv (n:=1)).mpr
      refine ⟨fun u => (d u).differentiableAt,by simp,?_⟩
      rw [da]
      have p1 : ContDiff ℝ 1 p := s.of_le (by norm_num)
      unfold a
      fun_prop
    intro u
    have j := hasDerivAt_id' u
    have a' := (((s.differentiable (by norm_num) u).hasDerivAt).const_mul ((n:ℝ)+1)).add
      ((j.const_mul (((n:ℝ)+1)/(n+3))).mul ((s.differentiable_deriv_two u).hasDerivAt))
    have op := e u
    unfold radial at *
    rw [da]
    rw [show deriv a u = _ from a'.deriv]
    unfold a q
    push_cast
    field_simp
    linear_combination u*op

/-- Normalized zonal tests exist at every degree. Their integrals against
the Abel profile recover exactly the adjacent scalar multipliers. -/
def Harmonics : Prop := ∀ (g : ℝ → ℝ), Extends g → ∀ n : ℕ,
    ∃ p : ℝ → ℝ, ContDiff ℝ 2 p ∧ p 1 = 1 ∧
    (∀ u, -radial p u = (n:ℝ)*(n+3)*p u) ∧
    (∫ u in (-1:ℝ)..1, 2*π^2*(1-u^2)*g u*p u) = 4*weight n*weight (n+1)

private theorem harmonics : Harmonics := by
  intro g hg n
  obtain ⟨p,h,v,e⟩ := zonalModes n
  refine ⟨p,h,v,e,?_⟩
  have a := (normalized hg 2).mpr rfl p h
  rw [v] at a
  have op (u : ℝ) : 2*π^2*(1-u^2)*g u*(-radial p u + 2*p u) =
      2*π^2*(1-u^2)*g u*p u*((n:ℝ)*(n+3)+2) := by rw [e]; ring
  simp_rw [op] at a
  rw [intervalIntegral.integral_mul_const] at a
  rw [(mode n 2 (by norm_num)).mpr rfl]
  exact (eq_div_iff (by positivity)).mpr a

structure Facts : Prop where
  harmonics : Harmonics
  equatorial : Equator
  source : ∀ {g}, Extends g → ∀ s, Identity g s ↔ s = 2
  modes : ∀ n s, 0 < s → (4*weight n*weight (n+1) = 1/((n:ℝ)*(n+3)+s) ↔ s = 2)
  generating : ∀ {z : ℂ}, ‖z‖ = 1 → ∀ {r : ℝ}, |r| < 1 →
    HasSum (fun n => (r:ℂ)^n * weight n * projected n z)
      ((1/(4*π^2*(1-2*r*z.re+r^2)) : ℝ) : ℂ)
  abel : Extends G
  unique : ∀ g, Extends g ↔ Set.EqOn g G (Set.Ico (-1) 1)
  equation : ∀ {u}, u < 1 → ∀ s, -radial G u + s * G u = (s-2) * G u
  shift : ∀ {u}, u < 1 → ∀ s, -radial G u + s * G u = 0 ↔ s = 2

theorem facts : Facts := ⟨harmonics,equator,normalized,mode,generate,fun _ => boundary,extend,shifted,detect⟩

end
end Physics.Zonal

/-! ## The scalar trace of the fermion vacuum on the three-sphere -/
namespace Physics.VacuumScalar
noncomputable section
open FieldTheory.Vacuum FieldTheory.Vacuum.ConcreteWeyl FieldTheory.Vacuum.WeylBasis FieldTheory.Vacuum.WeylOccupation
open FieldTheory.Vacuum.ModeReadings FieldTheory.Vacuum.GlobalOccupation FieldTheory.Vacuum.PolynomialDensity
open FieldTheory.Vacuum.PolynomialSymmetry FieldTheory.Vacuum.Geometry
open scoped ComplexOrder
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000

def project (n : ℕ) : Spinor →ₗ[ℂ] Spinor :=
  (1/(2*(n+1)):ℂ) • (dirac + (n+3/2:ℂ) • LinearMap.id)

private theorem mode (k : Mode) :
    project k.1 (coreMode k) = if 0 < omega k then coreMode k else 0 := by
  rw [project,LinearMap.smul_apply,LinearMap.add_apply,coreMode_frequency,LinearMap.smul_apply,
    LinearMap.id_apply,← add_smul (omega k:ℂ) (k.1+3/2:ℂ) (coreMode k),smul_smul]
  rcases Physics.Frequency.roots k with e|e <;> rw [e]
  · rw [ite_eq_right (by have h : 0 ≤ (k.1:ℝ) := Nat.cast_nonneg _; linarith)]
    push_cast
    rw [neg_add_cancel,mul_zero,zero_smul ℂ (coreMode k)]
  · rw [ite_eq_left (by positivity)]
    push_cast
    rw [show (k.1:ℂ)+1/2+(k.1+3/2) = 2*(k.1+1) by ring,
      one_div,inv_mul_cancel₀ (by exact_mod_cast (show (2*(k.1+1):ℝ) ≠ 0 by positivity)),one_smul]

/-- The fermion vacuum on the completed field algebra, including off-diagonal probes. -/
def Positive : Prop := ∀ {n : ℕ} {x : Spinor} (_ : x ∈ layer piece n) (v : FullSpinor),
    completedWeylState (field (embed x) * star (field v)) = inner ℂ v (embed (project n x))

private theorem positive : Positive := by
  intro n x hx v
  classical
  have core (k : Mode) (w : FullSpinor) :
      vacuumState (physicalField (embed (coreMode k)) * star (physicalField w)) =
        inner ℂ w (embed (project k.1 (coreMode k))) := by
    refine embed_dense.induction_on (p:=fun w =>
      vacuumState (physicalField (embed (coreMode k)) * star (physicalField w)) =
        inner ℂ w (embed (project k.1 (coreMode k)))) w ?_ ?_
    · apply isClosed_eq
      · change Continuous (fun u : FullSpinor => inner ℂ vacuum
          ((physicalField (embed (coreMode k)) * star (physicalField u)) vacuum))
        fun_prop (disch := exact physicalField.continuous)
      · fun_prop
    intro y
    have a : y ∈ Submodule.span ℂ (Set.range coreMode) := by rw [coreMode_span]; trivial
    induction a using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨j,rfl⟩ := hz
      rw [mode]
      change completedWeylState (field (fullMode k) * star (field (fullMode j))) = _
      rw [← completedBasis_apply,← completedBasis_apply,Observables.SignedOccupation.signed_covariance]
      by_cases h : 0 < omega k
      · rw [ite_eq_left h,embed_inner,orthonormal_iff_ite.mp orthonormal_coreMode]
        simp [h,eq_comm]
      · simp [h]
    | zero => simp only [map_zero,star_zero Operators,mul_zero,inner_zero_left]
    | add a b _ _ ha hb => rw [map_add,map_add,star_add (physicalField (embed a)) (physicalField (embed b)),mul_add,map_add,ha,hb,inner_add_left]
    | smul c y _ h => rw [map_smul,map_smul,star_smul,mul_smul_comm,map_smul,h,inner_smul_left]; rfl
  let b := (layerBasis piece dirac dirac_symmetric (fun m _ h => dirac_preserves m h) n).toBasis
  let u : layer piece n := ⟨x,hx⟩
  have e := congrArg (layer piece n).subtype (b.sum_repr u)
  change _ = x at e
  rw [map_sum] at e
  change vacuumState (physicalField (embed x) * star (physicalField v)) = _
  rw [← e]
  simp only [map_sum,map_smul,Finset.sum_mul,smul_mul_assoc,smul_eq_mul,inner_sum,inner_smul_right]
  exact Finset.sum_congr rfl fun i _ => congrArg (_ * ·) (core ⟨n,i⟩ v)

def up (f : Scalar) := unpack.symm (f,0)
def down (f : Scalar) := unpack.symm (0,f)
def traceSpin (n : ℕ) (f : Scalar) :=
  (unpack (project n (up f))).1 + (unpack (project n (down f))).2

private theorem pair_layer {n} {x y : Scalar}
    (a : x ∈ layer (roundCorePiece μ) n) (b : y ∈ layer (roundCorePiece μ) n) :
    unpack.symm (x,y) ∈ layer piece n := by
  cases n with
  | zero =>
    rw [layer,mem_piece,ContinuousLinearEquiv.apply_symm_apply]
    exact ⟨a,b⟩
  | succ n =>
    refine ⟨?_,((piece n).mem_orthogonal _).mpr ?_⟩
    · refine (mem_piece _ _).mpr ?_
      rw [ContinuousLinearEquiv.apply_symm_apply]
      exact ⟨a.1,b.1⟩
    intro z hz
    obtain ⟨l,r⟩ := (mem_piece _ _).mp hz
    rw [spinor_inner,ContinuousLinearEquiv.apply_symm_apply]
    rw [((roundCorePiece μ n).mem_orthogonal _).mp a.2 _ l,
      ((roundCorePiece μ n).mem_orthogonal _).mp b.2 _ r,add_zero]

def measure (x y : Spinor) := completedWeylState (field (embed x) * star (field (embed y)))

def SpinTrace : Prop := ∀ {n} {f : Scalar} (_ : f ∈ layer (roundCorePiece μ) n),
    (∀ g, measure (up f) (up g) + measure (down f) (down g) = inner ℂ g (traceSpin n f)) ∧
    (1/2:ℂ) • f - (1/2:ℂ) • traceSpin n f = (Zonal.weight n : ℂ) • f

private theorem spin_trace : SpinTrace := by
  intro n f hf
  constructor
  · intro g
    have h : (0 : Scalar) ∈ layer (roundCorePiece μ) n := Submodule.zero_mem _
    unfold measure up down
    rw [positive (pair_layer hf h),positive (pair_layer h hf),embed_inner,embed_inner,
      spinor_inner,spinor_inner,traceSpin,inner_add_right (𝕜:=ℂ) (E:=Scalar)]
    simp only [up,down,ContinuousLinearEquiv.apply_symm_apply,inner_zero_left (𝕜:=ℂ) (E:=Scalar),
      zero_add,add_zero]
  · have q : traceSpin n f = (1/(2*(n+1)):ℂ) • ((2*n:ℂ) • f) := by
      simp [traceSpin,project,dirac,principal,up,down,clifford,spinA,spinB,spinC]
      module
    rw [q,smul_smul,smul_smul,← sub_smul (1/2:ℂ) _ f]
    congr 1
    have hn : (n:ℂ)+1 ≠ 0 := by exact_mod_cast (show (n:ℝ)+1 ≠ 0 by positivity)
    unfold Zonal.weight
    push_cast
    field_simp
    ring

end
end Physics.VacuumScalar

namespace Physics.VacuumScalar
noncomputable section
open Single Equilibrium.Round
open FieldTheory.Scalar.RoundBasis FieldTheory.Scalar.RoundClosed FieldTheory.Scalar.RoundEigenvalues

/-- Adjacent mode weights, on the entire scalar Hilbert basis. -/
def adjacent (C : Cov) : Prop :=
  ∀ k : Mode 5, coeff (C (fullMode k)) k = (4 * Zonal.weight k.1 * Zonal.weight (k.1+1) : ℝ)

/-- Every positive pair occurs. The adjacent product selects precisely the
unit-amplitude shift two, with precisions two and six at levels zero and four. -/
def Spectrum : Prop := ∀ (z : AllScales) (_ : z ∈ models raw) (H : ℝ),
    let p : Cal × Cal := (⟨1,one_pos⟩,⟨2,by norm_num⟩)
    (∀ n : ℕ, (∃ k : Mode 5, eigenvalue k = lambda 5 n) ∧
      4 * Zonal.weight n * Zonal.weight (n+1) = 1 / ((n:ℝ)*((n:ℝ)+3)+2)) ∧
    (∀ q : Cal × Cal, ∃! C : Cov, C ∈ (z.1 H).scalars ∧ readsPair C q) ∧
    (∃! C : Cov, C ∈ (z.1 H).scalars ∧ adjacent C) ∧
    (∀ C ∈ (z.1 H).scalars, adjacent C ↔ ∀ q, readsPair C q ↔ q = p) ∧
    ∃ i j : Mode 5, eigenvalue i = 0 ∧ eigenvalue j = 4 ∧
      ∀ C, adjacent C → (coeff (C (fullMode i)) i)⁻¹ = 2 ∧ (coeff (C (fullMode j)) j)⁻¹ = 6

private theorem reconstruction : Spectrum := by
  intro z hz H
  obtain rfl := (Physics.raw_answer z).mp hz
  intro p
  have product (n : ℕ) : 4 * Zonal.weight n * Zonal.weight (n+1) = 1 / ((n:ℝ)*((n:ℝ)+3)+2) :=
    (Zonal.facts.modes n 2 (by norm_num)).mpr rfl
  have all (q : Cal × Cal) : ∃! C : Cov, C ∈ (determinedLaw.1 H).scalars ∧ readsPair C q := by
    let C : Cov := ((q.1.val⁻¹ : ℝ) : ℂ) • massiveResolvent q.2.val q.2.property
    have h : Equilibrium.Round.presents C q := fun _ => rfl
    refine ⟨C,⟨⟨_,_,q.1.property,q.2.property,h⟩,(probes_exact h q).mpr rfl⟩,?_⟩
    rintro D ⟨hd,rd⟩
    have t := ((parameters hd).2.1 q).mp rd
    exact ContinuousLinearMap.ext fun f => (t f).trans (h f).symm
  have a (k : Mode 5) : 4 * Zonal.weight k.1 * Zonal.weight (k.1+1) = (line p (eigenvalue k))⁻¹ := by
    rw [product,eigenvalue_exact,one_div]
    congr 1
    simp only [line,p,lambda,one_mul,Nat.cast_ofNat]
    ring
  have eq (C : Cov) (hc : C ∈ (determinedLaw.1 H).scalars) : adjacent C ↔ readsPair C p := by
    constructor
    · intro e
      obtain ⟨i,j,hi,hj⟩ := two_points
      exact ⟨i,j,hi,hj,by rw [e i,a],by rw [e j,a]⟩
    intro e k
    rw [a]
    exact readout (((parameters hc).2.1 p).mp e) k
  obtain ⟨C,⟨hc,r⟩,unique⟩ := all p
  refine ⟨fun n => ⟨FieldTheory.Scalar.RoundSpectrum.realized (by decide) n,product n⟩,all,
    ⟨C,⟨hc,(eq C hc).mpr r⟩,fun D h => unique D ⟨h.1,(eq D h.1).mp h.2⟩⟩,?_,?_⟩
  · intro D h
    rw [eq D h]
    exact ⟨fun e => probes_exact (((parameters h).2.1 p).mp e), fun e => (e p).mpr rfl⟩
  obtain ⟨i,hi⟩ := FieldTheory.Scalar.RoundSpectrum.realized (d:=5) (by decide) 0
  obtain ⟨j,hj⟩ := FieldTheory.Scalar.RoundSpectrum.realized (d:=5) (by decide) 1
  norm_num [lambda] at hi hj
  refine ⟨i,j,hi,hj,?_⟩
  intro D h
  rw [h i,h j,a,a,hi,hj]
  norm_num [line,p]

/-- The adjacent product generates the entire positive family by a bounded
operator shift. Its inverse is explicit on the full Hilbert space. -/
def Resolvent : Prop := ∀ (z : AllScales) (_ : z ∈ models raw) (H : ℝ)
    (V C : Cov) (_ : V ∈ (z.1 H).scalars) (_ : adjacent V)
    (_ : C ∈ (z.1 H).scalars) (p : Cal × Cal) (_ : readsPair C p),
    let d := ((p.2.val - 2 : ℝ) : ℂ)
    let A := 1 + d • V
    let J := 1 - d • ((p.1.val : ℂ) • C)
    A * J = 1 ∧ J * A = 1 ∧ C = (p.1.val : ℂ)⁻¹ • (V * J)

private theorem generate : Resolvent := by
  intro z hz H V C hv v hc p r
  have w := (((reconstruction z hz H).2.2.2.1 V hv).mp v _).mpr rfl
  obtain rfl := (Physics.raw_answer z).mp hz
  let R (s : ℝ) (hs : 0 < s) : Cov := massiveResolvent s hs
  have shift (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
      R a ha * (1 - ((b-a : ℝ) : ℂ) • R b hb) = R b hb := by
    apply ContinuousLinearMap.ext
    intro x
    change R a ha (x - ((b-a : ℝ) : ℂ) • R b hb x) = R b hb x
    apply Eq.symm
    unfold R
    rw [← massiveResolvent_iff]
    rw [Complex.ofReal_sub,sub_smul,sub_sub,sub_add_cancel]
    exact (massiveResolvent_iff b hb x (R b hb x)).mpr rfl
  have e : V = R 2 (by norm_num) := by
    apply ContinuousLinearMap.ext
    intro x
    simpa [R] using (((parameters hv).2.1 _).mp w x)
  have t : C = (p.1.val : ℂ)⁻¹ • R p.2.val p.2.property := by
    apply ContinuousLinearMap.ext
    intro x
    simpa [R] using (((parameters hc).2.1 p).mp r x)
  have f : (p.1.val : ℂ) • C = R p.2.val p.2.property := by
    rw [t,smul_inv_smul₀ (by exact_mod_cast p.1.property.ne')]
  have q := shift 2 p.2.val (by norm_num) p.2.property
  have g := shift p.2.val 2 p.2.property (by norm_num)
  rw [← neg_sub p.2.val 2,Complex.ofReal_neg,
    neg_smul ((p.2.val-2:ℝ):ℂ) (R 2 (by norm_num)),sub_neg_eq_add] at g
  dsimp only
  rw [f,e]
  refine ⟨?_,?_,by rw [q,t]⟩
  · erw [add_mul,one_mul,smul_mul_assoc,q,sub_add_cancel]
  · erw [sub_mul,one_mul,smul_mul_assoc,g,add_sub_cancel_right]

structure Facts : Prop where
  positive : Positive
  spinTrace : SpinTrace
  transform : Zonal.Facts
  spectrum : Spectrum
  resolvent : Resolvent

theorem facts : Facts := ⟨positive,spin_trace,Zonal.facts,reconstruction,generate⟩

end
end Physics.VacuumScalar

namespace Physics.VacuumScalar
noncomputable section

def blend {ι : Type*} [Fintype ι] (w s : ι → ℝ) (t : ℝ) :=
  ∑ i, w i / (t + s i)

/-- Three scalar levels distinguish the adjacent resolvent even among finite
positive mixtures. The first two alone admit a second response. -/
def Mixture : Prop :=
  (∀ {ι : Type*} [Fintype ι] (w s : ι → ℝ), (∀ i, 0 < w i) → (∀ i, 0 < s i) →
    let C := blend w s
    let gap := C 0 - 15*C 4 + 24*C 10
    let samples := C 0 = 1/2 ∧ C 4 = 1/6 ∧ C 10 = 1/12
    gap = 10 * ∑ i, w i * (s i-2)^2 / (s i * (s i+4) * (s i+10)) ∧
    0 ≤ gap ∧ (gap = 0 ↔ ∀ i, s i = 2) ∧
    (samples ↔ (∀ i, s i = 2) ∧ ∑ i, w i = 1) ∧
    (samples ↔ ∀ t : ℝ, 0 ≤ t → C t = 1/(t+2))) ∧
  ∃ w s : Fin 2 → ℝ, (∀ i, 0 < w i) ∧ (∀ i, 0 < s i) ∧
    blend w s 0 = 1/2 ∧ blend w s 4 = 1/6 ∧ 1/12 < blend w s 10

theorem mixture : Mixture := by
  constructor
  · intro ι _ w s hw hs C gap samples
    let f i := w i * (s i-2)^2 / (s i * (s i+4) * (s i+10))
    have formula : gap = 10 * ∑ i, f i := by
      simp only [gap,C,blend,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have := hs i
      unfold f
      field_simp
      ring
    have pos (i) : 0 ≤ f i := by
      have := hs i
      have := hw i
      unfold f
      positivity
    have rigid : gap = 0 ↔ ∀ i, s i = 2 := by
      rw [formula,mul_eq_zero,or_iff_right (by norm_num : (10:ℝ) ≠ 0),
        Finset.sum_eq_zero_iff_of_nonneg (fun i _ => pos i)]
      simp only [Finset.mem_univ,true_implies]
      apply forall_congr'
      intro i
      have := hs i
      unfold f
      rw [div_eq_zero_iff,or_iff_left
        (by positivity : s i * (s i+4) * (s i+10) ≠ 0),mul_eq_zero,
        or_iff_right (hw i).ne',sq_eq_zero_iff,sub_eq_zero]
    have read (h : ∀ i, s i = 2) (t : ℝ) : C t = (∑ i, w i)/(t+2) := by
      simp only [C,blend,h,Finset.sum_div]
    have a : samples → (∀ i, s i = 2) ∧ ∑ i, w i = 1 := by
      rintro ⟨e,g,k⟩
      have h := rigid.mp (by unfold gap; rw [e,g,k]; norm_num)
      rw [read h] at e
      exact ⟨h,by linarith⟩
    have b : (∀ i, s i = 2) ∧ ∑ i, w i = 1 → ∀ t : ℝ, 0 ≤ t → C t = 1/(t+2) := by
      rintro ⟨h,m⟩ t _
      rw [read h,m]
    have c : (∀ t : ℝ, 0 ≤ t → C t = 1/(t+2)) → samples := by
      intro h
      unfold samples
      norm_num [h 0 (by norm_num),h 4 (by norm_num),h 10 (by norm_num)]
    exact ⟨formula,formula.symm ▸ mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun i _ => pos i),rigid,⟨a,c ∘ b⟩,⟨b ∘ a,c⟩⟩
  · refine ⟨![5/24,7/8],![1,3],?_,?_,?_⟩
    · intro i; fin_cases i <;> norm_num
    · intro i; fin_cases i <;> norm_num
    · norm_num [blend,Fin.sum_univ_two]

end
end Physics.VacuumScalar
