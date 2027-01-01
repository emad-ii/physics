module

public import Derivations.Dirac
public import Derivations.Horizons

@[expose] public section

/-! Three quantities called mass. In the doubled Dirac equation the coupling m joins the two chiral
components, and all solutions return to their starts at one common positive time, up to one common
factor, exactly when m = 0. For the vacuum scalar at H ≠ 0 the squared gap times H² is one sixth of
the scalar curvature. For a static round vacuum the mass M multiplies the part of the curvature that
the Ricci tensor omits. -/
namespace Physics.MassReading
noncomputable section
open Dirac Gravity Horizons Foundation.Root Single Equilibrium.Heat Equilibrium.Round
open FieldTheory.Vacuum FieldTheory.Vacuum.WeylBasis FieldTheory.Vacuum.ConcreteWeyl
open FieldTheory.Vacuum.Evolution FieldTheory.Cartan FieldTheory.Cartan.Contractions
open FieldTheory.Cartan.FieldVacuum (curvature)

/-- When only the first chiral component x is present at time zero, the second one has the time
derivative −i m x there. -/
theorem rate {m : ℝ} {u : ℝ → Spinor × Spinor} (h : Solves m u) (x : Spinor) (i : u 0 = (x,0)) :
    HasDerivAt (fun t => (u t).2) ((-Complex.I * (m:ℂ)) • x) 0 := by
  refine ((ContinuousLinearMap.snd ℝ Spinor Spinor).hasFDerivAt.comp_hasDerivAt (0:ℝ)
    (h 0)).congr_deriv ?_
  rw [i]
  change (-Complex.I) • ((m:ℂ) • x - dirac 0) = _
  rw [map_zero,sub_zero,smul_smul]

private def freq (m : ℝ) (n : ℕ) : ℝ := Real.sqrt ((n+3/2)^2+m^2)

private theorem freq_sq (m : ℝ) (n : ℕ) : freq m n ^ 2 = (n+3/2)^2+m^2 :=
  Real.sq_sqrt (by positivity)

/-- For m ≠ 0 the frequency steps increase strictly below one, and T/2π times a step is whole. -/
private theorem rigid {m T : ℝ} {c : ℂ} (hT : 0 < T) (h : ∀ n, phase (freq m n) T = c) : m = 0 := by
  by_contra nz
  have int (n : ℕ) : ∃ k : ℤ, (k:ℝ) * (2*Real.pi) = T * (freq m (n+1) - freq m n) := by
    obtain ⟨k,w⟩ := Complex.exp_eq_exp_iff_exists_int.mp ((h n).trans (h (n+1)).symm)
    have := congrArg Complex.im w
    simp at this
    exact ⟨k,by linarith⟩
  choose k hk using int
  have above (n : ℕ) : n+3/2 < freq m n :=
    Real.lt_sqrt_of_sq_lt (lt_add_of_pos_right _ (by positivity))
  have sq (n : ℕ) : freq m (n+1) ^ 2 = freq m n ^ 2 + 2*(n+3/2) + 1 := by
    rw [freq_sq,freq_sq]; push_cast; ring
  have step (n : ℕ) : freq m n < freq m (n+1) ∧ freq m (n+1) < freq m n + 1 := by
    constructor <;> nlinarith [sq n,above n,above (n+1),Nat.cast_nonneg (α := ℝ) n]
  have mono : StrictMono k := strictMono_nat_of_lt_succ fun n => by
    have a := sq (n+1)
    push_cast at a
    have : freq m (n+1) - freq m n < freq m (n+1+1) - freq m (n+1) := by
      by_contra! q
      nlinarith [sq n,mul_pos (sub_pos.mpr (step n).1) (sub_pos.mpr (step n).2),above n,mul_nonneg
        (sub_nonneg.mpr q) (by linarith [step n,step (n+1),above n] :
          0 ≤ 2*freq m (n+1) - freq m n + freq m (n+1+1))]
    have := mul_lt_mul_of_pos_left this hT
    rw [← hk,← hk] at this
    exact_mod_cast lt_of_mul_lt_mul_right this Real.two_pi_pos.le
  refine mono.not_bddAbove_range_of_isSuccArchimedean ⟨⌈T⌉,Set.forall_mem_range.mpr fun n => ?_⟩
  exact_mod_cast (by nlinarith [hk n,step n,Real.two_le_pi] : (k n:ℝ) ≤ T).trans (Int.le_ceil T)

/-- Each component of the massless motion returns at 4π. Every frequency is half an odd number. -/
private theorem back {s : ℝ} (hs : s = 1 ∨ s = -1) {w : ℝ → Spinor}
    (h : ∀ t, HasDerivAt w ((-Complex.I*s) • dirac (w t)) t) : w (4*Real.pi) = w 0 := by
  have orth (k : Mode) : inner ℂ (coreMode k) (w (4*Real.pi) - w 0) = 0 := by
    have p : phase (-(s*omega k)) (4*Real.pi) = 1 := by
      rw [phase,Complex.exp_eq_one_iff]
      rcases hs with rfl|rfl <;> rcases Frequency.roots k with e|e <;> rw [e]
      exacts [⟨-(2*k.1+3),by push_cast; ring⟩,⟨2*k.1+1,by push_cast; ring⟩,
        ⟨2*k.1+3,by push_cast; ring⟩,⟨-(2*k.1+1),by push_cast; ring⟩]
    let g (t : ℝ) := phase (-(s*omega k)) t * inner ℂ (coreMode k) (w t)
    have d (t : ℝ) : HasDerivAt g 0 t := by
      have q := mode_derivative (-(s*omega k)) t 1
      simp only [mul_one] at q
      refine (q.mul ((hasDerivAt_const t (coreMode k)).inner ℂ (h t))).congr_deriv ?_
      have a := dirac_symmetric (coreMode k) (w t)
      rw [coreMode_frequency,inner_smul_left (𝕜 := ℂ) (E := Spinor),Complex.conj_ofReal] at a
      rw [inner_smul_right (𝕜 := ℂ) (E := Spinor),inner_zero_left (𝕜 := ℂ) (E := Spinor),← a]
      push_cast
      ring
    have e := is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv)
      (4*Real.pi) 0
    simp only [g,p,phase_zero,one_mul] at e
    rw [inner_sub_right (𝕜 := ℂ) (E := Spinor),e,sub_self]
  have z := LinearMap.ext_on coreMode_span (f := innerₛₗ ℂ (w (4*Real.pi) - w 0)) (g := 0) (by
    rintro _ ⟨k,rfl⟩; exact (inner_eq_zero_symm (𝕜 := ℂ) (E := Spinor)).mp (orth k))
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (LinearMap.congr_fun z _))

/-- There are one positive time T and one complex number c with u T = c u 0 for every solution u of
the doubled equation exactly when m = 0. Here m ranges over real constants in the conformal time t. -/
theorem returns (m : ℝ) :
    (∃ T > 0, ∃ c : ℂ, ∀ u, Solves m u → u T = c • u 0) ↔ m = 0 := by
  constructor
  · rintro ⟨T,hT,c,h⟩
    by_contra nz
    refine nz (rigid (c := c) hT fun n => ?_)
    obtain ⟨k,hk⟩ := Frequency.attained n
    let w : Spinor × Spinor := ((0:ℂ) • coreMode k,(1:ℂ) • coreMode k)
    let x := Mass.block m w + (freq m n:ℂ) • w
    have hx : x ≠ 0 := fun z => by
      have f : (dirac ((0:ℂ) • coreMode k) + (m:ℂ) • (1:ℂ) • coreMode k) +
        (freq m n:ℂ) • (0:ℂ) • coreMode k = 0 := congrArg Prod.fst z
      refine smul_ne_zero (Complex.ofReal_ne_zero.mpr nz) (orthonormal_coreMode.ne_zero k)
        (.trans ?_ f)
      rw [map_smul]; module
    have eig : Mass.block m x = (freq m n:ℂ) • x := by
      rw [map_add,map_smul,Mass.facts.modes,Mass.level,hk,neg_sq,← freq_sq,Complex.ofReal_pow]
      module
    have e := h (fun t => phase (freq m n) t • x) fun t => by
      have q := (mode_derivative (freq m n) t 1).smul_const x
      simp only [mul_one] at q
      rw [map_smul,eig]
      exact q.congr_deriv (by simp only [smul_smul]; congr 1; ring)
    simp only [phase_zero,one_smul] at e
    exact smul_left_injective ℂ hx e
  · rintro rfl
    refine ⟨4*Real.pi,by positivity,1,fun u hu => .trans ?_ (one_smul ℂ _).symm⟩
    refine Prod.ext (back (s := 1) (w := fun t => (u t).1) (Or.inl rfl) fun t => ?_)
      (back (s := -1) (w := fun t => (u t).2) (Or.inr rfl) fun t => ?_)
    · simpa [Mass.block,Function.comp_def] using
        (ContinuousLinearMap.fst ℝ Spinor Spinor).hasFDerivAt.comp_hasDerivAt t (hu t)
    · simpa [Mass.block,Function.comp_def] using
        (ContinuousLinearMap.snd ℝ Spinor Spinor).hasFDerivAt.comp_hasDerivAt t (hu t)

universe u v
variable {L : Type u} {G : Type v} {S : Consequence L G} {y : (ℝ → Trial) × AllScales}

/-- Take a scalar correlation in the table at H ≠ 0 and read its inverse amplitude p.1 and its
squared gap p.2. Its diagonal entries are four times the products of adjacent fermion weights
exactly when p.1 is one and p.2 H² is one sixth of the scalar curvature of a geometry v at H. -/
theorem vacuum_gap (r : Entailment.run S y) {H : ℝ} (hH : H ≠ 0) {C : Cov}
    (hc : C ∈ (y.2.1 H).scalars) {p : Cal × Cal} (read : readsPair C p)
    {v : Patch} (hv : v ∈ (y.2.1 H).patches) {x : FieldVacuum.Point} (hx : x ∈ v.U) :
    VacuumScalar.adjacent C ↔ p.1.val = 1 ∧ p.2.val * H^2 = scalarCurvature v x / 6 := by
  have hz : y.2 ∈ models raw := by
    rw [((determination.entailment S).complete y |>.mp r).2]
    exact (determination.{0,0}.direct.answer _).mpr rfl
  have w := (determination.{u,v}.vacuum.spectrum _ hz H).2.2.2.1 C hc
  rw [(determination.{u,v}.direct.physics _ hz).geometry.scalar H v hv x hx,w]
  refine ⟨fun a => ?_,fun ⟨a,b⟩ q => ?_⟩
  · rw [(a p).mp read]
    exact ⟨rfl,by norm_num; ring⟩
  · have e : p = (⟨1,one_pos⟩,⟨2,by norm_num⟩) := Prod.ext (Subtype.ext a)
      (Subtype.ext (mul_right_cancel₀ (pow_ne_zero 2 hH) (b.trans (by ring))))
    rw [(determination.{0,0}.direct.answer _).mp hz] at hc
    exact e ▸ ⟨fun t => (parameters hc).1.unique t read,fun t => t ▸ read⟩

/-- A curvature with zero Ricci tensor. Its sectional curvature is 2 on the planes 01 and 23 and −1
on the four mixed planes. -/
def tide : Curvature := radial 2 (-1) (-1) 2

/-- The static round curvature `tidal` is the constant curvature H² plus M/r³ times `tide`. The
curvature `tide` is nonzero and has zero Ricci tensor. -/
theorem split (H r M : ℝ) :
    tidal H r M = constantCurvature (H^2) + (M/r^3) • tide ∧
    (∀ i j, curvatureRicci tide i j = 0) ∧ tide ≠ 0 := by
  refine ⟨?_,fun i j => ?_,fun h => ?_⟩
  · funext i j k l
    simp only [tidal,radial,constantCurvature,tide,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    split_ifs <;> ring
  · rw [tide,trace_radial]
    split_ifs <;> norm_num
  · have e := congrFun (congrFun (congrFun (congrFun h 2) 3) 2) 3
    norm_num [tide,radial,lorentzMetric,FieldTheory.Cartan.lorentzSign] at e

/-- Take a local vacuum of the law at H and an event p r for each r in an open interval of positive
radii. Assume that the curvature at p r has the form `staticShape` of a static round metric with
functions f > 0 and δ of r. Then exactly one number M satisfies the three formulas at every r. The
first gives the whole curvature, the second reads M from the plane 23, and the third gives f. -/
theorem static {z : AllScales} (geo : GeometryFacts z) {H : ℝ}
    {v : Patch} (hv : v ∈ (z.1 H).patches)
    {I : Set ℝ} (op : IsOpen I) (conn : IsPreconnected I) (ne : I.Nonempty)
    (p : ℝ → FieldVacuum.Point) (A f δ : ℝ → ℝ)
    (chart : ∀ r ∈ I, p r ∈ v.U ∧ 0 < r ∧ 0 < f r)
    (df : DifferentiableOn ℝ f I) (dδ : DifferentiableOn ℝ δ I)
    (shape : ∀ r ∈ I, curvature v.E v.Γ (p r) =
      staticShape (A r) r (f r) (deriv f r) (deriv δ r)) :
    ∃! M : ℝ, ∀ r ∈ I,
      curvature v.E v.Γ (p r) = constantCurvature (H^2) + (M/r^3) • tide ∧
      M = r^3 * (curvature v.E v.Γ (p r) 2 3 2 3 - H^2) / 2 ∧
      f r = 1 - 2*M/r - H^2*r^2 := by
  obtain ⟨M,c,k⟩ := kottler geo hv op conn p A f δ chart df dδ shape
  have all (r : ℝ) (hr : r ∈ I) : curvature v.E v.Γ (p r) = tidal H r M := by
    obtain ⟨hp,pos,_⟩ := chart r hr
    have vac : Vacuum H (curvature v.E v.Γ (p r)) := geo.ricci H v hv (p r) hp
    have d : (1-f r)/r^2 = H^2+2*M/r^3 := by
      rw [(k r hr).1,Limits.Spherical.f]; field_simp; ring
    rw [shape r hr,staticShape,radial_iff,d] at vac
    obtain ⟨a,b,e⟩ := vac
    rw [shape r hr,staticShape,a,b,d,tidal,
      show -deriv f r/(2*r) = H^2-M/r^3 by linear_combination e/2]
  have form (r : ℝ) (hr : r ∈ I) : M = r^3 * (curvature v.E v.Γ (p r) 2 3 2 3 - H^2) / 2 := by
    have pos := (chart r hr).2.1
    rw [all r hr,(Horizons.recover pos H M).2,Limits.Spherical.angular,Limits.Spherical.f]
    field_simp; ring
  refine ⟨M,fun r hr => ⟨(all r hr).trans (split H r M).1,form r hr,(k r hr).1⟩,fun N hN => ?_⟩
  obtain ⟨r,hr⟩ := ne
  exact (hN r hr).2.1.trans (form r hr).symm

/-- On the positive energy branch, with P the squared momentum, the rest energy
is attained precisely at P = 0. This includes m = 0. -/
theorem rest_energy {m c P : ℝ} (hm : 0 ≤ m) (hc : 0 < c) (hp : 0 ≤ P) :
    Limits.Slow.energy m c P = m*c^2 ↔ P = 0 := by
  unfold Limits.Slow.energy
  rw [show m*c^2 = c*(m*c) by ring]
  constructor
  · intro e
    have sq := Real.sq_sqrt (show 0 ≤ P + (m*c)^2 by positivity)
    rw [mul_left_cancel₀ hc.ne' e] at sq
    linarith
  · rintro rfl
    rw [zero_add,Real.sqrt_sq (mul_nonneg hm hc.le)]

/-- In the spectrum of the unit three-sphere every mode has strictly more than the
rest energy, since its absolute frequency is at least 3/2. -/
theorem mode_energy {z : AllScales} (hz : Consequences z) (k : Mode)
    {m c : ℝ} (hm : 0 ≤ m) (hc : 0 < c) :
    m*c^2 < Limits.Slow.energy m c (omega k ^ 2) := by
  obtain ⟨n,e,_⟩ := hz.spectrum k
  have pos : 0 < |omega k| := by rw [e]; positivity
  have nz := abs_pos.mp pos
  unfold Limits.Slow.energy
  rw [show m*c^2 = c*(m*c) by ring]
  apply mul_lt_mul_of_pos_left _ hc
  apply (Real.lt_sqrt (mul_nonneg hm hc.le)).mpr
  exact lt_add_of_pos_left _ (sq_pos_of_ne_zero nz)

end
end Physics.MassReading
