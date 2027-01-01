module

public import Physics.Cascade.Vacuum
public import Physics.Cascade.Geometry

@[expose] public section

/-! # The temperature of the vacuum kernel on a free fall

The kernel `Zonal.G` of the unit four-sphere, scaled by H² to radius 1/H, is read
on a great circle of length 2π/H and continued to the clock time of a free fall. -/

namespace Physics.FreeFall
noncomputable section
open Set Filter Topology Complex
open Single hiding Report
open scoped Real RealInnerProductSpace

/-- The two-point function at complex clock time on a free fall. The bridge below shows that the
kernel on the circle forces this formula. -/
def W (H : ℝ) (τ : ℂ) : ℂ := -((H:ℂ)^2 / (16*(π:ℂ)^2)) / sinh (H*τ/2)^2

/-- The open strip of width β below the real clock. -/
def strip (β : ℝ) : Set ℂ := {τ | -β < τ.im ∧ τ.im < 0}

/-- The strip with both edges, without the two coincident points. -/
def edges (β : ℝ) : Set ℂ := {τ | -β ≤ τ.im ∧ τ.im ≤ 0} \ {0, -(β*I)}

/-- Lowering the clock by β exchanges the two measurements in the heat balance. -/
def Balance (f : ℂ → ℂ) (β : ℝ) : Prop := ∀ τ : ℝ, τ ≠ 0 → f (τ - β*I) = f (-τ)

variable {H : ℝ}

/-- The kernel formula itself, at the argument cosh Hτ. -/
private theorem same (H : ℝ) (τ : ℂ) : W H τ = (H:ℂ)^2 * (1 / (8*(π:ℂ)^2*(1 - cosh (H*τ)))) := by
  have e : cosh (H*τ) = 1 + 2*sinh (H*τ/2)^2 := by
    rw [show (H:ℂ)*τ = 2*(H*τ/2) by ring, cosh_two_mul, cosh_sq]
    ring_nf
  rw [W, e]
  ring


/-- Recover the curvature scale from the ratio at two nonzero time separations. -/
def scale (t r : ℝ) :=
  let c := r/2-1
  Real.log (c + Real.sqrt (c^2-1)) / |t|

private theorem onReal (H t : ℝ) :
    W H t = ((H^2 * Zonal.G (Real.cosh (H*t)) : ℝ) : ℂ) := by
  rw [same]
  unfold Zonal.G
  push_cast
  rfl

private theorem ratio (h : 0 < H) (t : ℝ) (ht : t ≠ 0) :
    W H t / W H ((2*t:ℝ):ℂ) = ((2+2*Real.cosh (H*t):ℝ):ℂ) ∧
    scale t (W H t / W H ((2*t:ℝ):ℂ)).re = H := by
  have a := (Real.one_lt_cosh.mpr (mul_ne_zero h.ne' ht)).ne
  have b := (Real.one_lt_cosh.mpr (mul_ne_zero h.ne' (mul_ne_zero two_ne_zero ht))).ne
  have e : W H t / W H ((2*t:ℝ):ℂ) = ((2+2*Real.cosh (H*t):ℝ):ℂ) := by
    rw [onReal,onReal,← ofReal_div,ofReal_inj]
    unfold Zonal.G
    have sa := sub_ne_zero.mpr a
    have sb := sub_ne_zero.mpr b
    field_simp
    rw [mul_comm (H*t) 2, Real.cosh_two_mul]
    linear_combination Real.cosh_sq (H*t)
  refine ⟨e,?_⟩
  rw [e,ofReal_re]
  unfold scale
  dsimp only
  rw [show (2+2*Real.cosh (H*t))/2-1 = Real.cosh (H*t) by ring,
    ← Real.cosh_abs,show Real.cosh |H*t| ^2 -1 = Real.sinh |H*t| ^2 by rw [Real.cosh_sq];ring,
    Real.sqrt_sq (Real.sinh_nonneg_iff.mpr (abs_nonneg _)),Real.cosh_add_sinh,
    Real.log_exp,abs_mul,abs_of_pos h,mul_div_cancel_right₀ _ (abs_ne_zero.mpr ht)]

private theorem circle (H s : ℝ) : W H (-(s*I)) = ((H^2 * Zonal.G (Real.cos (H*s)) : ℝ) : ℂ) := by
  rw [same, show (H:ℂ)*-(s*I) = -((H*s : ℝ) * I) by push_cast; ring, cosh_neg, cosh_mul_I]
  unfold Zonal.G
  push_cast
  ring

private theorem coincide (h : 0 < H) {τ : ℂ} (e : cosh (H*τ) = 1) :
    ∃ n : ℤ, τ = -((n*(2*π/H) : ℝ) * I) := by
  rw [← cos_mul_I, cos_eq_one_iff] at e
  obtain ⟨n, e⟩ := e
  refine ⟨n, ?_⟩
  have k : (H:ℂ) ≠ 0 := by exact_mod_cast h.ne'
  push_cast
  field_simp
  linear_combination I*e + H*τ*I_sq

private theorem smooth {τ : ℂ} (e : cosh (H*τ) ≠ 1) : DifferentiableAt ℂ (W H) τ := by
  rw [show W H = _ from funext (same H)]
  have p : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have q := sub_ne_zero.mpr e.symm
  fun_prop (disch := simp [p, q])

/-- With both edges the strip up to one turn meets the coincident points only at its corners. -/
private theorem apart (h : 0 < H) {β : ℝ} (hβ : β ≤ 2*π/H) {τ : ℂ} (m : τ ∈ edges β) :
    cosh (H*τ) ≠ 1 := by
  intro e
  obtain ⟨n, rfl⟩ := coincide h e
  obtain ⟨⟨a, b⟩, c⟩ := m
  have p : 0 < 2*π/H := by positivity
  simp only [neg_im, mul_im, ofReal_re, I_im, ofReal_im, I_re, mul_one, mul_zero, add_zero] at a b
  have l : (0:ℝ) ≤ n := by
    by_contra! u
    nlinarith
  have r : (n:ℝ) ≤ 1 := by
    by_contra! u
    nlinarith
  norm_cast at l r
  apply c
  obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
  · simp
  · have : β = 2*π/H := le_antisymm hβ (by push_cast at a; linarith)
    simp [this]

private theorem inside {β : ℝ} : strip β ⊆ edges β := by
  rintro τ ⟨a, b⟩
  refine ⟨⟨a.le, b.le⟩, ?_⟩
  rintro (rfl | rfl)
  · simp at b
  · simp at a

private theorem segment {β s : ℝ} (hs : s ∈ Ioo 0 β) : -((s:ℂ)*I) ∈ strip β := by
  simpa [strip] using hs.symm

private theorem opened (β : ℝ) : IsOpen (strip β) :=
  (isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const)

private theorem joined (β : ℝ) : IsPreconnected (strip β) :=
  ((convex_Ioo (-β) 0).linear_preimage imLm).isPreconnected

/-- Two functions that are holomorphic on the strip and agree on the imaginary segment agree on the
whole strip. -/
private theorem identity {β : ℝ} (hβ : 0 < β) {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f (strip β))
    (hg : DifferentiableOn ℂ g (strip β)) (e : ∀ s ∈ Ioo 0 β, f (-(s*I)) = g (-(s*I))) :
    EqOn f g (strip β) := by
  have m : β/2 ∈ Ioo 0 β := ⟨by positivity, by linarith⟩
  refine (hf.analyticOnNhd (opened β)).eqOn_of_preconnected_of_frequently_eq
    (hg.analyticOnNhd (opened β)) (joined β) (segment m) ?_
  have c : Tendsto (fun s : ℝ => -((s:ℂ)*I)) (𝓝[≠] (β/2)) (𝓝[≠] (-(((β/2:ℝ):ℂ)*I))) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact (Continuous.tendsto (by fun_prop) _).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs q
      exact hs (by exact_mod_cast mul_right_cancel₀ I_ne_zero (neg_injective q))
  refine c.frequently (Eventually.frequently ?_)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds m.1 m.2)] with s hs using e s hs

/-- No function that is continuous at the point where the circle closes agrees with the kernel along
the circle. -/
private theorem pole (h : 0 < H) {f : ℂ → ℂ} (c : ContinuousAt f (-((2*π/H : ℝ)*I)))
    (e : ∀ s ∈ Ioo 0 (2*π/H), f (-(s*I)) = W H (-(s*I))) : False := by
  have p : 0 < 2*π/H := by positivity
  let g := fun s : ℝ => f (-(s*I)) * (1 - cosh (H*-(s*I)))
  have t : Tendsto g (𝓝[<] (2*π/H)) (𝓝 (g (2*π/H))) := by
    have a : ContinuousAt (fun s : ℝ => f (-((s:ℂ)*I))) (2*π/H) :=
      ContinuousAt.comp (g := f) (f := fun s : ℝ => -((s:ℂ)*I)) c (by fun_prop)
    exact (a.mul (by fun_prop)).tendsto.mono_left nhdsWithin_le_nhds
  have z : g (2*π/H) = 0 := by
    have k : (H:ℂ) ≠ 0 := by exact_mod_cast h.ne'
    have u : (H:ℂ)*-((2*π/H : ℝ)*I) = -(2*π*I) := by push_cast; field_simp
    simp only [g]
    rw [u, cosh_neg, cosh_mul_I, cos_two_pi, sub_self, mul_zero]
  have q : ∀ᶠ s in 𝓝[<] (2*π/H), g s = (H:ℂ)^2/(8*(π:ℂ)^2) := by
    filter_upwards [Ioo_mem_nhdsLT p] with s hs
    have n := sub_ne_zero.mpr (apart h le_rfl (inside (segment hs))).symm
    simp only [g]
    rw [e s hs, same]
    generalize (1:ℂ) - cosh _ = x at n ⊢
    field_simp
  rw [z] at t
  have o := tendsto_nhds_unique (t.congr' q) tendsto_const_nhds
  exact (by positivity : (H^2/(8*π^2) : ℝ) ≠ 0) (by exact_mod_cast o.symm)

/-- Lowering the clock by a whole number of turns reverses it. -/
private theorem turn (h : 0 < H) (n : ℕ) (τ : ℂ) :
    W H (τ - (n*(2*π/H) : ℝ)*I) = W H (-τ) := by
  have k : (H:ℂ) ≠ 0 := by exact_mod_cast h.ne'
  have e : (H:ℂ)*(τ - (n*(2*π/H) : ℝ)*I) = H*τ - (n*(2*π) : ℂ)*I := by push_cast; field_simp
  rw [same, same, e, cosh_sub, cosh_mul_I, sinh_mul_I, mul_neg, cosh_neg]
  have c := cos_nat_mul_two_pi n
  have s : sin (n*(2*π) : ℂ) = 0 := by
    have := sin_nat_mul_pi (n*2)
    push_cast at this
    rwa [mul_assoc] at this
  rw [c, s]
  ring_nf

private theorem multiples (h : 0 < H) {β : ℝ} (hβ : 0 < β) :
    Balance (W H) β ↔ ∃ n : ℕ, β = n*(2*π/H) := by
  constructor
  · intro b
    have e := b 1 one_ne_zero
    have k : (H:ℂ)^2 ≠ 0 := by exact_mod_cast (pow_pos h 2).ne'
    have k' : 8*(π:ℂ)^2 ≠ 0 := by exact_mod_cast (by positivity : 8*π^2 ≠ 0)
    rw [same, same, mul_right_inj' k, one_div, one_div, inv_inj, mul_right_inj' k', sub_right_inj,
      show (H:ℂ)*((1:ℝ) - β*I) = (H:ℝ) - (H*β : ℝ)*I by push_cast; ring,
      show (H:ℂ)*-(1:ℝ) = -(H:ℝ) by push_cast; ring, cosh_neg, cosh_sub, cosh_mul_I, sinh_mul_I,
      ← ofReal_cosh, ← ofReal_sinh, ← ofReal_cos, ← ofReal_sin] at e
    have e := congrArg re e
    simp only [sub_re, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, zero_mul,
      add_zero, sub_zero] at e
    replace e := mul_left_cancel₀ (Real.cosh_pos H).ne' (e.trans (mul_one _).symm)
    obtain ⟨n, e⟩ := (Real.cos_eq_one_iff _).mp e
    have n0 : 0 ≤ n := by
      by_contra! u
      have u : (n:ℝ) < 0 := by exact_mod_cast u
      nlinarith [mul_pos h hβ, Real.pi_pos]
    lift n to ℕ using n0
    exact ⟨n, by field_simp; push_cast at e; linarith⟩
  · rintro ⟨n, rfl⟩ τ -
    exact turn h n τ

/-- At clock time -is with 0 < s < β, off the source, f is the kernel at length s on the circle. -/
def Reads (H : ℝ) (f : ℂ → ℂ) (β : ℝ) : Prop := ∀ s ∈ Ioo 0 β, Real.cos (H*s) ≠ 1 →
  f (-(s*I)) = ((H^2 * Zonal.G (Real.cos (H*s)) : ℝ) : ℂ)

/-- A two-point function at inverse temperature β. It is holomorphic in the strip,
continuous up to both edges away from coincidence, and in heat balance. -/
structure Warm (f : ℂ → ℂ) (β : ℝ) : Prop where
  holomorphic : DifferentiableOn ℂ f (strip β)
  edge : ContinuousOn f (edges β)
  balance : Balance f β

/-- T is a temperature of the vacuum kernel on the fall: some continuation is warm at 1/T. -/
def Temperature (H T : ℝ) : Prop := 0 < H ∧ 0 < T ∧ ∃ f, Reads H f T⁻¹ ∧ Warm f T⁻¹

private theorem reads {f : ℂ → ℂ} {β : ℝ} (h : 0 < H) (hβ : β ≤ 2*π/H) :
    Reads H f β ↔ ∀ s ∈ Ioo 0 β, f (-(s*I)) = W H (-(s*I)) := by
  refine forall₂_congr fun s hs => ?_
  rw [circle]
  refine ⟨fun a => a fun e => apart h hβ (inside (segment hs)) ?_, fun a _ => a⟩
  rw [show (H:ℂ)*-(s*I) = -((H*s : ℝ) * I) by push_cast; ring, cosh_neg, cosh_mul_I,
    ← ofReal_cos, e, ofReal_one]

private theorem holomorphic (h : 0 < H) {β : ℝ} (hβ : β ≤ 2*π/H) :
    DifferentiableOn ℂ (W H) (strip β) :=
  fun _ m => (smooth (apart h hβ (inside m))).differentiableWithinAt

private theorem forced (h : 0 < H) {β : ℝ} (p : 0 < β) (hβ : β ≤ 2*π/H) (f : ℂ → ℂ) :
    (DifferentiableOn ℂ f (strip β) ∧ Reads H f β) ↔ EqOn f (W H) (strip β) := by
  rw [reads h hβ]
  exact ⟨fun a => identity p a.1 (holomorphic h hβ) a.2,
    fun e => ⟨(holomorphic h hβ).congr e, fun s hs => e (segment hs)⟩⟩

private theorem sides {β τ : ℝ} (p : 0 < β) (t : τ ≠ 0) :
    (τ - β*I : ℂ) ∈ edges β ∧ (-τ : ℂ) ∈ edges β := by
  refine ⟨⟨by simp [p.le], ?_⟩, ⟨by simp [p.le], ?_⟩⟩ <;> rintro (q | q) <;>
    exact t (by simpa using congrArg re q)

/-- Among periods 0 < β ≤ 2π/H, heat balance of W holds only at the full turn β = 2π/H. -/
private theorem single (h : 0 < H) {β : ℝ} (p : 0 < β) (hβ : β ≤ 2*π/H)
    (b : Balance (W H) β) : β = 2*π/H := by
  obtain ⟨n, k⟩ := (multiples h p).mp b
  have p' : 0 < 2*π/H := by positivity
  have l : 0 < (n:ℝ) := by
    by_contra! u
    nlinarith
  have r : (n:ℝ) < 2 := by nlinarith
  norm_cast at l r
  obtain rfl : n = 1 := by omega
  simpa using k

private theorem only (h : 0 < H) {β : ℝ} (p : 0 < β) (f : ℂ → ℂ) :
    (Reads H f β ∧ Warm f β) ↔ β = 2*π/H ∧ EqOn f (W H) (edges β) := by
  have p' : 0 < 2*π/H := by positivity
  have cont {β : ℝ} (hβ : β ≤ 2*π/H) : ContinuousOn (W H) (edges β) :=
    fun _ m => (smooth (apart h hβ m)).continuousAt.continuousWithinAt
  constructor
  · rintro ⟨r, d, c, b⟩
    have hβ : β ≤ 2*π/H := by
      by_contra! u
      refine pole h (d.differentiableAt ((opened β).mem_nhds (segment ⟨p', u⟩))).continuousAt ?_
      exact (reads h le_rfl).mp fun s hs => r s ⟨hs.1, hs.2.trans u⟩
    have e : EqOn f (W H) (edges β) := by
      refine ((forced h p hβ f).mp ⟨d, r⟩).of_subset_closure c (cont hβ) inside ?_
      rintro τ ⟨m, -⟩
      change τ ∈ closure (im ⁻¹' Ioo (-β) 0)
      rw [closure_preimage_im, closure_Ioo (by linarith)]
      exact m
    exact ⟨single h p hβ fun τ t => by rw [← e (sides p t).1, ← e (sides p t).2, b τ t], e⟩
  · rintro ⟨rfl, e⟩
    have i := (forced h p le_rfl f).mpr (e.mono inside)
    refine ⟨i.2, i.1, (cont le_rfl).congr e, fun τ t => ?_⟩
    rw [e (sides p t).1, e (sides p t).2]
    exact (multiples h p).mpr ⟨1, by simp⟩ τ t

private theorem temperature (h : 0 < H) (T : ℝ) : Temperature H T ↔ T = H/(2*π) := by
  constructor
  · rintro ⟨_, p, f, w⟩
    rw [← inv_inv T, ((only h (inv_pos.mpr p) f).mp w).1, inv_div]
  · rintro rfl
    refine ⟨h, by positivity, W H, ?_⟩
    rw [inv_div]
    exact (only h (by positivity) _).mpr ⟨rfl, fun _ _ => rfl⟩

private theorem sharp (h : 0 < H) {β : ℝ} (p : 0 < β) :
    (DifferentiableOn ℂ (W H) (strip β) ∧ Balance (W H) β) ↔ β = 2*π/H := by
  have p' : 0 < 2*π/H := by positivity
  constructor
  · rintro ⟨d, b⟩
    have hβ : β ≤ 2*π/H := by
      by_contra! u
      exact pole h (d.differentiableAt ((opened β).mem_nhds (segment ⟨p', u⟩))).continuousAt
        fun _ _ => rfl
    exact single h p hβ b
  · rintro rfl
    exact ⟨holomorphic h le_rfl, (multiples h p).mpr ⟨1, by simp⟩⟩

/-- Unit axes of a free fall in a signed pairing: velocity a, position n. -/
def Axes (p : Mat × Mat) (a n : Vec) : Prop :=
  polarized p a a = -1 ∧ polarized p n n = 1 ∧ polarized p a n = 0

/-- The free fall through n/H with velocity a, in the five labels. -/
def path (H : ℝ) (a n : Vec) (τ : ℝ) : Vec :=
  H⁻¹ • (Real.sinh (H*τ) • a + Real.cosh (H*τ) • n)

private theorem velocity (h : 0 < H) (a n : Vec) :
    deriv (path H a n) = fun τ => Real.cosh (H*τ) • a + Real.sinh (H*τ) • n := by
  funext τ
  have l : HasDerivAt (fun τ => H*τ) H τ := by simpa using (hasDerivAt_id τ).const_mul H
  convert! (((l.sinh.smul_const a).add (l.cosh.smul_const n)).const_smul H⁻¹).deriv using 1
  rw [smul_add, smul_smul, smul_smul, mul_comm _ H, mul_comm _ H, inv_mul_cancel_left₀ h.ne',
    inv_mul_cancel_left₀ h.ne']

private theorem acceleration (h : 0 < H) (a n : Vec) :
    deriv (deriv (path H a n)) = H^2 • path H a n := by
  rw [velocity h]
  funext τ
  have l : HasDerivAt (fun τ => H*τ) H τ := by simpa using (hasDerivAt_id τ).const_mul H
  convert! ((l.cosh.smul_const a).add (l.sinh.smul_const n)).deriv using 1
  rw [Pi.smul_apply, path, smul_smul, smul_add, smul_smul, smul_smul]
  congr 2 <;> field_simp

private theorem speed (h : 0 < H) {a n : Vec} (x : Axes ground a n) (τ : ℝ) :
    polarized ground (deriv (path H a n) τ) (deriv (path H a n) τ) = -1 := by
  obtain ⟨u, v, w⟩ := x
  rw [signed_chart] at *
  rw [velocity h]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, u, v, w,
    (q_sym n a).trans w]
  linear_combination -(Real.cosh_sq (H*τ))

private theorem along (h : 0 < H) {a n : Vec} (x : Axes ground a n) (τ σ : ℝ) :
    H^2 * polarized ground (path H a n τ) (path H a n σ) = Real.cosh (H*(τ-σ)) := by
  obtain ⟨u, v, w⟩ := x
  rw [signed_chart] at *
  simp only [path, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, u, v,
    w, (q_sym n a).trans w]
  rw [mul_sub, Real.cosh_sub]
  field_simp
  ring

private theorem frame : Axes ground (axis 0) (axis 4) := by
  simp only [Axes, signed_chart, q_axis]
  simp [sg, mark, axis, FieldTheory.RealForm.sign]

/-- The vacuum kernel of the four-sphere, a free fall at scale H, and its temperature. -/
structure Bridge (z : AllScales) (H : ℝ) : Prop where
  /-- On any great circle an invariant kernel that reads the vacuum on one equator is `Zonal.G`. -/
  sphere : ∀ (K : Zonal.Point → Zonal.Point → ℝ) (g : ℝ → ℝ) (n : Zonal.Point), Zonal.Extends g →
    (∀ R : Zonal.Point ≃ₗᵢ[ℝ] Zonal.Point, ∀ x y, K (R x) (R y) = K x y) → ‖n‖ = 1 →
    (∀ x y, ‖x‖ = 1 → ‖y‖ = 1 → x ≠ y → ⟪n,x⟫ = 0 → ⟪n,y⟫ = 0 → K x y = g ⟪x,y⟫) →
    ∀ e f, ‖e‖ = 1 → ‖f‖ = 1 → ⟪e,f⟫ = 0 → ∀ s : ℝ, Real.cos (H*s) ≠ 1 →
      K (Real.cos (H*s) • e + Real.sin (H*s) • f) e = Zonal.G (Real.cos (H*s))
  /-- At imaginary clock time the function W is the kernel on the circle of length 2π/H. -/
  circle : ∀ s : ℝ, Real.cos (H*s) ≠ 1 →
    W H (-(s*I)) = ((H^2 * Zonal.G (Real.cos (H*s)) : ℝ) : ℂ)
  /-- The kernel on the circle has exactly one holomorphic continuation to the strip. -/
  forced : ∀ f : ℂ → ℂ, (DifferentiableOn ℂ f (strip (2*π/H)) ∧ Reads H f (2*π/H)) ↔
    EqOn f (W H) (strip (2*π/H))
  /-- Heat balance alone, at all complex times off the poles or at real times only, leaves
  every whole multiple of 2π/H. -/
  multiples : ∀ β : ℝ, 0 < β → List.TFAE [
    ∀ τ : ℂ, sinh (H*τ/2) ≠ 0 → W H (τ - β*I) = W H (-τ), Balance (W H) β,
    ∃ n : ℕ, β = n*(2*π/H)]
  /-- With holomorphy in the strip, only one turn of the circle remains. -/
  balance : ∀ β : ℝ, 0 < β →
    ((DifferentiableOn ℂ (W H) (strip β) ∧ Balance (W H) β) ↔ β = 2*π/H)
  /-- The same without naming W: any warm continuation of the kernel is W at β = 2π/H. -/
  only : ∀ β : ℝ, 0 < β → ∀ f : ℂ → ℂ,
    (Reads H f β ∧ Warm f β) ↔ β = 2*π/H ∧ EqOn f (W H) (edges β)
  /-- The two edges agree with the same regulator. The limits exist at separated times. -/
  boundary : (∀ t ε : ℝ, W H (t-(((2*π/H-ε:ℝ):ℂ)*I)) = W H (-(t:ℂ)-ε*I)) ∧
    (∀ t : ℝ, t ≠ 0 → Tendsto (fun ε : ℝ => W H ((t:ℂ)-ε*I)) (𝓝[>] 0) (𝓝 (W H t)))
  /-- Two separated measurements determine H. -/
  ratio : ∀ t : ℝ, t ≠ 0 → W H t / W H ((2*t:ℝ):ℂ) = ((2+2*Real.cosh (H*t):ℝ):ℂ) ∧
    scale t (W H t / W H ((2*t:ℝ):ℂ)).re = H
  /-- The curvature of every local solution and the cosmological constant, read from the
  temperature. -/
  curvature : ∀ T, Temperature H T →
    (∀ v ∈ (z.1 H).patches, ∀ x ∈ v.U, scalarCurvature v x = 48*π^2*T^2) ∧
    FieldTheory.Projections.vacuumLambda H = 12*π^2*T^2
  /-- The clock is proper time on a free fall in the hyperboloid (x,x) = 1/H² of the law's own
  pairing: unit speed, and an acceleration H²x normal to it. There W is the same kernel formula
  at the signed inner product, and depends only on elapsed time. -/
  fall : (∃ a n, Axes (z.1 H).pair a n) ∧ ∀ a n, Axes (z.1 H).pair a n →
    (∀ τ, polarized (z.1 H).pair (deriv (path H a n) τ) (deriv (path H a n) τ) = -1) ∧
    deriv (deriv (path H a n)) = H^2 • path H a n ∧
    ∀ τ σ, H^2 * polarized (z.1 H).pair (path H a n τ) (path H a n σ) = Real.cosh (H*(τ-σ)) ∧
      (τ ≠ σ → W H (τ-σ) = ((H^2 * Zonal.G
        (H^2 * polarized (z.1 H).pair (path H a n τ) (path H a n σ)) : ℝ) : ℂ))

private theorem bridge (t : Zonal.Facts)
    (z : AllScales) (hz : z ∈ models raw) (H : ℝ) (h : 0 < H) : Bridge z H := by
  obtain rfl := (Physics.raw_answer z).mp hz
  refine ⟨?_, fun s _ => circle H s, forced h (by positivity) le_rfl, ?_, fun β p => sharp h p,
    fun β p => only h p, ⟨?_,?_⟩, ratio h, ?_, ⟨_, _, frame⟩, fun a n x => ⟨speed h x,
      acceleration h a n, fun τ σ => ⟨along h x τ σ, fun _ => ?_⟩⟩⟩
  · intro K g n hg inv hn on e f he hf o s hs
    have ip : ⟪Real.cos (H*s) • e + Real.sin (H*s) • f, e⟫ = Real.cos (H*s) := by
      rw [inner_add_left, inner_smul_left, inner_smul_left, real_inner_self_eq_norm_sq, he,
        real_inner_comm, o]
      simp
    have unit : ‖Real.cos (H*s) • e + Real.sin (H*s) • f‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_add_sq_real, norm_smul, norm_smul, he, hf,
        inner_smul_left, inner_smul_right, o]
      simp
    have apart : Real.cos (H*s) • e + Real.sin (H*s) • f ≠ e := by
      intro q
      rw [q, real_inner_self_eq_norm_sq, he] at ip
      exact hs (by simpa using ip.symm)
    refine (t.equatorial n hn K inv (fun x y hx hy ne nx ny => ?_) _ e unit he apart).trans
      (congrArg _ ip)
    rw [on x y hx hy ne nx ny]
    refine (t.unique g).mp hg ⟨?_, (inner_lt_one_iff_real_of_norm_eq_one hx hy).mpr ne⟩
    have := neg_le_of_abs_le (abs_real_inner_le_norm x y)
    rwa [hx, hy, one_mul] at this
  · intro β p
    tfae_have 1 → 2 := fun a τ t => a τ (by
      rw [← ofReal_mul, ← ofReal_ofNat, ← ofReal_div, ← ofReal_sinh, Ne, ofReal_eq_zero,
        Real.sinh_eq_zero]
      have := h.ne'
      positivity)
    tfae_have 2 → 3 := (multiples h p).mp
    tfae_have 3 → 1 := by
      rintro ⟨n, rfl⟩
      exact fun τ _ => turn h n τ
    tfae_finish
  · intro u ε
    convert turn h 1 ((u:ℂ) + ε*I) using 2 <;> push_cast <;> ring
  · intro u hu
    have ne : cosh ((H:ℂ)*u) ≠ 1 := by
      rw [← ofReal_mul, ← ofReal_cosh]
      exact_mod_cast (Real.one_lt_cosh.mpr (mul_ne_zero h.ne' hu)).ne'
    have lim : Tendsto (fun ε : ℝ => (u:ℂ)-ε*I) (𝓝[>] 0) (𝓝 (u:ℂ)) := by
      simpa using (Continuous.tendsto
        (show Continuous (fun ε : ℝ => (u:ℂ)-ε*I) by fun_prop) 0).mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi 0))
    exact (smooth ne).continuousAt.tendsto.comp lim
  · intro T w
    obtain rfl := (temperature h T).mp w
    refine ⟨fun v hv x hx => ?_, ?_⟩
    · rw [Physics.geometryFacts.scalar H v hv x hx]
      field_simp
      norm_num
    · unfold FieldTheory.Projections.vacuumLambda
      field_simp
      norm_num
  · change _ = ((H^2 * Zonal.G (H^2 * polarized ground _ _) : ℝ) : ℂ)
    rw [along h x, ← ofReal_sub, onReal]

structure Facts : Prop where
  temperature : ∀ H T, Temperature H T ↔ 0 < H ∧ T = H/(2*π)
  bridge : ∀ z, z ∈ models raw → ∀ H, 0 < H → Bridge z H

theorem facts (t : Zonal.Facts) : Facts where
  temperature _ T := ⟨fun q => ⟨q.1,(temperature q.1 T).mp q⟩,
    fun q => (temperature q.1 T).mpr q.2⟩
  bridge := bridge t

end
end Physics.FreeFall
