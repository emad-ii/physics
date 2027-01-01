module

public import Derivations.MassWork

@[expose] public section

/-! Dilution for actual trajectories of the time-dependent two-component system.
All-time evolution and the expansion history are inputs. -/
namespace Physics.MassWork
noncomputable section
open Filter Topology
set_option maxHeartbeats 900000

variable {w : Pair} {a u m v : ℝ → ℝ} {k q : ℝ}

private theorem constant_of_rate {f : ℝ → ℝ} (d : ∀ t, HasDerivAt f 0 t) (s t : ℝ) :
    f s = f t := by
  have l := monotone_of_hasDerivAt_nonneg (f' := fun _ => 0) d le_rfl
  have r := antitone_of_hasDerivAt_nonpos (f' := fun _ => 0) d le_rfl
  rcases le_total s t with h|h
  · exact le_antisymm (l h) (r h)
  · exact le_antisymm (r h) (l h)

theorem norm_constant {p : ℝ → ℝ} (h : ∀ t, Evolves w (p t) (m t) t) (s t : ℝ) :
    N w s = N w t := constant_of_rate (fun i => (moments (h i)).1) s t

/-- Includes the massless case. The conserved quantity is a⁴ρ even for a
nonzero constant conformal mass. -/
theorem radiation (ha : ∀ t, 0 < a t) (da : ∀ t, HasDerivAt a (u t) t)
    (dm : ∀ t, HasDerivAt m (v t) t) (hc : ∀ t, u t*m t + a t*v t = 0)
    (h : ∀ t, Evolves w (k/a t) (m t) t) (s t : ℝ) :
    a s ^ 4 * density w k a m s = a t ^ 4 * density w k a m t := by
  have e (i : ℝ) : a i ^ 4 * density w k a m i = a i * energy w k a m i := by
    unfold density
    have := (ha i).ne'
    field_simp
  rw [e,e]
  exact constant_of_rate (f := fun i => a i * energy w k a m i)
    (fun i => (work (ha i).ne' (da i) (dm i) (h i)).congr_deriv (by rw [hc,zero_mul])) s t

/-- Pressure from varying the volume while holding the proper coupling fixed. -/
def pressure (w : Pair) (k : ℝ) (a : ℝ → ℝ) (t : ℝ) :=
  k / a t * Z w t / (3*a t^3)

theorem pressure_law {t : ℝ} (ha : 0 < a t) (da : HasDerivAt a (u t) t)
    (h : Evolves w (k/a t) q t) :
    Conserved a (u t) (density w k a (fun _ => q)) (pressure w k a t) t ∧
    density w k a (fun _ => q) t - 3*pressure w k a t = q*X w t/a t^3 := by
  rw [trace_iff ha.ne' da (hasDerivAt_const t q) h]
  unfold density pressure energy
  constructor <;> field_simp <;> ring

/-- A positive late-time comoving energy and vanishing pressure fraction.
No adiabatic following of the instantaneous positive eigenvector is assumed.
The strict initial energy margin excludes vanishing or signed cancellation. -/
theorem cold (ha : ∀ t, 0 < a t) (da : ∀ t, HasDerivAt a (u t) t)
    (hu : ∀ t, 0 ≤ u t) (large : Tendsto a atTop atTop) (hk : 0 ≤ k)
    (h : ∀ t, Evolves w (k/a t) q t) (unit : N w 0 = 1)
    (initial : k/a 0 < energy w k a (fun _ => q) 0) :
    ∃ L : ℝ, 0 < L ∧
      Tendsto (fun t => a t^3 * density w k a (fun _ => q) t) atTop (𝓝 L) ∧
      Tendsto (fun t => pressure w k a t / density w k a (fun _ => q) t) atTop (𝓝 0) := by
  let p (t : ℝ) := k/a t
  let E := energy w k a (fun _ => q)
  have hp (t : ℝ) : 0 ≤ p t := div_nonneg hk (ha t).le
  have z (t : ℝ) : -1 ≤ Z w t ∧ Z w t ≤ 1 := by
    have n := (norm_constant (p := p) (m := fun _ => q) h t 0).trans unit
    unfold N at n
    unfold Z
    constructor <;> nlinarith [sq_nonneg (w.A t),sq_nonneg (w.B t),
      sq_nonneg (w.C t),sq_nonneg (w.D t)]
  have dp (t : ℝ) : HasDerivAt p (-(u t/a t)*p t) t := momentum_rate k (ha t).ne' (da t)
  have dE (t : ℝ) : HasDerivAt E (-(u t/a t)*p t*Z w t) t :=
    (energy_rate (ha t).ne' (da t) (hasDerivAt_const t q) (h t)).congr_deriv (by ring)
  have down (t : ℝ) : -(u t/a t)*p t ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_nonneg (hu t) (ha t).le)) (hp t)
  let lo (t : ℝ) := E t - p t
  have l : Monotone lo := by
    refine monotone_of_deriv_nonneg (fun t => ((dE t).sub (dp t)).differentiableAt) ?_
    intro t
    rw [show deriv lo t = _ from ((dE t).sub (dp t)).deriv]
    nlinarith [mul_nonneg_of_nonpos_of_nonpos (down t) (sub_nonpos.mpr (z t).2)]
  have r : Antitone (fun t => E t + p t) := by
    refine antitone_of_deriv_nonpos (fun t => ((dE t).add (dp t)).differentiableAt) ?_
    intro t
    rw [show deriv (fun s => E s + p s) t = _ from ((dE t).add (dp t)).deriv]
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (down t) (neg_le_iff_add_nonneg.mp (z t).1)]
  have b : BddAbove (Set.range lo) := by
    refine ⟨E 0 + p 0, ?_⟩
    rintro _ ⟨t,rfl⟩
    rcases le_total t 0 with ht|ht
    · exact (l ht).trans ((sub_le_self _ (hp 0)).trans (le_add_of_nonneg_right (hp 0)))
    · exact ((sub_le_self _ (hp t)).trans (le_add_of_nonneg_right (hp t))).trans (r ht)
  have pl : Tendsto p atTop (𝓝 0) := large.const_div_atTop k
  have el : Tendsto E atTop (𝓝 (⨆ i, lo i)) := by
    simpa only [lo,sub_add_cancel,add_zero] using (tendsto_atTop_ciSup l b).add pl
  have pos : 0 < ⨆ i, lo i := lt_of_lt_of_le (sub_pos.mpr initial : 0 < lo 0) (le_ciSup b 0)
  have zl : Tendsto (fun t => p t * Z w t) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun t => -p t) (h := p)
      (by simpa using pl.neg) pl (fun t => ?_) (fun t => ?_)
    · simpa using mul_le_mul_of_nonneg_left (z t).1 (hp t)
    · simpa using mul_le_mul_of_nonneg_left (z t).2 (hp t)
  refine ⟨_,pos,el.congr' (Eventually.of_forall fun t => ?_),?_⟩
  · change E t = a t^3 * (E t/a t^3)
    rw [mul_div_cancel₀ _ (pow_ne_zero 3 (ha t).ne')]
  have lim := (zl.div el pos.ne').div_const 3
  rw [zero_div,zero_div] at lim
  refine lim.congr' (Eventually.of_forall fun t => ?_)
  change p t * Z w t / E t / 3 = p t * Z w t / (3*a t^3) / (E t / a t^3)
  have := (ha t).ne'
  field_simp

/-- The acceleration and continuity equations propagate a single Friedmann
normalization. The constant of integration is still initial data. -/
theorem friedmann {ρ P h : ℝ → ℝ} (K κ : ℝ) (ha : ∀ t, 0 < a t)
    (da : ∀ t, HasDerivAt a (a t*h t) t)
    (dh : ∀ t, HasDerivAt h (K/a t^2 - κ*(ρ t + P t)/2) t)
    (dρ : ∀ t, Conserved a (a t*h t) ρ (P t) t) (s t : ℝ) :
    h s^2 + K/a s^2 - κ*ρ s/3 = h t^2 + K/a t^2 - κ*ρ t/3 := by
  apply constant_of_rate (f := fun i => h i^2 + K/a i^2 - κ*ρ i/3) _ s t
  intro i
  have e := (ha i).ne'
  have d := dρ i
  unfold Conserved at d
  refine ((((dh i).pow 2).add ((hasDerivAt_const i K).div ((da i).pow 2)
    (pow_ne_zero 2 e))).sub ((d.const_mul κ).div_const 3)).congr_deriv ?_
  simp only [Pi.pow_apply]
  field_simp
  ring

end
end Physics.MassWork
