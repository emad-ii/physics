module

public import Physics.Cascade.Consequences

@[expose] public section

/-!
# From finite exchange to a shear mode

A continuous semigroup of exchanges acts on the two marginals of a
joint table. Its generator has a free time scale. Adding two streaming
velocities gives a slow branch with a diffusive limit. The proof uses
the formula for that branch and requires no convergence of derivatives.
-/

namespace Physics.Transport
noncomputable section

open Equilibrium.ThermalTable Equilibrium.Heat
open FieldTheory.Vacuum.WeylBasis
open Equilibrium.Round (decay)
open Filter Topology

def collision (r a b : ℝ) := r * (b - a)
def fraction (r t : ℝ) := (1 - decay (2*r) t) / 2
def evolve (r t a b : ℝ) := ((a+b) + decay (2*r) t * (a-b)) / 2

theorem fraction_valid {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) :
    0 ≤ fraction r t ∧ fraction r t ≤ 1 := by
  have e := Real.exp_pos (-(t * (2*r)))
  have u := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht (by positivity : 0 ≤ 2*r)))
  unfold fraction decay
  constructor <;> linarith

/-- Both marginals of an arbitrary joint table, including correlated inputs. -/
theorem exchange_flow {z : AllScales} (hz : Consequences z) {ι : Type} [Fintype ι]
    (E : ι → ℝ) (J : ι × ι → ℝ) (r t : ℝ) :
    let K := swapMix (fraction r t) J
    (∀ i, left K i = evolve r t (left J i) (right J i)) ∧
    (∀ i, right K i = evolve r t (right J i) (left J i)) ∧
    energy E (left K) + energy E (right K) = energy E (left J) + energy E (right J) := by
  obtain ⟨⟨l,h⟩,e⟩ := hz.exchange (fraction r t) E J
  refine ⟨?_,?_,e⟩
  · intro i
    rw [l]
    unfold evolve mix fraction
    ring
  · intro i
    rw [h]
    unfold evolve mix fraction
    ring

theorem semigroup (r a b s t : ℝ) :
    evolve r 0 a b = a ∧
    evolve r t (evolve r s a b) (evolve r s b a) = evolve r (s+t) a b := by
  unfold evolve decay
  rw [add_mul, neg_add, Real.exp_add, zero_mul, neg_zero, Real.exp_zero]
  constructor <;> ring

theorem generator (r a b t : ℝ) :
    HasDerivAt (fun s => evolve r s a b)
      (collision r (evolve r t a b) (evolve r t b a)) t := by
  have h := (((Equilibrium.Round.first (2*r) t).mul_const (a-b)).const_add (a+b)).div_const 2
  convert h using 1
  · rfl
  unfold collision evolve Equilibrium.Round.speed
  ring

/-- Each marginal has time derivative equal to its collision term. -/
theorem collision_equation {z : AllScales} (hz : Consequences z) {ι : Type} [Fintype ι]
    (J : ι × ι → ℝ) (i : ι) (r t : ℝ) :
    let a := fun s => left (swapMix (fraction r s) J) i
    let b := fun s => right (swapMix (fraction r s) J) i
    HasDerivAt a (collision r (a t) (b t)) t ∧
    HasDerivAt b (collision r (b t) (a t)) t := by
  let e := exchange_flow hz (fun _ => 0) J r
  have l : (fun s => left (swapMix (fraction r s) J) i) =
      (fun s => evolve r s (left J i) (right J i)) := funext fun s => (e s).1 i
  have h : (fun s => right (swapMix (fraction r s) J) i) =
      (fun s => evolve r s (right J i) (left J i)) := funext fun s => (e s).2.1 i
  dsimp only
  rw [l,h,(e t).1 i,(e t).2.1 i]
  exact ⟨generator .., generator ..⟩

/-- For signed times, strict monotonicity and composition determine
a unique positive rate. The proof applies the exchange-ratio
classification to the contrast 1−2s and requires no differentiability. -/
theorem clock_unique {s : ℝ → ℝ} (mono : StrictMono s)
    (add : ∀ t u, s (t+u) = s t + (1-2*s t)*s u) :
    ∃! r : ℝ, 0 < r ∧ s = fraction r := by
  let w := fun t => 1 - 2*s t
  have hw : Ratio w := by
    constructor
    · intro t u h
      unfold w
      linarith [mono h]
    · intro t u
      unfold w
      rw [add]
      ring
  obtain ⟨b,⟨hb,e⟩,one⟩ := (ratio_iff w).mp hw
  refine ⟨b/2,⟨by positivity,funext fun t => ?_⟩,?_⟩
  · have q := congrFun e t
    unfold w boltzmann at q
    rw [fraction,decay,show 2*(b/2) = b by ring,mul_comm t b]
    linarith
  · rintro c ⟨hc,h⟩
    have ce : 2*c = b := by
      refine one (2*c) ⟨by positivity,funext fun t => ?_⟩
      unfold w boltzmann
      rw [h,fraction,decay,mul_comm t (2*c)]
      ring
    linarith

/-- Contact with a replenished bath. -/
def relax {ι : Type} (r t : ℝ) (p g : ι → ℝ) := mix (1 - decay r t) p g

theorem relaxation {ι : Type} (r t : ℝ) (p g : ι → ℝ) (i : ι) :
    HasDerivAt (fun s => relax r s p g i) (collision r (relax r t p g i) (g i)) t := by
  have d := (Equilibrium.Round.first r t).const_sub 1
  have h := ((d.const_sub 1).mul_const (p i)).add (d.mul_const (g i))
  convert h using 1
  · rfl
  unfold collision relax mix Equilibrium.Round.speed
  ring

/-- An exponential relative-entropy bound for the measured finite Gibbs bath. -/
theorem gibbs_relaxation {z : AllScales} (hz : Consequences z) (H : ℝ)
    (b : Temp) {ι : Type} [Fintype ι] [DecidableEq ι] (e : ι ↪ Mode)
    {p : (ι → Bool) → ℝ} (hp : Prob p) {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    let g := table ((z.2 H).family b) e
    g = gibbs b.val (levels e) ∧
    Prob (relax r t p g) ∧ KL (relax r t p g) g ≤ decay r t * KL p g ∧
    (p ≠ g → cost b.val (levels e) (relax r t p g) < cost b.val (levels e) p) := by
  have h := hz.finiteTables H b e
  have a : 0 < 1 - decay r t :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos ht hr)))
  have u : 1 - decay r t ≤ 1 := sub_le_self _ (Real.exp_pos _).le
  refine ⟨h.gibbsLaw,mix_prob a.le u hp h.positive.prob,?_,h.strictly _ a u p hp⟩
  simpa only [sub_sub_cancel, relax] using h.contracts _ a u p hp

/-! ## Two-speed kinetic equation

The unknowns are signed perturbations about equilibrium. The two equations
use the same generator as above, with opposite streaming velocities.
-/

def stream (r c ε : ℝ) (f g : ℝ → ℝ → ℝ) : Prop :=
  ∀ t y, ε^2 * deriv (fun s => f s y) t + ε*c * deriv (f t) y =
    collision r (f t y) (g t y)

def packet (γ d k t y : ℝ) :=
  decay γ t * (Real.cos (y*k) + d*Real.sin (y*k)) / 2

private theorem time (γ d k t y : ℝ) :
    deriv (fun s => packet γ d k s y) t =
    -γ * decay γ t * (Real.cos (y*k) + d*Real.sin (y*k)) / 2 :=
  (((Equilibrium.Round.first γ t).mul_const _).div_const 2).deriv

private theorem space (γ d k t y : ℝ) :
    deriv (packet γ d k t) y =
    decay γ t * (-Real.sin (y*k)*k + d*(Real.cos (y*k)*k)) / 2 := by
  have h := (hasDerivAt_id' y).mul_const k
  rw [one_mul] at h
  exact (((h.cos.add (h.sin.const_mul d)).const_mul (decay γ t)).div_const 2).deriv

private theorem solution {r c ε γ d k : ℝ}
    (h : c*k*d = ε*γ) (j : (2*r - ε^2*γ)*d = ε*c*k) :
    stream r c ε (packet γ d k) (packet γ (-d) k) := by
  intro t y
  rw [time, space]
  unfold collision packet
  linear_combination (ε * decay γ t * Real.cos (y*k) / 2) * h +
    (decay γ t * Real.sin (y*k) / 2) * j

def denominator (r c k ε : ℝ) := r + Real.sqrt (r^2 - ε^2*c^2*k^2)
def rate (r c k ε : ℝ) := c^2*k^2 / denominator r c k ε
def contrast (r c k ε : ℝ) := ε*c*k / denominator r c k ε
def viscosity (r c : ℝ) := c^2/(2*r)

/-- A nontrivial family solving both transport equations, including finite ε. -/
theorem slow_branch {r c k ε : ℝ} (hr : 0 < r) (hε : ε^2*c^2*k^2 ≤ r^2) :
    let γ := rate r c k ε
    let d := contrast r c k ε
    stream r c ε (packet γ d k) (packet γ (-d) k) ∧
    stream r (-c) ε (packet γ (-d) k) (packet γ d k) := by
  have h : c*k*contrast r c k ε = ε*rate r c k ε := by
    unfold contrast rate
    ring
  have hn : 0 < denominator r c k ε :=
    add_pos_of_pos_of_nonneg hr (Real.sqrt_nonneg _)
  have g : 2*r - ε^2*rate r c k ε = denominator r c k ε := by
    unfold rate
    field_simp
    unfold denominator
    nlinarith [Real.sq_sqrt (sub_nonneg.mpr hε)]
  have j : (2*r - ε^2*rate r c k ε)*contrast r c k ε = ε*c*k := by
    rw [g, contrast, mul_div_cancel₀ _ hn.ne']
  dsimp only
  refine ⟨solution h j,?_⟩
  convert solution (c := -c) (d := -contrast r c k ε) (γ := rate r c k ε)
    (r := r) (k := k) (ε := ε) (by linear_combination h) (by linear_combination -j) using 1
  simp

def shear (ν k t y : ℝ) := decay (ν*k^2) t * Real.cos (y*k)

/-- Pointwise convergence of the total perturbation at every time and position. -/
theorem shear_limit {r : ℝ} (hr : 0 < r) (c k t y : ℝ) :
    Tendsto (fun ε =>
      packet (rate r c k ε) (contrast r c k ε) k t y +
      packet (rate r c k ε) (-contrast r c k ε) k t y)
      (𝓝 0) (𝓝 (shear (viscosity r c) k t y)) := by
  have pos : 0 < denominator r c k 0 :=
    add_pos_of_pos_of_nonneg hr (Real.sqrt_nonneg _)
  have continuous : ContinuousAt (denominator r c k) 0 := by
    unfold denominator
    fun_prop
  have h : ContinuousAt (rate r c k) 0 :=
    continuousAt_const.div continuous pos.ne'
  have q : rate r c k 0 = viscosity r c * k^2 := by
    simp only [rate, denominator, zero_pow (by decide : 2 ≠ 0), zero_mul, sub_zero,
      Real.sqrt_sq hr.le, viscosity, ← two_mul]
    ring
  have f : ContinuousAt (fun ε => decay (rate r c k ε) t * Real.cos (y*k)) 0 := by
    unfold decay
    fun_prop
  have a : Tendsto (fun ε => decay (rate r c k ε) t * Real.cos (y*k))
      (𝓝 0) (𝓝 (decay (rate r c k 0) t * Real.cos (y*k))) := f
  rw [q] at a
  refine a.congr' (Filter.Eventually.of_forall fun ε => ?_)
  unfold packet decay
  ring

/-- Constant-pressure incompressible shear (U(t,y),0,0) is divergence-free
and its advective term vanishes. Its only remaining equation is this one. -/
theorem shear_equation (ν k t y : ℝ) :
    deriv (fun s => shear ν k s y) t = ν * deriv (deriv (shear ν k t)) y := by
  have dx (x : ℝ) : HasDerivAt (fun z => z*k) k x := by
    simpa using (hasDerivAt_id' x).mul_const k
  have d : deriv (shear ν k t) =
      fun x => decay (ν*k^2) t * (-Real.sin (x*k)*k) :=
    funext fun x => ((dx x).cos.const_mul _).deriv
  have dt := ((Equilibrium.Round.first (ν*k^2) t).mul_const (Real.cos (y*k))).deriv
  have dd := ((((dx y).sin.neg).mul_const k).const_mul (decay (ν*k^2) t)).deriv
  simp only [Pi.neg_apply] at dd
  rw [d,dd]
  unfold shear
  rw [dt]
  unfold Equilibrium.Round.speed
  ring

abbrev Space := Fin 3 → ℝ

def dx (i : Fin 3) (f : Space → ℝ) (x : Space) :=
  deriv (fun y => f (Function.update x i y)) (x i)

/-- Unit density and no body force. -/
def NavierStokes (ν : ℝ) (u : ℝ → Space → Space) (p : ℝ → Space → ℝ) : Prop :=
  (∀ i, ContDiff ℝ 2 (fun y : ℝ × Space => u y.1 y.2 i)) ∧
  (∀ t, ContDiff ℝ 1 (p t)) ∧
  ∀ t x, (∑ i, dx i (fun y => u t y i) x) = 0 ∧
    ∀ i, deriv (fun s => u s x i) t + (∑ j, u t x j * dx j (fun y => u t y i) x) =
      -dx i (p t) x + ν * ∑ j, dx j (dx j (fun y => u t y i)) x

def velocity (ν k t : ℝ) (x : Space) : Space := ![shear ν k t (x 1),0,0]

/-- The limiting mode solves the three-dimensional equation exactly.
For this geometry the advection term vanishes. -/
theorem shear_solution (ν k : ℝ) :
    NavierStokes ν (velocity ν k) (fun _ _ => 0) := by
  refine ⟨?_,fun _ => contDiff_const,?_⟩
  · intro i
    fin_cases i <;> simp [velocity,shear,decay] <;> fun_prop
  intro t x
  constructor
  · simp [Fin.sum_univ_three,velocity,dx]
  intro i
  fin_cases i <;> simp [Fin.sum_univ_three,velocity,dx]
  exact shear_equation ν k t (x 1)

/-- The same rate controls the measured swap generator, both streaming
equations and the viscosity of the limiting Fourier mode. -/
theorem kinetic_limit {z : AllScales} (hz : Consequences z) {s : ℝ → ℝ}
    (mono : StrictMono s) (add : ∀ t u, s (t+u) = s t + (1-2*s t)*s u) (c k : ℝ) :
    ∃! r : ℝ, 0 < r ∧ s = fraction r ∧
      (∀ {ι : Type} [Fintype ι] (J : ι × ι → ℝ) (i : ι) (t : ℝ),
        let a := fun u => left (swapMix (s u) J) i
        let b := fun u => right (swapMix (s u) J) i
        HasDerivAt a (collision r (a t) (b t)) t ∧
        HasDerivAt b (collision r (b t) (a t)) t) ∧
      ∃ f g : ℝ → ℝ → ℝ → ℝ,
        (∀ᶠ ε in 𝓝[>] (0:ℝ), stream r c ε (f ε) (g ε) ∧ stream r (-c) ε (g ε) (f ε)) ∧
        (∀ t y, Tendsto (fun ε => f ε t y + g ε t y)
          (𝓝[>] 0) (𝓝 (shear (viscosity r c) k t y))) ∧
        NavierStokes (viscosity r c) (velocity (viscosity r c) k) (fun _ _ => 0) := by
  obtain ⟨r,⟨hr,eq⟩,one⟩ := clock_unique mono add
  refine ⟨r,⟨hr,eq,?_,fun ε => packet (rate r c k ε) (contrast r c k ε) k,
    fun ε => packet (rate r c k ε) (-contrast r c k ε) k,
    ?_,fun t y => (shear_limit hr c k t y).mono_left nhdsWithin_le_nhds,
    shear_solution _ _⟩,fun q h => one q ⟨h.1,h.2.1⟩⟩
  · rw [eq]
    exact fun J i t => collision_equation hz J i r t
  have cont : ContinuousAt (fun ε : ℝ => ε^2*c^2*k^2) 0 := by fun_prop
  have lt : (0:ℝ)^2*c^2*k^2 < r^2 := by simpa using sq_pos_of_pos hr
  have eventual : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε^2*c^2*k^2 < r^2 :=
    cont.continuousWithinAt.eventually (gt_mem_nhds lt)
  exact eventual.mono fun ε he => slow_branch hr (le_of_lt he)

/-- At a fixed nonzero speed the exchange family admits every positive viscosity. -/
theorem viscosity_range {c ν : ℝ} (hc : c ≠ 0) (hν : 0 < ν) :
    ∃ r : ℝ, 0 < r ∧ viscosity r c = ν := by
  refine ⟨c^2/(2*ν), by positivity, ?_⟩
  unfold viscosity
  field_simp

end
end Physics.Transport
