module

public import Derivations.ElectroweakMass

@[expose] public section

/-!
# Static doublet at different sphere radii

Assume that the homogeneous spin Laplacian on a sphere of radius R > 0
scales as R⁻² times its value on the unit sphere. We compare keeping the
original scalar potential with scaling its quadratic coefficient by R⁻².
Both prescriptions have the same quartic coefficient and coincide at R = 1.
These are equilibrium comparisons at fixed radii. They do not imply that
a field follows the minima in an evolving geometry. The gauge masses use
the kinetic normalization in `ElectroweakMass`.
-/

namespace Physics.MassScale
noncomputable section
open Gauge (Pair)
open ElectroweakMass Matrix Filter Topology

/-- Zero acceleration with the scaled spatial term in `Higgs.balance`. -/
def balance (R : ℝ) (V : Pair → ℝ) (z : Pair) : Prop :=
  ∀ w : Pair, HasDerivAt (fun t : ℝ => V (z + t • w))
    (-Higgs.pairing (0 - (1/R^2 : ℝ) • (RoundGauge.lap RoundGauge.spin *ᵥ z)) w) 0

def potential (m : ℝ) := Higgs.potential (1/4) (-m) 1
def shift (R : ℝ) := (3/4)/R^2
def vev (R m : ℝ) := Real.sqrt (m - shift R)
def energy (R m : ℝ) (z : Pair) := potential m z + shift R / 2 * Higgs.size z

theorem original : potential 1 = BeforeProjection.energy := by
  funext z
  unfold potential Higgs.potential BeforeProjection.energy
  ring

theorem stationary (R m : ℝ) (z : Pair) :
    balance R (potential m) z ↔ Higgs.size z = m - shift R ∨ z = 0 := by
  have eq : balance R (potential m) z ↔
      Higgs.balance (potential m) z ((shift R - 3/4) • z) := by
    unfold balance Higgs.balance
    have e : 0 - (1/R^2 : ℝ) • (RoundGauge.lap RoundGauge.spin *ᵥ z) =
        (shift R - 3/4) • z - RoundGauge.lap RoundGauge.spin *ᵥ z := by
      rw [RoundGauge.actual,RoundGauge.lap_frame,Matrix.smul_mulVec,Matrix.one_mulVec]
      funext i
      simp [Complex.real_smul,shift]
      ring
    rw [e]
  rw [eq,potential,Higgs.equation,← add_smul,smul_eq_zero,
    show shift R - 3/4 + (3/4 + -m + 1*Higgs.size z) = Higgs.size z - (m - shift R) by ring,
    sub_eq_zero]

private theorem line (v : ℝ) : Higgs.size (Higgs.neutral v) = v^2 := by
  simp [Higgs.neutral,Higgs.size,Complex.normSq_apply,pow_two]

/-- The neutral representative minimizes the total homogeneous energy.
Equality determines the length of an arbitrary complex doublet. -/
theorem minimum (R m : ℝ) (z : Pair) :
    energy R m (Higgs.neutral (vev R m)) ≤ energy R m z ∧
    (energy R m z = energy R m (Higgs.neutral (vev R m)) ↔
      Higgs.size z = max (m - shift R) 0) := by
  have nz : 0 ≤ Higgs.size z := add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  unfold energy potential Higgs.potential
  rw [line,vev,Real.sq_sqrt']
  rcases le_total (shift R) m with h|h
  · rw [max_eq_left (sub_nonneg.mpr h)]
    have s := sq_nonneg (Higgs.size z - (m - shift R))
    refine ⟨by nlinarith, ?_⟩
    constructor
    · intro e
      have q : (Higgs.size z - (m - shift R))^2 = 0 := by nlinarith
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp q)
    · intro e
      rw [e]
  · rw [max_eq_right (sub_nonpos.mpr h)]
    have b := mul_nonneg (sub_nonneg.mpr h) nz
    refine ⟨by nlinarith, ?_⟩
    constructor
    · intro e
      nlinarith
    · intro e
      rw [e]

theorem threshold {R : ℝ} (hR : 0 < R) :
    0 < vev R 1 ↔ Real.sqrt 3 / 2 < R := by
  rw [vev, Real.sqrt_pos, sub_pos, shift, div_lt_iff₀ (by positivity),
    div_lt_iff₀ (by norm_num : (0:ℝ) < 2),Real.sqrt_lt' (by positivity)]
  constructor <;> intro h <;> nlinarith

private theorem positive_iff (R m : ℝ) {v : ℝ} (hv : 0 < v) :
    balance R (potential m) (Higgs.neutral v) ↔ v = vev R m := by
  have nz : Higgs.neutral v ≠ 0 := by
    intro e
    have q := congrFun e 1
    simp [Higgs.neutral,hv.ne'] at q
  rw [stationary,or_iff_left nz,line,vev,eq_comm (a := v),Real.sqrt_eq_iff_mul_self_eq_of_pos hv,
    pow_two]

theorem fixed_iff (R : ℝ) {v : ℝ} (hv : 0 < v) :
    balance R BeforeProjection.energy (Higgs.neutral v) ↔ v = vev R 1 := by
  rw [← original,positive_iff R 1 hv]

theorem scaled_value {R : ℝ} (hR : 0 < R) : vev R (1/R^2) = 1/(2*R) := by
  rw [vev, Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity),shift]
  field_simp
  ring

theorem scaled_iff {R v : ℝ} (hR : 0 < R) (hv : 0 < v) :
    balance R (potential (1/R^2)) (Higgs.neutral v) ↔ v = 1/(2*R) := by
  rw [positive_iff R _ hv, scaled_value hR]

/-- The fixed-potential model has exactly one positive stationary radius
above threshold and none below or at it. -/
theorem exists_iff {R : ℝ} (hR : 0 < R) :
    (∃! v : ℝ, 0 < v ∧ balance R BeforeProjection.energy (Higgs.neutral v)) ↔
      Real.sqrt 3 / 2 < R := by
  rw [← threshold hR]
  constructor
  · rintro ⟨v,⟨hv,eq⟩,_⟩
    rwa [← (fixed_iff R hv).mp eq]
  · intro h
    exact ⟨_,⟨h,(fixed_iff R h).mpr rfl⟩,fun _ hv => (fixed_iff R hv.1).mp hv.2⟩

/-- The masses at the minimizing radius, including their vanishing when
the curvature shift dominates the negative quadratic coefficient. -/
theorem masses (R m g g' : ℝ) :
    mW2 (vev R m) g = max (m - shift R) 0 * g^2/4 ∧
    mZ2 (vev R m) g g' = max (m - shift R) 0 * (g^2 + g'^2)/4 := by
  simp only [mW2,mZ2,vev,Real.sq_sqrt',and_self]

/-- At fixed couplings, the large-radius predictions separate the two
prescriptions even though they agree on the original sphere. -/
theorem limits (g g' : ℝ) :
    Tendsto (fun R => vev R 1) atTop (𝓝 1) ∧
    Tendsto (fun R => vev R (1/R^2)) atTop (𝓝 0) ∧
    Tendsto (fun R => mW2 (vev R 1) g) atTop (𝓝 (g^2/4)) ∧
    Tendsto (fun R => mZ2 (vev R 1) g g') atTop (𝓝 ((g^2 + g'^2)/4)) ∧
    Tendsto (fun R => mW2 (vev R (1/R^2)) g) atTop (𝓝 0) ∧
    Tendsto (fun R => mZ2 (vev R (1/R^2)) g g') atTop (𝓝 0) := by
  have decay (c : ℝ) : Tendsto (fun R : ℝ => c/R^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide))
  have fixed : Tendsto (fun R => vev R 1) atTop (𝓝 1) := by
    simpa [vev,shift] using ((tendsto_const_nhds (x := (1:ℝ))).sub (decay (3/4))).sqrt
  have scaled : Tendsto (fun R => vev R (1/R^2)) atTop (𝓝 0) := by
    simpa [vev,shift] using ((decay 1).sub (decay (3/4))).sqrt
  refine ⟨fixed,scaled,?_,?_,?_,?_⟩
  · simpa [mW2] using ((fixed.pow 2).mul_const (g^2)).div_const 4
  · simpa [mZ2] using ((fixed.pow 2).mul_const (g^2 + g'^2)).div_const 4
  · simpa [mW2] using ((scaled.pow 2).mul_const (g^2)).div_const 4
  · simpa [mZ2] using ((scaled.pow 2).mul_const (g^2 + g'^2)).div_const 4

/-- Above threshold the fixed-potential minimum increases strictly toward
one. Each finite radius gives a smaller amplitude than this limit. -/
theorem growth {R S : ℝ} (lo : Real.sqrt 3 / 2 < R) (lt : R < S) :
    0 < vev R 1 ∧ vev R 1 < vev S 1 ∧ vev S 1 < 1 := by
  have r : 0 < R := lt_trans (by positivity) lo
  have s := r.trans lt
  have a := (threshold r).mpr lo
  have b := (threshold s).mpr (lo.trans lt)
  have d : shift S < shift R := by
    unfold shift
    exact div_lt_div_of_pos_left (by norm_num) (by positivity) (by nlinarith)
  have e : 0 < shift S := by unfold shift; positivity
  have u := Real.sq_sqrt (Real.sqrt_pos.mp a).le
  have v := Real.sq_sqrt (Real.sqrt_pos.mp b).le
  unfold vev at *
  exact ⟨a,by nlinarith,by nlinarith⟩

/-- With positive couplings the limiting squared masses for the fixed
potential are strictly positive and distinct. -/
theorem positive_limits {g g' : ℝ} (hg : 0 < g) (hk : 0 < g') :
    0 < g^2/4 ∧ g^2/4 < (g^2 + g'^2)/4 ∧
    Tendsto (fun R => mW2 (vev R 1) g) atTop (𝓝 (g^2/4)) ∧
    Tendsto (fun R => mZ2 (vev R 1) g g') atTop (𝓝 ((g^2 + g'^2)/4)) := by
  obtain ⟨_,_,w,z,_⟩ := limits g g'
  exact ⟨by positivity, by nlinarith, w, z⟩

end
end Physics.MassScale
