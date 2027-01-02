module

public import Limits.ChargedBalance

@[expose] public section

namespace Physics.HorizonPair
noncomputable section
open Gravity Limits.Spherical
open scoped Real Topology
open Filter
set_option maxHeartbeats 1500000
variable {H M q a b r : ℝ}

open FieldTheory.Cartan FieldTheory.Cartan.Contractions
open FieldTheory.Cartan.FieldVacuum (curvature Point)
open FieldTheory.Cartan.RawRestrictions FieldTheory.Cartan.FourDimensions
open FieldTheory.Cartan.ProperEquivariance
open Single (Patch)

theorem radial_continuous (t : ℝ) (ht : 0 < t) : ContinuousAt (radial H M q) t := by
  unfold radial f
  fun_prop (disch := positivity)

/-- Endpoint hypotheses refer to the measured coefficient from within
the chart. They do not assume a value of the mass, charge or slope. -/
theorem extend (ha : 0 < a) (ab : a < b) {F : ℝ → ℝ}
    (inside : ∀ r ∈ Set.Ioo a b, 0 < F r)
    (lo : Tendsto F (𝓝[>] a) (𝓝 0)) (hi : Tendsto F (𝓝[<] b) (𝓝 0))
    (eq : Set.EqOn F (radial H M q) (Set.Ioo a b)) : Region H M q a b := by
  have l : Tendsto (radial H M q) (𝓝[>] a) (𝓝 0) :=
    lo.congr' (by filter_upwards [Ioo_mem_nhdsGT ab] with x hx; exact eq hx)
  have u : Tendsto (radial H M q) (𝓝[<] b) (𝓝 0) :=
    hi.congr' (by filter_upwards [Ioo_mem_nhdsLT ab] with x hx; exact eq hx)
  have z : Roots H M q a b :=
    ⟨ha,ab,tendsto_nhds_unique (radial_continuous a ha).continuousWithinAt l,
      tendsto_nhds_unique (radial_continuous b (ha.trans ab)).continuousWithinAt u⟩
  exact ⟨z,fun t h => (eq h) ▸ inside t h⟩

/-- The existing Gauss comparison and angularly symmetric Einstein response
give the coefficient on the open interval. With zero endpoint limits the
temperature comparison now follows for the very same integration constants. -/
theorem from_electrovac {B : RawBiv} {V : RawVec} (ad : Admissible H B V)
    {v : Patch} (reg : Single.regular v) (T : Point → Idx → Idx → ℝ)
    (response : ∀ x ∈ v.U, originalVolumes B V (FieldVacuum.torsion v.E v.Γ x)
      (curvature v.E v.Γ x) = (0,fun s i => gain V * T x s i))
    (ha : 0 < a) (ab : a < b) (p : ℝ → Point) (A F δ E : ℝ → ℝ)
    (chart : ∀ r ∈ Set.Ioo a b, p r ∈ v.U ∧ 0 < r ∧ 0 < F r)
    (df : DifferentiableOn ℝ F (Set.Ioo a b)) (dδ : DifferentiableOn ℝ δ (Set.Ioo a b))
    (shape : ∀ r ∈ Set.Ioo a b, curvature v.E v.Γ (p r) =
      staticShape (A r) r (F r) (deriv F r) (deriv δ r))
    (dE : DifferentiableOn ℝ E (Set.Ioo a b))
    (gauss : ∀ r ∈ Set.Ioo a b, r*deriv E r + 2*E r = 0)
    (stress : ∀ r ∈ Set.Ioo a b, T (p r) 0 0 = -(E r)^2 ∧ T (p r) 1 1 = -(E r)^2)
    (lo : Tendsto F (𝓝[>] a) (𝓝 0)) (hi : Tendsto F (𝓝[<] b) (𝓝 0)) :
    ∃ q M c : ℝ, (∀ r ∈ Set.Ioo a b, E r = q/r^2 ∧
        F r = radial H M q r ∧ δ r = c) ∧
      Region H M q a b ∧
      HasDerivAt (radial H M q) (slope H q a) a ∧
      HasDerivAt (radial H M q) (slope H q b) b ∧
      (reading H q a = reading H q b ↔ M = |q|) := by
  obtain ⟨q,M,c,h⟩ := Gravity.electrovac ad reg T response isOpen_Ioo isPreconnected_Ioo
    p A F δ E chart df dδ shape dE gauss stress
  have eq : Set.EqOn F (radial H M q) (Set.Ioo a b) := fun r hr => (h r hr).2.1
  have z := extend ha ab (fun r hr => (chart r hr).2.2) lo hi eq
  exact ⟨q,M,c,h,z,rate ha z.first,rate z.hb z.last,z.order.2.1⟩

end
end Physics.HorizonPair
