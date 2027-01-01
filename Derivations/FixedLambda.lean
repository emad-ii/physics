module

public import Derivations.CurvatureDynamics
public import Derivations.MetricTime
import Batteries.Tactic.OpenPrivate
import all Derivations.PatchConnection
import all Derivations.CurvatureJet
import all Derivations.CurvatureDynamics

@[expose] public section

/-! Let the cosmological constant be an arbitrary function of the event. Two contractions of the
cyclic identity show that Einstein’s equation in vacuum makes it constant. With a source it is
constant exactly when the source is conserved. -/
open private Physics.PatchConnection.ofPatch from Derivations.PatchConnection
open private Physics.CurvatureJet.algebraic_sub Physics.CurvatureJet.algebraic_raw
  Physics.CurvatureJet.algebraic_adjust Physics.CurvatureJet.ricci_raw
  Physics.CurvatureJet.ricci_adjust from Derivations.CurvatureJet
open private Physics.CurvatureDynamics.trace from Derivations.CurvatureDynamics

namespace Physics.FixedLambda
noncomputable section
open Foundation.Root Single ConnectionIdentity CurvatureJet CurvatureTransport CurvatureDynamics
open FieldTheory.Cartan FieldTheory.Cartan.Contractions FieldTheory.Cartan.FieldVacuum
open ExpandingCylinder (divergence)
open Gravity (einsteinTensor)
open scoped Topology
set_option maxHeartbeats 1600000
universe u v

/-- One local geometry with its Levi-Civita connection on a connected domain. The first derivative
of each connection coefficient is differentiable at every event. -/
structure Smooth (v : Patch) : Prop where
  reg : regular v
  levi : Set.EqOn v.Γ (levi v.E) v.U
  limit : ∀ x ∈ v.U, Limit v x
  conn : IsPreconnected v.U

/-- Einstein’s equation with source T and a cosmological function l on the domain of v. -/
def Sourced (v : Patch) (l : Point → ℝ) (T : Point → Idx → Idx → ℝ) : Prop :=
  ∀ x ∈ v.U, ∀ i j, einsteinTensor v 0 x i j + (if i = j then l x else 0) = T x i j

/-- The divergence of Ricci is half the rate of its trace. -/
private theorem contracted (N : Idx → Curvature) (alg : ∀ e, TraceResponse.Algebraic (N e))
    (cyc : ∀ e i j a b, defect N e i j a b = 0) (b : Idx) :
    2 * ∑ e, sign e * curvatureRicci (N e) e b = ∑ a, sign a * curvatureRicci (N b) a a := by
  have key : ∑ e, ∑ a, sign e * sign a * defect N b e a e a = 0 := by simp [cyc]
  have p (e a : Idx) : N e e a a b = - N e a e a b := (alg e).1 e a a b
  have q (e a : Idx) : N a e a b e = - N a e a e b := (alg a).2.1 e a b e
  simp only [defect,p,q,mul_add,Finset.sum_add_distrib] at key
  have x : ∑ e, ∑ a, sign e * sign a * N b e a e a = ∑ a, sign a * curvatureRicci (N b) a a := by
    rw [Finset.sum_comm]
    simp only [curvatureRicci,Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun e _ => ?_
    change _ = sign a * (sign e * _); ring
  have y : ∑ e, ∑ a, sign e * sign a * -N e a e a b = -∑ e, sign e * curvatureRicci (N e) e b := by
    simp only [curvatureRicci,Finset.mul_sum,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun a _ => ?_
    change _ = -(sign e * (sign a * _)); ring
  have z : ∑ e, ∑ a, sign e * sign a * -N a e a e b = -∑ e, sign e * curvatureRicci (N e) e b := by
    rw [Finset.sum_comm]
    simp only [curvatureRicci,Finset.mul_sum,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun a _ => ?_
    change _ = -(sign e * (sign a * _)); ring
  rw [x,y,z] at key
  linarith

private theorem flat {E : Frame} {f : Point → ℝ} {x : Point} (h : ∀ b, along E b f x = 0) :
    fderiv ℝ f x = 0 := by
  have z : (fderiv ℝ f x).comp (E x).toContinuousLinearMap = 0 := by
    apply ContinuousLinearMap.coe_injective
    refine (Pi.basisFun ℝ Idx).ext fun b => ?_
    simpa [Pi.basisFun_apply,along,FieldVacuum.axis] using h b
  ext y
  simpa using congrArg (fun T : Point →L[ℝ] ℝ => T ((E x).symm y)) z

private theorem ricci_diff {v : Patch} (g : regular v) {x : Point} (hx : x ∈ v.U)
    (t : Limit v x) (lev : Set.EqOn v.Γ (levi v.E) v.U) (a b : Idx) :
    DifferentiableAt ℝ (fun y => curvatureRicci (curvature v.E v.Γ y) a b) x :=
  DifferentiableAt.fun_sum fun m _ => (curvature_diff g hx (ofLimit g lev hx t) m a m b).const_mul _

private theorem scalar_diff {v : Patch} (g : regular v) {x : Point} (hx : x ∈ v.U)
    (t : Limit v x) (lev : Set.EqOn v.Γ (levi v.E) v.U) :
    DifferentiableAt ℝ (fun y => (-1/2) * scalarCurvature v y) x :=
  (show DifferentiableAt ℝ (scalarCurvature v) x from
    DifferentiableAt.fun_sum fun a _ => (ricci_diff g hx t lev a a).const_mul _).const_mul _

private theorem split (v : Patch) (i k : Idx) : (fun y => einsteinTensor v 0 y i k) = fun y =>
    (if i = k then (-1/2) * scalarCurvature v y else 0) +
      sign i * curvatureRicci (curvature v.E v.Γ y) i k := by
  funext y
  simp only [einsteinTensor,mixedRicci]
  split <;> ring

private theorem einstein_diff {v : Patch} (g : regular v) {x : Point} (hx : x ∈ v.U)
    (t : Limit v x) (lev : Set.EqOn v.Γ (levi v.E) v.U) (i k : Idx) :
    DifferentiableAt ℝ (fun y => einsteinTensor v 0 y i k) x := by
  rw [split]
  refine DifferentiableAt.fun_add ?_ ((ricci_diff g hx t lev i k).const_mul _)
  by_cases h : i = k
  · simpa only [h,ite_true] using scalar_diff g hx t lev
  · simp only [h,ite_false]; exact differentiableAt_const _

/-- The Einstein tensor has zero covariant divergence before any field equation is imposed. -/
theorem conserved {v : Patch} (g : regular v) (lev : Set.EqOn v.Γ (levi v.E) v.U)
    {x : Point} (hx : x ∈ v.U) (t : Limit v x) (j : Idx) :
    divergence v (einsteinTensor v 0) x j = 0 := by
  have w := ofLimit g lev hx t
  have d := curvature_diff g hx w
  have alg : ∀ᶠ y in 𝓝 x, TraceResponse.Algebraic (curvature v.E v.Γ y) :=
    (show ∀ᶠ y in 𝓝 x, y ∈ v.U from g.1.mem_nhds hx).mono
      fun _ hy => Physics.PatchConnection.ofPatch g lev hy
  have sk (e : Idx) : ∀ i k, v.Γ x e i k = -v.Γ x e k i := g.2.2.1 x hx e
  let ρ : Idx → Idx → Point → ℝ := fun a b y => curvatureRicci (curvature v.E v.Γ y) a b
  have dr (a b : Idx) : DifferentiableAt ℝ (ρ a b) x := ricci_diff g hx t lev a b
  have form (e : Idx) : jet v.E v.Γ x e =
      Physics.CurvatureJet.raw (curvature v.E v.Γ) x (FieldVacuum.axis v.E e x) -
      Physics.CurvatureJet.adjust (curvature v.E v.Γ x) (v.Γ x e) := rfl
  have algJ (e : Idx) : TraceResponse.Algebraic (jet v.E v.Γ x e) := by
    rw [form]
    exact Physics.CurvatureJet.algebraic_sub (Physics.CurvatureJet.algebraic_raw _ alg d)
      (Physics.CurvatureJet.algebraic_adjust alg.self_of_nhds _)
  have ric (e a b : Idx) : curvatureRicci (jet v.E v.Γ x e) a b = along v.E e (ρ a b) x -
      ∑ m, sign m * (v.Γ x e a m * ρ m b x + v.Γ x e b m * ρ a m x) := by
    have sub (A B : Curvature) : curvatureRicci (A-B) a b =
        curvatureRicci A a b - curvatureRicci B a b := by
      simp only [curvatureRicci,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
    rw [form,sub,Physics.CurvatureJet.ricci_raw _ d,Physics.CurvatureJet.ricci_adjust _ (sk e)]
    rfl
  have c := contracted _ algJ (BianchiEvolution.bianchi g lev hx w) j
  have tr : ∑ a, sign a * curvatureRicci (jet v.E v.Γ x j) a a =
      along v.E j (scalarCurvature v) x := (Physics.CurvatureDynamics.trace g hx d j).symm
  rw [tr] at c
  let f : Point → ℝ := fun y => (-1/2) * scalarCurvature v y
  have df : DifferentiableAt ℝ f x := scalar_diff g hx t lev
  have ds : DifferentiableAt ℝ (scalarCurvature v) x :=
    DifferentiableAt.fun_sum fun a _ => (dr a a).const_mul _
  have da : along v.E j f x = (-1/2) * along v.E j (scalarCurvature v) x := by
    simp only [along,f,fderiv_const_mul ds]; rfl
  have eq : einsteinTensor v 0 = fun y i k => (if i = k then f y else 0) + sign i * ρ i k y := by
    funext y i k
    exact congrFun (split v i k) y
  have sh := MetricTime.shift v (fun y i k => sign i * ρ i k y) f x j df
    fun i => (dr i j).const_mul _
  rw [eq,sh,da]
  have b : divergence v (fun y i k => sign i * ρ i k y) x j =
      ∑ e, sign e * curvatureRicci (jet v.E v.Γ x e) e j := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ric,mul_sub,sub_eq_add_neg,Finset.mul_sum,← Finset.sum_neg_distrib]
    congr 1
    · simp only [along,fderiv_const_mul (dr i j)]; rfl
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [sk i k i]; ring
  rw [b]
  linarith

/-- With a differentiable source T, its covariant divergence is the rate of the cosmological
function along the frame. -/
theorem exchange {v : Patch} (s : Smooth v) {l : Point → ℝ} {T : Point → Idx → Idx → ℝ}
    (eq : Sourced v l T) {x : Point} (hx : x ∈ v.U)
    (dT : ∀ i j, DifferentiableAt ℝ (fun y => T y i j) x) (j : Idx) :
    DifferentiableAt ℝ l x ∧ divergence v T x j = along v.E j l x := by
  have near : ∀ᶠ y in 𝓝 x, y ∈ v.U := s.reg.1.mem_nhds hx
  have dG (i k : Idx) := einstein_diff s.reg hx (s.limit x hx) s.levi i k
  have dl : DifferentiableAt ℝ l x := ((dT 0 0).fun_sub (dG 0 0)).congr_of_eventuallyEq
    (near.mono fun y hy => by
      change l y = T y 0 0 - einsteinTensor v 0 y 0 0
      rw [← eq y hy 0 0]; simp)
  refine ⟨dl,?_⟩
  have e (i k : Idx) : (fun y => T y i k) =ᶠ[𝓝 x]
      (fun y => (if i = k then l y else 0) + einsteinTensor v 0 y i k) :=
    near.mono fun y hy => by change T y i k = _; rw [← eq y hy i k,add_comm]
  have sh := MetricTime.shift v (einsteinTensor v 0) l x j dl (fun i => dG i j)
  rw [conserved s.reg s.levi hx (s.limit x hx),add_zero] at sh
  rw [← sh]
  simp only [divergence,along]
  refine Finset.sum_congr rfl fun i _ => ?_
  have at_x (i k : Idx) : T x i k = (if i = k then l x else 0) + einsteinTensor v 0 x i k :=
    (e i k).self_of_nhds
  rw [(e i j).fderiv_eq]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by rw [at_x k j,at_x i k]

/-- The cosmological function is constant exactly when the source is conserved. -/
theorem matter {v : Patch} (s : Smooth v) {l : Point → ℝ} {T : Point → Idx → Idx → ℝ}
    (eq : Sourced v l T) (dT : ∀ x ∈ v.U, ∀ i j, DifferentiableAt ℝ (fun y => T y i j) x) :
    (∃ c, ∀ x ∈ v.U, l x = c) ↔ ∀ x ∈ v.U, ∀ j, divergence v T x j = 0 := by
  constructor
  · rintro ⟨c,h⟩ x hx j
    rw [(exchange s eq hx (dT x hx) j).2]
    have n : l =ᶠ[𝓝 x] fun _ => c := Filter.mem_of_superset (s.reg.1.mem_nhds hx) h
    rw [along,n.fderiv_eq]; simp
  · intro h
    exact s.reg.1.exists_is_const_of_fderiv_eq_zero s.conn
      (fun x hx => (exchange s eq hx (dT x hx) 0).1.differentiableWithinAt)
      (fun x hx => flat fun j => by rw [← (exchange s eq hx (dT x hx) j).2,h x hx j])

/-- If Ricci equals l times the metric, the geometry forces l to be constant on the domain. -/
theorem vacuum {v : Patch} (s : Smooth v) {l : Point → ℝ} (ric : ∀ x ∈ v.U, ∀ i j,
      curvatureRicci (curvature v.E v.Γ x) i j = l x * lorentzMetric i j) :
    ∃ c, ∀ x ∈ v.U, l x = c := by
  refine (matter s (T := fun _ _ _ => 0) (fun x hx i j => ?_) fun _ _ _ _ =>
    differentiableAt_const _).mpr fun x _ j => by simp [divergence,along]
  have m (i j : Idx) : mixedRicci (curvature v.E v.Γ x) i j = if i = j then l x else 0 := by
    rw [mixedRicci,ric x hx,mul_left_comm,lorentz]; simp
  have r : scalarCurvature v x = 4 * l x := by simp [scalarCurvature,m]
  rw [einsteinTensor,m,r]
  split <;> ring

/-- Λ in the table and law of a solution. -/
structure Facts (z : AllScales) : Prop where
  /-- If Ricci is a function l times the metric on a connected local geometry, then l is a constant
  c. The table at H contains the geometry exactly when c = 3H². -/
  constant : ∀ {v : Patch}, Smooth v → ∀ {l : Point → ℝ}, (∀ x ∈ v.U, ∀ i j,
      curvatureRicci (curvature v.E v.Γ x) i j = l x * lorentzMetric i j) →
    ∃ c, (∀ x ∈ v.U, l x = c) ∧ ∀ H, v ∈ (z.1 H).patches ↔ c = 3*H^2
  /-- With a differentiable source T, the function l in Einstein’s equation is constant exactly when
  the covariant divergence of T vanishes. -/
  source : ∀ {v : Patch}, Smooth v → ∀ {l : Point → ℝ} {T : Point → Idx → Idx → ℝ},
    Sourced v l T → (∀ x ∈ v.U, ∀ i j, DifferentiableAt ℝ (fun y => T y i j) x) →
      ((∃ c, ∀ x ∈ v.U, l x = c) ↔ ∀ x ∈ v.U, ∀ j, divergence v T x j = 0)
  /-- For H ≠ 0 a change of the unit of length carries the geometries at H onto those at scale 1,
  where Λ = 3. -/
  unit : ∀ {H : ℝ} (hH : H ≠ 0),
    Scale.move (Units.mk0 H⁻¹ (inv_ne_zero hH)) '' (z.1 H).patches = (z.1 1).patches

theorem fromRun {L : Type u} {G : Type v} {S : Consequence L G}
    {y : (ℝ → Trial) × AllScales} (r : Entailment.run S y) (hz : Consequences y.2) :
    Facts y.2 where
  constant := by
    intro v s l ric
    obtain ⟨c,h⟩ := vacuum s ric
    refine ⟨c,h,fun H => ⟨fun hv => ?_,fun e => ?_⟩⟩
    · obtain ⟨x,hx⟩ := s.reg.2.1
      have q := (ric x hx 1 1).symm.trans (hz.geometry.ricci H v hv x hx 1 1)
      rw [h x hx] at q
      simpa [lorentzMetric,lorentzSign] using q
    · rw [((determination.entailment S).complete y |>.mp r).2]
      refine ⟨s.reg,s.levi,fun x hx i j => ?_⟩
      rw [← FieldVacuum.curvature_congr v.E s.reg.1 s.levi hx,ric x hx,h x hx,tangent_metric,
        neg_mul_neg,e]
  source := matter
  unit := by
    intro H hH
    rw [hz.rescaling.carries]
    simp [hH]

end
end Physics.FixedLambda
