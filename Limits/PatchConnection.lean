module

public import Limits.TraceResponse
public import Derivations.PlaneDuality
import Batteries.Tactic.OpenPrivate
import all Limits.TraceResponse
import all Physics.Cartan.Restrictions

@[expose] public section

/-! The curvature of a regular local geometry with its own metric connection carries an internal
plane and a spacetime plane, and rotating either one into its complement gives the same result
exactly when the trace-free Ricci tensor vanishes. Among these geometries, the duality together with
the scalar curvature 12 H² selects the ones retained at H. When the covariant derivative of the
curvature has zero Ricci tensor, the second Bianchi identity gives the source-free Yang–Mills
equation. -/
open private Physics.TraceResponse.exchange from Limits.TraceResponse
open private FieldTheory.Cartan.RawVacuum.shifted_skew_left FieldTheory.Cartan.RawVacuum.shifted_skew_right from Physics.Cartan.Restrictions

namespace Physics.PatchConnection
noncomputable section
open Foundation.Root Single
open FieldTheory.Cartan FieldTheory.Cartan.Contractions FieldTheory.Cartan.FieldVacuum
open TraceResponse (Algebraic)
universe u v
set_option maxHeartbeats 1600000

abbrev internal := PlaneDuality.internal
abbrev dual := PlaneDuality.dual
abbrev tracePart := PlaneDuality.tracePart

theorem dual_iff {K : Curvature} (h : Algebraic K) :
    internal K = dual K ↔ tracePart K :=
  PlaneDuality.dual_iff h.1 h.2.1 h.2.2.1

private theorem ofPatch {v : Patch} (g : regular v) (e : Set.EqOn v.Γ (levi v.E) v.U)
    {x : Point} (hx : x ∈ v.U) : Algebraic (curvature v.E v.Γ x) := by
  obtain ⟨op,_,lg,frame,dualE⟩ := g
  have h := Physics.TraceResponse.exchange
    (FieldTheory.Cartan.RawVacuum.shifted_skew_left v.E v.Γ op lg hx 0)
    (FieldTheory.Cartan.RawVacuum.shifted_skew_right v.E v.Γ x 0)
    (shifted_bianchi v.E v.Γ op e hx (frame x hx) (dualE x hx) (0^2))
  have e : shifted v.E v.Γ x 0 = curvature v.E v.Γ x := by
    funext a b i j
    simp [shifted,constantCurvature]
  rwa [e] at h

/-- On every local solution of Einstein’s vacuum equations in the table, the curvature of its own
connection is self-dual in this sense at every point. It uses two derivatives of the frame. -/
theorem fromRun {z : AllScales} (geo : GeometryFacts z) {H : ℝ} {v : Patch}
    (hv : v ∈ (z.1 H).patches) {x : Point} (hx : x ∈ v.U) :
    internal (curvature v.E v.Γ x) = dual (curvature v.E v.Γ x) := by
  refine (dual_iff (ofPatch ((geo.fields H v).mp hv).choose (geo.connection H v hv) hx)).mpr fun a b => ?_
  have s := geo.scalar H v hv x hx
  rw [scalarCurvature] at s
  rw [s,geo.ricci H v hv x hx a b]
  ring

/-- The converse. A regular local geometry with its own metric connection belongs to the solution
table at H exactly when that connection has the duality and the scalar curvature is 12 H². The nine
trace-free Einstein equations are the duality. -/
theorem retained_iff {L : Type u} {G : Type v} {S : Consequence L G}
    {y : (ℝ → Trial) × AllScales} (r : Entailment.run S y) (H : ℝ) (v : Patch) :
    v ∈ (y.2.1 H).patches ↔ regular v ∧ Set.EqOn v.Γ (levi v.E) v.U ∧
      ∀ x ∈ v.U, internal (curvature v.E v.Γ x) = dual (curvature v.E v.Γ x) ∧
        scalarCurvature v x = 12 * H^2 := by
  rw [((determination.entailment S).complete y |>.mp r).2]
  have geo : GeometryFacts determinedLaw := (determination.{0,0}.direct.physics _
    ((determination.{0,0}.direct.answer _).mpr rfl)).geometry
  constructor
  · intro hv
    exact ⟨hv.1,hv.2.1,fun x hx => ⟨fromRun geo hv hx,geo.scalar H v hv x hx⟩⟩
  · rintro ⟨g,e,all⟩
    refine ⟨g,e,fun x hx i j => ?_⟩
    have a := ofPatch g e hx
    have t := (dual_iff a).mp (all x hx).1 i j
    have s := (all x hx).2
    rw [scalarCurvature] at s
    rw [← curvature_congr v.E g.1 e hx,t,s,tangent_metric,neg_mul_neg]
    ring

/-- Differentiate once more. N e stands for the covariant derivative of the
curvature along e, and `cyclic` is the second Bianchi identity. When the Ricci
tensor stays constant the connection has no Yang–Mills source. -/
theorem no_source (N : Idx → Curvature) (right : ∀ e, SkewRight (N e))
    (pair : ∀ e a b i j, N e a b i j = N e i j a b)
    (cyclic : ∀ e i j a b, N e a b i j + N i a b j e + N j a b e i = 0)
    (ricci : ∀ e a b, curvatureRicci (N e) a b = 0) (a b j : Idx) :
    ∑ e, sign e * N e a b e j = 0 := by
  have h (e : Idx) : N e a b e j = -(N a e j b e) - N b e j e a := by
    rw [pair]; linear_combination cyclic e a b e j
  have p := ricci a j b
  have q := ricci b j a
  unfold curvatureRicci at p q
  simp only [h]
  have s1 (e : Idx) : N a e j b e = -N a e j e b := right a e j b e
  simp only [s1,mul_sub,neg_neg,Finset.sum_sub_distrib]
  exact (congrArg₂ (· - ·) p q).trans (sub_zero 0)

end
end Physics.PatchConnection
