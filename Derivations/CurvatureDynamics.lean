module

public import Derivations.ModeReading
public import Derivations.HiddenConnection
public import Derivations.TidalObservers
public import Derivations.Polarization
public import Derivations.WaveSymbol
import Batteries.Tactic.OpenPrivate
import all Derivations.PatchConnection
import all Derivations.CurvatureJet
import all Derivations.HiddenConnection

@[expose] public section

/-! Reconstruct curvature and its evolution in the same frame at the same event. First establish
the identities for a regular geometry, then specialize to the local solutions of Einstein’s vacuum
equations. -/
open private Physics.PatchConnection.ofPatch from Derivations.PatchConnection
open private Physics.CurvatureJet.algebraic_sub Physics.CurvatureJet.algebraic_raw
  Physics.CurvatureJet.algebraic_adjust Physics.CurvatureJet.ricci_raw Physics.CurvatureJet.ricci_adjust
  from Derivations.CurvatureJet
open private Physics.HiddenConnection.trace_act from Derivations.HiddenConnection

namespace Physics.CurvatureDynamics
noncomputable section
open Foundation.Root Single TraceResponse CurvatureJet HiddenTransport
open FieldTheory.Cartan FieldTheory.Cartan.Contractions FieldTheory.Cartan.FieldVacuum
open scoped Topology Matrix
set_option maxHeartbeats 1400000
universe u v

def Limit (p : Patch) (x : Point) :=
  ∀ i a b, DifferentiableAt ℝ (fderiv ℝ (fun y => p.Γ y i a b)) x

private theorem trace {v : Patch} (g : regular v) {x : Point} (hx : x ∈ v.U)
    (d : ∀ a b i j, DifferentiableAt ℝ (fun y => curvature v.E v.Γ y a b i j) x)
    (e : Idx) :
    along v.E e (scalarCurvature v) x = tr (curvatureRicci (jet v.E v.Γ x e)) := by
  have sk := g.2.2.1 x hx e
  let R := curvature v.E v.Γ
  let V := axis v.E e x
  have t : curvatureRicci (jet v.E v.Γ x e) =
      curvatureRicci (Physics.CurvatureJet.raw R x V) -
      Physics.HiddenConnection.act (v.Γ x e) (curvatureRicci (R x)) := by
    funext a b
    change curvatureRicci (Physics.CurvatureJet.raw R x V -
      Physics.CurvatureJet.adjust (R x) (v.Γ x e)) a b = _ - _
    rw [Physics.HiddenConnection.act,← Physics.CurvatureJet.ricci_adjust (R x) sk]
    simp only [curvatureRicci,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
  have diff (a : Idx) : DifferentiableAt ℝ (fun y => curvatureRicci (R y) a a) x :=
    DifferentiableAt.fun_sum fun m _ => (d m a m a).const_mul _
  have sub (A B : Tensor) : tr (A-B) = tr A - tr B := by
    simp only [tr,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
  rw [t,sub,Physics.HiddenConnection.trace_act sk,sub_zero]
  change fderiv ℝ (fun y => ∑ a, sign a * curvatureRicci (R y) a a) x V = _
  rw [fderiv_fun_sum (A := fun a y => sign a * curvatureRicci (R y) a a)
    (fun a _ => (diff a).const_mul _),sum_apply]
  apply Finset.sum_congr rfl
  intro a _
  rw [fderiv_const_mul (diff a),Physics.CurvatureJet.ricci_raw V d]
  rfl

/-- The time derivatives of the matrix and the scalar on a regular geometry with its Levi-Civita
connection, before imposing a field equation. -/
def Equations (v : Patch) (x : Point) : Prop :=
  let N := jet v.E v.Γ x
  let D := HiddenConnection.covariant v.E v.Γ x 0
  (∀ i j : Fin 3, 4*(D i j).im = Stress.cross (mixed N) i j) ∧
  (∀ i j : Fin 3, N 0 0 i.succ 0 j.succ = spatial N i j -
      (if i = j then total N/2 else 0) - 4*(D i j).re) ∧
  along v.E 0 (scalarCurvature v) x = 2*total N + 8*D.trace.re

theorem before {v : Patch} (g : regular v) (l : Set.EqOn v.Γ (levi v.E) v.U)
    {x : Point} (hx : x ∈ v.U) (t : Limit v x) : Equations v x := by
  have w := ConnectionIdentity.ofLimit g l hx t
  have d := ConnectionIdentity.curvature_diff g hx w
  have b := BianchiEvolution.bianchi g l hx w
  have alg : ∀ᶠ y in 𝓝 x, Algebraic (curvature v.E v.Γ y) :=
    Filter.mem_of_superset (g.1.mem_nhds hx) (fun _ hy => Physics.PatchConnection.ofPatch g l hy)
  have r : Algebraic (jet v.E v.Γ x 0) :=
    Physics.CurvatureJet.algebraic_sub
      (Physics.CurvatureJet.algebraic_raw (axis v.E 0 x) alg d)
      (Physics.CurvatureJet.algebraic_adjust alg.self_of_nhds (v.Γ x 0))
  unfold Equations
  dsimp only
  rw [HiddenConnection.derivative g l hx d,trace g hx d]
  exact ⟨fun i j => (components r b i j).2,tides r b,(scalar r b).1⟩

/-- Project the vacuum result to the same hidden coordinates. -/
theorem after {z : AllScales} (geo : GeometryFacts z) {H : ℝ} {v : Patch}
    (hv : v ∈ (z.1 H).patches) {x : Point} (hx : x ∈ v.U) (t : Limit v x) :
    BianchiEvolution.Vacuum (jet v.E v.Γ x) ∧
    (∀ e, HiddenConnection.covariant v.E v.Γ x e = 0) ∧
    total (jet v.E v.Γ x) = 0 := by
  have g := ((geo.fields H v).mp hv).choose
  have l := geo.connection H v hv
  have w := ConnectionIdentity.ofLimit g l hx t
  have b := BianchiEvolution.fromRun geo hv hx w
  refine ⟨b,fun e => ?_,?_⟩
  · rw [HiddenConnection.derivative g l hx (ConnectionIdentity.curvature_diff g hx w),silent b]
  · rw [(contractions (b.algebraic 0) b.cyclic).1]
    simp [tr,b.ricci]


/-- Only the three spatial rows are scanned. Their ten scalar entries
each suffice to recover the whole first covariant derivative, time included.
The thirty entries can be redundant. -/
theorem spatial_scan {N M : Jet} (a : BianchiEvolution.Vacuum N)
    (b : BianchiEvolution.Vacuum M) {s : ℝ} (hs : s ≠ 0) :
    (∀ i : Idx, i ≠ 0 → TidalObservers.finite (N i) s = TidalObservers.finite (M i) s) ↔
      N = M := by
  constructor
  · intro h
    have eq (i : Idx) (hi : i ≠ 0) : N i = M i :=
      (TidalObservers.single (a.algebraic i) (b.algebraic i)
        (by funext j k; rw [a.ricci,b.ricci]) hs).mp (h i hi)
    funext i
    by_cases hi : i = 0
    · subst i
      exact CurvatureTransport.unique (a.algebraic 0) (b.algebraic 0) eq
        (fun i j _ _ m n => by rw [a.cyclic,b.cyclic]) (fun i j _ _ => by rw [a.ricci,b.ricci])
    exact eq i hi
  rintro rfl _ _
  rfl

structure Facts (z : AllScales) : Prop where
  scan : ∀ {H : ℝ} {v w : Patch}, v ∈ (z.1 H).patches → w ∈ (z.1 H).patches →
    ∀ {x y : Point}, x ∈ v.U → y ∈ w.U → ∀ {s : ℝ}, s ≠ 0 →
      (TidalObservers.finite (curvature v.E v.Γ x) s =
        TidalObservers.finite (curvature w.E w.Γ y) s ↔
        curvature v.E v.Γ x = curvature w.E w.Γ y)
  general : ∀ {v : Patch}, regular v → Set.EqOn v.Γ (levi v.E) v.U →
    ∀ {x : Point}, x ∈ v.U → Limit v x → Equations v x
  retained : ∀ {H : ℝ} {v : Patch}, v ∈ (z.1 H).patches →
    ∀ {x : Point}, x ∈ v.U → Limit v x →
    BianchiEvolution.Vacuum (jet v.E v.Γ x) ∧
    (∀ e, HiddenConnection.covariant v.E v.Γ x e = 0) ∧ total (jet v.E v.Γ x) = 0
  event : ∀ {w : Point}, w ≠ 0 →
    ((∃ K, CurvatureTransport.Mode w K ∧ K ≠ 0) ↔
      (EightEvent.tangent (w 0) (w 1) (w 2) (w 3)).det = 0)
  modes : ∀ {w : Point}, w ≠ 0 →
    ((∃ K, CurvatureTransport.Mode w K ∧ K ≠ 0) ↔ CurvatureTransport.normSq w = 0) ∧
    (CurvatureTransport.normSq w = 0 →
      Module.finrank ℝ (LinearMap.range (Polarization.synthesis w)) = 2)
  realization : ∀ K N : Curvature,
    CurvatureTransport.Mode WaveSymbol.cov K ∧ CurvatureTransport.Mode WaveSymbol.cov N ↔
    ∃ f : VacuumWave.Pulse, VacuumWave.patch f ∈ (z.1 0).patches ∧
      (VacuumWave.patch f).E 0 = ContinuousLinearEquiv.refl ℝ Point ∧
      (VacuumWave.patch f).Γ 0 = 0 ∧
      curvature (VacuumWave.patch f).E (VacuumWave.patch f).Γ 0 = K ∧
      ∀ e, jet (VacuumWave.patch f).E (VacuumWave.patch f).Γ 0 e = WaveSymbol.cov e • N
  incoming : ∃ v ∈ (z.1 0).patches, ∃ q ∈ (z.1 0).patches,
    v.U = Set.univ ∧ q.U = Set.univ ∧
    (∀ p, VacuumWave.phase p ≤ 0 → v.E p = q.E p ∧ v.Γ p = q.Γ p ∧
      curvature v.E v.Γ p = curvature q.E q.Γ p) ∧
    (∀ t, v.E (VacuumWave.line t) = q.E (VacuumWave.line t) ∧
      v.Γ (VacuumWave.line t) = q.Γ (VacuumWave.line t)) ∧
    (∀ t, 0 < t → curvature v.E v.Γ (VacuumWave.line t) 0 1 0 1 ≠
      curvature q.E q.Γ (VacuumWave.line t) 0 1 0 1)

theorem together {L : Type u} {G : Type v} {S : Consequence L G}
    {y : (ℝ → Trial) × AllScales} (r : Entailment.run S y) (geo : GeometryFacts y.2) :
    Facts y.2 where
  scan := TidalObservers.retained geo
  general := before
  retained := after geo
  event := ModeReading.event
  modes := fun n => ⟨Polarization.characteristic n,fun h => (Polarization.dimension h n).2⟩
  realization := WaveSymbol.range r
  incoming := VacuumWave.branching r

end
end Physics.CurvatureDynamics
