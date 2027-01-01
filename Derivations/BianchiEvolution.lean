module

public import Derivations.ConnectionIdentity
public import Derivations.CurvatureJet
public import Derivations.CurvatureTransport

@[expose] public section

/-! For a twice differentiable connection on a moving vacuum frame, the differential
Bianchi identity and the derivative of the Ricci equation determine curvature evolution. -/
namespace Physics.BianchiEvolution
noncomputable section
open Single ConnectionIdentity CurvatureJet CurvatureTransport
open FieldTheory.Cartan FieldTheory.Cartan.Contractions FieldTheory.Cartan.FieldVacuum
set_option maxHeartbeats 1200000

/-- Passing from exterior to tensor covariant derivatives. Torsion vanishes
because the connection is the one computed from the frame. -/
theorem bianchi {v : Patch} (g : regular v) (e : Set.EqOn v.Γ (levi v.E) v.U)
    {x : Point} (hx : x ∈ v.U) (t : Twice v.Γ x) (i j k a b : Idx) :
    defect (jet v.E v.Γ x) i j k a b = 0 := by
  have h := congrArg (fun M : Mat4 => sign a * M a b) (exterior g hx t i j k)
  simp only [Matrix.add_apply,Matrix.zero_apply,mul_zero,mul_add,lowered g hx e] at h
  unfold defect jet
  rw [← h]
  simp only [sub_eq_add_neg,← Finset.sum_neg_distrib]
  have regroup (x y z u v w : ℝ) :
      x + u + (y + v) + (z + w) = (x+y+z) + (u+v+w) := by ring
  rw [regroup,regroup]
  congr 1
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  rw [curvature_right v.E v.Γ x a b m k,curvature_right v.E v.Γ x a b m i,
    curvature_right v.E v.Γ x a b m j]
  ring

variable {z : AllScales} {H : ℝ} {v w : Patch} {x y : Point}

structure Vacuum (N : Idx → Curvature) : Prop where
  algebraic : ∀ e, TraceResponse.Algebraic (N e)
  ricci : ∀ e a b, curvatureRicci (N e) a b = 0
  cyclic : ∀ e i j a b, defect N e i j a b = 0

theorem fromRun (geo : GeometryFacts z) (hv : v ∈ (z.1 H).patches) (hx : x ∈ v.U)
    (t : Twice v.Γ x) : Vacuum (jet v.E v.Γ x) := by
  have g := ((geo.fields H v).mp hv).choose
  have f := CurvatureJet.fromRun geo hv hx (curvature_diff g hx t)
  exact ⟨fun e => (f e).1,fun e => (f e).2,bianchi g (geo.connection H v hv) hx t⟩

theorem no_source (geo : GeometryFacts z) (hv : v ∈ (z.1 H).patches) (hx : x ∈ v.U)
    (t : Twice v.Γ x) (a b j : Idx) :
    ∑ e, sign e * jet v.E v.Γ x e a b e j = 0 := by
  have h := fromRun geo hv hx t
  exact PatchConnection.no_source _ (fun e => (h.algebraic e).2.1)
    (fun e => (h.algebraic e).2.2.1) h.cyclic h.ricci a b j

theorem rates (geo : GeometryFacts z) (hv : v ∈ (z.1 H).patches) (hx : x ∈ v.U)
    (t : Twice v.Γ x) (i j : Idx) (hi : i ≠ 0) (hj : j ≠ 0) :
    let N := jet v.E v.Γ x
    (∀ a b, N 0 a b i j = curl N a b i j) ∧
      N 0 0 i 0 j = ∑ s : Fin 3, curl N s.succ i s.succ j := by
  have h := fromRun geo hv hx t
  exact CurvatureTransport.vacuum _ h.cyclic (fun a b _ _ => h.ricci 0 a b) i j hi hj

theorem determined {H' : ℝ} (geo : GeometryFacts z) (hv : v ∈ (z.1 H).patches)
    (hw : w ∈ (z.1 H').patches) (hx : x ∈ v.U) (hy : y ∈ w.U)
    (t : Twice v.Γ x) (u : Twice w.Γ y)
    (space : ∀ i : Idx, i ≠ 0 → jet v.E v.Γ x i = jet w.E w.Γ y i) :
    jet v.E v.Γ x 0 = jet w.E w.Γ y 0 := by
  have h := fromRun geo hv hx t
  have f := fromRun geo hw hy u
  exact CurvatureTransport.unique (h.algebraic 0) (f.algebraic 0) space
    (fun i j _ _ a b => by rw [h.cyclic,f.cyclic]) (fun i j _ _ => by rw [h.ricci,f.ricci])

end
end Physics.BianchiEvolution
