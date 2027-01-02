module

public import Limits.CurvedField
public import Limits.Gravity

@[expose] public section

/-! A change of units. Only κH² is left, and it is the horizon's entropy. -/

namespace Physics.Units
noncomputable section
open FieldTheory.Cartan FieldTheory.Cartan.Contractions FieldTheory.Cartan.FieldVacuum
open FieldTheory.Projections (contorsion)
open Single (Patch)
open CurvedField

/-- The same spacetime measured in units smaller by the factor c. -/
def finer (v : Patch) (c : ℝ) (hc : 0 < c) : Patch :=
  ⟨stretched v.E (fun _ => c) fun _ => hc, levi (stretched v.E (fun _ => c) fun _ => hc), v.U⟩
variable {v : Patch} {c : ℝ} (hc : 0 < c)

theorem axis_finer (i : Idx) (x : Point) : axis (finer v c hc).E i x = c • axis v.E i x := rfl

theorem bracket_finer {x : Point} (e : ∀ i, DifferentiableAt ℝ (axis v.E i) x) (i j a : Idx) :
    bracket (finer v c hc).E x i j a = c * bracket v.E x i j a := by
  have h := bracket_stretched (w := fun _ => c) (fun _ => hc) e (differentiableAt_const c) i j a
  have z : fderiv ℝ (fun _ : Point => c) x = 0 := fderiv_const_apply c
  rw [z] at h
  refine h.trans ?_
  simp

theorem connection_finer {x : Point} (m : v.Γ x = levi v.E x) (e : ∀ i, DifferentiableAt ℝ (axis v.E i) x) (i j k : Idx) :
    (finer v c hc).Γ x i j k = c * v.Γ x i j k := by
  rw [m]
  change contorsion (bracket (finer v c hc).E x) i j k = c * contorsion (bracket v.E x) i j k
  unfold contorsion
  simp only [bracket_finer hc e]; ring

/-- Curvature counts inverse area. -/
theorem curvature_finer (op : IsOpen v.U) (metric : ∀ x ∈ v.U, v.Γ x = levi v.E x)
    (smooth : ∀ x ∈ v.U, ∀ i, DifferentiableAt ℝ (axis v.E i) x) {x : Point} (hx : x ∈ v.U) (a b i j : Idx) :
    curvature (finer v c hc).E (finer v c hc).Γ x a b i j = c^2 * curvature v.E v.Γ x a b i j := by
  have d (i j k l : Idx) : along (finer v c hc).E l (fun y => (finer v c hc).Γ y i j k) x = c^2 * along v.E l (fun y => v.Γ y i j k) x := by
    have e : (fun y => (finer v c hc).Γ y i j k) =ᶠ[nhds x] c • fun y => v.Γ y i j k := by
      filter_upwards [op.mem_nhds hx] with y hy using connection_finer hc (metric y hy) (smooth y hy) i j k
    unfold along
    rw [e.fderiv_eq, fderiv_const_smul_field, axis_finer, map_smul]
    change c * (c * fderiv ℝ (fun y => v.Γ y i j k) x (axis v.E l x)) = c^2 * fderiv ℝ (fun y => v.Γ y i j k) x (axis v.E l x)
    ring
  unfold curvature
  simp only [d, connection_finer hc (metric x hx) (smooth x hx), bracket_finer hc (smooth x hx)]
  rw [mul_add, mul_sub, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem einstein_finer (op : IsOpen v.U) (metric : ∀ x ∈ v.U, v.Γ x = levi v.E x)
    (smooth : ∀ x ∈ v.U, ∀ i, DifferentiableAt ℝ (axis v.E i) x) {x : Point} (hx : x ∈ v.U) (H : ℝ) (i j : Idx) :
    Gravity.einsteinTensor (finer v c hc) (c*H) x i j = c^2 * Gravity.einsteinTensor v H x i j := by
  have r (i j) : mixedRicci (curvature (finer v c hc).E (finer v c hc).Γ x) i j = c^2 * mixedRicci (curvature v.E v.Γ x) i j := by
    unfold mixedRicci curvatureRicci
    simp only [curvature_finer hc op metric smooth hx, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have s : scalarCurvature (finer v c hc) x = c^2 * scalarCurvature v x := by
    unfold scalarCurvature
    simp only [r, Finset.mul_sum]
  unfold Gravity.einsteinTensor
  rw [r, s]
  split_ifs <;> ring

/-- Gravity with any source, before and after the change of units: H counts inverse length, the coupling counts area,
and the source counts energy per volume. -/
theorem gravity_finer (op : IsOpen v.U) (metric : ∀ x ∈ v.U, v.Γ x = levi v.E x)
    (smooth : ∀ x ∈ v.U, ∀ i, DifferentiableAt ℝ (axis v.E i) x) (H κ : ℝ) (T : Point → Idx → Idx → ℝ) :
    (∀ x ∈ v.U, ∀ i j, Gravity.einsteinTensor v H x i j = κ * T x i j) ↔
      ∀ x ∈ v.U, ∀ i j, Gravity.einsteinTensor (finer v c hc) (c*H) x i j = κ/c^2 * (c^4 * T x i j) := by
  have c2 : c^2 ≠ 0 := (pow_pos hc 2).ne'
  have e (t : ℝ) : κ/c^2 * (c^4 * t) = c^2 * (κ * t) := by field_simp
  refine forall₂_congr fun x hx => forall₂_congr fun i j => ?_
  rw [einstein_finer hc op metric smooth hx, e, mul_right_inj' c2]

/-- Only the number κH² is left: two values of the scale and the coupling with the same κH² describe the same
spacetimes and the same fields in different units. -/
theorem one_number {H κ H' κ' : ℝ} (hH : 0 < H) (hH' : 0 < H') (same : κ*H^2 = κ'*H'^2) : ∃ c, ∃ hc : 0 < c, c*H = H' ∧
    ∀ v : Patch, IsOpen v.U → (∀ x ∈ v.U, v.Γ x = levi v.E x) → (∀ x ∈ v.U, ∀ i, DifferentiableAt ℝ (axis v.E i) x) →
      (∀ T : Point → Idx → Idx → ℝ, (∀ x ∈ v.U, ∀ i j, Gravity.einsteinTensor v H x i j = κ * T x i j) ↔
        ∀ x ∈ v.U, ∀ i j, Gravity.einsteinTensor (finer v c hc) H' x i j = κ' * (c^4 * T x i j)) ∧
      ∀ ψ, Solves v ψ → Solves (finer v c hc) fun p => ((c ^ (3/2 : ℝ) : ℝ) : ℂ) • ψ p := by
  have hc : 0 < H'/H := div_pos hH' hH
  have e : H'/H*H = H' := div_mul_cancel₀ _ hH.ne'
  refine ⟨H'/H, hc, e, fun v op m s => ⟨fun T => ?_, fun ψ h => CurvedField.conformal m s (fun _ => hc) (fun _ _ => differentiableAt_const _) h⟩⟩
  have k : κ/(H'/H)^2 = κ' := by field_simp; linear_combination same
  rw [gravity_finer hc op m s H κ T, e, k]

/-- With the coupling 2π/η fixed by the horizon's heat, that number is the horizon's total entropy N: κH² = 8π²/N. -/
theorem entropy {H η : ℝ} (hH : 0 < H) (hη : 0 < η) : 2*Real.pi/η * H^2 = 8*Real.pi^2/(η * Gravity.area (1/H)) := by
  have := Real.pi_pos
  unfold Gravity.area
  field_simp; ring

/-- Each amount of horizon entropy belongs to exactly one scale of the law, as each mass belongs to one black hole. -/
theorem size {G N : ℝ} (hG : 0 < G) (hN : 0 < N) : ∃! H : ℝ, 0 < H ∧ Gravity.area (1/H)/(4*G) = N := by
  have hp := Real.pi_pos
  have e {H : ℝ} (h : 0 < H) : Gravity.area (1/H)/(4*G) = N ↔ H^2 = Real.pi/(G*N) := by
    unfold Gravity.area
    rw [div_eq_iff (by positivity), eq_div_iff (by positivity)]
    constructor <;> intro k
    · field_simp at k; linarith
    · field_simp; linarith
  have q : 0 < Real.pi/(G*N) := by positivity
  refine ⟨Real.sqrt (Real.pi/(G*N)), ⟨Real.sqrt_pos.mpr q, (e (Real.sqrt_pos.mpr q)).mpr (Real.sq_sqrt q.le)⟩, fun K ⟨k, h⟩ => ?_⟩
  rw [← (e k).mp h, Real.sqrt_sq k.le]

end
end Physics.Units
