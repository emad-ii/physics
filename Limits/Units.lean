module

public import Limits.CurvedField
public import Limits.Gravity

@[expose] public section

/-! # Changes of units for sourced gravity and the massless field

The dimensionless combination κH² is inversely proportional to the area contribution
to horizon entropy for κ = 8πG. -/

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

/-- A scale change by c gives the coupling weight −2 and the stress weight 4. -/
theorem gravity_finer (op : IsOpen v.U) (metric : ∀ x ∈ v.U, v.Γ x = levi v.E x)
    (smooth : ∀ x ∈ v.U, ∀ i, DifferentiableAt ℝ (axis v.E i) x) (H κ : ℝ) (T : Point → Idx → Idx → ℝ) :
    (∀ x ∈ v.U, ∀ i j, Gravity.einsteinTensor v H x i j = κ * T x i j) ↔
      ∀ x ∈ v.U, ∀ i j, Gravity.einsteinTensor (finer v c hc) (c*H) x i j = κ/c^2 * (c^4 * T x i j) := by
  have c2 : c^2 ≠ 0 := (pow_pos hc 2).ne'
  have e (t : ℝ) : κ/c^2 * (c^4 * t) = c^2 * (κ * t) := by field_simp
  refine forall₂_congr fun x hx => forall₂_congr fun i j => ?_
  rw [einstein_finer hc op metric smooth hx, e, mul_right_inj' c2]

/-- The field transport is reversible, including the factor on the two components. -/
theorem field_finer (metric : ∀ x ∈ v.U, v.Γ x = levi v.E x)
    (smooth : ∀ x ∈ v.U, ∀ i, DifferentiableAt ℝ (axis v.E i) x) (ψ : Point → Fin 2 → ℂ) :
    Solves v ψ ↔ Solves (finer v c hc) (fun p => ((c ^ (3/2 : ℝ) : ℝ) : ℂ) • ψ p) := by
  refine ⟨CurvedField.conformal metric smooth (fun _ => hc) (fun _ _ => differentiableAt_const _),?_⟩
  intro u
  have back := inv_pos.mpr hc
  have sm (x) (hx : x ∈ v.U) (i) : DifferentiableAt ℝ (axis (finer v c hc).E i) x :=
    (smooth x hx i).const_smul c
  have k := CurvedField.conformal (v := finer v c hc) (fun _ _ => rfl) sm (fun _ => back)
    (fun _ _ => differentiableAt_const _) u
  have frame : stretched (finer v c hc).E (fun _ => c⁻¹) (fun _ => back) = v.E := by
    funext p
    apply ContinuousLinearEquiv.ext
    funext z
    exact inv_smul_smul₀ hc.ne' (v.E p z)
  have fields : (fun p => ((c⁻¹ ^ (3/2 : ℝ) : ℝ) : ℂ) •
      (((c ^ (3/2 : ℝ) : ℝ) : ℂ) • ψ p)) = ψ := by
    funext p
    rw [Real.inv_rpow hc.le,Complex.ofReal_inv]
    exact inv_smul_smul₀ (by exact_mod_cast (Real.rpow_pos_of_pos hc (3/2:ℝ)).ne') _
  rw [frame,fields] at k
  intro x hx
  have f := k x hx
  simpa only [metric x hx] using f

/-- The two sourced residuals have the same scaling for every stress, including
    away from solutions, precisely when the dimensionless coupling is preserved. -/
theorem residual_iff {H κ κ' : ℝ} (hH : 0 < H) (op : IsOpen v.U)
    (metric : ∀ x ∈ v.U, v.Γ x = levi v.E x)
    (smooth : ∀ x ∈ v.U, ∀ i, DifferentiableAt ℝ (axis v.E i) x)
    {x : Point} (hx : x ∈ v.U) :
    (∀ i j (s : ℝ), Gravity.einsteinTensor (finer v c hc) (c*H) x i j - κ'*(c^4*s) =
      c^2 * (Gravity.einsteinTensor v H x i j - κ*s)) ↔ κ*H^2 = κ'*(c*H)^2 := by
  simp_rw [einstein_finer hc op metric smooth hx]
  constructor
  · intro u
    have t : κ = κ'*c^2 := by
      apply mul_left_cancel₀ (pow_pos hc 2).ne'
      linear_combination u 0 0 1
    rw [t]
    ring
  · intro h i j s
    rw [mul_pow, ← mul_assoc] at h
    rw [mul_right_cancel₀ (pow_pos hH 2).ne' h]
    ring

/-- Equal κH² gives a reversible change of scale for both equations. -/
theorem one_number {H κ H' κ' : ℝ} (hH : 0 < H) (hH' : 0 < H') (same : κ*H^2 = κ'*H'^2) : ∃ c, ∃ hc : 0 < c, c*H = H' ∧
    ∀ v : Patch, IsOpen v.U → (∀ x ∈ v.U, v.Γ x = levi v.E x) → (∀ x ∈ v.U, ∀ i, DifferentiableAt ℝ (axis v.E i) x) →
      (∀ T : Point → Idx → Idx → ℝ, (∀ x ∈ v.U, ∀ i j, Gravity.einsteinTensor v H x i j = κ * T x i j) ↔
        ∀ x ∈ v.U, ∀ i j, Gravity.einsteinTensor (finer v c hc) H' x i j = κ' * (c^4 * T x i j)) ∧
      ∀ ψ, Solves v ψ ↔ Solves (finer v c hc) fun p => ((c ^ (3/2 : ℝ) : ℝ) : ℂ) • ψ p := by
  have hc : 0 < H'/H := div_pos hH' hH
  have e : H'/H*H = H' := div_mul_cancel₀ _ hH.ne'
  refine ⟨H'/H, hc, e, fun v op m s => ⟨fun T => ?_, field_finer hc m s⟩⟩
  have k : κ/(H'/H)^2 = κ' := by field_simp; linear_combination same
  rw [gravity_finer hc op m s H κ T, e, k]

/-- For area entropy N = η A(1/H) and coupling κ = 2π/η, the product NκH² equals 8π². -/
theorem entropy {H η : ℝ} (hH : 0 < H) (hη : 0 < η) : 2*Real.pi/η * H^2 = 8*Real.pi^2/(η * Gravity.area (1/H)) := by
  have := Real.pi_pos
  unfold Gravity.area
  field_simp; ring

/-- At fixed G every positive area entropy determines exactly one positive scale. -/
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
