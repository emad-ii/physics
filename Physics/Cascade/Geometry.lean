module

public import Physics.Cascade.Equations

@[expose] public section

namespace Physics
noncomputable section
open Single Equilibrium.Heat FieldTheory.Cartan FieldTheory.Cartan.Contractions
open FieldTheory.Cartan.FieldVacuum (curvature levi Point)

/-- Scalar curvature of the connection, traced in its Lorentz frame. -/
def scalarCurvature (v : Patch) (x : Point) : ℝ :=
  ∑ i, mixedRicci (curvature v.E v.Γ x) i i

/-- The local geometry is regular and lies in the vacuum set of every admissible four-dimensional
response at scale H. -/
def vacuumAt (H : ℝ) (v : Patch) : Prop :=
  ∃ hv : regular v, ∀ r : (RealContinuation.fourDimensional H).Response,
    (RealContinuation.fourDimensional H).admissible r → (RealContinuation.fourDimensional H).vacuum r ⟨v,hv⟩

structure GeometryFacts (z : AllScales) : Prop where
  metric : ∀ h i j, tangentMetric (z.1 h).pair i j = lorentzMetric i j
  fields : ∀ h v, v ∈ (z.1 h).patches ↔ vacuumAt h v
  connection : ∀ h, ∀ v ∈ (z.1 h).patches, Set.EqOn v.Γ (levi v.E) v.U
  ricci : ∀ h, ∀ v ∈ (z.1 h).patches, ∀ x ∈ v.U, ∀ i j,
    curvatureRicci (curvature v.E v.Γ x) i j = 3 * h^2 * lorentzMetric i j
  scalar : ∀ h, ∀ v ∈ (z.1 h).patches, ∀ x ∈ v.U, scalarCurvature v x = 12 * h^2
  scale : ∀ h, ∀ v ∈ (z.1 h).patches, ∀ x ∈ v.U,
    Real.sqrt (scalarCurvature v x / 12) = |h| ∧
    -(scalarCurvature v x / 12) = (z.1 h).coefficient
  bracket : ∀ h, Real.sqrt (-(z.1 h).coefficient) = |h|
  shared : ∀ h k, ((z.1 h).patches ∩ (z.1 k).patches).Nonempty ↔ h = k ∨ h = -k
  curved : ∀ h, ∃ v ∈ (z.1 h).patches, ∀ x ∈ v.U,
    curvature v.E v.Γ x ≠ constantCurvature (h^2)

theorem geometryFacts : GeometryFacts determinedLaw := by
  have ric (h : ℝ) (v : Patch) (p : v ∈ (atScale h).patches)
      (x : Point) (q : x ∈ v.U) (i j : Idx) :
      curvatureRicci (curvature v.E v.Γ x) i j = 3 * h^2 * lorentzMetric i j := by
    rw [FieldVacuum.curvature_congr v.E p.1.1 p.2.1 q, p.2.2 x q, tangent_metric, neg_mul_neg]
  have scalar (h : ℝ) (v : Patch) (p : v ∈ (atScale h).patches)
      (x : Point) (q : x ∈ v.U) : scalarCurvature v x = 12 * h^2 := by
    have e (i : Idx) : mixedRicci (curvature v.E v.Γ x) i i = 3 * h^2 := by
      have m : lorentzMetric i i = sign i := by rw [lorentzMetric, ite_eq_left rfl]; rfl
      rw [mixedRicci, ric h v p x q, m]
      unfold sign
      split <;> ring
    simp only [scalarCurvature, e, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    norm_num [Idx]
    ring
  have scale (h : ℝ) (v : Patch) (p : v ∈ (atScale h).patches)
      (x : Point) (q : x ∈ v.U) : Real.sqrt (scalarCurvature v x / 12) = |h| ∧
      -(scalarCurvature v x / 12) = (atScale h).coefficient := by
    rw [scalar h v p x q, show 12 * h^2 / 12 = h^2 by ring, Real.sqrt_sq_eq_abs _]
    exact ⟨rfl, rfl⟩
  refine ⟨fun _ => tangent_metric, ?_, fun _ _ p => p.2.1, ric, scalar, scale, ?_,
    Physics.RealContinuation.samePatch, ?_⟩
  · intro h v
    constructor
    · intro p
      exact ⟨p.1, fun r hr => (Physics.RealContinuation.fourEquation h r hr ⟨v,p.1⟩).mpr p⟩
    · rintro ⟨hv,ok⟩
      let r := (CanonicalResponse.bivector,CanonicalVector.vector h)
      exact (Physics.RealContinuation.fourEquation h r (Physics.RealContinuation.canonicalMatched h) ⟨v,hv⟩).mp
        (ok r (Physics.RealContinuation.canonicalMatched h))
  · intro h
    exact (congrArg Real.sqrt (neg_neg (h^2))).trans (Real.sqrt_sq_eq_abs h)
  · intro h
    obtain ⟨v, p, k⟩ := Physics.RealContinuation.curvedWitness h
    refine ⟨v, p, fun x q => ?_⟩
    rw [FieldVacuum.curvature_congr v.E p.1.1 p.2.1 q]
    exact k x q

namespace Scale
open Single (Patch einstein ground)
open FieldTheory.Cartan FieldTheory.Cartan.Contractions FieldTheory.Cartan.FieldVacuum FieldTheory.Projections
open scoped ContDiff
variable (r : ℝˣ)

def dilate : Point ≃L[ℝ] Point := (LinearEquiv.smulOfUnit r).toContinuousLinearEquiv
def frame (E : Frame) : Frame := fun x => (dilate r).trans (E x)
def conn (Γ : Connection) : Connection := (r:ℝ) • Γ
def move (v : Patch) : Patch := ⟨frame r v.E, conn r v.Γ, v.U⟩

private theorem axes (E : Frame) (i : Idx) : axis (frame r E) i = (r:ℝ) • axis E i :=
  funext fun x => map_smul (E x) (r:ℝ) _

private theorem structure_eq (E : Frame) (x : Point) (i j k : Idx) :
    bracket (frame r E) x i j k = (r:ℝ) * bracket E x i j k := by
  have dual (y : Point) : (frame r E x).symm y = (r:ℝ)⁻¹ • (E x).symm y := by
    rw [← Units.val_inv_eq_inv_val]
    rfl
  simp only [bracket, dual, axes, fderiv_const_smul_field, Pi.smul_apply,
    smul_apply, map_smul, map_sub, Pi.sub_apply, smul_eq_mul]
  field_simp [r.ne_zero]

private theorem curvature_eq (E : Frame) (Γ : Connection) (x : Point) (a b i j : Idx) :
    curvature (frame r E) (conn r Γ) x a b i j = (r:ℝ)^2 * curvature E Γ x a b i j := by
  have along_eq (s t : Idx) : along (frame r E) s (fun y => conn r Γ y t b a) x =
      (r:ℝ)^2 * along E s (fun y => Γ y t b a) x := by
    have e : (fun y => conn r Γ y t b a) = (r:ℝ) • (fun y => Γ y t b a) := rfl
    simp only [e, along, axes, fderiv_const_smul_field, Pi.smul_apply, smul_apply, map_smul, smul_eq_mul]
    ring
  unfold curvature
  rw [along_eq, along_eq, mul_add, mul_sub, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [structure_eq, conn, Pi.smul_apply, smul_eq_mul]
  ring

private theorem carry {v : Patch} {a : ℝ} (e : einstein ground a v) :
    einstein ground ((r:ℝ)^2*a) (move r v) := by
  have p := e.1
  have lc : levi (frame r v.E) = conn r (levi v.E) := by
    funext x i j k
    change contorsion (bracket (frame r v.E) x) i j k = (r:ℝ) * contorsion (bracket v.E x) i j k
    simp only [contorsion, structure_eq]
    ring
  refine ⟨⟨p.1,p.2.1,?_,?_,?_⟩,?_,?_⟩
  · intro x hx i j k
    change (r:ℝ) * v.Γ x i j k = -((r:ℝ) * v.Γ x i k j)
    rw [p.2.2.1 x hx i j k,mul_neg]
  · intro x hx i
    change ContDiffAt ℝ 2 (axis (frame r v.E) i) x
    rw [axes]
    exact (p.2.2.2.1 x hx i).const_smul (r:ℝ)
  · exact fun x hx => (differentiableAt_const (𝕜 := ℝ) (c := (dilate r).symm.toContinuousLinearMap)).clm_comp
      (p.2.2.2.2 x hx)
  · intro x hx
    change conn r v.Γ x = levi (frame r v.E) x
    rw [lc]
    exact congrArg ((r:ℝ) • ·) (e.2.1 hx)
  intro x hx i j
  change curvatureRicci (curvature (frame r v.E) (levi (frame r v.E)) x) i j = _
  rw [lc, show -3 * ((r:ℝ)^2*a) * _ = (r:ℝ)^2 * (-3*a * Single.tangentMetric ground i j) by ring,
    ← e.2.2 x hx i j]
  change (∑ k, sign k * curvature (frame r v.E) (conn r (levi v.E)) x k i k j) =
    (r:ℝ)^2 * (∑ k, sign k * curvature v.E (levi v.E) x k i k j)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [curvature_eq, mul_left_comm]

private theorem undo (v : Patch) : move r⁻¹ (move r v) = v := by
  have eq : frame r⁻¹ (frame r v.E) = v.E := by
    funext x
    apply ContinuousLinearEquiv.ext
    funext y
    change v.E x ((r:ℝ) • ((↑r⁻¹:ℝ) • y)) = v.E x y
    rw [Units.val_inv_eq_inv_val, smul_inv_smul₀ r.ne_zero]
  simp [move, eq, conn, Units.val_inv_eq_inv_val, inv_smul_smul₀ r.ne_zero]

/-- The full multiplier action. At zero every unit fixes the family of local solutions. -/
structure Transport (z : AllScales) : Prop where
  curvature : ∀ r E Γ x a b i j, FieldVacuum.curvature (frame r E) (conn r Γ) x a b i j =
    (r:ℝ)^2 * FieldVacuum.curvature E Γ x a b i j
  carries : ∀ h (r : ℝˣ), move r '' (z.1 h).patches = (z.1 ((r:ℝ)*h)).patches
  unique : ∀ h k, ∀ v ∈ (z.1 h).patches, ∀ r : ℝˣ,
    move r v ∈ (z.1 k).patches ↔ (r:ℝ)*h = k ∨ (r:ℝ)*h = -k
  coefficient : ∀ h (r : ℝˣ), (r:ℝ)^2 * (z.1 h).coefficient = (z.1 ((r:ℝ)*h)).coefficient

theorem transport : Transport determinedLaw := by
  have coeff (h : ℝ) (s : ℝˣ) : (s:ℝ)^2 * -(h^2) = -(((s:ℝ)*h)^2) := by
    rw [mul_pow, mul_neg]
  refine ⟨curvature_eq, ?_, ?_, coeff⟩
  · intro h s
    ext v
    change _ ↔ einstein ground (-(((s:ℝ)*h)^2)) v
    rw [← coeff]
    constructor
    · rintro ⟨w,e,rfl⟩
      exact carry _ e
    · intro p
      have q := carry s⁻¹ p
      rw [Units.val_inv_eq_inv_val, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero 2 s.ne_zero)] at q
      exact ⟨_, q, by simpa only [inv_inv] using undo s⁻¹ v⟩
  · intro h k v e s
    have w : einstein ground (-(((s:ℝ)*h)^2)) (move s v) := by
      rw [← coeff]
      exact carry s e
    refine ⟨fun q => (geometryFacts.shared _ _).mp ⟨_, w, q⟩, fun q => ?_⟩
    change einstein ground (-(k^2)) _
    rwa [← sq_eq_sq_iff_eq_or_eq_neg.mpr q]

end Scale
end
end Physics

namespace Physics.Tree
open FieldTheory.Foundation BinaryComparison

noncomputable def reading (a : ℝ) := InferenceOpening.profile (d:=0) (cube 3) ![a, 1-a, 0] 0

structure Facts (H a : ℝ) : Prop where
  value : reading a = 2*(1+H^2)^2 + 1/3
  recover : Real.sqrt ((9*reading a-3)/2) - 3 = 3*H^2
  zero : reading a = 7/3 ↔ H = 0

theorem facts (H a : ℝ) (e : a = -(H^2)) : Facts H a := by
  have fit : Fits (d:=0) (fun x => euclidean x x) :=
    (Set.singleton_subset_iff.mp (BinaryComparison.determination (d:=0)).1.symm.subset).1
  have q : reading a = 2*(1+H^2)^2 + 1/3 := by
    change BinaryComparison.profile (d:=0) ![a, 1-a, 0] 0 = _
    rw [BinaryComparison.profile, ← fit]
    simp [euclidean, label, Fin.sum_univ_three, e]
    ring
  refine ⟨q, ?_, ?_⟩
  · rw [q, show (9*(2*(1+H^2)^2+1/3)-3)/2 = (3*H^2+3)^2 by ring, Real.sqrt_sq (by positivity)]
    ring
  · rw [q]
    constructor
    · intro r
      nlinarith [sq_nonneg (H^2)]
    · rintro rfl
      norm_num
end Physics.Tree

/-! ## Time displacement on the ten generator labels -/
namespace Physics.Adjoint
noncomputable section
open Single
set_option maxHeartbeats 1800000

/-- Time and the three spatial rotations, then three boosts and three spatial displacements. -/
abbrev Slot := Fin 4 ⊕ Fin 3 ⊕ Fin 3

def axes : Slot → Ix × Ix
  | .inl i => ![(0,4),(1,2),(1,3),(2,3)] i
  | .inr (.inl i) => (0,i.succ.castSucc)
  | .inr (.inr i) => (i.succ.castSucc,4)

def weight (H : ℝ) : Slot → ℝ
  | .inl i => if i = 0 then H else 1
  | .inr (.inl _) => 1
  | .inr (.inr _) => H

def gen (H : ℝ) (i : Slot) := L (weight H i) (axis (axes i).1) (axis (axes i).2)

/-- Column action of time displacement in the abstract ten-dimensional presentation.
At zero the displacement matrices in the five-label representation vanish. -/
def ad (a : ℝ) : Matrix Slot Slot ℝ
  | .inr (.inl i), .inr (.inr j) => if i = j then a else 0
  | .inr (.inr i), .inr (.inl j) => if i = j then -1 else 0
  | _, _ => 0

def level (a : ℝ) : Slot → ℝ
  | .inl _ => 0
  | .inr _ => -a

def represents (H a : ℝ) : Prop :=
  ∀ j, gen H (.inl 0) * gen H j - gen H j * gen H (.inl 0) =
    ∑ i : Slot, ad a i j • gen H i

private theorem action (H : ℝ) : represents H (-(H^2)) := by
  rintro (i|i|i) <;> simp [Fintype.sum_sum_type, ad, ite_smul] <;>
    fin_cases i <;> ext x y <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_succ, gen, axes, weight, L, sg, mark, FieldTheory.RealForm.sign, axis] <;>
    fin_cases y <;> norm_num <;> split_ifs <;> ring

private theorem square (a : ℝ) : ad a ^ 2 = Matrix.diagonal (level a) := by
  ext (i|i|i) (j|j|j) <;>
    simp [sq, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.diagonal_apply, ad, level, ite_mul]
  split <;> simp_all

private theorem trace (a : ℝ) : (ad a ^ 2).trace = -6*a := by
  rw [square, Matrix.trace_diagonal]
  simp [Fintype.sum_sum_type, level]

private theorem independent (H : ℝ) : LinearIndependent ℝ (gen H) ↔ H ≠ 0 := by
  constructor
  · rintro h rfl
    apply h.ne_zero (.inl 0)
    ext x y
    simp [gen,weight,L]
  intro h
  have pairs : ∀ i j : Slot,
      ((axes i).1 = (axes j).1 ∧ (axes i).2 = (axes j).2 ↔ i = j) ∧
      ¬((axes i).1 = (axes j).2 ∧ (axes i).2 = (axes j).1) := by decide
  have pivot (i j : Slot) :
      gen H j (axes i).1 (axes i).2 = if j = i then weight H i else 0 := by
    have ok : ∀ i : Slot, (axes i).2 ≠ 0 := by decide
    obtain ⟨p,q⟩ := pairs i j
    simp [gen, L, sg, mark, FieldTheory.RealForm.sign, axis, ok]
    split_ifs <;> grind
  rw [Fintype.linearIndependent_iff]
  intro f zero i
  have c := congrArg (fun z : Mat => z (axes i).1 (axes i).2) zero
  simp [Matrix.sum_apply, pivot, mul_ite] at c
  have w : weight H i ≠ 0 := by
    rcases i with (i|i|i) <;> simp [weight,h]
    split <;> simp [h]
  exact c.resolve_right w

private theorem detected (H a : ℝ) : represents H a ↔ a = -(H^2) := by
  have read (b : ℝ) (hb : represents H b) :
      (gen H (.inl 0) * gen H (.inr (.inr 0)) -
        gen H (.inr (.inr 0)) * gen H (.inl 0)) 0 1 = b := by
    rw [hb]
    norm_num [Fintype.sum_sum_type, Fin.sum_univ_three, ad, ite_smul, Matrix.sum_apply, gen, axes, weight,
      L, sg, mark, FieldTheory.RealForm.sign, axis]
  exact ⟨fun h => (read a h).symm.trans (read _ (action H)), fun e => e.symm ▸ action H⟩

private theorem five_trace (H : ℝ) : (gen H (.inl 0) ^ 2).trace = 2 * H^2 := by
  norm_num [Matrix.trace, Matrix.diag, sq, Matrix.mul_apply, Fin.sum_univ_succ, gen,
    axes, weight, L, sg, mark, FieldTheory.RealForm.sign, axis]
  ring

/-- The time commutator determines a. The trace of its square is the time
entry of the Killing form in this ten-generator presentation. -/
structure Facts (H a : ℝ) : Prop where
  unique : ∀ b, represents H b ↔ b = a
  faithful : LinearIndependent ℝ (gen H) ↔ H ≠ 0
  diagonal : ad a ^ 2 = Matrix.diagonal (level a)
  killing : (ad a ^ 2).trace = -6*a ∧ (ad a ^ 2).trace = 6*H^2
  defining : (ad a ^ 2).trace = 3 * (gen H (.inl 0) ^ 2).trace
  positive : 0 < (ad a ^ 2).trace ↔ H ≠ 0
  zero : (ad a ^ 2).trace = 0 ↔ H = 0
  contracted : H = 0 → ad a ≠ 0 ∧ ad a ^ 2 = 0
  scaling : ∀ r : ℝ, represents (r*H) a ↔ H = 0 ∨ r^2 = 1

theorem facts (H a : ℝ) (e : a = -(H^2)) : Facts H a := by
  have t : (ad a ^ 2).trace = 6*H^2 := by rw [trace,e]; ring
  refine ⟨fun b => (detected H b).trans (by rw [e]),independent H,square a,
    ⟨trace a,t⟩,?_,?_,?_,?_,?_⟩
  · rw [t, five_trace]; ring
  · rw [t,mul_pos_iff_of_pos_left (by norm_num),sq_pos_iff]
  · simp [t]
  · intro z
    constructor
    · intro q
      have v := congrArg (fun M : Matrix Slot Slot ℝ => M (.inr (.inr 0)) (.inr (.inl 0))) q
      simp [ad] at v
    · rw [square,e,z]
      ext (i|i) j <;> simp [Matrix.diagonal_apply,level]
  · intro r
    rw [detected,e,mul_pow,neg_inj,← sub_eq_zero,
      show H^2 - r^2 * H^2 = H^2 * (1-r^2) by ring]
    rw [mul_eq_zero, pow_eq_zero_iff (by decide : 2 ≠ 0), sub_eq_zero, eq_comm (a := (1:ℝ))]

end
end Physics.Adjoint

/-! The time commutator at nonzero H determines a and the value -3a. Exactly one continuous function
of H takes these values, and it is `vacuumLambda`. -/
namespace Physics
open Filter Topology FieldTheory.Projections

def Continues (f : ℝ → ℝ) : Prop :=
  Continuous f ∧ ∀ H : ℝ, H ≠ 0 → ∀ a, Adjoint.represents H a → f H = -3*a

theorem continues_iff (f : ℝ → ℝ) : Continues f ↔ f = vacuumLambda := by
  have c : Continuous vacuumLambda := by unfold vacuumLambda; fun_prop
  have read (H : ℝ) := (Adjoint.facts H _ rfl).unique
  constructor
  · rintro ⟨cf, e⟩
    have eq (H : ℝ) (h : H ≠ 0) : f H = vacuumLambda H :=
      (e H h _ ((read H _).mpr rfl)).trans (lambda_from_displacement H).symm
    funext H
    by_cases h : H = 0
    · subst H
      have near : f =ᶠ[𝓝[≠] (0:ℝ)] vacuumLambda := by
        filter_upwards [self_mem_nhdsWithin] with x hx
        exact eq x hx
      exact tendsto_nhds_unique ((cf.continuousWithinAt).congr' near) c.continuousWithinAt
    exact eq H h
  · rintro rfl
    exact ⟨c,fun H _ a ha => by rw [(read H a).mp ha]; exact lambda_from_displacement H⟩

end Physics

namespace Physics.Axes
noncomputable section
open FieldTheory.Cartan FieldTheory.Cartan.Contractions FieldTheory.Cartan.RawRestrictions
open FieldTheory.Cartan.FourDimensions FieldTheory.Cartan.VectorContraction Single

def Correspondence : Prop := ∀ H B V, (Matched H B V ↔ Admissible H B V) ∧
  (∀ p s hs i x, epsilon (x 0) (x 1) i (x 2) ≠ 0 →
    (Matched H B V ↔ Bare B V ∧ ∃ c, reading p H s hs (-c) ∧ response V c i x = 0)) ∧
  ∀ p C, ScalarTest p C →
    (Matched H B V ↔ Bare B V ∧
      ∃! c : ℝ, measuredBracket H C (-c) ∧ ∀ i x, response V c i x = 0)

theorem correspondence : Correspondence := by
  intro H B V
  refine ⟨Physics.Axes.matched H B V,?_,?_⟩
  · intro p s hs i x hx
    exact ⟨fun h => ⟨h.1,H^2,(Physics.Axes.reading_iff _ _ _ _ _).mpr rfl,((Physics.Axes.matched _ _ _).mp h).calibrated _ _⟩,
      fun ⟨h,c,d,v⟩ => ⟨h,p,s,hs,c,i,x,d,hx,v⟩⟩
  intro p C hC
  have hc := hC.2
  rw [Observables.scalarCovarianceFibre _ (by decide)] at hc
  have read (c : ℝ) : measuredBracket H C (-c) ↔ c = H^2 :=
    (Physics.bracket_iff H C hc _).trans neg_inj
  constructor
  · intro h
    exact ⟨h.1,H^2,⟨(read _).mpr rfl,((Physics.Axes.matched _ _ _).mp h).calibrated⟩,
      fun c t => (read c).mp t.1⟩
  · rintro ⟨h,c,⟨e,r⟩,_⟩
    obtain rfl := (read c).mp e
    exact (Physics.Axes.matched _ _ _).mpr ⟨h.bivector_natural,h.vector_natural,h.bivector_proper,h.vector_proper,
      h.detects,h.nonzero,r⟩

end
end Physics.Axes
