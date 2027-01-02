module

public import Limits.VacuumWave
public import Limits.Gravity
public import Limits.AnySpacetime
import Batteries.Tactic.OpenPrivate
import all Limits.VacuumWave

@[expose] public section

/-! Exact fields on the law's gravitational waves and on static round spaces. -/

open private Physics.VacuumWave.connection Physics.VacuumWave.phase_ray from Limits.VacuumWave

namespace Physics.CurvedField
noncomputable section
open FieldTheory.Cartan FieldTheory.Cartan.Contractions FieldTheory.Cartan.FieldVacuum Matrix VacuumWave
open FieldTheory.Projections (contorsion)
set_option maxHeartbeats 4000000

/-- The spin matrices of the law, with the identity for time. -/
def S : Idx → Matrix (Fin 2) (Fin 2) ℂ := ![1, !![-1,0;0,1], !![0,Complex.I;-Complex.I,0], !![0,-1;-1,0]]
def place : Palomar.Spin.Tetrad → Idx := Sum.elim (fun _ => 0) Fin.succ
/-- The products used by the law's spin lift. -/
def P (b c : Idx) : Matrix (Fin 2) (Fin 2) ℂ := if b = 0 then -S c else S b * S c
/-- The spin lift of any connection. By `same` it is the law's own formula at the metric connection. -/
def lift (Γ : Idx → Idx → Idx → ℝ) (a : Idx) : Matrix (Fin 2) (Fin 2) ℂ := (-1/4 : ℂ) • ∑ b, ∑ c, (Γ a b c : ℂ) • P b c
/-- The massless field equation on any spacetime patch. -/
def Solves (v : Single.Patch) (ψ : Point → Fin 2 → ℂ) : Prop :=
  ∀ x ∈ v.U, DifferentiableAt ℝ ψ x ∧ ∑ a, S a *ᵥ (fderiv ℝ ψ x (axis v.E a x) + lift (v.Γ x) a *ᵥ ψ x) = 0
/-- The same spin term as the law's, written with a connection. -/
theorem same (B : Idx → Idx → Idx → ℝ) (a : Palomar.Spin.Tetrad) :
    lift (contorsion B) (place a) = AnySpacetime.lift (fun i j k => (B (place i) (place j) (place k) : ℂ)) a := by
  unfold lift AnySpacetime.lift contorsion
  simp only [AnySpacetime.products, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, Fin.sum_univ_four,
    Fin.sum_univ_three, P, S, AnySpacetime.sb0, AnySpacetime.sb1, AnySpacetime.sb2, place, Sum.elim_inl, Sum.elim_inr]
  rw [← Matrix.ext_iff]
  simp [Fin.forall_fin_two]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> ring_nf

/-- The equation in the law's own labels. -/
theorem labels (B : Idx → Idx → Idx → ℝ) (d : Idx → Fin 2 → ℂ) (φ : Fin 2 → ℂ) :
    ∑ a, S a *ᵥ (d a + lift (contorsion B) a *ᵥ φ) =
      AnySpacetime.weyl (fun i j k => (B (place i) (place j) (place k) : ℂ)) (fun a => d (place a)) φ := by
  unfold AnySpacetime.weyl
  rw [Fintype.sum_sum_type, Fin.sum_univ_succ]
  simp only [← same, Finset.univ_unique, Finset.sum_singleton]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  fin_cases i
  · exact AnySpacetime.sb0.symm
  · exact AnySpacetime.sb1.symm
  · exact AnySpacetime.sb2.symm

/-- A frame stretched by one factor in every direction. -/
def stretched (E : Frame) (w : Point → ℝ) (pos : ∀ p, 0 < w p) : Frame := fun p => LinearEquiv.toContinuousLinearEquiv {
  toFun := fun v => w p • E p v
  invFun := fun v => (E p).symm ((w p)⁻¹ • v)
  map_add' := by intro a b; rw [map_add, smul_add]
  map_smul' := by intro a b; rw [map_smul, smul_comm]; rfl
  left_inv := by intro v; change (E p).symm ((w p)⁻¹ • w p • E p v) = v; rw [inv_smul_smul₀ (pos p).ne', ContinuousLinearEquiv.symm_apply_apply]
  right_inv := by intro v; change w p • E p ((E p).symm ((w p)⁻¹ • v)) = v; rw [ContinuousLinearEquiv.apply_symm_apply, smul_inv_smul₀ (pos p).ne'] }
theorem bracket_stretched {E : Frame} {w : Point → ℝ} (pos : ∀ p, 0 < w p) {x : Point}
    (e : ∀ i, DifferentiableAt ℝ (axis E i) x) (hw : DifferentiableAt ℝ w x) (i j a : Idx) :
    bracket (stretched E w pos) x i j a = w x * bracket E x i j a +
      sign a * ((if a = j then fderiv ℝ w x (axis E i x) else 0) - (if a = i then fderiv ℝ w x (axis E j x) else 0)) := by
  have d (k : Idx) : fderiv ℝ (axis (stretched E w pos) k) x = w x • fderiv ℝ (axis E k) x + (fderiv ℝ w x).smulRight (axis E k x) :=
    (hw.hasFDerivAt.smul (e k).hasFDerivAt).fderiv
  have ax (k : Idx) : (E x).symm (axis E k x) = Pi.single k 1 := (E x).symm_apply_apply _
  have n := (pos x).ne'
  unfold bracket
  change sign a * (E x).symm ((w x)⁻¹ • (fderiv ℝ (axis (stretched E w pos) j) x (w x • axis E i x) -
    fderiv ℝ (axis (stretched E w pos) i) x (w x • axis E j x))) a = _
  rw [d, d]
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply, map_smul, map_add, map_sub, ax,
    Pi.smul_apply, Pi.sub_apply, Pi.add_apply, Pi.single_apply, smul_eq_mul]
  split_ifs <;> field_simp <;> ring
/-- For a differentiable frame with its metric connection, rescaling the frame by a positive
differentiable factor w and the field by w^(3/2) carries solutions to solutions. -/
theorem conformal {v : Single.Patch} (metric : ∀ x ∈ v.U, v.Γ x = levi v.E x)
    (smooth : ∀ x ∈ v.U, ∀ i, DifferentiableAt ℝ (axis v.E i) x) {w : Point → ℝ} (pos : ∀ p, 0 < w p)
    (hw : ∀ x ∈ v.U, DifferentiableAt ℝ w x) {ψ : Point → Fin 2 → ℂ} (s : Solves v ψ) :
    Solves ⟨stretched v.E w pos, levi (stretched v.E w pos), v.U⟩ (fun p => ((w p ^ (3/2 : ℝ) : ℝ) : ℂ) • ψ p) := by
  intro x hx
  obtain ⟨dψ, sol⟩ := s x hx
  have n := (pos x).ne'
  have dc : HasFDerivAt (fun p => ((w p ^ (3/2 : ℝ) : ℝ) : ℂ))
      (Complex.ofRealCLM.comp (((3/2 : ℝ) * w x ^ ((3/2 : ℝ) - 1)) • fderiv ℝ w x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x ((hw x hx).hasFDerivAt.rpow_const (Or.inl n))
  have D := dc.fun_smul dψ.hasFDerivAt
  refine ⟨D.differentiableAt, ?_⟩
  rw [metric x hx, show levi v.E x = contorsion (bracket v.E x) from rfl, labels] at sol
  change ∑ a, S a *ᵥ (fderiv ℝ (fun p => ((w p ^ (3/2 : ℝ) : ℝ) : ℂ) • ψ p) x (w x • axis v.E a x) +
    lift (contorsion (bracket (stretched v.E w pos) x)) a *ᵥ _) = 0
  rw [labels]
  let g (a : Palomar.Spin.Tetrad) : ℂ := -((fderiv ℝ w x (axis v.E (place a) x) / w x : ℝ) : ℂ)
  have c := AnySpacetime.conformal (fun i j k => (bracket v.E x (place i) (place j) (place k) : ℂ)) g (w x) ((w x ^ (3/2 : ℝ) : ℝ) : ℂ)
    (fun a => fderiv ℝ ψ x (axis v.E (place a) x)) (ψ x)
  rw [sol, smul_zero] at c
  refine Eq.trans ?_ c
  congr 1
  · funext i j k
    have inj (p q : Palomar.Spin.Tetrad) : place p = place q ↔ p = q := by
      rcases p with _|p <;> rcases q with _|q <;> simp [place, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]
    have sg (p : Palomar.Spin.Tetrad) : ((sign (place p) : ℝ) : ℂ) = AnySpacetime.η p := by
      rcases p with _|p <;> simp [place, sign, AnySpacetime.η, Fin.succ_ne_zero]
    rw [bracket_stretched pos (smooth x hx) (hw x hx)]
    simp only [inj, g]
    have nc : (w x : ℂ) ≠ 0 := by exact_mod_cast n
    push_cast
    rw [sg]
    by_cases p : k = j
    · subst p
      by_cases q : k = i
      · subst q; simp
      · simp only [q, Ne.symm q, ite_true, ite_false, sub_zero, Complex.ofReal_zero, mul_zero]; field_simp; ring
    · by_cases q : k = i
      · subst q
        simp only [p, Ne.symm p, ite_true, ite_false, zero_sub, Complex.ofReal_zero, mul_zero]; field_simp; ring
      · simp only [p, q, Ne.symm p, Ne.symm q, ite_false, sub_zero, Complex.ofReal_zero, mul_zero, add_zero]
  · funext a
    have r : w x ^ ((3/2 : ℝ) - 1) * w x = w x ^ (3/2 : ℝ) := by rw [← Real.rpow_add_one n]; norm_num
    have rc : ((w x ^ ((3/2 : ℝ) - 1) : ℝ) : ℂ) * (w x : ℂ) = ((w x ^ (3/2 : ℝ) : ℝ) : ℂ) := by exact_mod_cast r
    have nc : (w x : ℂ) ≠ 0 := by exact_mod_cast n
    rw [D.fderiv]
    funext i
    simp only [g, map_smul, _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, Complex.ofRealCLM_apply, Complex.real_smul]
    rw [← rc]; push_cast; field_simp; ring

/-- A differentiable pulse moving with the gravitational wave. -/
def pulse (g : ℝ → ℂ) (p : Point) : Fin 2 → ℂ := g (phase p) • ![1,-1]
theorem still (w : Pulse) (p : Point) (a : Idx) : lift ((patch w).Γ p) a *ᵥ ![1,-1] = 0 := by
  have e : (patch w).Γ p = Γ w p := congrFun (connection w) p
  rw [e, lift]
  funext i
  fin_cases i <;>
  · simp only [S, P, Γ, l, grad, phase, X, Y, unit, Fin.sum_univ_four]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.single_apply]
    try ring
theorem wave (w : Pulse) {g : ℝ → ℂ} (hg : Differentiable ℝ g) : Solves (patch w) (pulse g) := by
  intro x _
  have d : HasFDerivAt (pulse g) ((phase.smulRight (deriv g (phase x))).smulRight (![1,-1] : Fin 2 → ℂ)) x := by
    have a := ((hg (phase x)).hasDerivAt).hasFDerivAt.comp x phase.hasFDerivAt
    have b := a.smul_const (![1,-1] : Fin 2 → ℂ)
    refine b.congr_fderiv ?_
    ext v i; simp
  refine ⟨d.differentiableAt, ?_⟩
  have ax (a : Idx) : phase (axis (patch w).E a x) = l a := by
    change phase (unit a + (height w x * l a) • ray) = _
    rw [map_add, map_smul, phase_ray, smul_zero, add_zero]; rfl
  have k (a : Idx) : lift ((patch w).Γ x) a *ᵥ pulse g x = 0 := by
    rw [pulse, mulVec_smul, still, smul_zero]
  simp only [k, add_zero, d.fderiv, ContinuousLinearMap.smulRight_apply, ax]
  funext i
  fin_cases i <;>
  · simp only [S, l, phase, unit, Fin.sum_univ_four]
    simp

/-- For any brackets, only the trace and the fully mixed part of the connection reach the field. -/
theorem total (B : Idx → Idx → Idx → ℝ) (sk : ∀ a b c, B a b c = -B b a c)
    (mixed : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → B a b c = 0) :
    ∑ a, S a * lift (contorsion B) a = (-1/2 : ℂ) • ∑ a, ((∑ b, sign b * B a b b : ℝ) : ℂ) • S a := by
  have z (a c) : B a a c = 0 := by have := sk a a c; linarith
  have s2 (c) : B 2 0 c = -B 0 2 c := sk _ _ _
  have s3 (c) : B 3 0 c = -B 0 3 c := sk _ _ _
  have s4 (c) : B 2 1 c = -B 1 2 c := sk _ _ _
  have s5 (c) : B 3 1 c = -B 1 3 c := sk _ _ _
  have s6 (c) : B 3 2 c = -B 2 3 c := sk _ _ _
  have m (a b c) (h : a ≠ b ∧ b ≠ c ∧ a ≠ c) : B a b c = 0 := mixed a b c h.1 h.2.1 h.2.2
  have m1 := m 0 1 2 (by decide); have m2 := m 0 1 3 (by decide); have m3 := m 0 2 1 (by decide)
  have m4 := m 0 2 3 (by decide); have m5 := m 0 3 1 (by decide); have m6 := m 0 3 2 (by decide)
  have m7 := m 1 2 0 (by decide); have m8 := m 1 2 3 (by decide); have m9 := m 1 3 0 (by decide)
  have m10 := m 1 3 2 (by decide); have m11 := m 2 3 0 (by decide); have m12 := m 2 3 1 (by decide)
  have r1 (c) : B 1 0 c = -B 0 1 c := sk _ _ _
  unfold lift contorsion
  rw [← Matrix.ext_iff]
  simp only [Fin.forall_fin_two, Fin.sum_univ_four, S, P, sign]
  simp [z, r1, s2, s3, s4, s5, s6, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> ring_nf <;> (try simp only [Complex.I_sq]) <;> ring1

/-- A frame that only stretches the four coordinate directions. -/
structure Stretch where
  c : Idx → Point → ℝ
  nz : ∀ i p, c i p ≠ 0
def Stretch.frame (s : Stretch) : Frame := fun p => LinearEquiv.toContinuousLinearEquiv {
  toFun := fun v i => s.c i p * v i
  invFun := fun v i => (s.c i p)⁻¹ * v i
  map_add' := by intro a b; funext i; simp [mul_add]
  map_smul' := by intro a b; funext i; simp [mul_left_comm]
  left_inv := by intro v; funext i; simp [s.nz i p]
  right_inv := by intro v; funext i; simp [s.nz i p] }
variable (s : Stretch)
theorem axis_s (i : Idx) : axis s.frame i = fun p => s.c i p • Pi.single i 1 := by
  funext p j
  change s.c j p * (Pi.single i 1 : Point) j = _
  by_cases h : j = i
  · subst h; simp
  · simp [h]
theorem bracket_s {x : Point} {D : Idx → Point →L[ℝ] ℝ} (d : ∀ i, HasFDerivAt (s.c i) (D i) x) (i j a : Idx) :
    bracket s.frame x i j a = sign a * ((s.c a x)⁻¹ *
      ((if a = j then s.c i x * D j (Pi.single i 1) else 0) - (if a = i then s.c j x * D i (Pi.single j 1) else 0))) := by
  have e (k : Idx) : fderiv ℝ (axis s.frame k) x = (D k).smulRight (Pi.single k 1) := by
    rw [axis_s]; exact ((d k).smul_const _).fderiv
  unfold bracket
  congr 1
  change (s.c a x)⁻¹ * _ = _
  congr 1
  rw [e, e, axis_s, axis_s]
  simp only [ContinuousLinearMap.smulRight_apply, map_smul, smul_eq_mul, Pi.sub_apply, Pi.smul_apply, Pi.single_apply]
  split_ifs <;> ring
/-- On any stretched frame the connection reaches the field only through the stretch of the other directions. -/
theorem spin_s {x : Point} {D : Idx → Point →L[ℝ] ℝ} (d : ∀ i, HasFDerivAt (s.c i) (D i) x) :
    ∑ a, S a * lift (levi s.frame x) a =
      (-1/2 : ℂ) • ∑ a, ((∑ b, if b = a then 0 else s.c a x * D b (Pi.single a 1) / s.c b x : ℝ) : ℂ) • S a := by
  have sgn (a : Idx) : sign a * sign a = 1 := by unfold sign; split_ifs <;> norm_num
  have t := total (bracket s.frame x) (fun a b c => by rw [bracket_s s d, bracket_s s d]; ring)
    (fun a b c h1 h2 h3 => by rw [bracket_s s d, ite_eq_right (Ne.symm h2), ite_eq_right (Ne.symm h3)]; ring)
  refine t.trans ?_
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 2
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [bracket_s s d, ite_eq_left rfl]
  by_cases h : b = a
  · subst h; simp
  · rw [ite_eq_right h, ite_eq_right h, ← mul_assoc, sgn, one_mul, sub_zero]; ring

/-- A static round space with any radial profile f. The profile found in `Gravity.kottler` is f = 1 - 2M/r - H²r². -/
def g (s : ℝ) : ℝ := if 0 < s then s else 1
theorem g_pos (s : ℝ) : 0 < g s := by unfold g; split_ifs <;> [assumption; exact one_pos]
theorem g_eq {s : ℝ} (h : 0 < s) : g s = s := ite_eq_left h
def hole (f : ℝ → ℝ) : Stretch where
  c i p := ![(Real.sqrt (g (f (p 1))))⁻¹, Real.sqrt (g (f (p 1))), (g (p 1))⁻¹, (g (p 1) * g (Real.sin (p 2)))⁻¹] i
  nz i p := by
    have a := g_pos (f (p 1)); have b := g_pos (p 1); have c := g_pos (Real.sin (p 2))
    have d := Real.sqrt_pos.mpr a
    fin_cases i <;> [exact (inv_pos.mpr d).ne'; exact d.ne'; exact (inv_pos.mpr b).ne'; exact (inv_pos.mpr (mul_pos b c)).ne']
def region (f : ℝ → ℝ) : Set Point := {p | 0 < p 1 ∧ 0 < f (p 1) ∧ 0 < Real.sin (p 2)}
def outside (f : ℝ → ℝ) : Single.Patch := ⟨(hole f).frame, levi (hole f).frame, region f⟩
abbrev pr (i : Idx) : Point →L[ℝ] ℝ := ContinuousLinearMap.proj i
def slopes (r F F' s c : ℝ) : Idx → Point →L[ℝ] ℝ :=
  ![(-F'/(2*F*Real.sqrt F)) • pr 1, (F'/(2*Real.sqrt F)) • pr 1, (-1/r^2) • pr 1,
    (-1/(r^2*s)) • pr 1 + (-c/(r*s^2)) • pr 2]
theorem hole_d {f : ℝ → ℝ} {F' : ℝ} {x : Point} (hx : x ∈ region f) (hf : HasDerivAt f F' (x 1)) (i : Idx) :
    HasFDerivAt ((hole f).c i) (slopes (x 1) (f (x 1)) F' (Real.sin (x 2)) (Real.cos (x 2)) i) x := by
  obtain ⟨r, F, s⟩ := hx
  have p1 : HasFDerivAt (fun p : Point => p 1) (pr 1) x := (pr 1).hasFDerivAt
  have p2 : HasFDerivAt (fun p : Point => p 2) (pr 2) x := (pr 2).hasFDerivAt
  have df := hf.comp_hasFDerivAt x p1
  have ds := (Real.hasDerivAt_sin (x 2)).comp_hasFDerivAt x p2
  have er : ∀ᶠ p : Point in nhds x, g (p 1) = p 1 :=
    (p1.continuousAt.eventually (lt_mem_nhds r)).mono fun p h => g_eq h
  have ef : ∀ᶠ p : Point in nhds x, g (f (p 1)) = f (p 1) :=
    (df.continuousAt.eventually (lt_mem_nhds F)).mono fun p h => g_eq h
  have es : ∀ᶠ p : Point in nhds x, g (Real.sin (p 2)) = Real.sin (p 2) :=
    (ds.continuousAt.eventually (lt_mem_nhds s)).mono fun p h => g_eq h
  have q := Real.sqrt_pos.mpr F
  have sqr := Real.sq_sqrt F.le
  have dq := (Real.hasDerivAt_sqrt F.ne').comp_hasFDerivAt x df
  have inv {u : Point → ℝ} {D : Point →L[ℝ] ℝ} (h : HasFDerivAt u D x) (n : u x ≠ 0) :
      HasFDerivAt (fun p => (u p)⁻¹) ((-(u x^2)⁻¹) • D) x := (hasDerivAt_inv n).comp_hasFDerivAt x h
  match i with
  | 0 =>
    refine ((inv dq q.ne').congr_of_eventuallyEq (ef.mono fun p h => ?_)).congr_fderiv ?_
    · change (Real.sqrt (g (f (p 1))))⁻¹ = _; rw [h]; rfl
    · ext v
      simp [slopes, Function.comp_def, sqr]; field_simp
  | 1 =>
    refine (dq.congr_of_eventuallyEq (ef.mono fun p h => ?_)).congr_fderiv ?_
    · change Real.sqrt (g (f (p 1))) = _; rw [h]; rfl
    · ext v
      simp [slopes]; field_simp
  | 2 =>
    refine ((inv p1 r.ne').congr_of_eventuallyEq (er.mono fun p h => ?_)).congr_fderiv ?_
    · change (g (p 1))⁻¹ = _; rw [h]
    · ext v
      simp [slopes]; field_simp
  | 3 =>
    refine ((inv (p1.mul ds) (mul_pos r s).ne').congr_of_eventuallyEq ((er.and es).mono fun p h => ?_)).congr_fderiv ?_
    · change (g (p 1) * g (Real.sin (p 2)))⁻¹ = _; rw [h.1, h.2]; rfl
    · ext v
      simp [slopes, Function.comp_def]; field_simp; ring
/-- A radial field with fixed weight and profile G in the retarded time t − ρ(r). -/
def weight (f : ℝ → ℝ) (p : Point) : ℝ :=
  Real.exp (-(1/4)*Real.log (f (p 1)) - Real.log (p 1) - (1/2)*Real.log (Real.sin (p 2)))
def falling (f ρ : ℝ → ℝ) (G : ℝ → ℂ) (p : Point) : Fin 2 → ℂ := ((weight f p : ℂ) * G (p 0 - ρ (p 1))) • ![0,1]
theorem falling_d {f ρ : ℝ → ℝ} {F' : ℝ} {x : Point} (hx : x ∈ region f) (df : HasDerivAt f F' (x 1))
    (hρ : HasDerivAt ρ (1/f (x 1)) (x 1)) {G : ℝ → ℂ} (hG : Differentiable ℝ G) :
    DifferentiableAt ℝ (falling f ρ G) x ∧ ∀ v, fderiv ℝ (falling f ρ G) x v =
      (((weight f x * (v 0 - v 1 / f (x 1)) : ℝ) : ℂ) * deriv G (x 0 - ρ (x 1)) +
        ((weight f x * (-(F'/(4*f (x 1))) * v 1 - v 1/x 1 - Real.cos (x 2)/(2*Real.sin (x 2)) * v 2) : ℝ) : ℂ) *
          G (x 0 - ρ (x 1))) • ![0,1] := by
  obtain ⟨r, F, s⟩ := hx
  have p0 : HasFDerivAt (fun p : Point => p 0) (pr 0) x := (pr 0).hasFDerivAt
  have p1 : HasFDerivAt (fun p : Point => p 1) (pr 1) x := (pr 1).hasFDerivAt
  have p2 : HasFDerivAt (fun p : Point => p 2) (pr 2) x := (pr 2).hasFDerivAt
  have lf : HasFDerivAt (fun p : Point => Real.log (f (p 1))) ((F'/f (x 1)) • pr 1) x :=
    HasDerivAt.comp_hasFDerivAt (h₂ := fun r => Real.log (f r)) x (df.log F.ne') p1
  have lr : HasFDerivAt (fun p : Point => Real.log (p 1)) ((x 1)⁻¹ • pr 1) x :=
    HasDerivAt.comp_hasFDerivAt (h₂ := fun r => Real.log r) x (Real.hasDerivAt_log r.ne') p1
  have ls : HasFDerivAt (fun p : Point => Real.log (Real.sin (p 2))) ((Real.cos (x 2)/Real.sin (x 2)) • pr 2) x :=
    HasDerivAt.comp_hasFDerivAt (h₂ := fun r => Real.log (Real.sin r)) x ((Real.hasDerivAt_sin (x 2)).log s.ne') p2
  have dw : HasFDerivAt (weight f) _ x := (((lf.const_mul (-(1/4))).fun_sub lr).fun_sub (ls.const_mul (1/2))).exp
  have dt : HasFDerivAt (fun p : Point => p 0 - ρ (p 1)) _ x := p0.fun_sub (hρ.comp_hasFDerivAt x p1)
  have dG : HasFDerivAt (fun p : Point => G (p 0 - ρ (p 1))) _ x := (hG (x 0 - ρ (x 1))).hasDerivAt.hasFDerivAt.comp x dt
  have dW : HasFDerivAt (fun p : Point => (weight f p : ℂ)) _ x := Complex.ofRealCLM.hasFDerivAt.comp x dw
  have d : HasFDerivAt (falling f ρ G) _ x := (dW.fun_mul dG).smul_const (![0,1] : Fin 2 → ℂ)
  refine ⟨d.differentiableAt, fun v => ?_⟩
  have w : Real.exp (-(1/4)*Real.log (f (x 1)) - Real.log (x 1) - (1/2)*Real.log (Real.sin (x 2))) = weight f x := rfl
  rw [d.fderiv, w]
  simp only [ContinuousLinearMap.smulRight_apply]
  congr 1
  simp [ContinuousLinearMap.toSpanSingleton_apply]
  have r' : (x 1 : ℂ) ≠ 0 := by exact_mod_cast r.ne'
  have F'' : (f (x 1) : ℂ) ≠ 0 := by exact_mod_cast F.ne'
  have s' : Complex.sin (x 2) ≠ 0 := by rw [← Complex.ofReal_sin]; exact_mod_cast s.ne'
  field_simp
/-- On the static chart r > 0, f(r) > 0 and sin θ > 0, any differentiable profile G gives a
solution when ρ' = 1/f. The chart admits the Kottler profile on each such interval. -/
theorem blackHole {f f' ρ : ℝ → ℝ} (hf : ∀ r, 0 < r → 0 < f r → HasDerivAt f (f' r) r)
    (hρ : ∀ r, 0 < r → 0 < f r → HasDerivAt ρ (1/f r) r) {G : ℝ → ℂ} (hG : Differentiable ℝ G) :
    Solves (outside f) (falling f ρ G) := by
  intro x hx
  have hx' := hx
  obtain ⟨r, F, s⟩ := hx'
  have D := hole_d hx (hf _ r F)
  obtain ⟨da, dv⟩ := falling_d hx (hf _ r F) (hρ _ r F) hG
  refine ⟨da, ?_⟩
  have split : ∑ a, S a *ᵥ (fderiv ℝ (falling f ρ G) x (axis (outside f).E a x) + lift ((outside f).Γ x) a *ᵥ falling f ρ G x) =
      ∑ a, S a *ᵥ fderiv ℝ (falling f ρ G) x (axis (outside f).E a x) +
        (∑ a, S a * lift (levi (hole f).frame x) a) *ᵥ falling f ρ G x := by
    simp only [mulVec_add, Finset.sum_add_distrib, mulVec_mulVec, Matrix.sum_mulVec]; rfl
  have ax (a : Idx) : axis (outside f).E a x = (hole f).c a x • Pi.single a 1 := congrFun (axis_s (hole f) a) x
  have q := Real.sqrt_pos.mpr F
  have sqr := Real.sq_sqrt F.le
  have c0 : (hole f).c 0 x = (Real.sqrt (f (x 1)))⁻¹ := by change (Real.sqrt (g (f (x 1))))⁻¹ = _; rw [g_eq F]
  have c1 : (hole f).c 1 x = Real.sqrt (f (x 1)) := by change Real.sqrt (g (f (x 1))) = _; rw [g_eq F]
  have c2 : (hole f).c 2 x = (x 1)⁻¹ := by change (g (x 1))⁻¹ = _; rw [g_eq r]
  have c3 : (hole f).c 3 x = (x 1 * Real.sin (x 2))⁻¹ := by change (g (x 1) * g (Real.sin (x 2)))⁻¹ = _; rw [g_eq r, g_eq s]
  have val : falling f ρ G x = ((weight f x : ℂ) * G (x 0 - ρ (x 1))) • ![0,1] := rfl
  rw [split, spin_s (hole f) D, val]
  simp only [dv, ax]
  generalize weight f x = A
  generalize G (x 0 - ρ (x 1)) = k
  generalize deriv G (x 0 - ρ (x 1)) = k'
  generalize hQ : Real.sqrt (f (x 1)) = Q at *
  have tot (a : Idx) : (∑ b, if b = a then 0 else (hole f).c a x * slopes (x 1) (f (x 1)) (f' (x 1)) (Real.sin (x 2)) (Real.cos (x 2)) b (Pi.single a 1) / (hole f).c b x) =
      ![0, Q * (-(f' (x 1))/(2*f (x 1)) - 2/x 1), -(Real.cos (x 2))/(x 1*Real.sin (x 2)), 0] a := by
    have q' := q.ne'; have r' := r.ne'; have s' := s.ne'
    fin_cases a <;> simp [Fin.sum_univ_four, slopes, c0, c1, c2, c3, hQ] <;> field_simp
    ring
  have r' : (x 1 : ℂ) ≠ 0 := by exact_mod_cast r.ne'
  have s' : Complex.sin (x 2) ≠ 0 := by rw [← Complex.ofReal_sin]; exact_mod_cast s.ne'
  have q' : (Q : ℂ) ≠ 0 := by exact_mod_cast q.ne'
  have Fq : (f (x 1) : ℂ) = (Q:ℂ)^2 := by exact_mod_cast sqr.symm
  have s0 : S 0 *ᵥ (![0,1] : Fin 2 → ℂ) = ![0,1] := by simp [S]
  have s1 : S 1 *ᵥ (![0,1] : Fin 2 → ℂ) = ![0,1] := by funext i; fin_cases i <;> simp [S, Matrix.mulVec, dotProduct]
  have s2 : S 2 *ᵥ (![0,1] : Fin 2 → ℂ) = ![Complex.I,0] := by funext i; fin_cases i <;> simp [S, Matrix.mulVec, dotProduct]
  have s3 : S 3 *ᵥ (![0,1] : Fin 2 → ℂ) = ![-1,0] := by funext i; fin_cases i <;> simp [S, Matrix.mulVec, dotProduct]
  clear split D dv da val ax hρ hf hG
  simp only [tot, Fin.sum_univ_four, mulVec_smul, smul_mulVec, add_mulVec, s0, s1, s2, s3]
  clear s0 s1 s2 s3
  funext i
  fin_cases i <;>
  · simp [c0, c1, c2, c3, Fq]
    try field_simp
    try ring

end
end Physics.CurvedField
