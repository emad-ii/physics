module

public import Limits.CurvedField
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section

/-! # Weyl fields on connected static Kottler regions -/

namespace Physics.BlackHole
noncomputable section
open FieldTheory.Cartan FieldTheory.Cartan.Contractions FieldTheory.Cartan.FieldVacuum Matrix Physics.CurvedField
open FieldTheory.Projections (contorsion)
open Foundation.Root
set_option maxHeartbeats 1000000

/-- A static round space in straight coordinates. G is the square root of the radial profile, I the radii it covers. -/
structure Ball where
  G : ℝ → ℝ
  I : Set ℝ
  op : IsOpen I
  ne : I.Nonempty
  away : ∀ s ∈ I, 0 < s
  pos : ∀ s, 0 < G s
  sm : ∀ s ∈ I, ContDiffAt ℝ 2 G s
variable (b : Ball)

def ρ (p : Point) : ℝ := Real.sqrt (p 1^2 + p 2^2 + p 3^2)

def n (p : Point) (i : Idx) : ℝ := if i = 0 then 0 else p i / ρ p

theorem sq (p : Point) : ρ p^2 = p 1^2 + p 2^2 + p 3^2 := Real.sq_sqrt (by positivity)

theorem unit {p : Point} (h : 0 < ρ p) : n p 1^2 + n p 2^2 + n p 3^2 = 1 := by
  have := sq p
  simp only [n, ite_eq_right (show (1:Idx) ≠ 0 by decide), ite_eq_right (show (2:Idx) ≠ 0 by decide), ite_eq_right (show (3:Idx) ≠ 0 by decide)]
  field_simp; linarith

theorem unit' (p : Point) (a : Idx) : n p a * (n p 1^2 + n p 2^2 + n p 3^2 - 1) = 0 := by
  rcases (Real.sqrt_nonneg (p 1^2 + p 2^2 + p 3^2)).lt_or_eq with h | h
  · rw [unit h]; ring
  · have : n p a = 0 := by unfold n ρ; rw [← h, div_zero, ite_self]
    rw [this, zero_mul]

/-- Stretch time by h and the radial direction by g. -/
def act (h g : ℝ) (k : Idx → ℝ) (v : Point) : Point :=
  fun a => if a = 0 then h * v 0 else v a + (g - 1) * k a * (k 1 * v 1 + k 2 * v 2 + k 3 * v 3)

theorem undo {h g h' g' : ℝ} (e : h' * h = 1) (f : g' * g = 1) {k : Idx → ℝ} (z : ∀ a, k a * (k 1^2 + k 2^2 + k 3^2 - 1) = 0) (v : Point) :
    act h' g' k (act h g k v) = v := by
  funext a
  by_cases q : a = 0
  · subst q; simp only [act, ite_true]; linear_combination v 0 * e
  · simp only [act, ite_eq_right q, ite_eq_right (show (1:Idx) ≠ 0 by decide), ite_eq_right (show (2:Idx) ≠ 0 by decide), ite_eq_right (show (3:Idx) ≠ 0 by decide)]
    linear_combination (g'-1)*(g-1)*(k 1 * v 1 + k 2 * v 2 + k 3 * v 3) * z a + k a * (k 1 * v 1 + k 2 * v 2 + k 3 * v 3) * f

def E : Frame := fun p => LinearEquiv.toContinuousLinearEquiv {
  toFun := act (b.G (ρ p))⁻¹ (b.G (ρ p)) (n p)
  invFun := act (b.G (ρ p)) (b.G (ρ p))⁻¹ (n p)
  map_add' := by intro v w; funext a; simp only [act, Pi.add_apply]; split_ifs <;> ring
  map_smul' := by intro c v; funext a; simp only [act, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring
  left_inv := undo (mul_inv_cancel₀ (b.pos _).ne') (inv_mul_cancel₀ (b.pos _).ne') (unit' p)
  right_inv := undo (inv_mul_cancel₀ (b.pos _).ne') (mul_inv_cancel₀ (b.pos _).ne') (unit' p) }

def region : Set Point := {p | ρ p ∈ b.I}

def patch : Single.Patch := ⟨E b, levi (E b), region b⟩

def o (i : Idx) : ℝ := if i = 0 then 1 else 0

def δ (i j : Idx) : ℝ := if i = j ∧ i ≠ 0 then 1 else 0

theorem axis_eq (i : Idx) : axis (E b) i = fun p a => o i * o a * (b.G (ρ p))⁻¹ + δ i a + (b.G (ρ p) - 1) * n p i * n p a := by
  funext p a
  change act (b.G (ρ p))⁻¹ (b.G (ρ p)) (n p) (Pi.single i 1) a = _
  fin_cases i <;> fin_cases a <;> simp [act, o, δ, n] <;> ring

theorem rho_smooth {p : Point} (h : 0 < ρ p) : ContDiffAt ℝ 2 ρ p := by
  have e : 0 < p 1^2 + p 2^2 + p 3^2 := Real.sqrt_pos.mp h
  exact (show ContDiffAt ℝ 2 (fun p : Point => p 1^2 + p 2^2 + p 3^2) p by fun_prop).sqrt e.ne'

def dir (p : Point) : Point →L[ℝ] ℝ := n p 1 • pr 1 + n p 2 • pr 2 + n p 3 • pr 3

theorem d_rho {p : Point} (h : 0 < ρ p) : HasFDerivAt ρ (dir p) p := by
  have e : 0 < p 1^2 + p 2^2 + p 3^2 := Real.sqrt_pos.mp h
  have c (i : Idx) : HasFDerivAt (fun p : Point => p i^2) ((2 * p i) • pr i) p := by
    have a : HasFDerivAt (fun p : Point => p i) (pr i) p := (pr i).hasFDerivAt
    refine ((hasDerivAt_pow 2 (p i)).comp_hasFDerivAt p a).congr_fderiv ?_
    norm_num
  refine ((((c 1).fun_add (c 2)).fun_add (c 3)).sqrt e.ne').congr_fderiv ?_
  ext v
  change _ = (n p 1 • pr 1 + n p 2 • pr 2 + n p 3 • pr 3) v
  have r : Real.sqrt (p 1^2 + p 2^2 + p 3^2) = ρ p := rfl
  rw [r]
  simp [n]; field_simp

theorem d_n {p : Point} (h : 0 < ρ p) (j : Idx) :
    HasFDerivAt (fun p => n p j) ((ρ p)⁻¹ • ((if j = 0 then 0 else pr j) - n p j • dir p)) p := by
  by_cases q : j = 0
  · subst q; simp only [n, ite_true, zero_smul, sub_zero, smul_zero]; exact hasFDerivAt_const _ _
  · have c : HasFDerivAt (fun p : Point => p j) (pr j) p := (pr j).hasFDerivAt
    have v : HasFDerivAt (fun p => (ρ p)⁻¹) _ p := (hasDerivAt_inv h.ne').comp_hasFDerivAt p (d_rho h)
    simp only [n, ite_eq_right q, div_eq_mul_inv]
    refine (c.fun_mul v).congr_fderiv ?_
    ext v
    simp only [_root_.sub_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
    field_simp; ring

theorem dir_axis {p : Point} (h : 0 < ρ p) (i : Idx) : dir p (axis (E b) i p) = b.G (ρ p) * n p i := by
  have u := unit h
  rw [axis_eq]
  simp only [dir, _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  fin_cases i <;> simp [o, δ, n] at u ⊢ <;> [linear_combination (b.G (ρ p) - 1) * (p 1/ρ p) * u; linear_combination (b.G (ρ p) - 1) * (p 2/ρ p) * u; linear_combination (b.G (ρ p) - 1) * (p 3/ρ p) * u]

theorem n_axis {p : Point} (h : 0 < ρ p) (i j : Idx) :
    fderiv ℝ (fun p => n p j) p (axis (E b) i p) = (ρ p)⁻¹ * (δ i j - n p i * n p j) := by
  rw [(d_n h j).fderiv]
  simp only [_root_.smul_apply, _root_.sub_apply, smul_eq_mul, dir_axis b h]
  congr 1
  by_cases q : j = 0
  · subst q; simp [δ, n]
  · simp only [ite_eq_right q, axis_eq, ContinuousLinearMap.proj_apply, o]
    ring

/-- Anything that depends only on the radius, along the frame. -/
theorem radial {p : Point} (h : 0 < ρ p) {F : ℝ → ℝ} {F' : ℝ} (d : HasDerivAt F F' (ρ p)) :
    HasFDerivAt (fun p => F (ρ p)) (F' • dir p) p := d.comp_hasFDerivAt p (d_rho h)

def G1 := deriv b.G

def G2 := deriv (deriv b.G)

theorem dG {s : ℝ} (h : s ∈ b.I) : HasDerivAt b.G (G1 b s) s := ((b.sm s h).differentiableAt (by norm_num)).hasDerivAt

theorem dG1 {s : ℝ} (h : s ∈ b.I) : HasDerivAt (G1 b) (G2 b s) s := by
  have : ContDiffAt ℝ 1 (deriv b.G) s := ((b.sm s h).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  exact (this.differentiableAt (by norm_num)).hasDerivAt

def comm (p : Point) (i j a : Idx) : ℝ :=
  -((b.G (ρ p) - 1)/ρ p) * (n p i * δ j a - n p j * δ i a) + o a * G1 b (ρ p) * (o j * n p i - o i * n p j)

theorem frame_bracket {p : Point} (hp : p ∈ region b) : bracket (E b) p = comm b p := by
  have h : 0 < ρ p := b.away _ hp
  have g := b.pos (ρ p)
  have dax (i j : Idx) : fderiv ℝ (axis (E b) j) p (axis (E b) i p) = fun a =>
      o j * o a * (-(b.G (ρ p)^2)⁻¹ * (G1 b (ρ p) * (b.G (ρ p) * n p i))) + (G1 b (ρ p) * (b.G (ρ p) * n p i)) * (n p j * n p a) +
        (b.G (ρ p) - 1) * ((ρ p)⁻¹ * (δ i j - n p i * n p j) * n p a + n p j * ((ρ p)⁻¹ * (δ i a - n p i * n p a))) := by
    have D (a : Idx) : HasFDerivAt (fun p => axis (E b) j p a)
        ((o j * o a) • ((-(b.G (ρ p)^2)⁻¹ * G1 b (ρ p)) • dir p) + ((n p j * n p a) • (G1 b (ρ p) • dir p) +
          (b.G (ρ p) - 1) • (n p a • fderiv ℝ (fun p => n p j) p + n p j • fderiv ℝ (fun p => n p a) p))) p := by
      have e : (fun p => axis (E b) j p a) = fun p => o j * o a * (b.G (ρ p))⁻¹ + δ j a + (b.G (ρ p) - 1) * (n p j * n p a) := by
        funext q; rw [axis_eq]; ring
      rw [e]
      have i1 := (radial h ((dG b hp).fun_inv g.ne')).const_mul (o j * o a)
      have i2 := (radial h ((dG b hp).sub_const 1))
      have i3 := ((d_n h j).differentiableAt.hasFDerivAt.fun_mul (d_n h a).differentiableAt.hasFDerivAt)
      refine ((i1.add_const (δ j a)).fun_add (i2.fun_mul i3)).congr_fderiv ?_
      ext v
      simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
      ring
    have P : HasFDerivAt (axis (E b) j) _ p := hasFDerivAt_pi.mpr D
    rw [P.fderiv]
    funext a
    simp only [ContinuousLinearMap.pi_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul, dir_axis b h, n_axis b h]
    ring
  funext i j a
  unfold bracket
  rw [dax, dax]
  change sign a * act (b.G (ρ p)) (b.G (ρ p))⁻¹ (n p) _ a = _
  have sy : δ i j = δ j i := by unfold δ; congr 1; exact propext ⟨fun ⟨x, y⟩ => ⟨x.symm, x ▸ y⟩, fun ⟨x, y⟩ => ⟨x.symm, x ▸ y⟩⟩
  have hn := unit h
  have n0 : n p 0 = 0 := rfl
  have r := h.ne'
  simp only [act, Pi.sub_apply, comm]
  rw [sy]
  generalize b.G (ρ p) = G at *
  generalize G1 b (ρ p) = H at *
  generalize ρ p = s at *
  by_cases q : a = 0
  · subst q
    simp only [ite_true, n0, sign, o, δ]
    by_cases u : i = 0 <;> by_cases w : j = 0 <;> simp [u, w, n0] <;> field_simp
  · have sa : sign a = 1 := ite_eq_right q
    have oa : o a = 0 := ite_eq_right q
    have pj : n p 1 * δ j 1 + n p 2 * δ j 2 + n p 3 * δ j 3 = n p j := by fin_cases j <;> simp [δ, n0]
    have pi : n p 1 * δ i 1 + n p 2 * δ i 2 + n p 3 * δ i 3 = n p i := by fin_cases i <;> simp [δ, n0]
    simp only [ite_eq_right q, sa, oa, show o 1 = 0 from rfl, show o 2 = 0 from rfl, show o 3 = 0 from rfl]
    generalize n p 1 = x at *
    generalize n p 2 = y at *
    generalize n p 3 = z at *
    linear_combination (G⁻¹-1)*n p a*(G-1)*s⁻¹*(n p j * pi - n p i * pj)

def Γ : Connection := fun p i j a =>
  -((b.G (ρ p) - 1)/ρ p) * (δ i j * n p a - δ i a * n p j) + o i * G1 b (ρ p) * (o j * n p a - o a * n p j)

theorem connection : Set.EqOn (levi (E b)) (Γ b) (region b) := by
  intro p hp
  funext i j a
  rw [levi, frame_bracket b hp]
  simp only [contorsion, comm, Γ]
  have sy (i j : Idx) : δ i j = δ j i := by unfold δ; congr 1; exact propext ⟨fun ⟨x, y⟩ => ⟨x.symm, x ▸ y⟩, fun ⟨x, y⟩ => ⟨x.symm, x ▸ y⟩⟩
  rw [sy j i, sy a j, sy a i]
  ring

theorem op : IsOpen (region b) := by
  have : Continuous ρ := by unfold ρ; fun_prop
  exact b.op.preimage this

theorem regular : Single.regular (patch b) := by
  have nsm {p : Point} (h : 0 < ρ p) (j : Idx) : ContDiffAt ℝ 2 (fun p => n p j) p := by
    unfold n
    by_cases q : j = 0
    · simp only [q, ite_true]; exact contDiffAt_const
    · simp only [ite_eq_right q]; exact (show ContDiffAt ℝ 2 (fun p : Point => p j) p by fun_prop).fun_div (rho_smooth h) h.ne'
  refine ⟨op b, ?_, levi_lorentz (E b) _, ?_, ?_⟩
  · obtain ⟨s, hs⟩ := b.ne
    refine ⟨Pi.single 1 s, ?_⟩
    change ρ _ ∈ b.I
    have : ρ (Pi.single 1 s) = s := by unfold ρ; simp [Real.sqrt_sq (b.away s hs).le]
    rw [this]; exact hs
  · intro p hp i
    have h : 0 < ρ p := b.away _ hp
    have gs : ContDiffAt ℝ 2 (fun p => b.G (ρ p)) p := (b.sm _ hp).comp p (rho_smooth h)
    change ContDiffAt ℝ 2 (axis (E b) i) p
    rw [axis_eq]
    refine contDiffAt_pi.mpr fun a => ?_
    exact ((contDiffAt_const.mul (gs.inv (b.pos _).ne')).add contDiffAt_const).add (((gs.sub contDiffAt_const).mul (nsm h i)).mul (nsm h a))
  · intro p hp
    have h : 0 < ρ p := b.away _ hp
    have gs : DifferentiableAt ℝ (fun p => b.G (ρ p)) p := ((b.sm _ hp).comp p (rho_smooth h)).differentiableAt (by norm_num)
    have nd (j) : DifferentiableAt ℝ (fun p => n p j) p := (d_n h j).differentiableAt
    have e : (fun y => ((patch b).E y).symm.toContinuousLinearMap) = fun y => ∑ i : Idx, (pr i).smulRight (act (b.G (ρ y)) (b.G (ρ y))⁻¹ (n y) (Pi.single i 1)) := by
      funext y; ext v a
      change act (b.G (ρ y)) (b.G (ρ y))⁻¹ (n y) v a = _
      simp only [Fin.sum_univ_four, act]
      fin_cases a <;> simp [act] <;> ring
    rw [e]
    refine DifferentiableAt.fun_sum fun i _ => ?_
    have : DifferentiableAt ℝ (fun y => act (b.G (ρ y)) (b.G (ρ y))⁻¹ (n y) (Pi.single i 1)) p := by
      refine differentiableAt_pi.mpr fun a => ?_
      unfold act
      split_ifs
      · exact gs.mul_const _
      · exact ((((gs.inv (b.pos _).ne').sub_const 1).mul (nd a)).mul ((((nd 1).mul_const _).add ((nd 2).mul_const _)).add ((nd 3).mul_const _))).const_add _
    exact (ContinuousLinearMap.smulRightL ℝ Point Point (pr i)).differentiableAt.comp p this

def Dq (p : Point) (i j : Idx) : ℝ :=
  -((G1 b (ρ p)/ρ p - (b.G (ρ p) - 1)/ρ p^2) * b.G (ρ p) * n p i * n p j + (b.G (ρ p) - 1)/ρ p * ((ρ p)⁻¹ * (δ i j - n p i * n p j)))

def Dz (p : Point) (i j : Idx) : ℝ :=
  G2 b (ρ p) * b.G (ρ p) * n p i * n p j + G1 b (ρ p) * ((ρ p)⁻¹ * (δ i j - n p i * n p j))

theorem along_Γ {p : Point} (hp : p ∈ region b) (i j k a : Idx) :
    along (E b) i (fun x => Γ b x j k a) p = δ j k * Dq b p i a - δ j a * Dq b p i k + o j * (o k * Dz b p i a - o a * Dz b p i k) := by
  have h : 0 < ρ p := b.away _ hp
  have q1 := radial h (((dG b hp).sub_const 1).fun_div (hasDerivAt_id' (ρ p)) h.ne')
  have z1 := radial h (dG1 b hp)
  have N (c) := (d_n h c).differentiableAt.hasFDerivAt
  have D := (q1.fun_neg.fun_mul (((N a).const_mul (δ j k)).fun_sub ((N k).const_mul (δ j a)))).fun_add
    ((z1.const_mul (o j)).fun_mul (((N a).const_mul (o k)).fun_sub ((N k).const_mul (o a))))
  unfold along
  have e : fderiv ℝ (fun x => Γ b x j k a) p = _ := D.fderiv
  rw [e]
  simp only [_root_.add_apply, _root_.sub_apply, _root_.neg_apply, _root_.smul_apply, smul_eq_mul, dir_axis b h, n_axis b h, Dq, Dz]
  field_simp; ring

def f (s : ℝ) := b.G s^2

/-- The Ricci tensor of any static round space, from its own connection. -/
theorem ricci {p : Point} (hp : p ∈ region b) (i a : Idx) :
    mixedRicci (curvature (E b) (levi (E b)) p) i a =
      o i * o a * (-2*b.G (ρ p)*G1 b (ρ p)/ρ p - b.G (ρ p)*G2 b (ρ p) - G1 b (ρ p)^2) +
      δ i a * ((1 - b.G (ρ p)^2)/ρ p^2 - 2*b.G (ρ p)*G1 b (ρ p)/ρ p) +
      n p i * n p a * ((b.G (ρ p)^2 - 1)/ρ p^2 - b.G (ρ p)*G2 b (ρ p) - G1 b (ρ p)^2) := by
  have h : 0 < ρ p := b.away _ hp
  have hn := unit h
  have n0 : n p 0 = 0 := rfl
  rw [curvature_congr (E b) (op b) (connection b) hp]
  simp only [mixedRicci, curvatureRicci, curvature, frame_bracket b hp, along_Γ b hp, Fin.sum_univ_four]
  simp only [Γ, comm, Dq, Dz, div_eq_mul_inv, ← inv_pow]
  generalize b.G (ρ p) = G at *
  generalize G1 b (ρ p) = G1 at *
  generalize G2 b (ρ p) = G2 at *
  generalize (ρ p)⁻¹ = u at *
  generalize n p = m at *
  fin_cases i <;> fin_cases a <;> simp [δ, o, sign, FieldTheory.Cartan.lorentzSign, n0]
  all_goals first
    | linear_combination (-2*G*G1*u - G*G2 - G1^2 + 3*G1*u) * hn
    | linear_combination (0) * hn
    | linear_combination (-G^2*u^2 - 2*G*G1*u + 4*G*u^2 + G1*u - 3*u^2) * hn

/-- The radial profile of a mass M at scale H. -/
def profile (H M s : ℝ) : ℝ := 1 - 2*M/s - H^2*s^2

/-- The Kottler patch with mass parameter M on the positive radii where the profile is positive. -/
def kottler (H M : ℝ) (some : ∃ s, 0 < s ∧ 0 < profile H M s) : Ball where
  G s := Real.sqrt (g (profile H M s))
  I := {s | 0 < s ∧ 0 < profile H M s}
  op := by
    rw [isOpen_iff_mem_nhds]
    intro s ⟨h, k⟩
    have c : ContinuousAt (profile H M) s := by
      unfold profile
      exact ((continuousAt_const.sub (continuousAt_const.div continuousAt_id h.ne')).sub (by fun_prop))
    exact Filter.inter_mem (lt_mem_nhds h) (c.eventually (lt_mem_nhds k))
  ne := some
  away s h := h.1
  pos s := Real.sqrt_pos.mpr (g_pos _)
  sm s h := by
    have c : ContDiffAt ℝ 2 (profile H M) s := by
      unfold profile
      exact ((contDiffAt_const.sub (contDiffAt_const.div contDiffAt_id h.1.ne')).sub (by fun_prop))
    refine (c.sqrt h.2.ne').congr_of_eventuallyEq ?_
    filter_upwards [c.continuousAt.eventually (lt_mem_nhds h.2)] with t ht
    rw [g_eq ht]
variable {H M : ℝ} (some : ∃ s, 0 < s ∧ 0 < profile H M s)

theorem slopes {s : ℝ} (h : s ∈ (kottler H M some).I) :
    (kottler H M some).G s^2 = 1 - 2*M/s - H^2*s^2 ∧
    2*(kottler H M some).G s * G1 (kottler H M some) s = 2*M/s^2 - 2*H^2*s ∧
    2*G1 (kottler H M some) s^2 + 2*(kottler H M some).G s * G2 (kottler H M some) s = -(4*M/s^3) - 2*H^2 := by
  let b := kottler H M some
  have val {t : ℝ} (ht : t ∈ b.I) : b.G t^2 = 1 - 2*M/t - H^2*t^2 := by
    change Real.sqrt (g (profile H M t))^2 = _
    rw [Real.sq_sqrt (g_pos _).le, g_eq ht.2]; rfl
  have near {t : ℝ} (ht : t ∈ b.I) : b.I ∈ nhds t := b.op.mem_nhds ht
  have one {t : ℝ} (ht : t ∈ b.I) : 2*b.G t * G1 b t = 2*M/t^2 - 2*H^2*t := by
    have n := (b.away t ht).ne'
    have l := ((dG b ht).fun_pow 2)
    have r : HasDerivAt (fun t => 1 - 2*M/t - H^2*t^2) (2*M/t^2 - 2*H^2*t) t := by
      refine ((((hasDerivAt_id' t).fun_inv n).const_mul (2*M)).const_sub 1 |>.fun_sub (((hasDerivAt_id' t).fun_pow 2).const_mul (H^2))).congr_deriv ?_
      field_simp; norm_num; ring
    have e : (fun t => b.G t^2) =ᶠ[nhds t] fun t => 1 - 2*M/t - H^2*t^2 := by
      filter_upwards [near ht] with q hq using val hq
    have := (l.congr_of_eventuallyEq e.symm).unique r
    rw [← this]; norm_num
  refine ⟨val h, one h, ?_⟩
  have n := (b.away s h).ne'
  have l := ((dG b h).const_mul 2).fun_mul (dG1 b h)
  have r : HasDerivAt (fun t => 2*M/t^2 - 2*H^2*t) (-(4*M/s^3) - 2*H^2) s := by
    refine (((((hasDerivAt_id' s).fun_pow 2).fun_inv (pow_ne_zero 2 n)).const_mul (2*M)).fun_sub ((hasDerivAt_id' s).const_mul (2*H^2))).congr_deriv ?_
    field_simp; norm_num; ring
  have e : (fun t => 2*b.G t * G1 b t) =ᶠ[nhds s] fun t => 2*M/t^2 - 2*H^2*t := by
    filter_upwards [near h] with q hq using one hq
  have := (l.congr_of_eventuallyEq e.symm).unique r
  rw [← this]; ring

/-- The Kottler metric satisfies the vacuum equation throughout the static region. -/
theorem vacuum {p : Point} (hp : p ∈ region (kottler H M some)) (i a : Idx) :
    mixedRicci (curvature (E (kottler H M some)) (levi (E (kottler H M some))) p) i a = if i = a then 3*H^2 else 0 := by
  obtain ⟨x, y, z⟩ := slopes some hp
  have h : 0 < ρ p := (kottler H M some).away _ hp
  rw [ricci _ hp]
  have a0 : -2*(kottler H M some).G (ρ p)*G1 (kottler H M some) (ρ p)/ρ p - (kottler H M some).G (ρ p)*G2 (kottler H M some) (ρ p) - G1 (kottler H M some) (ρ p)^2 = 3*H^2 := by
    have : -2*(kottler H M some).G (ρ p)*G1 (kottler H M some) (ρ p)/ρ p = -(2*M/ρ p^2 - 2*H^2*ρ p)/ρ p := by rw [← y]; ring
    rw [this]; field_simp at z ⊢; linear_combination -z/2
  have a1 : (1 - (kottler H M some).G (ρ p)^2)/ρ p^2 - 2*(kottler H M some).G (ρ p)*G1 (kottler H M some) (ρ p)/ρ p = 3*H^2 := by
    rw [x, y]; field_simp; ring
  have a2 : ((kottler H M some).G (ρ p)^2 - 1)/ρ p^2 - (kottler H M some).G (ρ p)*G2 (kottler H M some) (ρ p) - G1 (kottler H M some) (ρ p)^2 = 0 := by
    linear_combination a0 - a1
  rw [a0, a1, a2]
  fin_cases i <;> fin_cases a <;> simp [o, δ]

section
open Set

/-- An angle driven by P and turned back by Q sin 2α has a solution across the whole of any interval. -/
theorem piece {P Q : ℝ → ℝ} (α0 : ℝ) {c d t : ℝ} (ct : c < t) (td : t < d) (hP : ContinuousOn P (Icc c d)) (hQ : ContinuousOn Q (Icc c d)) :
    ∃ α : ℝ → ℝ, α t = α0 ∧ ∀ s ∈ Ioo c d, HasDerivAt α (P s - Q s * Real.sin (2*α s)) s := by
  obtain ⟨p, hp⟩ := isCompact_Icc.exists_bound_of_continuousOn hP
  obtain ⟨q, hq⟩ := isCompact_Icc.exists_bound_of_continuousOn hQ
  have tm : t ∈ Icc c d := ⟨ct.le, td.le⟩
  have p0 : 0 ≤ p := (norm_nonneg _).trans (hp t tm)
  have q0 : 0 ≤ q := (norm_nonneg _).trans (hq t tm)
  have m0 : 0 ≤ max (d - t) (t - c) := le_max_of_le_left (by linarith)
  have pl : IsPicardLindelof (fun s y => P s - Q s * Real.sin (2*y)) (⟨t, tm⟩ : Icc c d) α0
      (⟨(p+q) * max (d - t) (t - c), by positivity⟩ : NNReal) 0 ⟨p+q, by positivity⟩ ⟨2*q, by positivity⟩ := by
    constructor
    · intro s hs
      refine LipschitzOnWith.of_dist_le_mul fun x _ y _ => ?_
      rw [Real.dist_eq, Real.dist_eq]
      have l : |Real.sin (2*y) - Real.sin (2*x)| ≤ |2*y - 2*x| := by
        have := Real.lipschitzWith_sin.dist_le_mul (2*y) (2*x)
        simpa [Real.dist_eq] using this
      have b := hq s hs
      rw [Real.norm_eq_abs] at b
      calc |P s - Q s * Real.sin (2*x) - (P s - Q s * Real.sin (2*y))| = |Q s| * |Real.sin (2*y) - Real.sin (2*x)| := by rw [← abs_mul]; congr 1; ring
        _ ≤ q * |2*y - 2*x| := mul_le_mul b l (abs_nonneg _) q0
        _ = 2*q * |x - y| := by rw [← mul_sub, abs_mul, abs_sub_comm y x, abs_of_pos two_pos]; ring
    · intro y _
      exact hP.sub (hQ.mul continuousOn_const)
    · intro s hs y _
      have a := hp s hs
      have b := hq s hs
      rw [Real.norm_eq_abs] at a b ⊢
      change _ ≤ p + q
      refine (abs_sub _ _).trans (add_le_add a ?_)
      rw [abs_mul]
      exact (mul_le_mul b (Real.abs_sin_le_one _) (abs_nonneg _) q0).trans (mul_one q).le
    · change (p+q) * max (d - t) (t - c) ≤ (p+q) * max (d - t) (t - c) - 0
      rw [sub_zero]
  obtain ⟨α, a0, ha⟩ := pl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨α, a0, fun s hs => (ha s ⟨hs.1.le, hs.2.le⟩).hasDerivAt (Icc_mem_nhds hs.1 hs.2)⟩

theorem flow {I : Set ℝ} (op : IsOpen I) (conn : I.OrdConnected) {P Q : ℝ → ℝ} (hP : ContinuousOn P I) (hQ : ContinuousOn Q I)
    {t : ℝ} (ht : t ∈ I) (α0 : ℝ) : ∃ α : ℝ → ℝ, α t = α0 ∧ ∀ s ∈ I, HasDerivAt α (P s - Q s * Real.sin (2*α s)) s := by
  have room (s : ℝ) (hs : s ∈ I) : ∃ c d, c < t ∧ t < d ∧ s ∈ Ioo c d ∧ Icc c d ⊆ I := by
    have l : min s t ∈ I := by rcases min_choice s t with h | h <;> rw [h] <;> assumption
    have r : max s t ∈ I := by rcases max_choice s t with h | h <;> rw [h] <;> assumption
    obtain ⟨e, he, hb⟩ := Metric.isOpen_iff.mp op _ l
    obtain ⟨e', he', hb'⟩ := Metric.isOpen_iff.mp op _ r
    refine ⟨min s t - e/2, max s t + e'/2, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
    · linarith [min_le_right s t]
    · linarith [le_max_right s t]
    · linarith [min_le_left s t]
    · linarith [le_max_left s t]
    · refine conn.out (hb ?_) (hb' ?_)
      · rw [Metric.mem_ball, Real.dist_eq, show min s t - e/2 - min s t = -(e/2) by ring, abs_neg, abs_of_pos (by linarith)]; linarith
      · rw [Metric.mem_ball, Real.dist_eq, show max s t + e'/2 - max s t = e'/2 by ring, abs_of_pos (by linarith)]; linarith
  choose! c d h1 h2 h3 h4 using room
  have sol (s : ℝ) (hs : s ∈ I) := piece α0 (h1 s hs) (h2 s hs) (hP.mono (h4 s hs)) (hQ.mono (h4 s hs))
  choose! A a0 dA using sol
  have same (s : ℝ) (hs : s ∈ I) (r : ℝ) (hr : r ∈ Ioo (c s) (d s)) : A r r = A s r := by
    have rI : r ∈ I := h4 s hs ⟨hr.1.le, hr.2.le⟩
    obtain ⟨k, hk⟩ := isCompact_Icc.exists_bound_of_continuousOn (hQ.mono (h4 s hs))
    have k0 : 0 ≤ k := (norm_nonneg _).trans (hk r ⟨hr.1.le, hr.2.le⟩)
    let x := max (c r) (c s)
    let z := min (d r) (d s)
    have inr : ∀ q ∈ Ioo x z, q ∈ Ioo (c r) (d r) := fun q hq => ⟨(le_max_left _ _).trans_lt hq.1, hq.2.trans_le (min_le_left _ _)⟩
    have ins : ∀ q ∈ Ioo x z, q ∈ Ioo (c s) (d s) := fun q hq => ⟨(le_max_right _ _).trans_lt hq.1, hq.2.trans_le (min_le_right _ _)⟩
    have u := ODE_solution_unique_of_mem_Ioo (v := fun s y => P s - Q s * Real.sin (2*y)) (s := fun _ => univ) (K := ⟨2*k, by positivity⟩)
      (a := x) (b := z) (t₀ := t) (f := A r) (g := A s) (fun q hq => by
        refine LipschitzOnWith.of_dist_le_mul fun a _ b _ => ?_
        rw [Real.dist_eq, Real.dist_eq]
        have l : |Real.sin (2*b) - Real.sin (2*a)| ≤ |2*b - 2*a| := by
          have := Real.lipschitzWith_sin.dist_le_mul (2*b) (2*a)
          simpa [Real.dist_eq] using this
        have m := hk q ⟨(ins q hq).1.le, (ins q hq).2.le⟩
        rw [Real.norm_eq_abs] at m
        calc |P q - Q q * Real.sin (2*a) - (P q - Q q * Real.sin (2*b))| = |Q q| * |Real.sin (2*b) - Real.sin (2*a)| := by rw [← abs_mul]; congr 1; ring
          _ ≤ k * |2*b - 2*a| := mul_le_mul m l (abs_nonneg _) k0
          _ = 2*k * |a - b| := by rw [← mul_sub, abs_mul, abs_sub_comm b a, abs_of_pos two_pos]; ring)
      ⟨max_lt (h1 r rI) (h1 s hs), lt_min (h2 r rI) (h2 s hs)⟩
      (fun q hq => ⟨dA r rI q (inr q hq), mem_univ _⟩) (fun q hq => ⟨dA s hs q (ins q hq), mem_univ _⟩)
      ((a0 r rI).trans (a0 s hs).symm)
    exact u ⟨max_lt (h3 r rI).1 hr.1, lt_min (h3 r rI).2 hr.2⟩
  refine ⟨fun s => A s s, a0 t ht, fun s hs => ?_⟩
  refine (dA s hs s (h3 s hs)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds (h3 s hs).1 (h3 s hs).2] with r hr using same s hs r hr

end

theorem trace {p : Point} (hp : p ∈ region b) (a : Idx) : ∑ c, sign c * bracket (E b) p a c c =
    -(2*((b.G (ρ p) - 1)/ρ p) + G1 b (ρ p)) * n p a := by
  rw [frame_bracket b hp]
  have n0 : n p 0 = 0 := rfl
  simp only [comm, Fin.sum_univ_four]
  fin_cases a <;> simp [sign, δ, o, n0] <;> ring

/-- The spin turned into the radial direction. -/
def N (p : Point) (χ : Fin 2 → ℂ) : Fin 2 → ℂ := ∑ k : Idx, (n p k : ℂ) • (S k *ᵥ χ)

def wave (ω : ℝ) (A B : ℝ → ℂ) (χ : Fin 2 → ℂ) (p : Point) : Fin 2 → ℂ :=
  Complex.exp (-(Complex.I*ω)*p 0) • (A (ρ p) • χ + B (ρ p) • N p χ)

theorem wave_d {p : Point} (h : 0 < ρ p) (ω : ℝ) {A B : ℝ → ℂ} {A1 B1 : ℂ} (χ : Fin 2 → ℂ)
    (hA : HasDerivAt A A1 (ρ p)) (hB : HasDerivAt B B1 (ρ p)) :
    DifferentiableAt ℝ (wave ω A B χ) p ∧ ∀ a, fderiv ℝ (wave ω A B χ) p (axis (E b) a p) =
      (o a * (b.G (ρ p))⁻¹ : ℝ) • (-(Complex.I*ω)) • wave ω A B χ p + Complex.exp (-(Complex.I*ω)*p 0) •
        (((b.G (ρ p) * n p a : ℝ) : ℂ) • (A1 • χ + B1 • N p χ) + B (ρ p) • ∑ k : Idx, (((ρ p)⁻¹ * (δ a k - n p a * n p k) : ℝ) : ℂ) • (S k *ᵥ χ)) := by
  have e0 : HasFDerivAt (fun p : Point => Complex.exp (-(Complex.I*ω)*p 0))
      ((pr 0).smulRight (-(Complex.I*ω) * Complex.exp (-(Complex.I*ω)*p 0))) p := by
    have l : HasFDerivAt (fun p : Point => ((p 0 : ℝ) : ℂ)) (Complex.ofRealCLM.comp (pr 0)) p := (Complex.ofRealCLM.comp (pr 0)).hasFDerivAt
    refine ((l.const_mul (-(Complex.I*ω))).cexp).congr_fderiv ?_
    ext v; simp; ring
  have a0 : HasFDerivAt (fun p => A (ρ p)) ((dir p).smulRight A1) p := by
    refine (hA.hasFDerivAt.comp p (d_rho h)).congr_fderiv ?_
    ext v; simp
  have b0 : HasFDerivAt (fun p => B (ρ p)) ((dir p).smulRight B1) p := by
    refine (hB.hasFDerivAt.comp p (d_rho h)).congr_fderiv ?_
    ext v; simp
  have k0 (k : Idx) : HasFDerivAt (fun p => ((n p k : ℝ) : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ (fun p => n p k) p)) p :=
    Complex.ofRealCLM.hasFDerivAt.comp p (d_n h k).differentiableAt.hasFDerivAt
  have n0 : HasFDerivAt (fun p => N p χ) (∑ k : Idx, (Complex.ofRealCLM.comp (fderiv ℝ (fun p => n p k) p)).smulRight (S k *ᵥ χ)) p :=
    HasFDerivAt.fun_sum fun k _ => (k0 k).smul_const (S k *ᵥ χ)
  have D := e0.fun_smul ((a0.smul_const χ).fun_add (b0.fun_smul n0))
  refine ⟨D.differentiableAt, fun a => ?_⟩
  have ax0 : axis (E b) a p 0 = o a * (b.G (ρ p))⁻¹ := by
    rw [axis_eq]; change o a * o 0 * _ + δ a 0 + _ * n p a * n p 0 = _
    have : δ a 0 = 0 := ite_eq_right fun ⟨x, y⟩ => y x
    rw [this, show n p 0 = 0 from rfl, show o 0 = 1 from rfl]; ring
  have E1 : fderiv ℝ (wave ω A B χ) p = _ := D.fderiv
  rw [E1]
  funext i
  simp only [_root_.add_apply, _root_.smul_apply, _root_.sum_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    dir_axis b h, n_axis b h, ContinuousLinearMap.proj_apply, ax0, Complex.ofRealCLM_apply, wave, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Complex.real_smul]
  push_cast
  ring

theorem N_add (p : Point) (x y : Fin 2 → ℂ) : N p (x + y) = N p x + N p y := by
  simp only [N, mulVec_add, smul_add, Finset.sum_add_distrib]

theorem N_smul (p : Point) (c : ℂ) (x : Fin 2 → ℂ) : N p (c • x) = c • N p x := by
  simp only [N, mulVec_smul, Finset.smul_sum, smul_comm c]

theorem N_zero (p : Point) (χ : Fin 2 → ℂ) : N p χ 0 = -(n p 1:ℂ)*χ 0 + Complex.I*n p 2*χ 1 - n p 3*χ 1 := by
  have n0 : n p 0 = 0 := rfl
  simp [N, Fin.sum_univ_four, S, n0, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

theorem N_one (p : Point) (χ : Fin 2 → ℂ) : N p χ 1 = -Complex.I*n p 2*χ 0 - n p 3*χ 0 + n p 1*χ 1 := by
  have n0 : n p 0 = 0 := rfl
  simp [N, Fin.sum_univ_four, S, n0, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

theorem N_N {p : Point} (h : 0 < ρ p) (χ : Fin 2 → ℂ) : N p (N p χ) = χ := by
  have hn : (n p 1:ℂ)^2 + (n p 2:ℂ)^2 + (n p 3:ℂ)^2 = 1 := by exact_mod_cast unit h
  funext i
  fin_cases i
  · change N p (N p χ) 0 = χ 0
    rw [N_zero, N_zero, N_one]
    linear_combination χ 0 * hn - (n p 2:ℂ)^2*χ 0*Complex.I_sq
  · change N p (N p χ) 1 = χ 1
    rw [N_one, N_zero, N_one]
    linear_combination χ 1 * hn - (n p 2:ℂ)^2*χ 1*Complex.I_sq

theorem three (χ : Fin 2 → ℂ) : ∑ a, S a *ᵥ ∑ k, ((δ a k : ℝ) : ℂ) • (S k *ᵥ χ) = (3:ℂ) • χ := by
  have q (a : Idx) : S a *ᵥ ∑ k, ((δ a k : ℝ) : ℂ) • (S k *ᵥ χ) = ((if a = 0 then 0 else 1 : ℂ)) • χ := by
    have e : ∑ k, ((δ a k : ℝ) : ℂ) • (S k *ᵥ χ) = (if a = 0 then 0 else 1 : ℂ) • (S a *ᵥ χ) := by
      rw [Finset.sum_eq_single a]
      · congr 1; unfold δ; by_cases w : a = 0 <;> simp [w]
      · intro k _ w
        have : δ a k = 0 := ite_eq_right fun x => w x.1.symm
        rw [this, Complex.ofReal_zero, zero_smul]
      · intro w; exact absurd (Finset.mem_univ a) w
    rw [e, mulVec_smul, mulVec_mulVec]
    have : S a * S a = 1 := by
      ext i j; fin_cases a <;> fin_cases i <;> fin_cases j <;> simp [S, Matrix.mul_apply, Fin.sum_univ_two]
    rw [this, one_mulVec]
  rw [Finset.sum_congr rfl fun a _ => q a, Fin.sum_univ_four]
  funext i; simp; ring

theorem gather (p : Point) (P W χ : Fin 2 → ℂ) (c : ℂ) :
    ∑ a, S a *ᵥ (((o a : ℝ) : ℂ) • P + ((n p a : ℝ) : ℂ) • W + c • ∑ k, ((δ a k : ℝ) : ℂ) • (S k *ᵥ χ)) = P + N p W + (3*c) • χ := by
  simp only [mulVec_add, mulVec_smul, Finset.sum_add_distrib, ← Finset.smul_sum, three, smul_smul]
  congr 1
  · congr 1
    rw [Finset.sum_eq_single 0]
    · have : S 0 = 1 := rfl
      rw [this, one_mulVec]; simp [o]
    · intro k _ w
      have : o k = 0 := ite_eq_right w
      rw [this, Complex.ofReal_zero, zero_smul]
    · intro w; exact absurd (Finset.mem_univ _) w
  · rw [mul_comm]

/-- The two radial equations, as the part of the field equation along the spin and along the turned spin. -/
theorem parts {p : Point} (hp : p ∈ region b) (ω : ℝ) {A B : ℝ → ℂ} {a1 b1 : ℂ} (hA : HasDerivAt A a1 (ρ p)) (hB : HasDerivAt B b1 (ρ p)) (χ : Fin 2 → ℂ) :
    ∑ a, S a *ᵥ (fderiv ℝ (wave ω A B χ) p (axis (E b) a p) + lift (levi (E b) p) a *ᵥ wave ω A B χ p) =
      Complex.exp (-(Complex.I*ω)*p 0) • ((-(Complex.I*ω)*A (ρ p)/b.G (ρ p) + b.G (ρ p)*b1 + 2*B (ρ p)/ρ p + ((b.G (ρ p) - 1)/ρ p + G1 b (ρ p)/2)*B (ρ p)) • χ +
        (-(Complex.I*ω)*B (ρ p)/b.G (ρ p) + b.G (ρ p)*a1 + ((b.G (ρ p) - 1)/ρ p + G1 b (ρ p)/2)*A (ρ p)) • N p χ) := by
  have h : 0 < ρ p := b.away _ hp
  obtain ⟨d, D⟩ := wave_d b h ω χ hA hB
  have t := total (bracket (E b) p) (by intro a c e; rw [frame_bracket b hp]; simp only [comm]; ring)
    (by
      intro a c e x y z; rw [frame_bracket b hp]
      have q1 : δ c e = 0 := ite_eq_right fun w => y w.1
      have q2 : δ a e = 0 := ite_eq_right fun w => z w.1
      simp only [comm, q1, q2, o]
      by_cases w : e = 0
      · subst w; rw [ite_eq_right y, ite_eq_right z]; ring
      · rw [ite_eq_right w]; ring)
  have t' : ∑ a, S a *ᵥ (lift (levi (E b) p) a *ᵥ wave ω A B χ p) = (((b.G (ρ p) - 1)/ρ p + G1 b (ρ p)/2 : ℝ) : ℂ) • N p (wave ω A B χ p) := by
    simp only [mulVec_mulVec]
    rw [← Matrix.sum_mulVec]
    change (∑ a, S a * lift (contorsion (bracket (E b) p)) a) *ᵥ _ = _
    rw [t]
    simp only [trace b hp, N, smul_mulVec, Matrix.sum_mulVec, Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1; push_cast; ring
  simp only [mulVec_add, Finset.sum_add_distrib]
  rw [t']
  have D' (a : Idx) : fderiv ℝ (wave ω A B χ) p (axis (E b) a p) =
      ((o a : ℝ) : ℂ) • ((((b.G (ρ p))⁻¹ : ℝ) : ℂ) • (-(Complex.I*ω)) • wave ω A B χ p) +
      ((n p a : ℝ) : ℂ) • (Complex.exp (-(Complex.I*ω)*p 0) • ((b.G (ρ p) : ℂ) • (a1 • χ + b1 • N p χ) - (B (ρ p) * (((ρ p)⁻¹ : ℝ) : ℂ)) • N p χ)) +
      (Complex.exp (-(Complex.I*ω)*p 0) * B (ρ p) * (((ρ p)⁻¹ : ℝ) : ℂ)) • ∑ k, ((δ a k : ℝ) : ℂ) • (S k *ᵥ χ) := by
    rw [D]
    funext i
    simp only [N, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul, Fin.sum_univ_four]
    push_cast; ring
  simp only [D']
  rw [gather p]
  have gn : (b.G (ρ p) : ℂ) ≠ 0 := by exact_mod_cast (b.pos _).ne'
  have rn : (ρ p : ℂ) ≠ 0 := by exact_mod_cast h.ne'
  simp only [wave, sub_eq_add_neg, ← neg_smul, N_add, N_smul, N_N h]
  generalize N p χ = ν
  generalize Complex.exp (-(Complex.I*ω)*p 0) = ex
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

/-- A spinor constant along time and radius with angular equation of index l. -/
structure Angular (l : ℝ) (Y : Point → Fin 2 → ℂ) : Prop where
  diff : ∀ p, 0 < ρ p → DifferentiableAt ℝ Y p
  still : ∀ p, 0 < ρ p → fderiv ℝ Y p (Pi.single 0 1) = 0
  level : ∀ p, 0 < ρ p → fderiv ℝ Y p (n p) = 0
  turned : ∀ p, 0 < ρ p → ∑ k, S k *ᵥ fderiv ℝ Y p (Pi.single k 1) = (-(l/ρ p : ℝ) : ℂ) • N p (Y p)

def turnBy (k : Idx) : (Fin 2 → ℂ) →L[ℝ] (Fin 2 → ℂ) := ((Matrix.mulVecLin (S k)).restrictScalars ℝ).toContinuousLinearMap

theorem swap (p : Point) (u : Idx → Fin 2 → ℂ) (z : u 0 = 0) :
    ∑ a, S a *ᵥ N p (u a) = -N p (∑ a, S a *ᵥ u a) + (2:ℂ) • ∑ a, ((n p a : ℝ) : ℂ) • u a := by
  have n0 : n p 0 = 0 := rfl
  have I2 := Complex.I_sq
  funext i
  fin_cases i
  · change (∑ a, S a *ᵥ N p (u a)) 0 = -(N p (∑ a, S a *ᵥ u a) 0) + 2 * (∑ a, ((n p a : ℝ) : ℂ) • u a) 0
    rw [N_zero]
    simp only [Fin.sum_univ_four, z, n0, Pi.add_apply, Pi.smul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, N_zero, N_one, smul_eq_mul]
    simp [S]; ring_nf; simp only [I2]; ring
  · change (∑ a, S a *ᵥ N p (u a)) 1 = -(N p (∑ a, S a *ᵥ u a) 1) + 2 * (∑ a, ((n p a : ℝ) : ℂ) • u a) 1
    rw [N_one]
    simp only [Fin.sum_univ_four, z, n0, Pi.add_apply, Pi.smul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, N_zero, N_one, smul_eq_mul]
    simp [S]; ring_nf; simp only [I2]; ring

/-- The field with radial parts A and B on the angular pattern Y. -/
def swirl (ω : ℝ) (A B : ℝ → ℂ) (Y : Point → Fin 2 → ℂ) (p : Point) : Fin 2 → ℂ := wave ω A B (Y p) p

theorem swirl_d {p : Point} (h : 0 < ρ p) (ω : ℝ) {A B : ℝ → ℂ} {a1 b1 : ℂ} {Y : Point → Fin 2 → ℂ} (dY : DifferentiableAt ℝ Y p)
    (hA : HasDerivAt A a1 (ρ p)) (hB : HasDerivAt B b1 (ρ p)) : DifferentiableAt ℝ (swirl ω A B Y) p ∧ ∀ w,
      fderiv ℝ (swirl ω A B Y) p w = fderiv ℝ (wave ω A B (Y p)) p w +
        Complex.exp (-(Complex.I*ω)*p 0) • (A (ρ p) • fderiv ℝ Y p w + B (ρ p) • N p (fderiv ℝ Y p w)) := by
  let T (k : Idx) : (Fin 2 → ℂ) →L[ℝ] (Fin 2 → ℂ) := turnBy k
  have e0 : DifferentiableAt ℝ (fun p : Point => Complex.exp (-(Complex.I*ω)*p 0)) p := by
    have l : DifferentiableAt ℝ (fun p : Point => ((p 0 : ℝ) : ℂ)) p := (Complex.ofRealCLM.comp (pr 0)).differentiableAt
    exact (l.const_mul _).cexp
  have a0 : DifferentiableAt ℝ (fun p => A (ρ p)) p := hA.differentiableAt.comp p (d_rho h).differentiableAt
  have b0 : DifferentiableAt ℝ (fun p => B (ρ p)) p := hB.differentiableAt.comp p (d_rho h).differentiableAt
  have k0 (k : Idx) : DifferentiableAt ℝ (fun p => ((n p k : ℝ) : ℂ)) p := Complex.ofRealCLM.differentiableAt.comp p (d_n h k).differentiableAt
  have tY (k : Idx) : HasFDerivAt (fun p => S k *ᵥ Y p) ((T k).comp (fderiv ℝ Y p)) p := (T k).hasFDerivAt.comp p dY.hasFDerivAt
  have mk (Z : Point → Fin 2 → ℂ) (Z' : Point →L[ℝ] Fin 2 → ℂ) (dZ : HasFDerivAt Z Z' p) : HasFDerivAt (swirl ω A B Z)
      (Complex.exp (-(Complex.I*ω)*p 0) • ((A (ρ p) • Z' + (fderiv ℝ (fun p => A (ρ p)) p).smulRight (Z p)) +
        (B (ρ p) • (∑ k : Idx, (((n p k : ℝ) : ℂ) • (T k).comp Z' + (fderiv ℝ (fun p => ((n p k : ℝ) : ℂ)) p).smulRight (S k *ᵥ Z p))) + (fderiv ℝ (fun p => B (ρ p)) p).smulRight (N p (Z p)))) +
        (fderiv ℝ (fun p : Point => Complex.exp (-(Complex.I*ω)*p 0)) p).smulRight (A (ρ p) • Z p + B (ρ p) • N p (Z p))) p := by
    have tZ (k : Idx) : HasFDerivAt (fun p => S k *ᵥ Z p) ((T k).comp Z') p := (T k).hasFDerivAt.comp p dZ
    have nZ : HasFDerivAt (fun p => N p (Z p)) _ p := HasFDerivAt.fun_sum (u := Finset.univ) fun k _ => (k0 k).hasFDerivAt.fun_smul (tZ k)
    exact e0.hasFDerivAt.fun_smul ((a0.hasFDerivAt.fun_smul dZ).fun_add (b0.hasFDerivAt.fun_smul nZ))
  have m1 := mk Y _ dY.hasFDerivAt
  have m2 : HasFDerivAt (wave ω A B (Y p)) _ p := mk (fun _ => Y p) 0 (hasFDerivAt_const _ _)
  refine ⟨m1.differentiableAt, fun w => ?_⟩
  rw [m1.fderiv, m2.fderiv]
  have t (k : Idx) (x) : T k x = S k *ᵥ x := rfl
  funext i
  simp only [_root_.add_apply, _root_.smul_apply, _root_.sum_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply, _root_.zero_apply,
    mulVec_zero, smul_zero, zero_add, Pi.zero_apply, t, N, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.sum_add_distrib]
  ring

/-- The two radial equations at index l give a solution of the field equation. -/
theorem solves {l : ℝ} (ω : ℝ) {A B A1 B1 : ℝ → ℂ} (hA : ∀ s ∈ b.I, HasDerivAt A (A1 s) s) (hB : ∀ s ∈ b.I, HasDerivAt B (B1 s) s)
    (e1 : ∀ s ∈ b.I, -(Complex.I*ω)*A s/b.G s + b.G s*B1 s + (l+2)*B s/s + ((b.G s - 1)/s + G1 b s/2)*B s = 0)
    (e2 : ∀ s ∈ b.I, -(Complex.I*ω)*B s/b.G s + b.G s*A1 s - l*A s/s + ((b.G s - 1)/s + G1 b s/2)*A s = 0) {Y : Point → Fin 2 → ℂ} (ang : Angular l Y) :
    Solves (patch b) (swirl ω A B Y) := by
  intro p hp
  have h : 0 < ρ p := b.away _ hp
  obtain ⟨d, D⟩ := swirl_d h ω (ang.diff p h) (hA _ hp) (hB _ hp)
  refine ⟨d, ?_⟩
  change ∑ a, S a *ᵥ (fderiv ℝ (swirl ω A B Y) p (axis (E b) a p) + lift (levi (E b) p) a *ᵥ wave ω A B (Y p) p) = 0
  let u (a : Idx) := fderiv ℝ Y p (Pi.single a 1)
  have u0 : u 0 = 0 := ang.still p h
  have along (a : Idx) : fderiv ℝ Y p (axis (E b) a p) = u a := by
    have e : axis (E b) a p = (o a * (b.G (ρ p))⁻¹) • (Pi.single 0 1 : Point) + (if a = 0 then 0 else Pi.single a 1) + ((b.G (ρ p) - 1) * n p a) • n p := by
      rw [axis_eq]; funext c
      by_cases q : a = 0
      · subst q; by_cases r : c = 0
        · subst r; simp [o, δ, n]
        · simp [o, δ, n, r]
      · by_cases r : c = a
        · subst r; simp [o, δ, q]
        · simp [o, δ, q, r, Ne.symm r]
    rw [e, map_add, map_add, map_smul, map_smul, ang.still p h, ang.level p h, smul_zero, smul_zero, add_zero, zero_add]
    by_cases q : a = 0
    · subst q; rw [ite_eq_left rfl, map_zero]; exact u0.symm
    · rw [ite_eq_right q]
  have nu : ∑ a, ((n p a : ℝ) : ℂ) • u a = 0 := by
    have q : n p = ∑ a, n p a • (Pi.single a 1 : Point) := by
      funext c; simp [Finset.sum_apply, Pi.single_apply]
    have := ang.level p h
    rw [q, map_sum] at this
    rw [← this]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul]; exact Complex.coe_smul _ _
  have su : ∑ a, S a *ᵥ u a = (-(l/ρ p : ℝ) : ℂ) • N p (Y p) := ang.turned p h
  have whole : ∑ a, S a *ᵥ (fderiv ℝ (swirl ω A B Y) p (axis (E b) a p) + lift (levi (E b) p) a *ᵥ wave ω A B (Y p) p) =
      ∑ a, S a *ᵥ (fderiv ℝ (wave ω A B (Y p)) p (axis (E b) a p) + lift (levi (E b) p) a *ᵥ wave ω A B (Y p) p) +
        Complex.exp (-(Complex.I*ω)*p 0) • (A (ρ p) • ∑ a, S a *ᵥ u a + B (ρ p) • ∑ a, S a *ᵥ N p (u a)) := by
    simp only [D, along, mulVec_add, mulVec_smul, Finset.sum_add_distrib, Finset.smul_sum, smul_add]
    abel
  rw [whole, parts b hp ω (hA _ hp) (hB _ hp), swap p u u0, nu, su, N_smul, N_N h, smul_zero, add_zero]
  have f1 := e1 _ hp
  have f2 := e2 _ hp
  generalize N p (Y p) = ν
  generalize Complex.exp (-(Complex.I*ω)*p 0) = ex
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, Pi.zero_apply]
  push_cast
  linear_combination (ex*Y p i)*f1 + (ex*ν i)*f2

/-- A homogeneous field P of degree l with σ·∂P = 0 in flat space gives an angular mode of index l. -/
theorem pattern {l : ℕ} {P : Point → Fin 2 → ℂ} (d : Differentiable ℝ P) (still : ∀ p, fderiv ℝ P p (Pi.single 0 1) = 0)
    (degree : ∀ p, fderiv ℝ P p (ρ p • n p) = (l:ℝ) • P p) (flat : ∀ p, ∑ k, S k *ᵥ fderiv ℝ P p (Pi.single k 1) = 0) :
    Angular l fun p => ((ρ p)^l)⁻¹ • P p := by
  have D {p : Point} (h : 0 < ρ p) : HasFDerivAt (fun p => ((ρ p)^l)⁻¹ • P p)
      (((ρ p)^l)⁻¹ • fderiv ℝ P p + ((-(l:ℝ)/ρ p*((ρ p)^l)⁻¹) • dir p).smulRight (P p)) p := by
    have a : HasDerivAt (fun s => (s^l)⁻¹) (-(l:ℝ)/ρ p*((ρ p)^l)⁻¹) (ρ p) := by
      refine ((hasDerivAt_pow l (ρ p)).fun_inv (pow_pos h l).ne').congr_deriv ?_
      rcases l with _ | l
      · simp
      · have := h.ne'
        rw [Nat.add_sub_cancel]; field_simp; ring
    exact (a.comp_hasFDerivAt p (d_rho h)).fun_smul (d p).hasFDerivAt
  have dn {p : Point} (h : 0 < ρ p) : dir p (n p) = 1 := by
    have := unit h
    simp only [dir, _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]; linarith
  have ds (p : Point) (k : Idx) : dir p (Pi.single k 1) = n p k := by
    fin_cases k <;> simp [dir, n]
  refine ⟨fun p h => (D h).differentiableAt, fun p h => ?_, fun p h => ?_, fun p h => ?_⟩
  · rw [(D h).fderiv]
    simp [still, ds, n]
  · have e : fderiv ℝ P p (n p) = ((l:ℝ)/ρ p) • P p := by
      have := degree p
      rw [map_smul] at this
      rw [div_eq_inv_mul, mul_smul, ← this, smul_smul, inv_mul_cancel₀ h.ne', one_smul]
    rw [(D h).fderiv, _root_.add_apply, _root_.smul_apply, e, ContinuousLinearMap.smulRight_apply, _root_.smul_apply, dn h, smul_smul, ← add_smul]
    convert zero_smul ℝ (P p) using 2
    simp; ring
  · rw [(D h).fderiv]
    have t (k : Idx) : S k *ᵥ (((ρ p)^l)⁻¹ • fderiv ℝ P p + ((-(l:ℝ)/ρ p*((ρ p)^l)⁻¹) • dir p).smulRight (P p)) (Pi.single k 1) =
        (((ρ p)^l)⁻¹ : ℝ) • (S k *ᵥ fderiv ℝ P p (Pi.single k 1)) + (-(l:ℝ)/ρ p*((ρ p)^l)⁻¹) • (((n p k : ℝ) : ℂ) • (S k *ᵥ P p)) := by
      rw [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply, _root_.smul_apply, ds, mulVec_add, mulVec_smul, smul_eq_mul, mulVec_smul, mul_smul]
      rfl
    simp only [t, Finset.sum_add_distrib, ← Finset.smul_sum, flat, smul_zero, zero_add]
    change _ • N p (P p) = (-(l/ρ p : ℝ) : ℂ) • N p ((((ρ p)^l)⁻¹ : ℝ) • P p)
    rw [← Complex.coe_smul, ← Complex.coe_smul, N_smul, smul_smul]
    congr 1; push_cast; ring

/-- A nonzero pattern for every l: (x₂ + i x₃)^l in the second component. -/
def top (l : ℕ) (p : Point) : Fin 2 → ℂ := ![0, ((p 2 : ℂ) + Complex.I*p 3)^l]

theorem top_pattern (l : ℕ) : Angular l fun p => ((ρ p)^l)⁻¹ • top l p := by
  have c (i : Idx) (p : Point) : HasFDerivAt (fun p : Point => ((p i : ℝ) : ℂ)) (Complex.ofRealCLM.comp (pr i)) p := (Complex.ofRealCLM.comp (pr i)).hasFDerivAt
  have D (p : Point) : HasFDerivAt (top l) ((((l:ℂ)*((p 2 : ℂ) + Complex.I*p 3)^(l-1)) • (Complex.ofRealCLM.comp (pr 2) + Complex.I • Complex.ofRealCLM.comp (pr 3))).smulRight (![0,1] : Fin 2 → ℂ)) p := by
    have a := (hasDerivAt_pow l ((p 2 : ℂ) + Complex.I*p 3)).comp_hasFDerivAt p ((c 2 p).fun_add ((c 3 p).const_mul Complex.I))
    refine (a.smul_const (![0,1] : Fin 2 → ℂ)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_)
    funext i; fin_cases i <;> simp [top]
  have I2 := Complex.I_sq
  refine pattern (fun p => (D p).differentiableAt) (fun p => ?_) (fun p => ?_) fun p => ?_
  · rw [(D p).fderiv]; simp
  · rw [(D p).fderiv]
    rcases (Real.sqrt_nonneg (p 1^2 + p 2^2 + p 3^2)).lt_or_eq with h | h
    · have h : 0 < ρ p := h
      have r (i : Idx) (w : i ≠ 0) : (ρ p • n p) i = p i := by simp only [Pi.smul_apply, n, ite_eq_right w, smul_eq_mul]; field_simp
      funext i; fin_cases i
      · simp [top]
      · simp only [ContinuousLinearMap.smulRight_apply, _root_.smul_apply, _root_.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
          r 2 (by decide), r 3 (by decide), Complex.ofRealCLM_apply, top, Pi.smul_apply, smul_eq_mul]
        rcases l with _ | l
        · simp
        · simp; ring
    · have h : ρ p = 0 := h.symm
      have z := sq p
      rw [h] at z
      have p2 : p 2 = 0 := by nlinarith [sq_nonneg (p 1), sq_nonneg (p 2), sq_nonneg (p 3)]
      have p3 : p 3 = 0 := by nlinarith [sq_nonneg (p 1), sq_nonneg (p 2), sq_nonneg (p 3)]
      rw [h, zero_smul, map_zero]
      funext i; fin_cases i <;> rcases l with _ | l <;> simp [top, p2, p3]
  · rw [(D p).fderiv]
    funext i
    fin_cases i
    · simp [Fin.sum_univ_four, S, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    · simp [Fin.sum_univ_four, S, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The strength depends on the radius and the spin alone. -/
theorem strength {p : Point} (h : 0 < ρ p) (ω w θ : ℝ) {A B : ℝ → ℂ} (hA : A (ρ p) = w*Real.cos θ) (hB : B (ρ p) = Complex.I*(w*Real.sin θ)) (χ : Fin 2 → ℂ) :
    star (wave ω A B χ p) ⬝ᵥ wave ω A B χ p = ((w^2 : ℝ) : ℂ) * (star χ ⬝ᵥ χ) := by
  have hn : (n p 1:ℂ)^2 + (n p 2:ℂ)^2 + (n p 3:ℂ)^2 = 1 := by exact_mod_cast unit h
  have ex : star (Complex.exp (-(Complex.I*ω)*p 0)) * Complex.exp (-(Complex.I*ω)*p 0) = 1 := by
    rw [RCLike.star_def, ← Complex.exp_conj, ← Complex.exp_add]; simp
  have cs : (Real.cos θ : ℂ)^2 + (Real.sin θ : ℂ)^2 = 1 := by exact_mod_cast Real.cos_sq_add_sin_sq θ
  unfold wave
  rw [star_smul, smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul, ex, one_mul, hA, hB]
  simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, N_zero, N_one, RCLike.star_def, map_add, map_sub, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
  generalize (starRingEnd ℂ) (χ 0) = x
  generalize (starRingEnd ℂ) (χ 1) = y
  push_cast [-Complex.ofReal_cos, -Complex.ofReal_sin]
  have I2 := Complex.I_sq
  have I4 : Complex.I^4 = 1 := by rw [show Complex.I^4 = (Complex.I^2)^2 by ring, I2]; norm_num
  generalize (Real.cos θ : ℂ) = C at *
  generalize (Real.sin θ : ℂ) = T at *
  have c2 : C^2 = 1 - T^2 := by linear_combination cs
  have n2 : (n p 1:ℂ)^2 = 1 - (n p 2:ℂ)^2 - (n p 3:ℂ)^2 := by linear_combination hn
  ring_nf
  simp only [I2, I4, c2, n2]
  ring

/-- For each frequency and angular mode there is an exact field over the whole region, for each starting angle α0
at the radius t. Its strength is a function of the radius times the strength of its angular pattern. -/
theorem field (conn : b.I.OrdConnected) (ω l : ℝ) {t : ℝ} (ht : t ∈ b.I) (α0 : ℝ) : ∃ w α : ℝ → ℝ, (∀ s, 0 < w s) ∧ α t = α0 ∧ ∀ Y, Angular l Y →
    let ψ := swirl ω (fun s => (w s : ℂ)*Real.cos (α s)) (fun s => Complex.I*((w s : ℂ)*Real.sin (α s))) Y
    Solves (patch b) ψ ∧ ∀ p ∈ region b, star (ψ p) ⬝ᵥ ψ p = ((w (ρ p)^2 : ℝ) : ℂ) * (star (Y p) ⬝ᵥ Y p) := by
  have cG : ContinuousOn b.G b.I := fun s hs => (dG b hs).continuousAt.continuousWithinAt
  have cH : ContinuousOn (G1 b) b.I := fun s hs => (dG1 b hs).continuousAt.continuousWithinAt
  have ci : ContinuousOn (fun s => (b.G s)⁻¹) b.I := cG.inv₀ fun s _ => (b.pos s).ne'
  have cu : ContinuousOn (fun s : ℝ => s⁻¹) b.I := continuousOn_id.inv₀ fun s hs => (b.away s hs).ne'
  obtain ⟨α, ha0, hα⟩ := flow b.op conn (P := fun s => ω*((b.G s)⁻¹*(b.G s)⁻¹)) (Q := fun s => (l+1)*((b.G s)⁻¹*s⁻¹))
    (continuousOn_const.mul (ci.mul ci)) (continuousOn_const.mul (ci.mul cu)) ht α0
  have cα : ContinuousOn α b.I := fun s hs => (hα s hs).continuousAt.continuousWithinAt
  have cm : ContinuousOn (fun s => (l+1)*((Real.cos (α s)^2 - Real.sin (α s)^2)*((b.G s)⁻¹*s⁻¹))) b.I :=
    continuousOn_const.mul ((((Real.continuous_cos.comp_continuousOn cα).pow 2).sub ((Real.continuous_sin.comp_continuousOn cα).pow 2)).mul (ci.mul cu))
  obtain ⟨m, _, hm⟩ := flow b.op conn (P := fun s => (l+1)*((Real.cos (α s)^2 - Real.sin (α s)^2)*((b.G s)⁻¹*s⁻¹)) - s⁻¹ - G1 b s*(b.G s)⁻¹/2) (Q := fun _ => 0)
    ((cm.sub cu).sub ((cH.mul ci).div_const 2)) continuousOn_const ht 0
  refine ⟨fun s => Real.exp (m s), α, fun s => Real.exp_pos _, ha0, fun Y ang => ⟨?_, fun p hp => ?_⟩⟩
  · have dw (s) (hs : s ∈ b.I) := (hm s hs).exp.ofReal_comp
    have dc (s) (hs : s ∈ b.I) := (hα s hs).cos.ofReal_comp
    have ds (s) (hs : s ∈ b.I) := (hα s hs).sin.ofReal_comp
    refine solves b ω (fun s hs => (dw s hs).fun_mul (dc s hs)) (fun s hs => ((dw s hs).fun_mul (ds s hs)).const_mul Complex.I) ?_ ?_ ang
    all_goals
      intro s hs
      have hg : (b.G s : ℂ) * (b.G s : ℂ)⁻¹ = 1 := mul_inv_cancel₀ (by exact_mod_cast (b.pos s).ne')
      have cs : (Real.cos (α s) : ℂ)^2 + (Real.sin (α s) : ℂ)^2 = 1 := by exact_mod_cast Real.cos_sq_add_sin_sq (α s)
      simp only [Real.sin_two_mul]
      push_cast [-Complex.ofReal_cos, -Complex.ofReal_sin, -Complex.ofReal_exp]
      simp only [div_eq_mul_inv]
      generalize (Real.cos (α s) : ℂ) = C at *
      generalize (Real.sin (α s) : ℂ) = T at *
      generalize (Real.exp (m s) : ℂ) = w
      generalize (b.G s : ℂ)⁻¹ = g at *
      generalize (b.G s : ℂ) = G at *
      generalize (G1 b s : ℂ) = H
      generalize (s : ℂ)⁻¹ = u
    · linear_combination Complex.I*w*(T*((l+1)*(C^2-T^2)*u - H/2) + C*(ω*g - 2*(l+1)*T*C*u))*hg - Complex.I*w*T*u*(l+1)*cs
    · linear_combination w*(C*((l+1)*(C^2-T^2)*u - H/2) - T*(ω*g - 2*(l+1)*T*C*u))*hg + w*C*u*(l+1)*cs - ω*w*T*g*Complex.I_sq
  · exact strength (b.away _ hp) ω _ _ rfl rfl (Y p)

universe u v
variable {L : Type u} {K : Type v} {S' : Consequence L K} {y : (ℝ → Trial) × AllScales}

/-- Every such Kottler patch belongs to the solution at that scale. -/
theorem retained (r : Entailment.run S' y) : patch (kottler H M some) ∈ (y.2.1 H).patches := by
  rw [((determination.entailment S').complete y |>.mp r).2]
  change Single.einstein Single.ground (-(H^2)) (patch (kottler H M some))
  refine ⟨regular _, fun _ _ => rfl, fun p hp i a => ?_⟩
  have v := vacuum some hp i a
  have sg : sign i * sign i = 1 := by unfold sign; split_ifs <;> norm_num
  change curvatureRicci (curvature (E (kottler H M some)) (levi (E (kottler H M some))) p) i a = _
  have w : curvatureRicci (curvature (E (kottler H M some)) (levi (E (kottler H M some))) p) i a = sign i * (if i = a then 3*H^2 else 0) := by
    rw [← v, mixedRicci, ← mul_assoc, sg, one_mul]
  rw [w, Single.tangent_metric]
  fin_cases i <;> fin_cases a <;> simp [sign, lorentzMetric, FieldTheory.Cartan.lorentzSign]

/-- The black hole's region is one unbroken range of radii. -/
theorem unbroken : (kottler H M some).I.OrdConnected := by
  refine ⟨fun x hx y hy z hz => ?_⟩
  change 0 < z ∧ 0 < profile H M z
  have hx : 0 < x ∧ 0 < profile H M x := hx
  have hy : 0 < y ∧ 0 < profile H M y := hy
  have zp : 0 < z := hx.1.trans_le hz.1
  refine ⟨zp, ?_⟩
  have e {s : ℝ} (h : 0 < s) : s * profile H M s = s - 2*M - H^2*s^3 := by unfold profile; field_simp
  have a := mul_pos hx.1 hx.2
  have b := mul_pos hy.1 hy.2
  rw [e hx.1] at a; rw [e hy.1] at b
  refine pos_of_mul_pos_right (a := z) ?_ zp.le
  rw [e zp]
  rcases (hz.1.trans hz.2).eq_or_lt with w | w
  · have : z = x := le_antisymm (w ▸ hz.2) hz.1
    rw [this]; exact a
  · have k : (z - 2*M - H^2*z^3)*(y-x) = (x - 2*M - H^2*x^3)*(y-z) + (y - 2*M - H^2*y^3)*(z-x) + H^2*((y-z)*(z-x)*((y-x)*(x+y+z))) := by ring
    have yz := sub_nonneg.mpr hz.2
    have zx := sub_nonneg.mpr hz.1
    have yx := sub_pos.mpr w
    have q : 0 ≤ H^2*((y-z)*(z-x)*((y-x)*(x+y+z))) := by have := hx.1; have := hy.1; positivity
    have r : 0 < (x - 2*M - H^2*x^3)*(y-z) + (y - 2*M - H^2*y^3)*(z-x) := by
      rcases yz.eq_or_lt with v | v
      · rw [← v, mul_zero, zero_add]; exact mul_pos b (by linarith)
      · exact add_pos_of_pos_of_nonneg (mul_pos a v) (mul_nonneg b.le zx)
    have : 0 < (z - 2*M - H^2*z^3)*(y-x) := by rw [k]; linarith
    exact pos_of_mul_pos_left this yx.le

/-- On a retained static patch the separated equation has solutions at each real frequency,
    natural angular index and prescribed radial phase. -/
theorem around (r : Entailment.run S' y) (ω : ℝ) (l : ℕ) : patch (kottler H M some) ∈ (y.2.1 H).patches ∧
    (∃ Y, Angular l Y ∧ ∃ p, Y p ≠ 0) ∧ ∀ t ∈ (kottler H M some).I, ∀ α0 : ℝ, ∃ w α : ℝ → ℝ, (∀ s, 0 < w s) ∧ α t = α0 ∧ ∀ Y, Angular l Y →
      let ψ := swirl ω (fun s => (w s : ℂ)*Real.cos (α s)) (fun s => Complex.I*((w s : ℂ)*Real.sin (α s))) Y
      Solves (patch (kottler H M some)) ψ ∧ ∀ p ∈ region (kottler H M some), star (ψ p) ⬝ᵥ ψ p = ((w (ρ p)^2 : ℝ) : ℂ) * (star (Y p) ⬝ᵥ Y p) := by
  refine ⟨retained some r, ⟨_, top_pattern l, ![0,0,1,0], fun e => ?_⟩, fun t ht α0 => field _ (unbroken some) ω l ht α0⟩
  have := congrFun e 1
  simp [top, ρ] at this

/-- On each sphere the normalized top angular mode attains unit amplitude.
    The witness lies in the same region as the field. -/
theorem unit_top (l : ℕ) {s : ℝ} (hs : 0 < s) :
    let p : Point := ![0,0,s,0]
    ρ p = s ∧ ((ρ p)^l)⁻¹ • top l p = ![0,1] := by
  let p : Point := ![0,0,s,0]
  have e : ρ p = s := by simp [p,ρ,Real.sqrt_sq hs.le]
  refine ⟨e,?_⟩
  change ((ρ p)^l)⁻¹ • top l p = _
  rw [e]
  funext i
  fin_cases i <;> simp [p,top,Complex.real_smul,hs.ne']

/-- For any radial phase at any starting radius there is a solution that is
    nonzero somewhere on every sphere of the connected static interval. -/
theorem nonzero (b : Ball) (conn : b.I.OrdConnected) (ω : ℝ) (l : ℕ)
    {t : ℝ} (ht : t ∈ b.I) (α0 : ℝ) :
    ∃ w α : ℝ → ℝ, α t = α0 ∧
      let ψ := swirl ω (fun s => (w s : ℂ)*Real.cos (α s))
        (fun s => Complex.I*((w s : ℂ)*Real.sin (α s))) (fun p => ((ρ p)^l)⁻¹ • top l p)
      Solves (patch b) ψ ∧ ∀ s ∈ b.I, ∃ p ∈ region b, ρ p = s ∧ ψ p ≠ 0 := by
  obtain ⟨w,α,pos,start,h⟩ := field b conn ω l ht α0
  obtain ⟨a,k⟩ := h _ (top_pattern l)
  refine ⟨w,α,start,a,fun s hs => ?_⟩
  let p : Point := ![0,0,s,0]
  obtain ⟨e,q⟩ := unit_top l (b.away s hs)
  have hp : p ∈ region b := show ρ p ∈ b.I from e.symm ▸ hs
  refine ⟨p,hp,e,fun z => ?_⟩
  have b' := k p hp
  rw [z,q,e] at b'
  simp [dotProduct,Fin.sum_univ_two] at b'
  exact (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (pos s).ne')) b'.symm

end
end Physics.BlackHole
