module

public import Determination

@[expose] public section

/-!
# Massive Dirac evolution on the doubled Weyl modes

The square of the doubled operator gives a formula for the
free evolution with both spectral signs. The formula solves the
equation and satisfies the composition law. It is independent of
any choice of eigenbasis or branch of the complex square root.
-/

namespace Physics.Dirac
noncomputable section
open FieldTheory.Vacuum FieldTheory.Vacuum.WeylBasis FieldTheory.Vacuum.ConcreteWeyl
open FieldTheory.Vacuum.Evolution Foundation.Root
set_option maxHeartbeats 1000000

section Spectral
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

def component (B : V →ₗ[ℂ] V) (e : ℝ) (x : V) : V :=
  (2 : ℂ)⁻¹ • (x + (e : ℂ)⁻¹ • B x)

def evolve (B : V →ₗ[ℂ] V) (e t : ℝ) (x : V) : V :=
  phase e t • component B e x + phase (-e) t • component B (-e) x

private theorem split (B : V →ₗ[ℂ] V) (e : ℝ) (x : V) :
    component B e x + component B (-e) x = x := by
  simp only [component, Complex.ofReal_neg, inv_neg, neg_smul]
  module

private theorem eigen {B : V →ₗ[ℂ] V} {e : ℝ} {x : V} (he : e ≠ 0)
    (sq : B (B x) = (e : ℂ)^2 • x) :
    B (component B e x) = (e : ℂ) • component B e x := by
  have nz : (e : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr he
  unfold component
  rw [map_smul, map_add, map_smul, sq, smul_smul, pow_two,
    ← mul_assoc, inv_mul_cancel₀ nz, one_mul, smul_comm (e : ℂ), smul_add (e : ℂ),
    smul_inv_smul₀ nz, add_comm]

private theorem phase_deriv (e t : ℝ) :
    HasDerivAt (phase e) ((-(e:ℂ) * Complex.I) * phase e t) t := by
  simpa only [mul_one] using mode_derivative e t 1

/-- Initial value, strong first-order equation and time composition on a
single eigenspace of the squared generator. -/
theorem evolution {B : V →ₗ[ℂ] V} {e : ℝ} {x : V} (he : e ≠ 0)
    (sq : B (B x) = (e : ℂ)^2 • x) :
    evolve B e 0 x = x ∧
    (∀ t, HasDerivAt (fun u => evolve B e u x) ((-Complex.I) • B (evolve B e t x)) t) ∧
    ∀ t s, evolve B e t (evolve B e s x) = evolve B e (t+s) x := by
  have pos := eigen he sq
  have neg := eigen (B := B) (x := x) (neg_ne_zero.mpr he)
    (by rw [Complex.ofReal_neg, neg_sq]; exact sq)
  refine ⟨by simp only [evolve, phase_zero, one_smul, split], ?_, ?_⟩
  · intro t
    have d := ((phase_deriv e t).smul_const (component B e x)).add
      ((phase_deriv (-e) t).smul_const (component B (-e) x))
    convert d using 1
    · rfl
    simp only [evolve, map_add, map_smul, pos, neg]
    module
  · intro t s
    have proj (w : ℝ) (hw : w ≠ 0) (v : V) (hv : B v = (w:ℂ) • v) :
        component B w v = v ∧ component B (-w) v = 0 := by
      have wn := Complex.ofReal_ne_zero.mpr hw
      simp only [component, hv, Complex.ofReal_neg, inv_neg, neg_smul, inv_smul_smul₀ wn]
      constructor <;> module
    have p := proj e he _ pos
    have q := proj (-e) (neg_ne_zero.mpr he) _ neg
    rw [neg_neg] at q
    have linear (w : ℝ) (a b : ℂ) (u v : V) :
        component B w (a • u + b • v) =
          a • component B w u + b • component B w v := by
      simp only [component, map_add, map_smul]
      module
    simp only [evolve, linear, p.1, p.2, q.1, q.2, smul_zero, zero_add, add_zero,
      phase_add, smul_smul]

end Spectral

/-- Doubled Weyl initial data on one spatial mode. -/
def data (k : Mode) (a b : ℂ) : Spinor × Spinor :=
  (a • coreMode k, b • coreMode k)

def wave (m : ℝ) (k : Mode) (t : ℝ) : Spinor × Spinor → Spinor × Spinor :=
  evolve (Mass.block m) (Real.sqrt (Mass.level k m)) t

def Dynamics (m : ℝ) : Prop :=
  ∀ (k : Mode) (a b : ℂ), let x := data k a b
    wave m k 0 x = x ∧
    (∀ t, HasDerivAt (fun u => wave m k u x) ((-Complex.I) • Mass.block m (wave m k t x)) t) ∧
    ∀ t s, wave m k t (wave m k s x) = wave m k (t+s) x

theorem free (mass : Mass.Facts) (m : ℝ) : Dynamics m := by
  intro k a b
  have pos : 0 < Mass.level k m :=
    add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (frequency_nonzero k)) (sq_nonneg m)
  apply evolution (Real.sqrt_pos.mpr pos).ne'
  rw [← Complex.ofReal_pow, Real.sq_sqrt pos.le]
  exact mass.modes k m a b

/-- No spectral restriction on a competing strong solution. -/
def Solves (m : ℝ) (u : ℝ → Spinor × Spinor) : Prop :=
  ∀ t, HasDerivAt u ((-Complex.I) • Mass.block m (u t)) t

private theorem skew (m : ℝ) (x : Spinor × Spinor) :
    let v := (-Complex.I) • Mass.block m x
    inner ℂ x.1 v.1 + inner ℂ v.1 x.1 + (inner ℂ x.2 v.2 + inner ℂ v.2 x.2) = 0 := by
  obtain ⟨a,b⟩ := x
  change inner ℂ a ((-Complex.I) • (dirac a + (m:ℂ) • b)) +
    inner ℂ ((-Complex.I) • (dirac a + (m:ℂ) • b)) a +
    (inner ℂ b ((-Complex.I) • ((m:ℂ) • a - dirac b)) +
      inner ℂ ((-Complex.I) • ((m:ℂ) • a - dirac b)) b) = 0
  simp only [inner_smul_left (𝕜 := ℂ) (E := Spinor), inner_smul_right (𝕜 := ℂ) (E := Spinor),
    inner_add_left (𝕜 := ℂ) (E := Spinor), inner_add_right (𝕜 := ℂ) (E := Spinor),
    inner_sub_left (𝕜 := ℂ) (E := Spinor), inner_sub_right (𝕜 := ℂ) (E := Spinor),
    map_neg, Complex.conj_I, Complex.conj_ofReal,
    dirac_symmetric a a, dirac_symmetric b b]
  ring

/-- Conservation of the norm squared of the two chiral components together. -/
theorem conserved {m : ℝ} {u : ℝ → Spinor × Spinor} (hu : Solves m u) (t : ℝ) :
    ‖(u t).1‖^2 + ‖(u t).2‖^2 = ‖(u 0).1‖^2 + ‖(u 0).2‖^2 := by
  let f (s : ℝ) := inner ℂ (u s).1 (u s).1 + inner ℂ (u s).2 (u s).2
  have df (s : ℝ) : HasDerivAt f 0 s := by
    have a := (ContinuousLinearMap.fst ℝ Spinor Spinor).hasFDerivAt.comp_hasDerivAt s (hu s)
    have b := (ContinuousLinearMap.snd ℝ Spinor Spinor).hasFDerivAt.comp_hasDerivAt s (hu s)
    rw [← skew m (u s)]
    exact (HasDerivAt.inner ℂ a a).add (HasDerivAt.inner ℂ b b)
  have c := is_const_of_deriv_eq_zero (fun s => (df s).differentiableAt)
    (fun s => (df s).deriv) t 0
  have re (v : Spinor) : (inner ℂ v v).re = ‖v‖^2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) v
  simpa only [f, Complex.add_re, re] using congrArg Complex.re c

theorem uniqueness {m : ℝ} {u v : ℝ → Spinor × Spinor}
    (hu : Solves m u) (hv : Solves m v) (initial : u 0 = v 0) : u = v := by
  have d : Solves m (fun t => u t - v t) := by
    intro t
    rw [map_sub, smul_sub]
    exact (hu t).fun_sub (hv t)
  funext t
  have eq := conserved d t
  simp only [initial, sub_self, Prod.fst_zero, Prod.snd_zero, norm_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at eq
  have a := sq_nonneg ‖(u t - v t).1‖
  have b := sq_nonneg ‖(u t - v t).2‖
  apply sub_eq_zero.mp
  exact Prod.ext (norm_eq_zero.mp (by nlinarith)) (norm_eq_zero.mp (by nlinarith))

/-- The initial data of strong solutions are a linear subspace. -/
def admissible (m : ℝ) : Submodule ℂ (Spinor × Spinor) where
  carrier := {x | ∃ u, u 0 = x ∧ Solves m u}
  zero_mem' := by
    refine ⟨fun _ => 0, rfl, fun t => ?_⟩
    rw [map_zero, show (-Complex.I) • (0 : Spinor × Spinor) = 0 by module]
    exact hasDerivAt_const t _
  add_mem' := by
    rintro x y ⟨u, rfl, du⟩ ⟨v, rfl, dv⟩
    refine ⟨fun t => u t + v t, rfl, fun t => ?_⟩
    rw [map_add, smul_add]
    exact (du t).add (dv t)
  smul_mem' := by
    rintro c x ⟨u, rfl, du⟩
    refine ⟨fun t => c • u t, rfl, fun t => ?_⟩
    rw [map_smul, smul_comm (-Complex.I) c]
    exact (du t).const_smul c

/-- Existence and uniqueness on the entire doubled polynomial core. The
competing solution need not come with a mode expansion or a fixed cutoff. -/
theorem wellPosed {m : ℝ} (h : Dynamics m) (x : Spinor × Spinor) :
    ∃! u, u 0 = x ∧ Solves m u := by
  have mode (k : Mode) (a b : ℂ) : data k a b ∈ admissible m :=
    ⟨fun t => wave m k t (data k a b), (h k a b).1, (h k a b).2.1⟩
  have both (v : Spinor) : (v,0) ∈ admissible m ∧ (0,v) ∈ admissible m := by
    have mem : v ∈ Submodule.span ℂ (Set.range coreMode) := by rw [coreMode_span]; trivial
    induction mem using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨k, rfl⟩ := hw
      have h0 : (0 : ℂ) • coreMode k = 0 := zero_smul ℂ (coreMode k)
      exact ⟨by simpa [data,h0] using mode k 1 0, by simpa [data,h0] using mode k 0 1⟩
    | zero => exact ⟨(admissible m).zero_mem, (admissible m).zero_mem⟩
    | add a b _ _ ha hb =>
      exact ⟨by simpa [Prod.mk_add_mk] using (admissible m).add_mem ha.1 hb.1,
        by simpa [Prod.mk_add_mk] using (admissible m).add_mem ha.2 hb.2⟩
    | smul c a _ ha =>
      have z : c • (0 : Spinor) = 0 := by module
      exact ⟨by simpa [Prod.smul_mk,z] using (admissible m).smul_mem c ha.1,
        by simpa [Prod.smul_mk,z] using (admissible m).smul_mem c ha.2⟩
  have hx : x ∈ admissible m := by
    simpa [Prod.mk_add_mk] using (admissible m).add_mem (both x.1).1 (both x.2).2
  obtain ⟨u, e, du⟩ := hx
  exact ⟨u, ⟨e, du⟩, fun v hv => uniqueness hv.2 du (hv.1.trans e.symm)⟩

open Single
universe u v

/-- On a completed cascade each retained scalar field correlation fixes the positive mass parameter
used here by its two spectral measurements. -/
theorem fromRun {L : Type u} {G : Type v} {S : Consequence L G}
    {y : (ℝ → Trial) × AllScales} (r : Entailment.run S y) (h : ℝ) (C : Cov)
    (hc : C ∈ (y.2.1 h).scalars) :
    ∃! p : Cal × Cal, Equilibrium.Round.readsPair C p ∧ Pairing.Statement p.2.val ∧
      Dynamics (Real.sqrt p.2.val) ∧
      ∀ x : Spinor × Spinor, ∃! u, u 0 = x ∧ Solves (Real.sqrt p.2.val) u := by
  have c : Consequences y.2 := by
    rw [((Physics.determination.entailment S).complete y |>.mp r).2]
    exact Physics.determination.{0,0}.direct.physics _
      ((Physics.determination.{0,0}.direct.answer _).mpr rfl)
  obtain ⟨p,⟨hp,hb⟩,one⟩ := c.pairing h C hc
  have d := free c.mass (Real.sqrt p.2.val)
  exact ⟨p, ⟨hp, hb, d, wellPosed d⟩, fun q hq => one q ⟨hq.1,hq.2.1⟩⟩

end
end Physics.Dirac
