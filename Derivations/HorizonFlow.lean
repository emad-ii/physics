module

public import Derivations.HorizonModes

@[expose] public section

/-! # The two return times and the entropy slope

The spinor evolution gives one clock. Among automorphism families
preserving the CAR lowering lines, the KMS state determines a second
clock. The normalization uses the full field algebra, including odd
operators. The entropy calculation compares a finite measurement
with the vacuum work term in the differential of the spherical mass.

The horizon calculation uses the free-fall inverse temperature 2πr
in proper time. In flow time at the symmetric slice this is 2π at
every radius (`Horizons.onFlow`), so the second return time is 2.
The quarter-area formulas for the ratio of return times and the
entropy slope use the radius in the proper-time temperature. -/

namespace Physics.HorizonFlow
noncomputable section
open FieldTheory.Vacuum FieldTheory.Vacuum.WeylBasis FieldTheory.Vacuum.WeylOccupation
open FieldTheory.Vacuum.FieldEvolution Equilibrium.Heat Equilibrium.ThermalTable
open Foundation.Root Single Gravity Filter
open scoped Real Topology
local notation "A" => FieldAlgebra
local notation "St" => State FieldAlgebra
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 150000

def scaled (α : Flow) (b : ℝ) : Flow := fun s => α (b*s)

/-- This relation only receives the state and the automorphisms. It
does not receive geometric data, a time scale, or a list of frequencies. -/
def UnitClock (φ : St) (σ : Flow) : Prop :=
  KMS σ 1 φ ∧ ∀ i : Mode, ∃ ν : ℝ, Eigen σ (lower i) ν

/-- A return is tested on the entire field algebra. -/
def FirstReturn (α : Flow) (P : ℝ) : Prop :=
  0 < P ∧ α P = α 0 ∧ ∀ s : ℝ, 0 < s → α s = α 0 → P ≤ s

variable {α σ : Flow} {φ : St} {b : ℝ}

open Complex.HadamardThreeLines in
/-- The rescaling works on both boundaries and in the whole complex strip,
for every pair of elements of the completed algebra. -/
theorem unit_kms (hb : 0 < b) (h : KMS α b φ) : KMS (scaled α b) 1 φ := by
  refine ⟨h.1,fun x y => ?_⟩
  obtain ⟨f,hf⟩ := h.2 x y
  let g := fun z : ℂ => (b:ℂ)*z
  have cl : Set.MapsTo g (band 1) (band b) := by
    intro z hz
    change z.re ∈ Set.Icc 0 1 at hz
    change ((b:ℂ)*z).re ∈ Set.Icc 0 b
    rw [Complex.re_ofReal_mul]
    exact ⟨mul_nonneg hb.le hz.1,mul_le_of_le_one_right hb.le hz.2⟩
  have op : Set.MapsTo g (verticalStrip 0 1) (verticalStrip 0 b) := by
    intro z hz
    change z.re ∈ Set.Ioo 0 1 at hz
    change ((b:ℂ)*z).re ∈ Set.Ioo 0 b
    rw [Complex.re_ofReal_mul]
    exact ⟨mul_pos hb hz.1,mul_lt_of_lt_one_right hb hz.2⟩
  have edge_scale (a s : ℝ) : g (edge a s) = edge (b*a) (b*s) := by
    simp only [g,edge,Complex.ofReal_mul]
    ring
  refine ⟨f ∘ g,⟨hf.hol.continuous.comp (by unfold g; fun_prop) cl,
    hf.hol.diff.comp (by unfold g; fun_prop) op,?_⟩,?_,?_⟩
  · obtain ⟨M,hM⟩ := hf.hol.bound
    exact ⟨M,fun z hz => hM _ (cl hz)⟩
  · intro t
    rw [Function.comp_apply,edge_scale,mul_zero,hf.bottom]
    rfl
  · intro t
    rw [Function.comp_apply,edge_scale,mul_one,hf.top]
    rfl

/-- The CAR mixed relation rules out a zero reverse transition, even
without postulating faithfulness of the state. -/
private theorem clock_frequency (hb : 0 < b) (h : KMS α b φ) (w : KMS σ 1 φ)
    {i : Mode} {u v : ℝ} (hu : Eigen α (lower i) u) (hv : Eigen σ (lower i) v) :
    v = b*u := by
  have r := (kms_implies hb h).2 _ _ hu (star (lower i))
  have t := (kms_implies one_pos w).2 _ _ hv (star (lower i))
  have ne : φ (lower i * star (lower i)) ≠ 0 := by
    intro e
    rw [e,mul_zero] at r
    have k := congrArg φ (mixed i)
    rw [map_add,e,Equilibrium.Heat.number,r,h.1,add_zero] at k
    exact zero_ne_one k
  have m := mul_right_cancel₀ ne (t.symm.trans r)
  simpa only [rate,Complex.ofReal_inj,Real.exp_eq_exp,neg_inj,one_mul] using m

theorem unique_clock (hb : 0 < b) (h : KMS α b φ)
    (m : ∀ i, Eigen α (lower i) (gap i)) :
    UnitClock φ σ ↔ σ = scaled α b := by
  have rescaled (i : Mode) : Eigen (scaled α b) (lower i) (b*gap i) := by
    intro t
    rw [scaled,m i,Evolution.phase,Evolution.phase,show b*t*gap i = t*(b*gap i) by ring]
  constructor
  · intro d
    apply flow_unique
    intro t i
    obtain ⟨v,hv⟩ := d.2 i
    have hν := clock_frequency hb h d.1 (m i) hv
    rw [hν] at hv
    have eq := (hv t).trans (rescaled i t).symm
    by_cases u : plus i = true
    · simpa only [lower,signedAnnihilator,u,ite_true] using eq
    · simpa only [lower,signedAnnihilator,ite_eq_right u,map_star,star_star] using congrArg star eq
  · rintro rfl
    exact ⟨unit_kms hb h,fun i => ⟨_,rescaled i⟩⟩

theorem scaled_return {P : ℝ} (hb : 0 < b) (h : FirstReturn α P) :
    FirstReturn (scaled α b) (P/b) := by
  refine ⟨div_pos h.1 hb,?_,?_⟩
  · rw [scaled,scaled,mul_zero,mul_div_cancel₀ _ hb.ne',h.2.1]
  · intro s hs hs'
    rw [scaled,scaled,mul_zero] at hs'
    exact (div_le_iff₀ hb).mpr ((h.2.2 _ (mul_pos hb hs) hs').trans_eq (mul_comm _ _))

theorem first_unique {P Q : ℝ} (h : FirstReturn α P) (h' : FirstReturn α Q) : P = Q :=
  le_antisymm (h.2.2 Q h'.1 h'.2.1) (h'.2.2 P h.1 h.2.1)

/-- At every time the unit-KMS velocity on every finite local observable
is given by the same commutator measured in the time of the flow, rescaled. -/
theorem local_generator {z : AllScales} (c : Consequences z) (h : ℝ)
    (b : Temp) {s : Finset Mode} {x : A} (hx : x ∈ observables s) (t : ℝ) :
    let σ := scaled (z.2 h).flow b.val
    HasDerivAt (fun u => σ u x)
      (b.val • (Complex.I • (localH s * σ t x - σ t x * localH s))) t := by
  have d := (c.generator h hx (b.val*t)).scomp t ((hasDerivAt_id' t).const_mul b.val)
  rw [mul_one] at d
  exact d

universe u v
variable {L : Type u} {G : Type v} {S : Consequence L G}
  {y : (ℝ → Trial) × AllScales}

private theorem facts (run : Entailment.run S y) : Consequences y.2 := by
  rw [((determination.entailment S).complete y |>.mp run).2]
  exact determination.{0,0}.direct.physics _ ((determination.{0,0}.direct.answer _).mpr rfl)

private theorem lower_eigen (run : Entailment.run S y) (h : ℝ) (i : Mode) :
    Eigen (y.2.2 h).flow (lower i) (gap i) := by
  rw [((determination.entailment S).complete y |>.mp run).2]
  exact lower_spectrum i

private theorem actual_return (run : Entailment.run S y) (h : ℝ) :
    FirstReturn (y.2.2 h).flow (4*π) :=
  ⟨by positivity,by simpa using (facts run).period h 0,(facts run).least h⟩

/-- For each solution the state at inverse temperature b determines a
unique `UnitClock`. It is the original flow with time multiplied by b. -/
theorem clock_from_state (run : Entailment.run S y) (h : ℝ) (b : Temp) :
    UnitClock ((y.2.2 h).family b) σ ↔ σ = scaled (y.2.2 h).flow b.val :=
  unique_clock b.property (((facts run).states h b _).mpr rfl) (lower_eigen run h)

/-- The state determines the second period. The radius inserted in its
temperature can be read back from that period alone. -/
theorem returns (run : Entailment.run S y) {r : ℝ} (hr : 0 < r) :
    let p := y.2.2 r⁻¹
    let b := Horizons.beta r hr
    FirstReturn p.flow (4*π) ∧
    (∃! σ, UnitClock (p.family b) σ) ∧
    (∀ σ, UnitClock (p.family b) σ → FirstReturn σ (2/r)) := by
  intro p b
  have first := actual_return run r⁻¹
  refine ⟨first,⟨_,(clock_from_state run _ _).mpr rfl,fun _ h =>
    (clock_from_state run _ _).mp h⟩,?_⟩
  intro σ h
  rw [(clock_from_state run _ _).mp h]
  have eq : 2/r = (4*π)/b.val := by
    change 2/r = 4*π/(2*π*r)
    field_simp
    ring
  rw [eq]
  exact scaled_return b.property first

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Use only the positive-radius thermal family. The hot table on
the other half-line is a total extension for taking derivatives. -/
def reading (z : AllScales) (e : ι ↪ Mode) (r : ℝ) :=
  if hr : 0 < r then table ((z.2 r⁻¹).family (Horizons.beta r hr)) e
  else table (state 0) e

def entropySlope (z : AllScales) (e : ι ↪ Mode) (r : ℝ) : ℝ :=
  deriv (fun s => entropy (reading z e s)) r /
    deriv (fun s => energy (levels e) (reading z e s)) r

private theorem reading_eq {z : AllScales} (c : Consequences z) (e : ι ↪ Mode)
    {r : ℝ} (hr : 0 < r) :
    reading z e r = gibbs (2*π*r) (levels e) := by
  rw [reading,dite_eq_left hr]
  exact (c.finiteTables _ (Horizons.beta _ hr) e).gibbsLaw

variable [Nonempty ι]

private theorem variance_pos {J : Type} [Fintype J] {p : J → ℝ} (hp : Full p)
    (E : J → ℝ) {i j : J} (hne : E i ≠ E j) : 0 < variance E p := by
  apply Finset.sum_pos'
  · exact fun i _ => mul_nonneg (hp.1 i).le (sq_nonneg _)
  · have aux : ∃ k, E k ≠ energy E p := by
      by_contra! h
      exact hne ((h i).trans (h j).symm)
    obtain ⟨k,hk⟩ := aux
    exact ⟨k,Finset.mem_univ _,mul_pos (hp.1 k) (sq_pos_of_ne_zero (sub_ne_zero.mpr hk))⟩

omit [DecidableEq ι] in
private theorem nonconstant (e : ι ↪ Mode) :
    levels e (fun _ => true) ≠ levels e (fun _ => false) := by
  simp [levels]
  exact (Finset.sum_pos (fun i _ => gap_pos (e i)) Finset.univ_nonempty).ne'

theorem slope {z : AllScales} (c : Consequences z) (e : ι ↪ Mode)
    {r : ℝ} (hr : 0 < r) :
    deriv (fun s => energy (levels e) (reading z e s)) r < 0 ∧
    entropySlope z e r = 2*π*r := by
  let E := levels e
  let b := 2*π*r
  let V := variance E (gibbs b E)
  have hv : 0 < V := variance_pos (gibbs_full _ _) _ (nonconstant e)
  have hg : reading z e =ᶠ[𝓝 r] (fun s => gibbs (2*π*s) E) := by
    filter_upwards [eventually_gt_nhds hr] with s hs using reading_eq c e hs
  have db := (hasDerivAt_id' r).const_mul (2*π)
  rw [mul_one] at db
  have du : HasDerivAt (fun s => energy E (reading z e s)) ((-V)*(2*π)) r :=
    ((beta_deriv b E).comp r db).congr_of_eventuallyEq
      (hg.mono (fun _ he => congrArg (energy E) he))
  have ds : HasDerivAt (fun s => entropy (gibbs s E)) (-b*V) b := by
    simp_rw [entropy_gibbs]
    convert ((hasDerivAt_id' b).mul (beta_deriv b E)).add
      (Equilibrium.ThermalTable.log_partition b E) using 1
    unfold V
    ring
  have d := (ds.comp r db).congr_of_eventuallyEq
    (hg.mono (fun _ he => congrArg entropy he))
  unfold entropySlope
  dsimp [E] at du
  rw [du.deriv,d.deriv]
  constructor
  · exact mul_neg_of_neg_of_pos (neg_neg_of_pos hv) (by positivity)
  · change -b*V*(2*π)/(-V*(2*π)) = b
    field_simp

open FieldTheory.Projections

/-- Spherical mass as a function of radius and cosmological constant Λ. -/
def massAt (r Λ : ℝ) := r * (1 - Λ/3 * r^2)/2

theorem mass_eq (r H : ℝ) : massAt r (vacuumLambda H) = horizonMass H r := by
  unfold massAt vacuumLambda horizonMass
  ring

/-- The fixed-radius Λ contribution to dM along the massless branch.
This is a partial term of the differential. The total dM vanishes. -/
def vacuumWork (r : ℝ) :=
  deriv (massAt r) (vacuumLambda r⁻¹) * deriv (fun s : ℝ => vacuumLambda s⁻¹) r

theorem vacuum_work {r : ℝ} (hr : 0 < r) :
    massAt r (vacuumLambda r⁻¹) = 0 ∧ vacuumWork r = 1 := by
  have dm (Λ : ℝ) : HasDerivAt (massAt r) (-r^3/6) Λ := by
    convert ((((hasDerivAt_id' Λ).div_const 3).mul_const (r^2)).const_sub 1).const_mul r
      |>.div_const 2 using 1
    · rfl
    ring
  have dl : HasDerivAt (fun s : ℝ => vacuumLambda s⁻¹) (-6/r^3) r := by
    convert (((hasDerivAt_id' r).inv hr.ne').pow 2).const_mul 3 using 1
    · rfl
    norm_num [Pi.inv_apply]
    field_simp
    ring
  rw [vacuumWork,(dm _).deriv,dl.deriv,mass_eq,horizonMass]
  constructor <;> field_simp
  ring

/-- The integral uses the microscopic entropy slope and the geometric
work coefficient separately. The starting radius can be arbitrary, including
the zero-radius endpoint as a limit. -/
theorem integrated {z : AllScales} (c : Consequences z) (e : ι ↪ Mode)
    {l r : ℝ} (hl : 0 ≤ l) (hr : l ≤ r) :
    (∫ s in l..r, entropySlope z e s * vacuumWork s) = area r/4 - area l/4 := by
  calc
    _ = ∫ s in l..r, 2*π*s := by
      apply intervalIntegral.integral_congr_Ioo_of_le hr
      intro s hs
      have pos := hl.trans_lt hs.1
      dsimp only
      rw [(slope c e pos).2,(vacuum_work pos).2,mul_one]
    _ = _ := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => area s/4)
      · intro x _
        convert (((hasDerivAt_id' x).pow 2).const_mul (4*π)).div_const 4 using 1
        · rfl
        ring
      · exact (continuous_const.mul continuous_id).intervalIntegrable _ _

/-- The periods and the microscopic slope are two properties of the same thermal state at the
inserted inverse temperature 2πr. Eliminating the radius identifies the work integral with P/Q². -/
theorem fromRun (run : Entailment.run S y) (e : ι ↪ Mode) {r : ℝ} (hr : 0 < r) :
    let p := y.2.2 r⁻¹
    let b := Horizons.beta r hr
    FreeFall.Temperature r⁻¹ b.val⁻¹ ∧
    (∃! σ, UnitClock (p.family b) σ) ∧
    (∫ s in (0:ℝ)..r, entropySlope y.2 e s * vacuumWork s) = area r/4 ∧
    ∀ σ, UnitClock (p.family b) σ →
      FirstReturn p.flow (4*π) ∧ FirstReturn σ (2/r) ∧
      ∀ P Q, FirstReturn p.flow P → FirstReturn σ Q →
        entropySlope y.2 e r = P/Q ∧
        P/Q^2 = area r/4 := by
  intro p b
  obtain ⟨first,u,ret⟩ := returns run hr
  refine ⟨(Horizons.clock hr _).mpr rfl,u,?_,fun σ h => ⟨first,ret σ h,?_⟩⟩
  · simpa [area] using integrated (facts run) e le_rfl hr.le
  · intro P Q hP hQ
    rw [first_unique hP first,first_unique hQ (ret σ h),(slope (facts run) e hr).2]
    unfold area
    constructor <;> field_simp <;> ring

/-! ## Construction from measured joint projections

For each finite set form the operator with eigenvalues minus the logarithms
of its measured probabilities. The conjugations constructed on overlapping
sets agree on the common local observables. This determines the clock again,
with no spectral-line or KMS condition imposed on the automorphisms. -/

open scoped Classical

def labels (s : Finset Mode) : ↥s ↪ Mode := ⟨Subtype.val,Subtype.val_injective⟩

/-- Diagonal calculus directly on the joint CAR projections. -/
def diagonal (s : Finset Mode) (f : (↥s → Bool) → ℂ) : A :=
  ∑ n, f n • block (labels s) n

def surprise (φ : St) (s : Finset Mode) : A :=
  diagonal s (fun n => ((-Real.log (table φ (labels s) n) : ℝ) : ℂ))

def unitary (φ : St) (s : Finset Mode) (t : ℝ) : A :=
  diagonal s (fun n => Evolution.phase (Real.log (table φ (labels s) n)) t)

private theorem diagonal_block (s : Finset Mode) (f : (↥s → Bool) → ℂ) (m : ↥s → Bool) :
    diagonal s f * block (labels s) m = f m • block (labels s) m := by
  rw [diagonal,Finset.sum_mul,Finset.sum_eq_single_of_mem m (Finset.mem_univ _)]
  · rw [smul_mul_assoc,(block_proj _ _).isIdempotentElem.eq]
  · intro n _ h
    rw [smul_mul_assoc,Equilibrium.Heat.disjoint _ h,smul_zero]

private theorem block_diagonal (s : Finset Mode) (f : (↥s → Bool) → ℂ) (m : ↥s → Bool) :
    block (labels s) m * diagonal s f = f m • block (labels s) m := by
  rw [diagonal,Finset.mul_sum,Finset.sum_eq_single_of_mem m (Finset.mem_univ _)]
  · rw [mul_smul_comm,(block_proj _ _).isIdempotentElem.eq]
  · intro n _ h
    rw [mul_smul_comm,Equilibrium.Heat.disjoint _ (Ne.symm h),smul_zero]

private theorem blocks_ext {x y : A} (s : Finset Mode)
    (h : ∀ m, block (labels s) m * x = block (labels s) m * y) : x = y := by
  have r := Finset.sum_congr (rfl : (Finset.univ : Finset (↥s → Bool)) = _) (fun n _ => h n)
  rwa [← Finset.sum_mul,← Finset.sum_mul,exhaustive,one_mul,one_mul] at r

private theorem local_block (s : Finset Mode) (n : ↥s → Bool) :
    block (labels s) n * localH s =
      (levels (labels s) n : ℂ) • block (labels s) n := by
  rw [localH,← Finset.sum_attach,Finset.mul_sum,levels,Complex.ofReal_sum,Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  have e : block (labels s) n * Equilibrium.Heat.number i.val =
      if n i then block (labels s) n else 0 :=
    spectral_event (labels s) n (Finset.nodup_toList _) (by simp)
  rw [mul_smul_comm,e]
  cases n i <;> simp [labels]

private theorem block_local (s : Finset Mode) (n : ↥s → Bool) :
    localH s * block (labels s) n =
      (levels (labels s) n : ℂ) • block (labels s) n := by
  simpa only [star_mul,local_star,(block_proj _ _).isSelfAdjoint.star_eq,
    star_smul,Complex.star_def,Complex.conj_ofReal] using congrArg star (local_block s n)

/-- The additive normalizing term cancels under conjugation. -/
theorem surprise_eq {z : AllScales} (c : Consequences z) (h : ℝ) (b : Temp)
    (s : Finset Mode) :
    surprise ((z.2 h).family b) s = (b.val:ℂ) • localH s +
      (Real.log (Z b.val (levels (labels s))) : ℂ) • (1:A) := by
  apply blocks_ext s
  intro m
  rw [surprise,block_diagonal,(c.finiteTables h b (labels s)).gibbsLaw,log_mass,
    mul_add,mul_smul_comm,mul_smul_comm,local_block,mul_one,smul_smul,← add_smul]
  push_cast
  ring_nf

private theorem phase_neg (a t : ℝ) :
    Evolution.phase a (-t) = star (Evolution.phase a t) := by
  rw [star_phase]
  simp [Evolution.phase]

theorem adjoint (φ : St) (s : Finset Mode) (t : ℝ) :
    star (unitary φ s t) = unitary φ s (-t) := by
  rw [unitary,unitary,diagonal,diagonal,star_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [star_smul,(block_proj _ _).isSelfAdjoint.star_eq,phase_neg]

theorem group (φ : St) (s : Finset Mode) (t u : ℝ) :
    unitary φ s t * unitary φ s u = unitary φ s (t+u) := by
  apply blocks_ext s
  intro m
  unfold unitary
  rw [← mul_assoc,block_diagonal,smul_mul_assoc,block_diagonal,
    block_diagonal,smul_smul,Evolution.phase_add]

theorem is_unitary (φ : St) (s : Finset Mode) (t : ℝ) :
    unitary φ s t * star (unitary φ s t) = 1 ∧ star (unitary φ s t) * unitary φ s t = 1 := by
  have h : unitary φ s 0 = 1 := by simp [unitary,diagonal,Evolution.phase_zero,exhaustive]
  rw [adjoint,group,group,add_neg_cancel,neg_add_cancel,h]
  exact ⟨rfl,rfl⟩

private theorem transition {s : Finset Mode} {x : A} {ν : ℝ} (hx : Equilibrium.Heat.Local s x ν)
    {m n : ↥s → Bool} (ne : block (labels s) m * x * block (labels s) n ≠ 0) :
    levels (labels s) n - levels (labels s) m = ν := by
  have d := congrArg (fun y => block (labels s) m * y * block (labels s) n) hx.2
  rw [mul_sub,sub_mul,← mul_assoc,local_block,smul_mul_assoc,smul_mul_assoc,
    ← mul_assoc (block (labels s) m) x, mul_assoc _ (localH s),block_local,
    mul_smul_comm,mul_smul_comm,smul_mul_assoc,← sub_smul] at d
  have h := smul_left_injective ℂ ne d
  have e : levels (labels s) m - levels (labels s) n = -ν := by exact_mod_cast h
  linarith

private theorem blocks_ext' {x y : A} (s : Finset Mode)
    (h : ∀ m, x * block (labels s) m = y * block (labels s) m) : x = y := by
  have r := Finset.sum_congr (rfl : (Finset.univ : Finset (↥s → Bool)) = _) (fun n _ => h n)
  rwa [← Finset.mul_sum,← Finset.mul_sum,exhaustive,mul_one,mul_one] at r

private theorem phase_pair (a b t : ℝ) :
    Evolution.phase a t * Evolution.phase b (-t) = Evolution.phase (a-b) t := by
  rw [Evolution.phase,Evolution.phase,Evolution.phase,← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem on_eigen {z : AllScales} (c : Consequences z) (h : ℝ) (b : Temp)
    {s : Finset Mode} {x : A} {ν : ℝ} (hx : Equilibrium.Heat.Local s x ν) (t : ℝ) :
    let U := unitary ((z.2 h).family b) s t
    U * x * star U = fieldEvolution (b.val*t) x := by
  intro U
  rw [hx.1]
  apply blocks_ext s
  intro m
  apply blocks_ext' s
  intro n
  unfold U
  rw [adjoint,← mul_assoc,← mul_assoc,mul_assoc _ (unitary _ _ (-t)),
    unitary,unitary,block_diagonal,diagonal_block,smul_mul_assoc,smul_mul_assoc,
    mul_smul_comm,mul_smul_comm,smul_mul_assoc,smul_smul,phase_pair]
  by_cases ne : block (labels s) m * x * block (labels s) n = 0
  · rw [ne,smul_zero,smul_zero]
  rw [(c.finiteTables h b (labels s)).gibbsLaw,log_mass,log_mass,← transition hx ne]
  unfold Evolution.phase
  congr 4
  ring

/-- The joint event probabilities and their projectors give
a unitary that implements the local evolution at time b·t. -/
theorem implementation (run : Entailment.run S y) (h : ℝ) (b : Temp)
    {s : Finset Mode} {x : A} (hx : x ∈ observables s) (t : ℝ) :
    let U := unitary ((y.2.2 h).family b) s t
    U * x * star U = (y.2.2 h).flow (b.val*t) x := by
  have f : (y.2.2 h).flow = fieldEvolution := by
    rw [((determination.entailment S).complete y |>.mp run).2]
    rfl
  rw [f]
  intro U
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨ls,hs,rfl⟩ := hx
    obtain ⟨ν,hν⟩ := word_local hs
    exact on_eigen (facts run) h b hν t
  | zero => simp
  | add x y _ _ a d => rw [mul_add,add_mul,map_add,a,d]
  | smul c x _ a => rw [mul_smul_comm,smul_mul_assoc,map_smul,a]

def FromTables (φ : St) (σ : Flow) : Prop :=
  ∀ (s : Finset Mode) (x : A), x ∈ observables s → ∀ t,
    unitary φ s t * x * star (unitary φ s t) = σ t x

/-- Local conjugations are compatible and specify one automorphism of
the whole completed algebra at each time. -/
theorem unique_extension (run : Entailment.run S y) (h : ℝ) (b : Temp) :
    FromTables ((y.2.2 h).family b) σ ↔ σ = scaled (y.2.2 h).flow b.val := by
  constructor
  · intro d
    apply flow_unique
    intro t i
    have m : lower i ∈ observables {i} := by
      apply Submodule.subset_span
      exact ⟨[(false,i)],by simp [supported],by simp [word,letter]⟩
    have eq : σ t (lower i) = scaled (y.2.2 h).flow b.val t (lower i) :=
      (d _ _ m t).symm.trans (implementation run h b m t)
    by_cases u : plus i = true
    · simpa only [lower,signedAnnihilator,u,ite_true] using eq
    · simpa only [lower,signedAnnihilator,ite_eq_right u,map_star,star_star] using congrArg star eq
  · rintro rfl s x hx t
    exact implementation run h b hx t

private theorem finite_support {x : A}
    (hx : x ∈ Submodule.span ℂ (Set.range (word algebraMode))) :
    ∀ᶠ s : Finset Mode in atTop, x ∈ observables s := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l,rfl⟩ := hx
    rw [← unswitch plus l]
    let L := l.map (relabel plus)
    filter_upwards [eventually_ge_atTop (L.map Prod.snd).toFinset] with s hs
    apply Submodule.subset_span
    refine ⟨L,fun j hj => hs ?_,rfl⟩
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨j,hj,rfl⟩)
  | zero => exact Eventually.of_forall fun s => (observables s).zero_mem
  | add _ _ _ _ a d =>
    filter_upwards [a,d] with s h k using (observables s).add_mem h k
  | smul c _ _ a =>
    filter_upwards [a] with s h using (observables s).smul_mem c h

private theorem unit_dist (φ : St) (s : Finset Mode) (t : ℝ) (x y : A) :
    let U := unitary φ s t
    dist (U*x*star U) (U*y*star U) = dist x y := by
  intro U
  have m : U ∈ _root_.unitary A := (is_unitary φ s t).symm
  have m' : star U ∈ _root_.unitary A := by
    unfold U
    rw [adjoint]
    exact (is_unitary φ s (-t)).symm
  rw [dist_eq_norm,dist_eq_norm,← sub_mul,← mul_sub,CStarRing.norm_mul_mem_unitary _ m',
    CStarRing.norm_mem_unitary_mul _ m]

/-- Convergence for every fixed observable, uniform on the entire time
axis. The directed set consists of *all* finite subsets ordered by inclusion.
Neither an exhaustion nor a choice of rate of growth is needed. -/
theorem uniform_limit (run : Entailment.run S y) (h : ℝ) (b : Temp) (x : A) :
    let p := y.2.2 h
    TendstoUniformly (fun s t => unitary (p.family b) s t * x * star (unitary (p.family b) s t))
      (fun t => p.flow (b.val*t) x) atTop := by
  intro p
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨w,hw,d⟩ := Metric.mem_closure_iff.mp (mode_words_dense x) (ε/2) (half_pos hε)
  filter_upwards [finite_support hw] with s hs
  intro t
  let U := unitary (p.family b) s t
  have eq : U*w*star U = p.flow (b.val*t) w := implementation run h b hs t
  apply lt_of_le_of_lt (dist_triangle _ (p.flow (b.val*t) w) _)
  rw [(StarAlgEquiv.isometry _).dist_eq,← eq,unit_dist,dist_comm w x]
  linarith

/-! ## What is lost on passing to bilinear coherences? -/

def coherence (i j : Mode) := star (lower i) * lower j

def PairReturn (α : Flow) (P : ℝ) : Prop :=
  ∀ i j, α P (coherence i j) = α 0 (coherence i j)

def FirstPairReturn (α : Flow) (P : ℝ) : Prop :=
  0 < P ∧ PairReturn α P ∧ ∀ s : ℝ, 0 < s → PairReturn α s → P ≤ s

private theorem coherence_ne (i j : Mode) : coherence i j ≠ 0 := by
  have comm : lower i * coherence i j - coherence i j * lower i = lower j := by
    rw [coherence,← mul_assoc,eq_sub_of_add_eq (mixed i),sub_mul,one_mul,
      Equilibrium.Heat.number,mul_assoc,mul_assoc,anticomm j i,mul_neg]
    abel
  intro e
  rw [e,mul_zero,zero_mul,sub_zero] at comm
  have z := mixed j
  rw [Equilibrium.Heat.number,← comm,zero_mul,mul_zero,zero_add] at z
  have u := (spec 0).1
  rw [← z,map_zero] at u
  exact zero_ne_one u

private theorem unit_beat (run : Entailment.run S y) :
    ∃ i j : Mode, Eigen fieldEvolution (coherence i j) 1 := by
  obtain ⟨i,hi⟩ := (facts run).realized 0
  obtain ⟨j,hj⟩ := (facts run).realized 1
  have eq : -gap i + gap j = 1 := by norm_num [gap,hi,hj]
  exact ⟨i,j,eq ▸ spectral_mul (spectral_star (lower_spectrum i)) (lower_spectrum j)⟩

theorem pair_period (run : Entailment.run S y) (h : ℝ) :
    FirstPairReturn (y.2.2 h).flow (2*π) := by
  have f : (y.2.2 h).flow = fieldEvolution := by
    rw [((determination.entailment S).complete y |>.mp run).2]
    rfl
  have sign (i : Mode) : (y.2.2 h).flow (2*π) (lower i) = -lower i := by
    unfold lower signedAnnihilator
    split
    · exact (facts run).parity h i
    · rw [map_star,(facts run).parity,star_neg]
  refine ⟨by positivity,?_,?_⟩
  · intro i j
    rw [coherence,map_mul,map_star,sign,sign,star_neg,neg_mul_neg,
      map_mul,map_star,lower_eigen run h i,lower_eigen run h j,
      Evolution.phase_zero,Evolution.phase_zero,one_smul,one_smul]
  · intro s hs e
    obtain ⟨i,j,hij⟩ := unit_beat run
    have r := e i j
    rw [f,hij,hij,Evolution.phase_zero] at r
    obtain ⟨n,w⟩ := Complex.exp_eq_one_iff.mp (smul_left_injective ℂ (coherence_ne i j) r)
    have eq : s = ((-n:ℤ):ℝ)*(2*π) := by
      apply Complex.ofReal_injective
      apply mul_right_cancel₀ Complex.I_ne_zero
      push_cast at w ⊢
      linear_combination -w
    rw [eq] at hs ⊢
    have hp : 0 < ((-n:ℤ):ℝ) := pos_of_mul_pos_left hs (by positivity)
    apply le_mul_of_one_le_left (by positivity)
    exact_mod_cast Int.add_one_le_of_lt (show 0 < -n by exact_mod_cast hp)

private theorem scaled_pair {P : ℝ} (hb : 0 < b) (h : FirstPairReturn α P) :
    FirstPairReturn (scaled α b) (P/b) := by
  refine ⟨div_pos h.1 hb,?_,?_⟩
  · intro i j
    rw [scaled,scaled,mul_zero,mul_div_cancel₀ _ hb.ne',h.2.1 i j]
  · intro s hs hs'
    have p : PairReturn α (b*s) := by
      intro i j
      have k := hs' i j
      rw [scaled,scaled,mul_zero] at k
      exact k
    exact (div_le_iff₀ hb).mpr ((h.2.2 _ (mul_pos hb hs) p).trans_eq (mul_comm _ _))

/-- For r > 0 the finite tables of the state at inverse temperature 2πr determine one family σ of
automorphisms, which is KMS at inverse temperature 1. On the full field algebra the first returns P
of the flow and Q of σ satisfy P/Q² = area/4. On the bilinear coherences both first returns are
halved, so the same quotient is area/2 while P/Q is unchanged. -/
theorem projection (run : Entailment.run S y) {r : ℝ} (hr : 0 < r) :
    let p := y.2.2 r⁻¹
    let b := Horizons.beta r hr
    (∃! σ, FromTables (p.family b) σ) ∧
    ∀ σ, FromTables (p.family b) σ →
      KMS σ 1 (p.family b) ∧
      ∃ P Q, FirstReturn p.flow P ∧ FirstReturn σ Q ∧
        FirstPairReturn p.flow (P/2) ∧ FirstPairReturn σ (Q/2) ∧
        P/Q^2 = area r/4 ∧ (P/2)/(Q/2)^2 = area r/2 := by
  intro p b
  refine ⟨⟨_,(unique_extension run _ _).mpr rfl,fun _ h =>
    (unique_extension run _ _).mp h⟩,fun σ h => ?_⟩
  have d := (unique_extension run _ _).mp h
  have u := (clock_from_state run _ _).mpr d
  obtain ⟨p₁,_,q₁⟩ := returns run hr
  refine ⟨u.1,4*π,2/r,p₁,q₁ σ u,?_,?_,?_⟩
  · rw [show 4*π/2 = 2*π by ring]
    exact pair_period run _
  · rw [d,show 2/r/2 = 2*π/b.val by
      change 2/r/2 = 2*π/(2*π*r)
      field_simp]
    exact scaled_pair b.property (pair_period run _)
  · unfold area
    constructor <;> field_simp
    ring

end
end Physics.HorizonFlow
