module

public import Derivations.Horizons

@[expose] public section

/-! # Uniform thermal entropy and information at a de Sitter horizon

Count the polynomial Weyl labels before selecting modes. A summable bound
controls all finite occupation tables, even for sets that vary arbitrarily
with the radius. The likelihoods of the same measurements recover the area.

The gaps are counted per unit of flow angle. The proper-time inverse temperature
of a free fall is 2πr. At the symmetric slice its conversion to flow time gives
2π at every radius (`Horizons.onFlow`). The radius recovered from the likelihoods
is the one encoded by the temperature. The bounds `bounded` and `fixed_clock`
apply at every fixed positive inverse temperature. -/

namespace Physics.HorizonModes
noncomputable section
open FieldTheory.Vacuum FieldTheory.Vacuum.WeylBasis FieldTheory.Vacuum.ConcreteWeyl
open FieldTheory.Vacuum.PolynomialDensity
open Equilibrium.Heat Equilibrium.ThermalTable Module Finset
open Foundation.Root Single Filter
open scoped Real Topology
set_option maxHeartbeats 1000000

private theorem monomials (n : ℕ) :
    finrank ℂ (MvPolynomial.restrictTotalDegree (Fin 4) ℂ n) ≤ (n+1)^4 := by
  apply (Submodule.finrank_mono
    (MvPolynomial.restrictTotalDegree_le_restrictDegree (Fin 4) ℂ n)).trans
  let J := {d : Fin 4 →₀ ℕ | ∀ i, d i ≤ n}
  let f : J → Fin 4 → Fin (n+1) := fun d i => ⟨d.val i, Nat.lt_succ_of_le (d.property i)⟩
  have inj : Function.Injective f := by
    intro x y e
    apply Subtype.ext
    ext i
    exact congrArg (fun g => (g i).val) e
  let _ := Fintype.ofInjective f inj
  rw [MvPolynomial.restrictDegree,finrank_eq_card_basis (MvPolynomial.basisRestrictSupport ℂ J)]
  simpa using Fintype.card_le_of_injective f inj

private theorem scalar_count (n : ℕ) : finrank ℂ (roundCorePiece μ n) ≤ (n+1)^4 := by
  let g : roundCorePiece μ n →ₗ[ℂ] degreePiece μ (roundCoord ℂ 4 1) n :=
    ((roundCore μ).subtype.comp (roundCorePiece μ n).subtype).codRestrict _
      (fun x => x.property)
  have inj : Function.Injective g := by
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : degreePiece μ (roundCoord ℂ 4 1) n => z.val) h
  exact (LinearMap.finrank_le_finrank_of_injective inj).trans
    ((Submodule.finrank_map_le _ _).trans (monomials n))

/-- A conservative count. Restricting to the sphere can only reduce rank. -/
theorem multiplicity (n : ℕ) : finrank ℂ (layer piece n) ≤ 2*(n+1)^4 := by
  apply (Submodule.finrank_mono (layer_le piece n)).trans
  let P := roundCorePiece μ n
  let f := unpack.symm.toLinearEquiv.toLinearMap.comp (P.subtype.prodMap P.subtype)
  let g : P × P →ₗ[ℂ] piece n := f.codRestrict _ (fun x => by
    apply (mem_piece n _).2
    change (unpack (unpack.symm (x.1.val,x.2.val))).1 ∈ P ∧
      (unpack (unpack.symm (x.1.val,x.2.val))).2 ∈ P
    rw [unpack.apply_symm_apply]
    exact ⟨x.1.property,x.2.property⟩)
  have onto : Function.Surjective g := by
    intro x
    obtain ⟨a,b⟩ := (mem_piece n x.val).1 x.property
    refine ⟨(⟨(unpack x).1,a⟩,⟨(unpack x).2,b⟩), ?_⟩
    apply Subtype.ext
    change unpack.symm ((unpack x).1,(unpack x).2) = x.val
    rw [Prod.eta,unpack.symm_apply_apply]
  apply (LinearMap.finrank_le_finrank_of_surjective onto).trans
  let _ : Module.Free ℂ P := Module.Free.of_divisionRing ℂ P
  rw [Module.finrank_prod,two_mul]
  exact Nat.add_le_add (scalar_count n) (scalar_count n)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private theorem count (e : ι ↪ Mode) (n : ℕ) :
    (univ.filter (fun i => (e i).1 = n)).card ≤ 2*(n+1)^4 := by
  let F := univ.filter (fun i => (e i).1 = n)
  let f : F → Fin (finrank ℂ (layer piece n)) := fun i =>
    Fin.cast (congrArg (fun m => finrank ℂ (layer piece m)) (mem_filter.mp i.property).2) (e i.val).2
  have inj : Function.Injective f := by
    intro x y h
    have hx : (e x.val).1 = n := (mem_filter.mp x.property).2
    have hy : (e y.val).1 = n := (mem_filter.mp y.property).2
    have eq : (e x.val).2.val = (e y.val).2.val := congrArg Fin.val h
    apply Subtype.ext
    apply e.injective
    have aux (a b : Mode) (u : a.1 = b.1) (v : a.2.val = b.2.val) : a = b := by
      rcases a with ⟨m,i⟩
      rcases b with ⟨k,j⟩
      dsimp only at u v
      subst k
      rw [Fin.ext v]
    exact aux _ _ (hx.trans hy.symm) eq
  have bound := Fintype.card_le_of_injective f inj
  rw [Fintype.card_fin,Fintype.card_coe] at bound
  exact bound.trans (multiplicity n)

private theorem decay {b : ℝ} (hb : 10 ≤ b) : Real.exp (-b/2) ≤ 1/32 := by
  have h : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have h5 := pow_le_pow_left₀ (by norm_num) h 5
  rw [← Real.exp_nat_mul] at h5
  norm_num at h5
  rw [neg_div,Real.exp_neg,one_div]
  exact inv_anti₀ (by norm_num) (h5.trans (Real.exp_le_exp.mpr (by linarith)))

private theorem lower {z : AllScales} (c : Consequences z) (k : Mode) :
    (k.1:ℝ)+1/2 ≤ gap k := by
  unfold gap
  rcases c.roots k with h|h
  · rw [h,abs_neg,abs_of_nonneg (by positivity)]
    linarith
  · rw [h,abs_of_nonneg (by positivity)]

omit [DecidableEq ι] in
private theorem tail {z : AllScales} (c : Consequences z) {b : ℝ} (hb : 10 ≤ b)
    (e : ι ↪ Mode) (n : ℕ) :
    (∑ i ∈ univ.filter (fun i => (e i).1 = n), odds (b/2) (e i)) ≤
      (2*Real.exp (-b/4))*(1/2:ℝ)^n := by
  let F := univ.filter (fun i => (e i).1 = n)
  have card : (F.card:ℝ) ≤ 2*16^n := by
    have u : n+1 ≤ 2^n := Nat.lt_two_pow_self
    have h : 2*(n+1)^4 ≤ 2*16^n := by
      rw [show (16:ℕ) = 2^4 by norm_num,← pow_mul,mul_comm 4, pow_mul]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left u _)
    exact_mod_cast (count e n).trans h
  have r := pow_le_pow_left₀ (Real.exp_nonneg _) (decay hb) n
  rw [← Real.exp_nat_mul] at r
  have term (i) (hi : i ∈ F) : odds (b/2) (e i) ≤ Real.exp (-b/4)*(1/32)^n := by
    apply le_trans _ (mul_le_mul_of_nonneg_left r (Real.exp_nonneg _))
    rw [odds,← Real.exp_add,Real.exp_le_exp]
    have h := lower c (e i)
    rw [(mem_filter.mp hi).2] at h
    nlinarith
  have q := Finset.sum_le_sum term
  rw [Finset.sum_const,nsmul_eq_mul] at q
  apply q.trans
  apply (mul_le_mul_of_nonneg_right card (by positivity : 0 ≤ Real.exp (-b/4)*(1/32:ℝ)^n)).trans
  rw [show (1/2:ℝ) = 16 * (1/32) by norm_num,mul_pow]
  exact le_of_eq (by ring)

theorem log_partition {z : AllScales} (c : Consequences z) {b : ℝ} (hb : 10 ≤ b)
    (e : ι ↪ Mode) : Real.log (Z (b/2) (levels e)) ≤ 4*Real.exp (-b/4) := by
  rw [partition_eq,Real.log_prod (fun i _ => (add_pos one_pos (odds_pos _ _)).ne')]
  have m (i : ι) (_ : i ∈ univ) : Real.log (1+odds (b/2) (e i)) ≤ odds (b/2) (e i) :=
    (Real.log_le_sub_one_of_pos (add_pos one_pos (odds_pos _ _))).trans (by linarith)
  apply (Finset.sum_le_sum m).trans
  let N := univ.sup (fun i => (e i).1) + 1
  have incl (i : ι) (h : i ∈ univ) : (e i).1 ∈ Finset.range N :=
    mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := fun i => (e i).1) h))
  rw [← sum_fiberwise_of_maps_to incl]
  apply (Finset.sum_le_sum (fun n _ => tail c hb e n)).trans
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (sum_geometric_two_le N) (by positivity)).trans
    (le_of_eq (by ring))

private theorem nonnegative {J : Type} [Fintype J] {p : J → ℝ} (hp : Full p) :
    0 ≤ entropy p := by
  apply neg_nonneg.mpr
  apply sum_nonpos
  intro j _
  have h : p j ≤ 1 := (single_le_sum (f := p) (fun i _ => (hp.1 i).le)
    (mem_univ j)).trans_eq hp.2
  exact mul_nonpos_of_nonneg_of_nonpos (hp.1 j).le (Real.log_nonpos (hp.1 j).le h)

private theorem half {z : AllScales} (c : Consequences z) (h : ℝ) (b : Temp) (e : ι ↪ Mode) :
    entropy (table ((z.2 h).family b) e) ≤ 2*Real.log (Z (b.val/2) (levels e)) := by
  have m := c.finiteTables h b e
  have hp : Full (table ((z.2 h).family b) e) := m.positive
  have exactValue := gap_identity hp.prob b.val (levels e)
  rw [← m.gibbsLaw, KL_self hp] at exactValue
  have upper := KL_nonneg hp.prob (gibbs_full (b.val/2) (levels e))
  rw [gap_identity hp.prob] at upper
  unfold cost at exactValue upper
  have hZ : 0 ≤ Real.log (Z b.val (levels e)) := by
    apply Real.log_nonneg
    have h := Finset.single_le_sum (s := univ)
      (f := fun i => Real.exp (-(b.val * levels e i)))
      (fun i _ => Real.exp_nonneg _) (mem_univ (fun _ => false))
    simpa [Equilibrium.ThermalTable.Z,levels] using h
  linarith

/-- At any fixed temperature one constant bounds the entropy of every finite
selection of modes, at every scale. -/
theorem bounded {z : AllScales} (c : Consequences z) (b : Temp) :
    ∃ C : ℝ, ∀ h {J : Type} [Fintype J] [DecidableEq J] (e : J ↪ Mode),
      entropy (table ((z.2 h).family b) e) ≤ C := by
  have pos : 0 < b.val/2 := half_pos b.property
  let f : ℕ → ℝ := fun n =>
    2*Real.exp (b.val/4) * (((n+1:ℕ):ℝ)^4 * Real.exp (-(b.val/2) * ((n+1:ℕ):ℝ)))
  have sf : Summable f := ((summable_nat_add_iff 1).mpr
    (Real.summable_pow_mul_exp_neg_nat_mul 4 pos)).mul_left _
  have nn (n : ℕ) : 0 ≤ f n := by positivity
  refine ⟨2*∑' n, f n,fun h J _ _ e => (half c h b e).trans
    (mul_le_mul_of_nonneg_left ?_ zero_le_two)⟩
  rw [partition_eq,Real.log_prod (fun i _ => (add_pos one_pos (odds_pos _ _)).ne')]
  have m (i : J) (_ : i ∈ univ) :
      Real.log (1+odds (b.val/2) (e i)) ≤ odds (b.val/2) (e i) :=
    (Real.log_le_sub_one_of_pos (add_pos one_pos (odds_pos _ _))).trans (by linarith)
  apply (Finset.sum_le_sum m).trans
  let N := univ.sup (fun i => (e i).1) + 1
  have incl (i : J) (h : i ∈ univ) : (e i).1 ∈ Finset.range N :=
    mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := fun i => (e i).1) h))
  rw [← sum_fiberwise_of_maps_to incl]
  refine (Finset.sum_le_sum fun n _ => ?_).trans (sf.sum_le_tsum _ fun n _ => nn n)
  let F := univ.filter (fun i => (e i).1 = n)
  have term (i) (hi : i ∈ F) : odds (b.val/2) (e i) ≤
      Real.exp (b.val/4) * Real.exp (-(b.val/2) * ((n+1:ℕ):ℝ)) := by
    rw [odds,← Real.exp_add,Real.exp_le_exp]
    have l := lower c (e i)
    rw [(mem_filter.mp hi).2] at l
    push_cast
    nlinarith
  have q := Finset.sum_le_sum term
  rw [Finset.sum_const,nsmul_eq_mul] at q
  have card : (F.card:ℝ) ≤ 2*((n+1:ℕ):ℝ)^4 := by exact_mod_cast count e n
  exact q.trans ((mul_le_mul_of_nonneg_right card (by positivity)).trans (le_of_eq (by ring)))

/-- No finite selection has an area law at a fixed temperature in the time of
the flow, even if the selection grows arbitrarily with the radius. -/
theorem fixed_clock {z : AllScales} (c : Consequences z) (b : Temp) {a : ℝ} (ha : 0 < a) (u : ℝ) :
    ∀ᶠ r : ℝ in atTop, ∀ {J : Type} [Fintype J] [DecidableEq J] (e : J ↪ Mode),
      entropy (table ((z.2 r⁻¹).family b) e) < a*Gravity.area r + u := by
  obtain ⟨C,hC⟩ := bounded c b
  have t : Tendsto (fun r : ℝ => a * Gravity.area r) atTop atTop :=
    (((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).const_mul_atTop
      (by positivity : 0 < 4*π)).const_mul_atTop ha)
  filter_upwards [t.eventually_gt_atTop (C-u)] with r h
  intro J _ _ e
  exact (hC r⁻¹ e).trans_lt (by linarith)

/-- For β ≥ 10 the entropy of every finite occupation table of the thermal state at β, including the
empty table, lies between 0 and 8 exp(−β/4). The upper bound combines positivity of the KL
divergence from the table at β to the Gibbs reference at β/2 with the bound `log_partition` on the
partition function. -/
theorem entropy_bound {z : AllScales} (c : Consequences z) (h : ℝ)
    (b : Temp) (hb : 10 ≤ b.val) (e : ι ↪ Mode) :
    let p := table ((z.2 h).family b) e
    0 ≤ entropy p ∧ entropy p ≤ 8*Real.exp (-b.val/4) := by
  intro p
  exact ⟨nonnegative (c.finiteTables h b e).positive,
    by linarith [half c h b e,log_partition c hb e]⟩

private theorem large : Tendsto (fun r : ℝ => 2*π*r) atTop atTop :=
  tendsto_id.const_mul_atTop (by positivity : 0 < 2*π)

/-- The entropy tends to zero as r → ∞ uniformly over all
finite sets of modes. The choice of modes may depend on r. -/
theorem uniform {z : AllScales} (c : Consequences z) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℝ in atTop, ∀ (hr : 0 < r) {J : Type} [Fintype J] [DecidableEq J]
      (e : J ↪ Mode), let p := table ((z.2 r⁻¹).family (Horizons.beta r hr)) e
      0 ≤ entropy p ∧ entropy p < ε := by
  have small : Tendsto (fun r : ℝ => 8 * Real.exp (-(2*π*r)/4)) atTop (𝓝 0) := by
    have t := Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (large.atTop_div_const (by norm_num : (0:ℝ) < 4)))
    simpa [Function.comp_def,neg_div] using t.const_mul 8
  filter_upwards [large.eventually_gt_atTop 10,small.eventually_lt_const hε] with r h t
  intro hr J _ _ e
  have b := entropy_bound c r⁻¹ (Horizons.beta r hr) h.le e
  exact ⟨b.1,b.2.trans_lt t⟩

/-- At sufficiently large de Sitter horizons, every finite thermal entropy
lies strictly below any fixed positive area coefficient with any offset. -/
theorem no_count {z : AllScales} (c : Consequences z) {a : ℝ} (ha : 0 < a) (u : ℝ) :
    ∀ᶠ r : ℝ in atTop, ∀ (hr : 0 < r) {J : Type} [Fintype J] [DecidableEq J]
      (e : J ↪ Mode),
      entropy (table ((z.2 r⁻¹).family (Horizons.beta r hr)) e) < a*Gravity.area r + u := by
  have t : Tendsto (fun r : ℝ => a * Gravity.area r) atTop atTop :=
    (((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).const_mul_atTop
      (by positivity : 0 < 4*π)).const_mul_atTop ha)
  filter_upwards [uniform c zero_lt_one,t.eventually_gt_atTop (1-u)] with r b h
  intro hr J _ _ e
  exact (b hr e).2.trans (by linarith)

/-! ## What the likelihoods determine

The reference is the unique hot trace on the same algebra. No rescaling
of the gaps or mode counting measure enters the comparison. -/
def logRatio {J : Type} (p q : J → ℝ) := fun j => Real.log (p j / q j)

private theorem contrast {J : Type} [Fintype J] [Nonempty J] (E : J → ℝ) (b : ℝ) :
    variance (logRatio (gibbs b E) (gibbs 0 E)) (gibbs 0 E) =
      b^2*variance E (gibbs 0 E) := by
  let D := Real.log (Z 0 E) - Real.log (Z b E)
  have eq (i) : logRatio (gibbs b E) (gibbs 0 E) i = D - b * E i := by
    rw [logRatio,Real.log_div ((gibbs_full _ _).1 i).ne' ((gibbs_full _ _).1 i).ne',
      log_mass,log_mass]
    unfold D
    ring
  have avg : energy (logRatio (gibbs b E) (gibbs 0 E)) (gibbs 0 E) =
      D - b*energy E (gibbs 0 E) := by
    simp only [energy,eq,mul_sub,Finset.sum_sub_distrib]
    rw [← Finset.sum_mul,(gibbs_full 0 E).2,one_mul,Finset.mul_sum]
    exact congrArg (D - ·) (Finset.sum_congr rfl (by intros; ring))
  rw [variance,variance,avg,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [eq]
  ring

private theorem hot_gap [Nonempty ι] (e : ι ↪ Mode) :
    0 < variance (levels e) (gibbs 0 (levels e)) := by
  let p := gibbs 0 (levels e)
  let E := levels e
  have hp : Full p := gibbs_full _ _
  have pos : 0 < E (fun _ => true) := by
    simp only [E,levels,ite_true]
    exact Finset.sum_pos (fun i _ => gap_pos _) univ_nonempty
  have zero : E (fun _ => false) = 0 := by simp [E,levels]
  apply Finset.sum_pos'
  · exact fun i _ => mul_nonneg (hp.1 i).le (sq_nonneg _)
  · by_cases h : energy E p = 0
    · exact ⟨fun _ => true,mem_univ _,mul_pos (hp.1 _)
        (sq_pos_of_pos (sub_pos.mpr (h ▸ pos : energy E p < E _)))⟩
    · exact ⟨fun _ => false,mem_univ _,mul_pos (hp.1 _)
        (sq_pos_of_ne_zero (sub_ne_zero.mpr (zero ▸ Ne.symm h : E _ ≠ energy E p)))⟩

/-- The area in the variance of the log likelihood, normalized by the
variance of the Hamiltonian in the same hot table. The ratio is the
square of the inserted inverse temperature 2πr. -/
theorem information {z : AllScales} (c : Consequences z)
    {r : ℝ} (hr : 0 < r) [Nonempty ι] (e : ι ↪ Mode) :
    let p := table ((z.2 r⁻¹).family (Horizons.beta r hr)) e
    let q := table (state 0) e
    0 < variance (levels e) q ∧
      variance (logRatio p q) q / variance (levels e) q = π*Gravity.area r := by
  intro p q
  have pq : p = gibbs (2*π*r) (levels e) :=
    (c.finiteTables _ (Horizons.beta _ hr) e).gibbsLaw
  rw [pq,show q = gibbs 0 (levels e) from table_eq e 0,contrast,
    mul_div_cancel_right₀ _ (hot_gap e).ne']
  exact ⟨hot_gap e,by unfold Gravity.area; ring⟩

private theorem symmetric {J : Type} [Fintype J] [Nonempty J] (E : J → ℝ) (b : ℝ) :
    KL (gibbs b E) (gibbs 0 E) + KL (gibbs 0 E) (gibbs b E) =
      b*(energy E (gibbs 0 E) - energy E (gibbs b E)) := by
  rw [← free_gap (gibbs_full b E).prob, ← free_gap (gibbs_full 0 E).prob]
  unfold cost
  ring

/-- At small radius the symmetric relative entropy itself has an area
coefficient. It depends on which modes are measured. -/
theorem relative_limit {z : AllScales} (c : Consequences z) (e : ι ↪ Mode) :
    let p := fun r : ℝ => if hr : 0 < r then
      table ((z.2 r⁻¹).family (Horizons.beta r hr)) e else table (state 0) e
    let q := table (state 0) e
    Tendsto (fun r => (KL (p r) q + KL q (p r))/Gravity.area r)
      (𝓝[>] (0:ℝ)) (𝓝 (π * variance (levels e) q)) := by
  intro p q
  have t := (beta_deriv 0 (levels e)).tendsto_slope
  have mul : Tendsto (fun r : ℝ => 2*π*r) (𝓝[>] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have h := (continuous_const.mul continuous_id : Continuous (fun r : ℝ => 2*π*r))
      simpa using! (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      exact (show 2*π*r ≠ 0 by positivity)
  rw [show q = gibbs 0 (levels e) from table_eq e 0]
  have b := (t.comp mul).neg.const_mul π
  rw [neg_neg] at b
  apply b.congr'
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  have pq : p r = gibbs (2*π*r) (levels e) := by
    rw [show p r = _ from dite_eq_left hr]
    exact (c.finiteTables _ (Horizons.beta _ hr) e).gibbsLaw
  rw [pq,symmetric,Function.comp_apply,slope_def_field]
  unfold Gravity.area
  field_simp
  ring

private theorem odds_deriv (i : Mode) (b : ℝ) :
    HasDerivAt (fun t => odds t i) (-gap i * odds b i) b := by
  convert ((hasDerivAt_id' b).mul_const (gap i)).neg.exp using 1
  · rfl
  simp only [odds,Pi.neg_apply]
  ring

private theorem pressure_deriv (e : ι ↪ Mode) (b : ℝ) :
    HasDerivAt (fun t => Real.log (Z t (levels e)))
      (∑ i, -gap (e i) * odds b (e i) / (1 + odds b (e i))) b := by
  simp_rw [partition_eq,Real.log_prod (fun i _ => (add_pos one_pos (odds_pos _ _)).ne')]
  exact HasDerivAt.fun_sum (fun i _ =>
    ((odds_deriv (e i) b).const_add 1).log (add_pos one_pos (odds_pos _ _)).ne')

/-- The susceptibility in the unique hot trace counts the squared gaps. -/
theorem hot_variance (e : ι ↪ Mode) :
    variance (levels e) (gibbs 0 (levels e)) = (∑ i, (gap (e i))^2)/4 := by
  have v := partition_curvature 0 (levels e)
  simp_rw [fun b => (pressure_deriv e b).deriv] at v
  apply v.unique
  rw [Finset.sum_div]
  apply HasDerivAt.fun_sum
  intro i _
  have d := odds_deriv (e i) 0
  convert (d.const_mul (-gap (e i))).div (d.const_add 1) (add_pos one_pos (odds_pos _ _)).ne'
    using 1
  simp [odds]
  ring

private theorem variance_cont {J : Type} [Fintype J] [Nonempty J] (E : J → ℝ) :
    ContinuousAt (fun b => variance E (gibbs b E)) 0 := by
  have d (i : J) := gibbs_deriv (L := fun _ => E) (v := fun _ => 0)
    (hasDerivAt_id' (0:ℝ)) (fun j => hasDerivAt_const 0 (E j)) i
  exact (HasDerivAt.fun_sum (u := univ) (fun i _ =>
    (d i).mul (((beta_deriv 0 E).const_sub (E i)).pow 2))).continuousAt

private theorem deficit_deriv {J : Type} [Fintype J] [Nonempty J] (E : J → ℝ) (b : ℝ) :
    HasDerivAt (fun t => entropy (gibbs 0 E) - entropy (gibbs t E))
      (b * variance E (gibbs b E)) b := by
  have d := (((hasDerivAt_id' b).mul (beta_deriv b E)).add
    (Equilibrium.ThermalTable.log_partition b E)).const_sub (entropy (gibbs 0 E))
  simp_rw [fun t => entropy_gibbs t E] at d ⊢
  convert d using 1
  ring

private theorem deficit_eq {J : Type} [Fintype J] [Nonempty J] (E : J → ℝ)
    {b : ℝ} (hb : 0 < b) :
    ∃ t ∈ Set.Ioo 0 b, entropy (gibbs 0 E) - entropy (gibbs b E) =
      b^2 * variance E (gibbs t E) / 2 := by
  have d (t : ℝ) : HasDerivAt (fun x => x^2) (2*t) t := by
    simpa using! (hasDerivAt_id' t).pow 2
  obtain ⟨t,ht,h⟩ := exists_ratio_hasDerivAt_eq_ratio_slope _ _ hb
    (fun s _ => (deficit_deriv E s).continuousAt.continuousWithinAt)
    (fun s _ => deficit_deriv E s) _ _ (fun s _ => (d s).continuousAt.continuousWithinAt)
    (fun s _ => d s)
  refine ⟨t,ht,?_⟩
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero,sub_self] at h
  apply mul_right_cancel₀ ht.1.ne'
  linarith

theorem hot_entropy (e : ι ↪ Mode) :
    entropy (table (state 0) e) = Fintype.card ι * Real.log 2 := by
  rw [table_eq,entropy_gibbs,partition_eq]
  norm_num [odds,Real.log_pow]

/-- Entropy lost relative to the hot trace has a quadratic term in radius
with an exact spectral coefficient, at fixed finite mode content. -/
theorem deficit_limit {z : AllScales} (c : Consequences z) (e : ι ↪ Mode) :
    let p := fun r : ℝ => if hr : 0 < r then
      table ((z.2 r⁻¹).family (Horizons.beta r hr)) e else table (state 0) e
    Tendsto (fun r => (Fintype.card ι * Real.log 2 - entropy (p r))/Gravity.area r)
      (𝓝[>] (0:ℝ)) (𝓝 (π/8 * ∑ i, (gap (e i))^2)) := by
  intro p
  have a := (variance_cont (levels e)).const_mul (π/2)
  have v : π/8 * (∑ i, (gap (e i))^2) = π/2 * variance (levels e) (gibbs 0 (levels e)) := by
    rw [hot_variance]
    ring
  rw [v,Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp a ε hε
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (div_pos hδ (by positivity : 0 < 2*π))).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi 0))] with r (hr : 0 < r) hsmall
  have b : 2*π*r < δ := by rw [mul_comm]; exact (lt_div_iff₀ (by positivity)).mp hsmall
  obtain ⟨t,ht,k⟩ := deficit_eq (levels e) (by positivity : 0 < 2*π*r)
  have u : dist t 0 < δ := by rw [Real.dist_eq,sub_zero,abs_of_pos ht.1]; exact ht.2.trans b
  have pq : p r = gibbs (2*π*r) (levels e) := by
    rw [show p r = _ from dite_eq_left hr]
    exact (c.finiteTables _ (Horizons.beta _ hr) e).gibbsLaw
  rw [pq,← hot_entropy e,table_eq,k,show
    (2*π*r)^2 * variance (levels e) (gibbs t (levels e)) / 2 / Gravity.area r =
      π/2 * variance (levels e) (gibbs t (levels e)) by unfold Gravity.area; field_simp; ring]
  exact h u

omit [DecidableEq ι] in
/-- For any nonempty finite list of distinct modes, the minimum gap
3/2 puts the coefficient above one quarter in geometric mass units. -/
theorem above_quarter {z : AllScales} (c : Consequences z) [Nonempty ι] (e : ι ↪ Mode) :
    1/4 < π/8 * ∑ i, (gap (e i))^2 := by
  obtain ⟨j⟩ := ‹Nonempty ι›
  obtain ⟨n,h,_⟩ := c.spectrum (e j)
  have h1 := Real.sin_le (by positivity : 0 ≤ π/2)
  rw [Real.sin_pi_div_two] at h1
  have h2 : (3/2:ℝ)^2 ≤ (gap (e j))^2 := by
    unfold gap
    rw [h]
    gcongr
    linarith [(Nat.cast_nonneg (α := ℝ) n)]
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left (h2.trans
    (Finset.single_le_sum (f := fun i => (gap (e i))^2)
      (fun _ _ => sq_nonneg _) (mem_univ j))) (by positivity : 0 ≤ π/8))
  linarith

theorem unbounded {z : AllScales} (c : Consequences z) (a : ℝ) :
    ∃ e : Unit ↪ Mode, a < π/8 * ∑ i, (gap (e i))^2 := by
  obtain ⟨n,hn⟩ := exists_nat_gt (a * 8 / π)
  obtain ⟨k,h⟩ := c.realized n
  refine ⟨⟨fun _ => k, fun _ _ _ => Subsingleton.elim _ _⟩,?_⟩
  simp [gap]
  change a < π/8 * (omega k)^2
  rw [h,neg_sq]
  have w : a*8/π < ((n:ℝ)+3/2)^2 := hn.trans (by nlinarith [(Nat.cast_nonneg (α := ℝ) n)])
  linarith [(div_lt_iff₀ Real.pi_pos).mp w]

open Gravity

universe u v

/-- The geometric Smarr identity fixes the proportionality constant
between the variance ratio and the geometric primitive, by comparing all k. -/
theorem fromRun {L : Type u} {G : Type v} {S : Consequence L G}
    {y : (ℝ → Trial) × AllScales} (run : Entailment.run S y)
    {r : ℝ} (hr : 0 < r) [Nonempty ι] (e : ι ↪ Mode) (k : ℝ) :
    let p := table ((y.2.2 r⁻¹).family (Horizons.beta r hr)) e
    let q := table (state 0) e
    let I := variance (logRatio p q) q / variance (levels e) q
    FreeFall.Temperature r⁻¹ (Horizons.beta r hr).val⁻¹ ∧
    TraceLaw (state 0) ∧ 0 < variance (levels e) q ∧ I = π * area r ∧
    (horizonMass r⁻¹ r = 2*signedTemperature r⁻¹ r*(k*I) +
      FieldTheory.Projections.vacuumLambda r⁻¹ * r^3/3 ↔ k = 1/(4*π)) := by
  have c : Consequences y.2 := by
    rw [((determination.entailment S).complete y |>.mp run).2]
    exact determination.{0,0}.direct.physics _ ((determination.{0,0}.direct.answer _).mpr rfl)
  intro p q I
  obtain ⟨pos,h⟩ := information c hr e
  refine ⟨(Horizons.clock hr _).mpr rfl,(trace_iff _).mpr rfl,pos,h,?_⟩
  have simple : 1-3*(r⁻¹)^2*r^2 ≠ 0 := by field_simp; norm_num
  rw [Horizons.smarr hr,or_iff_right simple,show I = _ from h]
  unfold area
  field_simp

/-! ## What if the label count also varies?

At each radius keep the thermal state at the inserted inverse temperature
2πr. Vary only the finite set of measurements. No one of these selections is
singled out as a horizon. -/

private theorem area_large : Tendsto area atTop atTop :=
  (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).const_mul_atTop
    (by positivity : 0 < 4*π)

def sample (z : AllScales) {N : ℝ → ℕ} (e : ∀ r, Fin (N r) ↪ Mode) (r : ℝ) :=
  if hr : 0 < r then table ((z.2 r⁻¹).family (Horizons.beta r hr)) (e r)
  else table (state 0) (e r)

def deficit (z : AllScales) {N : ℝ → ℕ} (e : ∀ r, Fin (N r) ↪ Mode) (r : ℝ) :=
  entropy (table (state 0) (e r)) - entropy (sample z e r)

/-- A large-area law for the *deficit* is equivalent to exactly the same
law for the number of labels in nats, independently of the selection. -/
theorem deficit_iff {z : AllScales} (c : Consequences z) {N : ℝ → ℕ}
    (e : ∀ r, Fin (N r) ↪ Mode) (a : ℝ) :
    Tendsto (fun r => deficit z e r / area r) atTop (𝓝 a) ↔
    Tendsto (fun r => (N r:ℝ) * Real.log 2 / area r) atTop (𝓝 a) := by
  have s : Tendsto (fun r => entropy (sample z e r)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [uniform c hε,eventually_gt_atTop (0:ℝ)] with r h hr
    rw [sample,dite_eq_left hr,Real.dist_eq,sub_zero,abs_of_nonneg (h hr (e r)).1]
    exact (h hr (e r)).2
  have t := s.div_atTop area_large
  simp only [deficit,hot_entropy,Fintype.card_fin,sub_div]
  constructor
  · intro h
    simpa using! h.add t
  · intro h
    simpa using! h.sub t

/-- Every nonnegative real number is the large-radius limit of the
deficit divided by area for some radius-dependent choice of finite mode sets. -/
theorem all_coefficients {z : AllScales} (c : Consequences z) {a : ℝ} (ha : 0 ≤ a) :
    ∃ (N : ℝ → ℕ) (e : ∀ r, Fin (N r) ↪ Mode),
      Tendsto (fun r => deficit z e r / area r) atTop (𝓝 a) := by
  choose f hf using c.realized
  have inj : Function.Injective f := by
    intro m n h
    have eq := congrArg omega h
    rw [hf,hf,neg_inj,add_left_inj] at eq
    exact_mod_cast eq
  have pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let N := fun r => ⌊(a/Real.log 2)*area r⌋₊
  refine ⟨N, fun r => ⟨fun i => f i.val,inj.comp Fin.val_injective⟩,?_⟩
  apply (deficit_iff c _ _).mpr
  have t := ((tendsto_nat_floor_mul_div_atTop (div_nonneg ha pos.le)).comp
    area_large).mul_const (Real.log 2)
  rw [div_mul_cancel₀ _ pos.ne'] at t
  apply t.congr
  intro r
  simp only [Function.comp_apply,N]
  ring

end
end Physics.HorizonModes
