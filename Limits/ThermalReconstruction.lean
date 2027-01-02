module

public import Cascade
public import Limits.FlowSymmetry
public import Limits.ThermalReturn

@[expose] public section

/-! Recover the entire family from the heat capacity identity for one and two modes,
normalization, half occupation at infinite temperature and the symmetries of the flow.
The proof of uniqueness uses the Weyl spectrum and joint measurements on the candidate itself.
The comparison with KMS and assembly is made afterwards. -/
namespace Physics.ThermalReconstruction
noncomputable section
open FieldTheory.Vacuum FieldTheory.Vacuum.WeylBasis FieldTheory.Vacuum.WeylOccupation
open Equilibrium.Heat
open scoped ComplexOrder
local notation "A" => FieldAlgebra
local notation "St" => State FieldAlgebra
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000
open FieldTheory.Vacuum.FieldEvolution Equilibrium.ThermalTable
open Filter FlowSymmetry ResonantMoments
open scoped Topology
local notation "N" => Equilibrium.Heat.number

variable (φ : St) (e : Bool ↪ Mode)

private def bit (n : Bool → Bool) (i : Bool) : ℝ := if n i then 1 else 0

private theorem average (X : A) (v : (Bool → Bool) → ℝ)
    (h : ∀ n, block e n * X = (v n : ℂ) • block e n) :
    (∑ n, table φ e n * v n) = (φ X).re := by
  have t : ∑ n, (v n : ℂ) • block e n = X := by
    simp_rw [← h]
    rw [←Finset.sum_mul,exhaustive,one_mul]
  conv_rhs => rw [← t,map_sum,Complex.re_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_smul,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,table,mul_comm]

private theorem numEq (n : Bool → Bool) (i : Bool) :
    block e n * N (e i) = ((bit n i : ℝ):ℂ) • block e n := by
  have h : block e n * N (e i) = if n i then block e n else 0 :=
    spectral_event e n (Finset.nodup_toList _) (by simp)
  rw [h]
  cases a : n i <;> simp [bit,a]

private theorem first (i : Bool) :
    (∑ n, table φ e n * bit n i) = (φ (N (e i))).re :=
  average φ e _ _ (fun n => numEq e n i)

private theorem second (i j : Bool) :
    (∑ n, table φ e n * (bit n i * bit n j)) = (φ (N (e i) * N (e j))).re := by
  apply average
  intro n
  rw [← mul_assoc,numEq,smul_mul_assoc,numEq,smul_smul,Complex.ofReal_mul]

private theorem mass (h : φ 1 = 1) : ∑ n, table φ e n = 1 := by
  have a := average φ e 1 (fun _ => 1) (by simp)
  simpa [h] using a

private theorem mean :
    energy (levels e) (table φ e) =
      (φ (N (e true))).re * gap (e true) + (φ (N (e false))).re * gap (e false) := by
  rw [←first φ e true,←first φ e false,Finset.sum_mul,Finset.sum_mul,←Finset.sum_add_distrib]
  unfold energy
  apply Finset.sum_congr rfl
  intro n _
  unfold levels
  rw [Fintype.sum_bool]
  cases a : n true <;> cases b : n false <;> simp [bit,a,b,mul_add]

private theorem secondEnergy (μ : ℝ) (h : φ 1 = 1) :
    (∑ n, table φ e n * (levels e n - μ)^2) =
      (φ (N (e true))).re * (gap (e true)^2 - 2*μ*gap (e true)) +
      (φ (N (e false))).re * (gap (e false)^2 - 2*μ*gap (e false)) +
      (φ (N (e true)*N (e false))).re * (2*gap (e true)*gap (e false)) +
      1*μ^2 := by
  have u : 1*μ^2 = ∑ n, table φ e n * μ^2 := by rw [← Finset.sum_mul,mass φ e h]
  rw [u,← first _ _ true,← first _ _ false, ← second _ _ true false,
    Finset.sum_mul,Finset.sum_mul,Finset.sum_mul,
    ←Finset.sum_add_distrib,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  unfold levels
  rw [Fintype.sum_bool]
  cases a : n true <;> cases b : n false <;> simp only [bit,a,b,ite_true,Bool.false_eq_true,ite_false] <;> ring

/-- The heat capacity identity for each unordered pair, indexed by an embedding of Bool. -/
def PairHeat (F : ℝ → St) : Prop := ∀ e : Bool ↪ Mode, ∀ t : ℝ, 0 < t →
    HasDerivAt (fun s => energy (levels e) (table (F s) e)) (variance (levels e) (table (F t) e) / t^2) t

private def pair {i j : Mode} (n : i ≠ j) : Bool ↪ Mode where
  toFun x := if x then i else j
  inj' := by
    intro a b
    cases a <;> cases b <;> simp [n,Ne.symm n]

/-- The single-mode values to be deduced. -/
def OneMode (F : ℝ → St) := ∀ t, 0 < t → F t 1 = 1 ∧
    ∀ i, F t (N i) = (fermi t⁻¹ i : ℂ)

private theorem solve_occupation (a : ℝ) (ha : 0 < a) (p : ℝ → ℝ) (hn : ∀ t, 0 < t → 0 ≤ p t)
    (d : ∀ t, 0 < t → HasDerivAt p (a * p t * (1 - p t) / t^2) t)
    (hot : Tendsto p atTop (𝓝 (1/2))) (t : ℝ) (ht : 0 < t) :
    p t = 1 / (1 + Real.exp (t⁻¹ * a)) := by
  let w := fun s : ℝ => Real.exp (s⁻¹ * a)
  let C := fun s : ℝ => w s * p s / (w s * p s + (1-p s))
  have den (s : ℝ) (hs : 0 < s) : w s * p s + (1-p s) ≠ 0 := by
    have w1 : 1 ≤ w s := Real.one_le_exp (by positivity)
    nlinarith [mul_nonneg (sub_nonneg.mpr w1) (hn s hs)]
  have dc (s : ℝ) (hs : 0 < s) : HasDerivAt C 0 s := by
    have h := d s hs
    have u := ((((hasDerivAt_id' s).inv hs.ne').mul_const a).exp).mul h
    have v := u.div (u.add (h.const_sub 1)) (den s hs)
    apply v.congr_deriv
    simp only [Pi.add_apply,Pi.mul_apply,Pi.inv_apply]
    ring
  have const (s : ℝ) (hs : 0 < s) : C s = C t := by
    refine isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi (0:ℝ)).isPreconnected
      ?_ ?_ hs ht
    · exact fun r h => (dc r h).differentiableAt.differentiableWithinAt
    · exact fun {r} h => (dc r h).deriv
  have hw : Tendsto w atTop (𝓝 1) := by
    simpa [w] using ((tendsto_inv_atTop_zero (𝕜:=ℝ)).mul_const a).rexp
  have hc : Tendsto C atTop (𝓝 (1/2)) := by
    have u := hw.mul hot
    have v := u.div (u.add (tendsto_const_nhds (x:=(1:ℝ)) |>.sub hot)) (by norm_num)
    norm_num at v
    exact v
  have y : C t = 1/2 := tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds hc
    ((eventually_gt_atTop 0).mono (fun s e => (const s e).symm))
  have z := (div_eq_iff (den t ht)).mp y
  change p t = 1 / (1+w t)
  apply (eq_div_iff (by have : 0 < w t := Real.exp_pos _; linarith)).mpr
  linarith

/-- A one-mode measurement. -/
def singleton (i : Mode) : Unit ↪ Mode := ⟨fun _ => i,fun _ _ _ => Subsingleton.elim ..⟩

/-- Mean occupation of mode i. -/
def occupationMean (φ : St) (i : Mode) := (φ (N i)).re

private theorem bernoulli (φ : St) (i : Mode) (h : φ 1 = 1) :
    energy (levels (singleton i)) (table φ (singleton i)) = occupationMean φ i * gap i ∧
    variance (levels (singleton i)) (table φ (singleton i)) =
       (gap i)^2 * occupationMean φ i * (1 - occupationMean φ i) := by
  let u : Bool ≃ (Unit → Bool) :=
    ⟨fun b _ => b,fun f => f (),fun _ => rfl,fun f => by funext j; cases j; rfl⟩
  have sum (f : (Unit → Bool) → ℝ) :
      ∑ n, f n = f (fun _ => true) + f (fun _ => false) := by
    rw [← Equiv.sum_comp u f,Fintype.sum_bool]
    rfl
  have l : (Finset.univ : Finset Unit).toList = [()] := by
    rw [show (Finset.univ : Finset Unit) = {()} by ext x; simp]; simp
  have one (x : Unit) : singleton i x = i := rfl
  simp only [variance,energy,sum,levels,Fintype.sum_unique,table,block,l,event,click,
    one_mul,ite_true,Bool.false_eq_true,ite_false,one,
    map_sub,h,Complex.sub_re,Complex.one_re,occupationMean]
  constructor <;> ring

/-- The heat capacity identity for each single mode. -/
def SingleHeat (F : ℝ → St) : Prop := ∀ i : Mode, ∀ t : ℝ, 0 < t →
  HasDerivAt (fun s => energy (levels (singleton i)) (table (F s) (singleton i)))
    (variance (levels (singleton i)) (table (F t) (singleton i)) / t^2) t

/-- At high temperature each occupation tends to one half. -/
def Hot (F : ℝ → St) : Prop := ∀ i, Tendsto (fun t => occupationMean (F t) i) atTop (𝓝 (1/2))

/-- The normalized exponential odds have zero derivative. Their hot limit determines
the Fermi–Dirac occupations, including the temperature scale. -/
theorem singletonMeans {F : ℝ → St} (u : ∀ s, 0 < s → F s 1 = 1)
    (h : SingleHeat F) (hot : Hot F) : OneMode F := by
  intro t ht
  refine ⟨u _ ht,fun i => ?_⟩
  let p := fun s => occupationMean (F s) i
  have hn (s : ℝ) (_ : 0 < s) : 0 ≤ p s :=
    (Complex.le_def.mp ((F s).map_nonneg (number_proj i).nonneg)).1
  have d (s : ℝ) (hs : 0 < s) : HasDerivAt p (gap i * p s * (1-p s) / s^2) s := by
    have e := h i s hs
    rw [(bernoulli (F s) i (u s hs)).2] at e
    have m : p =ᶠ[𝓝 s] (fun r => energy (levels (singleton i)) (table (F r) (singleton i)) / gap i) := by
      filter_upwards [lt_mem_nhds hs] with r hr
      rw [(bernoulli (F r) i (u r hr)).1,mul_div_cancel_right₀ _ (gap_pos i).ne']
    apply ((e.div_const (gap i)).congr_of_eventuallyEq m).congr_deriv
    unfold p
    have := gap_pos i
    field_simp
  have f : p t = fermi t⁻¹ i := solve_occupation (gap i) (gap_pos i) p hn d (hot i) t ht
  refine Complex.ext (by rw [Complex.ofReal_re]; exact f) ?_
  have k := (Complex.le_def.mp ((F t).map_nonneg (number_proj i).nonneg)).2
  rw [Complex.ofReal_im]; exact k.symm

/-- The tracial hot limit implies the required single-mode limit. -/
theorem traceHot {F : ℝ → St} {τ : St} (tr : TraceLaw τ)
    (h : ∀ X, Tendsto (fun t => F t X) atTop (𝓝 (τ X))) : Hot F := by
  intro i
  have m := congrArg τ (mixed i)
  rw [map_add,tr.2,tr.1] at m
  change τ (N i) + τ (N i) = 1 at m
  have e : (τ (N i)).re = 1/2 := by
    have k := congrArg Complex.re m
    rw [Complex.add_re,Complex.one_re] at k
    linarith
  rw [← e]
  exact (Complex.continuous_re.tendsto _).comp (h (N i))

private theorem independent (F : ℝ → St) (u : ∀ t, 0 < t → F t 1 = 1)
    (single : SingleHeat F) (pair : PairHeat F) (t : ℝ) (ht : 0 < t)
    (e : Bool ↪ Mode) :
    (F t (N (e true) * N (e false))).re =
      occupationMean (F t) (e true) * occupationMean (F t) (e false) := by
  have same : (fun s => energy (levels e) (table (F s) e)) =ᶠ[𝓝 t]
      (fun s => energy (levels (singleton (e true))) (table (F s) (singleton (e true))) +
        energy (levels (singleton (e false))) (table (F s) (singleton (e false)))) := by
    filter_upwards [lt_mem_nhds ht] with s hs
    rw [mean,(bernoulli (F s) (e true) (u s hs)).1,
      (bernoulli (F s) (e false) (u s hs)).1]
    rfl
  have total := (single (e true) t ht).add (single (e false) t ht)
  have d := (pair e t ht).unique (total.congr_of_eventuallyEq same)
  rw [← add_div,div_left_inj' (pow_ne_zero 2 ht.ne'),
    (bernoulli (F t) (e true) (u t ht)).2,(bernoulli (F t) (e false) (u t ht)).2] at d
  unfold variance at d
  rw [mean,secondEnergy (F t) e _ (u t ht)] at d
  apply mul_right_cancel₀ (show 2 * gap (e true) * gap (e false) ≠ 0 from
    (mul_pos (mul_pos (by norm_num) (gap_pos _)) (gap_pos _)).ne')
  unfold occupationMean at d ⊢
  linear_combination d

/-- A family is indexed by temperature T. Values away from T > 0 are immaterial.
Symmetry refers to all complex-linear star automorphisms commuting with field evolution. -/
structure Fluctuations (F : ℝ → St) : Prop where
  normalized : ∀ t, 0 < t → F t 1 = 1
  high : Hot F
  single : SingleHeat F
  pair : PairHeat F
  symmetry : ∀ t, 0 < t → FlowSymmetry.Symmetric (F t)

/-- The single-mode heat identity and hot endpoint fix the individual occupations.
Subtracting the two singleton identities from the pair identity forces zero covariance. -/
theorem pairReadings {F : ℝ → St} (h : Fluctuations F) (t : ℝ) (ht : 0 < t) :
    FlowSymmetry.PairTable t⁻¹ (F t) := by
  have a := singletonMeans h.normalized h.single h.high t ht
  intro s hs
  rcases (show s.card = 0 ∨ s.card = 1 ∨ s.card = 2 by omega) with y|y|y
  · rw [Finset.card_eq_zero.mp y]
    simp [moment,ones,event,a.1,ResonantMoments.joint]
  · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp y
    simp [moment,ones,event,click,a.2,ResonantMoments.joint]
  · obtain ⟨i,j,ne,rfl⟩ := Finset.card_eq_two.mp y
    have hi : ones {j} = N j := by simp [ones,event,click]
    have ij : i ∉ ({j} : Finset Mode) := by simpa using ne
    have m := independent F h.normalized h.single h.pair t ht (pair ne.symm)
    change (F t (N j * N i)).re = occupationMean (F t) j * occupationMean (F t) i at m
    rw [moment,ones_insert ij,hi,m,ResonantMoments.joint,Finset.prod_insert ij,Finset.prod_singleton]
    simp [occupationMean,a.2,mul_comm]

/-- Equality of any two families on the entire positive temperature axis. No equilibrium
state is chosen in this proof. -/
theorem rigidity {F G : ℝ → St} (h : Fluctuations F) (k : Fluctuations G) (t : ℝ)
    (ht : 0 < t) : F t = G t :=
  FlowSymmetry.atMostOne (inv_pos.mpr ht) (h.symmetry t ht) (k.symmetry t ht)
    (pairReadings h t ht) (pairReadings k t ht)

/-- Existence and identification use the thermal state constructed in the core. In the
reverse direction the heat identities are transported on a neighborhood of each T > 0. -/
theorem characterization (F : ℝ → St) : Fluctuations F ↔ ∀ t, 0 < t → F t = state t⁻¹ := by
  constructor
  · intro h t ht
    exact (FlowSymmetry.state_iff (inv_pos.mpr ht) _).mp ⟨h.symmetry t ht,pairReadings h t ht⟩
  intro p
  have measured {ι : Type} [Fintype ι] [DecidableEq ι] (e : ι ↪ Mode) (t : ℝ) (ht : 0 < t) :
      HasDerivAt (fun s => energy (levels e) (table (F s) e))
        (variance (levels e) (table (F t) e) / t^2) t := by
    rw [p t ht,table_eq]
    apply (heat_capacity ht (levels e)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds ht] with s hs
    rw [p s hs,table_eq]
  refine ⟨fun t ht => by rw [p t ht]; exact (spec _).1,?_,
    fun i => measured (singleton i),fun e => measured e,fun t ht => ?_⟩
  · apply traceHot ((trace_iff _).mpr rfl)
    intro X
    apply ((Equilibrium.Heat.hot X).comp tendsto_inv_atTop_nhdsGT_zero).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [p t ht]
    rfl
  · rw [p t ht]
    exact canonicalSymmetric (inv_pos.mpr ht)

/-- The family satisfies the analytic KMS condition at each positive temperature exactly
when the hot limit, symmetries and the two heat identities hold. -/
theorem kms (F : ℝ → St) : Fluctuations F ↔
    ∀ t : ℝ, 0 < t → KMS fieldEvolution t⁻¹ (F t) := by
  rw [characterization]
  exact forall_congr' fun t => forall_congr' fun ht => (kms_iff (inv_pos.mpr ht) _).symm

/-- Profiles use the inverse temperature. The value assigned off the positive temperature
axis is immaterial to all the limits and derivatives in the comparison. -/
def atTemperature (f : Temp → St) (t : ℝ) : St :=
  if h : 0 < t then f ⟨t⁻¹,inv_pos.mpr h⟩ else 0

theorem family_iff (f : Temp → St) :
    Fluctuations (atTemperature f) ↔ ∀ b, f b = state b.val := by
  rw [characterization]
  constructor
  · intro h b
    have u := h b.val⁻¹ (inv_pos.mpr b.2)
    simpa only [atTemperature,dite_eq_left (inv_pos.mpr b.2),inv_inv] using u
  · intro h t ht
    rw [atTemperature,dite_eq_left ht,h]

/-- Exactly one family on positive inverse temperatures satisfies these conditions. -/
theorem uniqueFamily : ∃! f : Temp → St, Fluctuations (atTemperature f) := by
  exact ⟨fun b => state b.val,(family_iff _).mpr (fun _ => rfl),
    fun f h => funext ((family_iff f).mp h)⟩

open Foundation.Root Single Entailment
universe u v
variable {L : Type u} {G : Type v} (S : Consequence L G)

/-- At each positive inverse temperature one may use flow symmetry and the moments through
order two in place of the analytic equilibrium condition. -/
theorem run_pairs (y) :
    ThermalReturn.runBy S (fun _ b φ => FlowSymmetry.Symmetric φ ∧ PairTable b φ) y ↔
      Entailment.run S y :=
  ThermalReturn.run_of S (fun _ hb => FlowSymmetry.state_iff hb) y

/-- Retain the table, assembly, evolution and cold limit. Impose the hot limit of single
occupations, flow symmetry and the heat identities directly on the proposed families. -/
def byFluctuations (y : (ℝ → Trial) × AllScales) : Prop :=
  ThermalReturn.runBy S (fun _ _ _ => True) y ∧
  ∀ h, Fluctuations (atTemperature (y.2.2 h).family)

/-- The two formulations agree on every assignment. In particular the family in the
comparison is the proposed one at each scale, with all inverse temperatures tested together. -/
theorem run_iff (y) : byFluctuations S y ↔ Entailment.run S y := by
  rw [← ThermalReturn.run_of S (P := fun _ b φ => φ = state b)
    (fun _ _ _ => Iff.rfl) y]
  constructor
  · rintro ⟨⟨steps,assembly⟩,heat⟩
    refine ⟨steps,fun h => ?_⟩
    obtain ⟨a,v,⟨e,_,coldEnd⟩,m⟩ := assembly h
    exact ⟨a,v,⟨e,(family_iff _).mp (heat h),coldEnd⟩,m⟩
  · rintro ⟨steps,assembly⟩
    refine ⟨⟨steps,fun h => ?_⟩,fun h => ?_⟩
    · obtain ⟨a,v,⟨e,_,coldEnd⟩,m⟩ := assembly h
      exact ⟨a,v,⟨e,fun _ => trivial,coldEnd⟩,m⟩
    · exact (family_iff _).mpr (assembly h).2.2.1.2.1

/-- Detailed balance and the fluctuation equations give the same set of public
models, with a unique completion on all real scales. -/
theorem public_iff :
    ∃ e : Equilibrium.Heat.Candidate ↪ Palomar.Candidate,
      ∀ (L : Type u) (G : Type v) (S : Palomar.Consequence L G) (z : Palomar.Candidate),
        z ∈ Palomar.physicalModels S ↔
          ∃! y, byFluctuations S.stock y ∧ z = e (Comparison.positive y.2) := by
  obtain ⟨e,models⟩ := Cascade.models_iff.{u,v}
  refine ⟨e,fun L G S z => (models L G S z).trans (existsUnique_congr fun y => ?_)⟩
  rw [Comparison.run_iff, run_iff]

end
end Physics.ThermalReconstruction
