module

public import Limits.RoundUniverse
public import Limits.HorizonModes
public import Limits.WarmField
public import Solution

@[expose] public section

/-! Thermal energy above the cold state and a closed solution with this radiation source. -/

namespace Physics.WarmUniverse
noncomputable section
open FieldTheory.Vacuum.ConcreteWeyl FieldTheory.Vacuum.WeylBasis
/-- The size of each frequency of the law's field. -/
def w (k : Mode) : ℝ := |omega k|
theorem w_range (k : Mode) : (k.1:ℝ) + 1/2 ≤ w k ∧ w k ≤ (k.1:ℝ) + 3/2 := by
  have n : (0:ℝ) ≤ k.1 := Nat.cast_nonneg _
  unfold w
  rcases Physics.Frequency.roots k with h|h <;> rw [h]
  · rw [abs_neg, abs_of_pos (by linarith)]; constructor <;> linarith
  · rw [abs_of_pos (by linarith)]; constructor <;> linarith
theorem w_half (k) : 1/2 ≤ w k := by have := (w_range k).1; have n : (0:ℝ) ≤ k.1 := Nat.cast_nonneg _; linarith
theorem w_pos (k) : 0 < w k := by have := w_half k; linarith
theorem gauss {b : ℝ} (hb : 0 < b) : Summable fun k : Mode => w k * Real.exp (-(b*w k)) := by
  refine (summable_sigma_of_nonneg fun k => mul_nonneg (w_pos k).le (Real.exp_pos _).le).mpr ⟨fun n => Summable.of_finite, ?_⟩
  have base := (Real.summable_pow_mul_exp_neg_nat_mul 5 hb)
  have sh := ((summable_nat_add_iff 1).mpr base).mul_left (4 * Real.exp (b/2))
  refine Summable.of_nonneg_of_le (fun n => tsum_nonneg fun m => mul_nonneg (w_pos _).le (Real.exp_pos _).le) (fun n => ?_) sh
  rw [tsum_fintype]
  have nn : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have each (m : Fin (Module.finrank ℂ (layer piece n))) : w ⟨n,m⟩ * Real.exp (-(b*w ⟨n,m⟩)) ≤ 2*((n:ℝ)+1) * (Real.exp (b/2) * Real.exp (-b*((n:ℝ)+1))) := by
    obtain ⟨lo, hi⟩ := w_range ⟨n,m⟩
    change (n:ℝ) + 1/2 ≤ _ at lo; change _ ≤ (n:ℝ) + 3/2 at hi
    rw [← Real.exp_add]
    refine mul_le_mul (by linarith) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by linarith)
    nlinarith
  refine (Finset.sum_le_sum fun m _ => each m).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have mu : (Module.finrank ℂ (layer piece n) : ℝ) ≤ 2*((n:ℝ)+1)^4 := by exact_mod_cast Physics.HorizonModes.multiplicity n
  refine (mul_le_mul_of_nonneg_right mu (by positivity)).trans (le_of_eq ?_)
  push_cast; ring
/-- Energy of the thermal state above the cold one. -/
def part (b : ℝ) (k : Mode) : ℝ := w k / (Real.exp (b*w k) + 1)
def U (b : ℝ) : ℝ := ∑' k, part b k
theorem part_pos (b k) : 0 < part b k := div_pos (w_pos k) (by positivity)
theorem part_le (b k) : part b k ≤ w k * Real.exp (-(b*w k)) := by
  unfold part; rw [Real.exp_neg, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (w_pos k).le (Real.exp_pos _) (by linarith)
theorem part_sum {b : ℝ} (hb : 0 < b) : Summable (part b) := Summable.of_nonneg_of_le (fun k => (part_pos b k).le) (part_le b) (gauss hb)
theorem part_anti {a b : ℝ} (h : a < b) (k) : part b k < part a k := by
  unfold part
  refine div_lt_div_of_pos_left (w_pos k) (by positivity) ?_
  have := Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right h (w_pos k)); linarith
theorem infinite : Infinite Mode := by
  by_contra h
  rw [not_infinite_iff_finite] at h
  choose k hk using Physics.Frequency.attained
  have inj : Function.Injective k := fun a b e => by
    have := (hk a).symm.trans ((congrArg omega e).trans (hk b))
    have : (a:ℝ) = b := by linarith
    exact_mod_cast this
  exact not_injective_infinite_finite k inj
instance : Nonempty Mode := ⟨(Physics.Frequency.attained 0).choose⟩
theorem strict : StrictAntiOn U (Set.Ioi 0) := fun _ ha _ hb h =>
  Summable.tsum_lt_tsum (i := Classical.arbitrary Mode) (fun k => (part_anti h k).le) (part_anti h _) (part_sum hb) (part_sum ha)
theorem cont : ContinuousOn U (Set.Ioi 0) := by
  intro b hb
  have hb2 : 0 < b/2 := half_pos hb
  have c : ContinuousOn U (Set.Ioi (b/2)) := by
    refine continuousOn_tsum (u := fun k => part (b/2) k) (fun k => ?_) (part_sum hb2) fun k x hx => ?_
    · unfold part
      exact Continuous.continuousOn (continuous_const.div (by fun_prop) fun x => by positivity)
    · rw [Real.norm_of_nonneg (part_pos x k).le]; exact (part_anti hx k).le
  exact (c.continuousAt (Ioi_mem_nhds (half_lt_self hb))).continuousWithinAt
theorem hotEnd (K : ℝ) : ∃ b > 0, K < U b := by
  obtain ⟨n, hn⟩ := exists_nat_gt (8*K)
  obtain ⟨s, hs⟩ := (haveI := infinite; Infinite.exists_subset_card_eq Mode (n+1))
  have c : ContinuousAt (fun b => ∑ k ∈ s, part b k) 0 := by
    refine Continuous.continuousAt (continuous_finsetSum _ fun k _ => ?_)
    unfold part; exact continuous_const.div (by fun_prop) fun x => by positivity
  have v : K < ∑ k ∈ s, part 0 k := by
    have : ∑ k ∈ s, (1/4 : ℝ) ≤ ∑ k ∈ s, part 0 k := Finset.sum_le_sum fun k _ => by
      unfold part; rw [zero_mul, Real.exp_zero]; have := w_half k; linarith
    rw [Finset.sum_const, hs, nsmul_eq_mul] at this; push_cast at this; linarith
  obtain ⟨b, hb, l⟩ := ((c.eventually (lt_mem_nhds v)).filter_mono nhdsWithin_le_nhds |>.and self_mem_nhdsWithin : ∀ᶠ b : ℝ in nhdsWithin 0 (Set.Ioi 0), K < ∑ k ∈ s, part b k ∧ b ∈ Set.Ioi 0).exists
  exact ⟨b, l, hb.trans_le ((part_sum l).sum_le_tsum s fun k _ => (part_pos b k).le)⟩
theorem coldEnd {K : ℝ} (hK : 0 < K) : ∃ b > 0, U b < K := by
  let Q := ∑' k : Mode, w k * Real.exp (-(1*w k))
  have lim : Filter.Tendsto (fun b : ℝ => Real.exp (-((b-1)/2)) * Q) Filter.atTop (nhds 0) := by
    rw [← zero_mul Q]
    refine Filter.Tendsto.mul_const _ (Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_)
    exact (Filter.tendsto_atTop_add_const_right _ (-1) Filter.tendsto_id).atTop_div_const two_pos
  obtain ⟨b, hb, l⟩ := ((lim.eventually (gt_mem_nhds hK)).and (Filter.eventually_gt_atTop 1)).exists
  refine ⟨b, one_pos.trans l, lt_of_le_of_lt ?_ hb⟩
  unfold U
  rw [← tsum_mul_left]
  refine (part_sum (one_pos.trans l)).tsum_le_tsum (fun k => (part_le b k).trans ?_) ((gauss one_pos).mul_left _)
  rw [mul_left_comm, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (w_pos k).le
  nlinarith [w_half k]
/-- Each positive energy K determines a unique positive inverse temperature b. -/
theorem temperature {K : ℝ} (hK : 0 < K) : ∃! b, 0 < b ∧ U b = K := by
  obtain ⟨a, ha, h1⟩ := hotEnd K
  obtain ⟨b, hb, h2⟩ := coldEnd hK
  have sub : Set.uIcc a b ⊆ Set.Ioi 0 := fun x hx => lt_of_lt_of_le (lt_min ha hb) hx.1
  obtain ⟨c, hc, e⟩ := intermediate_value_uIcc (cont.mono sub) (show K ∈ Set.uIcc (U a) (U b) from ⟨(min_le_right _ _).trans h2.le, h1.le.trans (le_max_left _ _)⟩)
  exact ⟨c, ⟨sub hc, e⟩, fun d ⟨hd, e'⟩ => strict.injOn hd (sub hc) (e'.trans e.symm)⟩
theorem positive {b : ℝ} (hb : 0 < b) : 0 < U b :=
  (part_pos b (Classical.arbitrary _)).trans_le ((part_sum hb).le_tsum _ fun k _ => (part_pos b k).le)

/-- A closed solution with radiation density K/(2π²a⁴) on every region y = a² > ε > 0. -/
def ClosedRadiation (H κ K : ℝ) : Prop :=
    0 < K ∧ ∃ y : ℝ → ℝ, ∃ sm : ContDiff ℝ 2 y, ((∀ t, 0 < y t) ∧ 4*H^2*(κ*K/(6*Real.pi^2)) ≤ 1 ∨
      y 0 = 0 ∧ StrictMono y ∧ 1 < 4*H^2*(κ*K/(6*Real.pi^2))) ∧
      ∀ (ε : ℝ) (he : 0 < ε) (p : FieldTheory.Cartan.FieldVacuum.Point), ε < y (p 0) → ∀ i j,
        let m := RoundUniverse.squared y sm he
        Gravity.einsteinTensor (RoundUniverse.patch m) H p i j =
          κ * RoundUniverse.radiation (K / (2*Real.pi^2 * RoundUniverse.radius m (p 0)^4)) i j

/-- The threshold for the constructed solution is 4H²κU/(6π²) = 1. -/
theorem curved {H κ b : ℝ} (hH : 0 < H) (hk : 0 < κ) (hb : 0 < b) :
    ClosedRadiation H κ (U b) := by
  obtain ⟨y, y1, sm, d1, d2, con, alt⟩ := RoundUniverse.every hH (κ * U b / (6*Real.pi^2))
  refine ⟨positive hb, y, sm, alt, fun ε he p hp i j => ?_⟩
  have e := (RoundUniverse.exact sm hk.ne' d1 d2 con he p hp i j).2
  have q : 3*(κ * U b / (6*Real.pi^2))/(κ * RoundUniverse.radius (RoundUniverse.squared y sm he) (p 0)^4) =
      U b / (2*Real.pi^2 * RoundUniverse.radius (RoundUniverse.squared y sm he) (p 0)^4) := by
    have := RoundUniverse.pos (RoundUniverse.squared y sm he) (p 0)
    field_simp; ring
  rw [q] at e; exact e

open Equilibrium.ThermalTable in
/-- For one mode the occupation that minimises b·energy - entropy is the thermal one. -/
theorem occupation (b ν : ℝ) (p : Bool → ℝ) :
    Minimizes b (fun k => if k then ν else 0) p ↔ p true = 1/(Real.exp (b*ν) + 1) ∧ p false = 1 - p true := by
  rw [optimum]
  have z : Z b (fun k : Bool => if k then ν else 0) = Real.exp (-(b*ν)) + 1 := by simp [Z]
  have e := Real.exp_pos (b*ν)
  have t : gibbs b (fun k : Bool => if k then ν else 0) true = 1/(Real.exp (b*ν) + 1) := by
    unfold gibbs; rw [z]; simp only [ite_true, Real.exp_neg]; field_simp; ring
  have f : gibbs b (fun k : Bool => if k then ν else 0) false = 1 - 1/(Real.exp (b*ν) + 1) := by
    unfold gibbs; rw [z]; simp [Real.exp_neg]; field_simp; ring
  constructor
  · rintro rfl; rw [t, f]; exact ⟨rfl, rfl⟩
  · rintro ⟨x, y⟩
    funext k; cases k
    · rw [f, y, x]
    · rw [t, x]

/-! Energy and integrated stress read from the two states of a solution. -/

universe u v
open FieldTheory.Vacuum.WeylOccupation

/-- Difference of the thermal and vacuum readings on the same mode projection. -/
def excess {A : Palomar.Algebra} (F : Palomar.FullSpinor → ↥A)
    (z : Palomar.CandidateFor A) (h : Palomar.Cal) (b : Palomar.Temp) (k : Mode) : ℝ :=
  let a := F (completedBasis k)
  let N := star a * a
  ((z.2 h).family b N - (z.1 h).report.2.1 N).re

private def signedWeight (b ν : ℝ) : ℝ :=
  let r := 1 / (1 + Real.exp (b * |ν|))
  if 0 < ν then r else -r

open Equilibrium.Heat in
private theorem signedReading (b : ℝ) (k : Mode) :
    let N := star (algebraMode k) * algebraMode k
    (state b N - completedWeylState N).re = signedWeight b (omega k) := by
  have c : completedWeylState (Equilibrium.Heat.number k) = 0 := by
    simpa [Equilibrium.Heat.number] using vacuumCyclic.2 k (star (lower k))
  have t := Equilibrium.Heat.occupation b k
  by_cases p : 0 < omega k
  · have eq : star (algebraMode k) * algebraMode k = Equilibrium.Heat.number k := by
      simp [Equilibrium.Heat.number, lower, plus, FieldTheory.Vacuum.signedAnnihilator, p]
    dsimp only
    rw [eq,c,t,sub_zero,Complex.ofReal_re]
    simp [signedWeight,p,fermi,gap]
  have eq : star (algebraMode k) * algebraMode k = 1 - Equilibrium.Heat.number k := by
    rw [eq_sub_iff_add_eq]
    have m := mixed k
    have e : lower k = star (algebraMode k) := by
      simp [lower,plus,FieldTheory.Vacuum.signedAnnihilator,p]
    rw [e,star_star] at m
    exact m
  dsimp only
  rw [eq,map_sub,map_sub,(spec b).1,vacuumCyclic.1,t,c]
  rw [sub_zero,sub_right_comm,sub_self,zero_sub,Complex.neg_re,Complex.ofReal_re]
  simp [signedWeight,p,fermi,gap]

private def readings (d : Σ A : Palomar.Algebra, Palomar.FullSpinor → ↥A) : Prop :=
  ∀ {L : Type u} {G : Type v} {S : Palomar.Consequence L G} {z : Palomar.CandidateFor d.1},
    z ∈ Palomar.physicalModelsFor d.1 d.2 S → ∀ h b k,
      excess d.2 z h b k = signedWeight b.val (omega k)

private theorem fixedReadings : readings.{u,v} ⟨Palomar.fieldAlgebra,Palomar.field⟩ := by
  rw [Palomar.field_pair_eq]
  intro L G S z hz h b k
  obtain ⟨y,hy,rfl⟩ := (Palomar.models_iff S z).mp hz
  obtain ⟨_,rfl⟩ := (Physics.exact_answer S.stock y).mp hy
  exact signedReading b.val k

variable {L : Type u} {G : Type v} {S : Palomar.Consequence L G} {z : Palomar.Candidate}
  (hz : z ∈ Palomar.physicalModels S) (h : Palomar.Cal) (b : Palomar.Temp)

private theorem signedPart (k : Mode) :
    signedWeight b.val (omega k) * omega k = part b.val k := by
  unfold signedWeight part w
  by_cases e : 0 < omega k
  · rw [abs_of_pos e,ite_eq_left e,add_comm (1 : ℝ),one_div,inv_mul_eq_div]
  rw [abs_of_nonpos (le_of_not_gt e),ite_eq_right e,add_comm (1 : ℝ),one_div,neg_mul,
    inv_mul_eq_div,neg_div]

include hz

theorem energy (k : Mode) :
    excess Palomar.field z h b k * omega k = part b.val k := by
  rw [fixedReadings hz, signedPart]

/-- The measured energy above the vacuum converges to U. -/
theorem total :
    HasSum (fun k => excess Palomar.field z h b k * omega k) (U b.val) := by
  simp_rw [energy hz h b]
  exact (part_sum b.property).hasSum

/-- Energy is read in the states of the same solution at each scale. -/
theorem measuredTemperature {K : ℝ} (pos : 0 < K) :
    ∃! b : Palomar.Temp, HasSum (fun k => excess Palomar.field z h b k * omega k) K := by
  obtain ⟨t,⟨p,u⟩,unique⟩ := temperature pos
  refine ⟨⟨t,p⟩,u ▸ (total hz h ⟨t,p⟩),fun b r => ?_⟩
  exact Subtype.ext (unique b.val ⟨b.property,(total hz h b).unique r⟩)

/-- Integrated spatial stress on one complete polynomial layer, with the vacuum subtracted. -/
def layerStress (z : Palomar.Candidate) (h : Palomar.Cal) (b : Palomar.Temp) (i j : Fin 3)
    (n : ℕ) : ℂ :=
  ∑ m, (excess Palomar.field z h b ⟨n,m⟩ : ℂ) *
    inner ℂ (coreMode ⟨n,m⟩) (WarmField.T i j (coreMode ⟨n,m⟩))

/-- The sum over complete layers converges to the isotropic stress with pressure U/3. -/
theorem pressure (i j : Fin 3) :
    HasSum (layerStress z h b i j) (if i = j then (U b.val : ℂ) / 3 else 0) := by
  have e (n : ℕ) : layerStress z h b i j n =
      if i = j then ((∑ m, part b.val ⟨n,m⟩ : ℝ) : ℂ) / 3 else 0 := by
    unfold layerStress
    simp_rw [fixedReadings hz]
    rw [WarmField.weighted]
    simp_rw [signedPart]
  have s : HasSum (fun n : ℕ => ∑ m, part b.val ⟨n,m⟩) (U b.val) :=
    (part_sum b.property).hasSum.sigma fun n => hasSum_fintype _
  rw [funext e]
  by_cases d : i = j
  · simp only [ite_eq_left d]
    exact (s.map Complex.ofRealCLM Complex.ofRealCLM.continuous).div_const 3
  simp only [ite_eq_right d]
  exact hasSum_zero

/-- The same solution determines one positive excess energy and its integrated pressure.
    For each positive coupling, this energy gives a closed geometry for the radiation source. -/
theorem measuredSource :
    ∃! K : ℝ, 0 < K ∧ HasSum (fun k => excess Palomar.field z h b k * omega k) K ∧
      (∀ i j, HasSum (layerStress z h b i j) (if i = j then (K : ℂ) / 3 else 0)) ∧
      ∀ κ : ℝ, 0 < κ → ClosedRadiation h.val κ K := by
  refine ⟨U b.val, ⟨positive b.property, total hz h b, pressure hz h b,
    fun _ hk => curved h.property hk b.property⟩, ?_⟩
  exact fun _ e => e.2.1.unique (total hz h b)

end
end Physics.WarmUniverse
