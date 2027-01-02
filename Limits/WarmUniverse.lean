module

public import Limits.RoundUniverse
public import Limits.HorizonModes

@[expose] public section

/-! The energy of the law's spinor field at each temperature, and the universe it curves. -/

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
/-- Every amount of radiation belongs to exactly one temperature. -/
theorem temperature {K : ℝ} (hK : 0 < K) : ∃! b, 0 < b ∧ U b = K := by
  obtain ⟨a, ha, h1⟩ := hotEnd K
  obtain ⟨b, hb, h2⟩ := coldEnd hK
  have sub : Set.uIcc a b ⊆ Set.Ioi 0 := fun x hx => lt_of_lt_of_le (lt_min ha hb) hx.1
  obtain ⟨c, hc, e⟩ := intermediate_value_uIcc (cont.mono sub) (show K ∈ Set.uIcc (U a) (U b) from ⟨(min_le_right _ _).trans h2.le, h1.le.trans (le_max_left _ _)⟩)
  exact ⟨c, ⟨sub hc, e⟩, fun d ⟨hd, e'⟩ => strict.injOn hd (sub hc) (e'.trans e.symm)⟩
/-- Each temperature has its own exact universe, with the thermal energy above the cold state as its source. -/
theorem curved {H κ b : ℝ} (hH : 0 < H) (hk : 0 < κ) (hb : 0 < b) :
    ∃ y : ℝ → ℝ, ∃ sm : ContDiff ℝ 2 y, ((∀ t, 0 < y t) ∨ y 0 = 0 ∧ StrictMono y) ∧
      ∀ (ε : ℝ) (he : 0 < ε) (p : FieldTheory.Cartan.FieldVacuum.Point), ε < y (p 0) → ∀ i j,
        let m := RoundUniverse.squared y sm he
        Gravity.einsteinTensor (RoundUniverse.patch m) H p i j =
          κ * RoundUniverse.radiation (U b / (2*Real.pi^2 * RoundUniverse.radius m (p 0)^4)) i j := by
  have _up : 0 < U b := (part_pos b (Classical.arbitrary _)).trans_le ((part_sum hb).le_tsum _ fun k _ => (part_pos b k).le)
  obtain ⟨y, y1, sm, d1, d2, con, alt⟩ := RoundUniverse.every hH (κ * U b / (6*Real.pi^2))
  refine ⟨y, sm, alt.imp And.left fun h => ⟨h.1, h.2.1⟩, fun ε he p hp i j => ?_⟩
  have e := (RoundUniverse.exact sm hk.ne' d1 d2 con he p hp i j).2
  have q : 3*(κ * U b / (6*Real.pi^2))/(κ * RoundUniverse.radius (RoundUniverse.squared y sm he) (p 0)^4) =
      U b / (2*Real.pi^2 * RoundUniverse.radius (RoundUniverse.squared y sm he) (p 0)^4) := by
    have := RoundUniverse.pos (RoundUniverse.squared y sm he) (p 0)
    field_simp; norm_num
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


end
end Physics.WarmUniverse
