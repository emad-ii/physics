module

public import Derivations.Comparison
public import Physics.Scalar.Spectrum

@[expose] public section

namespace Physics.RadialComparison
noncomputable section
open FieldTheory.Scalar.RoundEigenvalues Physics.Comparison
abbrev Seq := ℕ → ℝ
def L (n : ℕ) := lambda 5 n

theorem level (n : ℕ) : L n = (n:ℝ) * (n+3) := by
  unfold L lambda
  push_cast
  ring

def z (n k : ℕ) : ℝ :=
  ∏ j ∈ Finset.range k, (L j - L n) / (((j:ℝ)+1)*(2*j+4))

theorem recurrence (n k : ℕ) :
    z n (k+1) * (((k:ℝ)+1)*(2*k+4)) = z n k * (L k - L n) := by
  rw [z,Finset.prod_range_succ,z,mul_assoc,div_mul_cancel₀ _ (by positivity)]

theorem leading (n : ℕ) : z n n ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun j hj => div_ne_zero (sub_ne_zero.mpr ?_) (by positivity)
  have t : (j:ℝ) < n := by exact_mod_cast Finset.mem_range.mp hj
  rw [level,level]
  exact ne_of_lt (mul_lt_mul' (by linarith : (j:ℝ) ≤ n) (by linarith)
    (by positivity) (lt_of_le_of_lt (by positivity : 0 ≤ (j:ℝ)) t))

theorem z0 (n) : z n 0 = 1 := by simp [z]
theorem z1 (n) : z n 1 = - L n / 4 := by simp [z,show L 0 = 0 by rw [level];norm_num]
theorem znext (n) : z n (n+1) = 0 := by rw [z,Finset.prod_range_succ];simp

def spectrum (m : Seq) (n : ℕ) := ∑ k ∈ Finset.range (n+1), z n k * m k

def moments (t : Seq) (n : ℕ) : ℝ :=
  (t n - ∑ k ∈ Finset.range n, z n k *
    (if _h : k < n then moments t k else 0)) / z n n
termination_by n

theorem inverse (t : Seq) : spectrum (moments t) = t := by
  funext n
  rw [spectrum,Finset.sum_range_succ,moments.eq_1 t n,mul_div_cancel₀ _ (leading n)]
  have e : ∑ k ∈ Finset.range n, z n k * (if _h : k < n then moments t k else 0) =
      ∑ k ∈ Finset.range n, z n k * moments t k := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [dite_eq_left (Finset.mem_range.mp hk)]
  rw [e]
  ring

theorem inject : Function.Injective spectrum := by
  intro m t h
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have e := congrFun h n
    rw [spectrum,spectrum,Finset.sum_range_succ,Finset.sum_range_succ] at e
    have s : ∑ k ∈ Finset.range n, z n k * m k = ∑ k ∈ Finset.range n, z n k * t k :=
      Finset.sum_congr rfl fun k hk => by rw [ih k (Finset.mem_range.mp hk)]
    rw [s] at e
    exact mul_left_cancel₀ (leading n) (add_left_cancel e)

def affine (a b : ℝ) : Seq
  | 0 => a
  | 1 => -4*b
  | _+2 => 0

theorem affine_spectrum (a b : ℝ) (n : ℕ) :
    spectrum (affine a b) n = a + b*L n := by
  cases n with
  | zero => simp [spectrum,affine,z0,level]
  | succ n =>
    rw [spectrum,Finset.sum_range_succ',Finset.sum_range_succ']
    simp [affine,z0,z1]
    ring

def good (m : Seq) :=
  (∀ n, 0 < spectrum m n) ∧
  ¬∃ c, ∀ n, spectrum m n = c

theorem good_affine (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : good (affine a b) := by
  refine ⟨fun n => ?_,?_⟩
  · rw [affine_spectrum,level]
    positivity
  · rintro ⟨c,h⟩
    have e := (h 0).trans (h 1).symm
    norm_num [affine_spectrum,level] at e
    linarith

def read (m : Seq) (k : ℕ) (t : ℝ) (j : ℕ) := t^k * m (k+j)

theorem shiftZero {m : Seq} {k l : ℕ} (h : read m k = read m l) (ne : k ≠ l) (j : ℕ) :
    m (k+j) = 0 := by
  have e := congrFun (congrFun h 1) j
  simp only [read, one_pow, one_mul] at e
  have q := congrFun (congrFun h 2) j
  simp only [read,← e] at q
  have d : (2:ℝ)^k ≠ 2^l := (pow_right_strictMono₀ (by norm_num : (1:ℝ) < 2)).injective.ne ne
  exact (mul_eq_zero.mp ((sub_mul _ _ _).trans (sub_eq_zero.mpr q))).resolve_left
    (sub_ne_zero.mpr d)

def short (m : Seq) := ∀ n, m (n+2) = 0

theorem short_iff (m : Seq) : short m ↔ ∃ a b, m = affine a b := by
  refine ⟨fun h => ⟨m 0,-m 1/4,?_⟩,?_⟩
  · funext n
    match n with
    | 0 => rfl
    | 1 => simp [affine];ring
    | n+2 => exact h n
  · rintro ⟨a,b,rfl⟩ n
    rfl

theorem low {m : Seq} (g : good m) {k l : ℕ} (e : read m k = read m l) (ne : k ≠ l) :
    2 ≤ k := by
  by_contra! h
  have vanish (n : ℕ) : m (n+1) = 0 := by
    have z := shiftZero e ne (n+1-k)
    rwa [show k+(n+1-k) = n+1 by omega] at z
  have a : m = affine (m 0) 0 := by
    funext n
    match n with
    | 0 => rfl
    | 1 => simpa [affine] using vanish 0
    | n+2 => exact vanish (n+1)
  apply g.2
  refine ⟨m 0,fun n => ?_⟩
  rw [a,affine_spectrum]
  simp [affine]

theorem high {m : Seq} (h : short m) {k : ℕ} (hk : 2 ≤ k) : read m k = 0 := by
  funext t j
  have z := h (k+j-2)
  rw [Nat.sub_add_cancel (by omega)] at z
  simp [read,z]

theorem exact_short (m : Seq) : Exact good read m ↔ good m ∧ short m := by
  constructor
  · rintro ⟨g,e⟩
    refine ⟨g,fun n => ?_⟩
    have z : short (affine 1 1) := fun _ => rfl
    have eq : read m 2 = read m 3 := by
      by_contra ne
      exact (e 2 3).mp ne _ (good_affine 1 1 one_pos one_pos)
        ((high z (by decide : 2 ≤ 2)).trans (high z (by decide : 2 ≤ 3)).symm)
    rw [add_comm]
    exact shiftZero eq (by decide) n
  · rintro ⟨g,h⟩
    refine ⟨g,fun k l => ⟨fun ne r hr e => ?_,fun f => f m g⟩⟩
    have kl : k ≠ l := fun a => ne (congrArg _ a)
    exact ne ((high h (low hr e kl)).trans (high h (low hr e.symm kl.symm)).symm)

theorem parameters (a b : ℝ) (g : good (affine a b)) : 0 < a ∧ 0 < b := by
  obtain ⟨bd,live⟩ := g
  have p := bd 0
  norm_num [affine_spectrum,level] at p
  refine ⟨p,?_⟩
  rcases lt_trichotomy b 0 with neg|rfl|yes
  · obtain ⟨n,hn⟩ := exists_nat_gt (a/(-b))
    have q := (div_lt_iff₀ (neg_pos.mpr neg)).mp hn
    have r := bd n
    rw [affine_spectrum] at r
    have bound : (n:ℝ) ≤ L n := by
      rw [level]
      nlinarith [Nat.cast_nonneg (α := ℝ) n,sq_nonneg (n:ℝ)]
    linarith [mul_le_mul_of_nonpos_left bound neg.le]
  · exact (live ⟨a,fun n => by rw [affine_spectrum,zero_mul,add_zero]⟩).elim
  · exact yes

theorem selection (m : Seq) :
    Exact good read m ↔ ∃ b s : ℝ, 0 < b ∧ 0 < s ∧ ∀ n, spectrum m n = b*(L n+s) := by
  rw [exact_short,short_iff]
  constructor
  · rintro ⟨g,a,b,rfl⟩
    obtain ⟨ha,hb⟩ := parameters a b g
    refine ⟨b,a/b,hb,div_pos ha hb,fun n => ?_⟩
    rw [affine_spectrum,mul_add,mul_div_cancel₀ _ hb.ne',add_comm]
  · rintro ⟨b,s,hb,hs,e⟩
    have k : m = affine (b*s) b := by
      apply inject
      funext n
      rw [e,affine_spectrum]
      ring
    exact ⟨k.symm ▸ good_affine _ _ (mul_pos hb hs) hb,_,_,k⟩

theorem direction (m : Seq) (h : Exact good read m) :
    (∃ δ : ℝ, 0 < δ ∧ ∀ n, δ ≤ spectrum m n) ∧
    ∀ M : ℝ, ∃ n, M < spectrum m n := by
  obtain ⟨b,s,hb,hs,e⟩ := (selection m).mp h
  refine ⟨⟨b*s,mul_pos hb hs,fun n => ?_⟩,fun M => ?_⟩
  · rw [e,mul_add,level]
    exact le_add_of_nonneg_left (by positivity)
  · obtain ⟨n,hn⟩ := exists_nat_gt (M/b)
    refine ⟨n,?_⟩
    rw [e,mul_comm,← div_lt_iff₀ hb,level]
    exact lt_of_lt_of_le hn (by nlinarith [Nat.cast_nonneg (α := ℝ) n,sq_nonneg (n:ℝ)])

theorem exact_spectrum (t : Seq) : Exact good read (moments t) ↔
    ∃ b s : ℝ, 0 < b ∧ 0 < s ∧ ∀ n, t n = b*(L n+s) := by
  rw [selection,inverse]

theorem shiftCriterion (m : Seq) (g : good m) {k : ℕ} (hk : 2 < k) :
    Exact good read m ↔ read m 2 = read m k := by
  rw [exact_short]
  refine ⟨fun h => (high h.2 le_rfl).trans (high h.2 hk.le).symm,fun e => ⟨g,fun n => ?_⟩⟩
  rw [add_comm]
  exact shiftZero e hk.ne n

theorem twoModes (t : Seq) :
    Exact good read (moments t) ↔
      0 < t 0 ∧ t 0 < t 1 ∧ ∀ n, t n = t 0 + (t 1 - t 0) / 4 * L n := by
  rw [exact_spectrum]
  constructor
  · rintro ⟨b,s,hb,hs,h⟩
    have h0 : t 0 = b*s := by simpa [level] using h 0
    have h1 : t 1 - t 0 = 4*b := by rw [h 1,h0,level]; push_cast; ring
    refine ⟨h0.symm ▸ mul_pos hb hs,sub_pos.mp (h1.symm ▸ mul_pos (by norm_num) hb),fun n => ?_⟩
    rw [h1,h0,h n]
    ring
  · rintro ⟨h0,h1,h⟩
    let b := (t 1 - t 0) / 4
    have hb : 0 < b := div_pos (sub_pos.mpr h1) (by norm_num)
    refine ⟨b,t 0 / b,hb,div_pos h0 hb,fun n => ?_⟩
    rw [mul_add,mul_div_cancel₀ _ hb.ne',add_comm]
    exact h n

/-- Every moment from index k onwards vanishes. -/
def EndsBy (m : Seq) (k : ℕ) := ∀ j, m (k+j) = 0

private theorem zero_read {m : Seq} {k : ℕ} (h : EndsBy m k) :
    read m k = 0 := by
  funext t j
  simp [read,h j]

/-- Exactness selects sequences whose moments end as early as any competitor's.
If every sequence has an infinite tail, every member is exact. -/
theorem shortest (P : Seq → Prop) (m : Seq) :
    Exact P read m ↔ P m ∧
      ∀ s, P s → ∀ k, EndsBy s k → EndsBy m k := by
  rw [exact_iff]
  constructor
  · rintro ⟨h,f⟩
    refine ⟨h,fun s hs k hk => ?_⟩
    have hn : EndsBy s (k+1) := fun j => by simpa [Nat.add_assoc] using hk (1+j)
    exact shiftZero (f s hs k (k+1) ((zero_read hk).trans (zero_read hn).symm)) (by omega)
  · rintro ⟨h,f⟩
    refine ⟨h,fun s hs i j e => ?_⟩
    by_cases same : i = j
    · rw [same]
    · exact (zero_read (f s hs i (shiftZero e same))).trans
        (zero_read (f s hs j (shiftZero e.symm (Ne.symm same)))).symm

/-- Every nonempty family has an exact representative for this reading.
If any sequence terminates, use the first attainable termination index. -/
theorem exists_shortest {P : Seq → Prop} (live : ∃ m, P m) :
    ∃ m, Exact P read m := by
  classical
  by_cases finite : ∃ k, ∃ m, P m ∧ EndsBy m k
  · obtain ⟨m,h,t⟩ := Nat.find_spec finite
    refine ⟨m,(shortest P m).mpr ⟨h,fun s hs k hk j => ?_⟩⟩
    have le := Nat.find_min' finite (m := k) ⟨s,hs,hk⟩
    rw [← Nat.add_sub_of_le (le.trans (Nat.le_add_right k j))]
    exact t _
  · obtain ⟨m,h⟩ := live
    exact ⟨m,(shortest P m).mpr ⟨h,fun s hs k hk => (finite ⟨k,s,hs,hk⟩).elim⟩⟩

/-- For any subfamily of positive nonconstant spectra containing an affine
spectrum, the exact spectra are precisely its affine members. -/
theorem retained_affine {P : Seq → Prop} (sub : ∀ m, P m → good m)
    (live : ∃ a b, P (affine a b)) (m : Seq) :
    Exact P read m ↔ P m ∧ ∃ a b, m = affine a b := by
  obtain ⟨a,b,h⟩ := live
  constructor
  · intro e
    refine ⟨e.1,(short_iff m).mp fun n => ?_⟩
    rw [Nat.add_comm]
    exact ((shortest P m).mp e).2 _ h 2 (fun j => by rw [Nat.add_comm]; rfl) n
  · rintro ⟨h,f⟩
    have base := (exact_short m).mpr ⟨sub m h,(short_iff m).mpr f⟩
    exact exact_iff.mpr ⟨h,fun s hs => (exact_iff.mp base).2 s (sub s hs)⟩

end
end Physics.RadialComparison
