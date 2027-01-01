module

public import Physics.Cascade.Gauge
public import Physics.Cascade.PlaneRead

@[expose] public section

/-! ## Return of the amplitudes of the five modes and the complementary three -/
namespace Physics.Clock
noncomputable section
open Matrix Gauge
set_option maxHeartbeats 750000

private theorem marked (x : Fin 4 → ℝ) :
    Affine.chart ((Physics.PlaneRead.trim Single.standard 0 - Physics.PlaneRead.B Single.standard 0) *ᵥ x) =
      Complex.I • Affine.chart x := by
  funext i
  simp only [Physics.PlaneRead.B,Matrix.sub_mulVec,← Matrix.mulVec_mulVec]
  fin_cases i <;> apply Complex.ext <;>
    simp [Affine.chart,Physics.PlaneRead.entry,Physics.PlaneRead.nxt,-Matrix.mulVec_mulVec]

def period := 4 * Real.pi / 3
def visible (t s : ℝ) : Five :=
  phase (5*t/2+s) • (1 : Five) + (phase (3*t/2) - phase (5*t/2+s)) • W
def other (t s : ℝ) := phase (5*t/2-s)

private theorem add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  simp [phase,add_mul,Complex.exp_add]

private theorem root : phase (7*period/2) = Grade.omega3 := by
  rw [show 7*period/2 = 2*Real.pi + (2*Real.pi + (Real.pi/3 + Real.pi/3)) by unfold period; ring,
    add,add,add,show phase (2*Real.pi) = 1 by simp [phase,Complex.exp_two_pi_mul_I]]
  simp only [phase,Complex.exp_ofReal_mul_I,Real.cos_pi_div_three,Real.sin_pi_div_three]
  simp only [
    Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat,Grade.omega3]
  have h : (↑(Real.sqrt 3):ℂ)^2 = 3 := by rw [← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]; norm_num
  linear_combination (Real.sqrt 3 : ℂ)^2 / 4 * Complex.I_sq - h / 4

private theorem multiples (t : ℝ) : phase (3*t/2) = 1 ↔ ∃ n : ℤ, t = n*period := by
  rw [phase,Complex.exp_eq_one_iff]
  apply exists_congr
  intro n
  constructor
  · intro h
    apply Complex.ofReal_injective
    apply mul_right_cancel₀ Complex.I_ne_zero
    unfold period
    push_cast at h ⊢
    linear_combination 2/3*h
  · rintro rfl; unfold period; push_cast; ring

private theorem phases {t s : ℝ} (h : phase (t+s) = 1) :
    visible t s = phase (3*t/2) • (1 : Five) ∧ other t s = phase (7*t/2) := by
  constructor
  · rw [visible,show 5*t/2+s = 3*t/2+(t+s) by ring,add,h,mul_one,sub_self,zero_smul,add_zero]
  · rw [other,show 7*t/2 = (5*t/2-s)+(t+s) by ring,add,h,mul_one]

private theorem preserve {z : Pair} (r : Connection.comm W (P z) ≠ 0) (t s : ℝ) :
    Commute (visible t s) (P z) ↔ phase (t+s) = 1 := by
  unfold Connection.comm at r
  rw [Commute,SemiconjBy,visible,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.smul_mul,
    Matrix.mul_smul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,add_right_inj,
    ← sub_eq_zero,← smul_sub,smul_eq_zero,or_iff_left r,sub_eq_zero,
    show 5*t/2+s = 3*t/2+(t+s) by ring,add]
  exact ⟨fun h => mul_left_cancel₀ (show phase (3*t/2) ≠ 0 from Complex.exp_ne_zero _) (by rw [mul_one]; exact h.symm),fun h => by rw [h,mul_one]⟩

structure Facts : Prop where
  generator : ∀ x : Fin 4 → ℝ,
    Affine.chart ((Physics.PlaneRead.trim Single.standard 0 - Physics.PlaneRead.B Single.standard 0) *ᵥ x) =
      Complex.I • Affine.chart x
  plane : ∀ {z}, unitPoint z → ∀ t s, Commute (visible t s) (P z) ↔ phase (t+s) = 1
  circle : ∀ {t s}, phase (t+s) = 1 →
    visible t s = phase (3*t/2) • (1 : Five) ∧ other t s = phase (7*t/2)
  amplitudes : ∀ z {t s}, phase (t+s) = 1 →
    (T z * visible t s = T z ↔ ∃ n : ℤ, t = n*period)
  first : 0 < period ∧ ∀ z (t s : ℝ), 0 < t → phase (t+s) = 1 → T z * visible t s = T z → period ≤ t
  grading : visible period (-period) = 1 ∧ other period (-period) = Grade.omega3
  returns : ∀ n : ℤ, ∀ s, phase (n*period+s) = 1 → other (n*period) s = Grade.omega3 ^ n

theorem facts : Facts := by
  have a (z : Pair) {t s : ℝ} (h : phase (t+s) = 1) :
      T z * visible t s = T z ↔ ∃ n : ℤ, t = n*period := by
    rw [(phases h).1,Matrix.mul_smul,Matrix.mul_one,← multiples]
    constructor
    · intro e
      have d := congrFun (congrFun e 0) 3
      simpa [T] using d
    · intro e; rw [e,one_smul]
  have hp : 0 < period := by unfold period; positivity
  refine ⟨marked,?_,fun h => phases h,a,⟨hp,?_⟩,?_,?_⟩
  · intro z u
    refine preserve ?_
    intro e
    have k := (Physics.Gauge.facts.spectrum u).response
    rw [e] at k
    norm_num at k
  · intro z t s t0 h e
    obtain ⟨n,rfl⟩ := (a z h).mp e
    have g := pos_of_mul_pos_left t0 hp.le
    exact le_mul_of_one_le_left hp.le (by exact_mod_cast Int.add_one_le_of_lt (show 0 < n by exact_mod_cast g))
  · obtain ⟨l,r⟩ := phases (t := period) (s := -period) (by simp [phase])
    rw [l,r,root,(multiples period).mpr ⟨1,by simp⟩,one_smul]
    exact ⟨rfl,rfl⟩
  · intro n s h
    rw [(phases h).2,← root,phase,phase,← Complex.exp_int_mul]
    congr 1; push_cast; ring

end
end Physics.Clock

/-! ## The two clocks on the exceptional lattice
Coordinates are doubled, in colour, weak and family order. -/
namespace Physics.TwoClocks
noncomputable section

abbrev Weight := Fin 8 → ℤ
def Lattice (x : Fin 8 → ℤ) : Prop :=
  (∀ i, x i % 2 = x 0 % 2) ∧ (∑ i, x i) % 4 = 0

def high (x : Weight) := x 0 + x 1 + x 2 + x 5 + x 6 + x 7
def low (x : Weight) := x 3 + x 4
def K (x : Weight) := (5 * high x + 3 * low x) / 4
def joint (x : Weight) := (x 5 + x 6 + x 7 + 3 * (x 0 % 2)) / 2
def electric (x : Weight) := (∑ i, Gauge.charge i * x (i.castAdd 3)) / 2
/-- For distinct j and k, the three complementary modes have frequency −4 at j, 5 at k and −1 at the
remaining index. -/
def spare (x : Weight) (j k : Fin 3) :=
  (6*x (k.natAdd 5) - 3*x (j.natAdd 5) - (x 5 + x 6 + x 7)) / 2

private theorem integral {x : Weight} (h : Lattice x) :
    4*K x = 5*high x + 3*low x ∧ 2*electric x = -x 0-x 1-x 2+3*x 3 ∧
    2*joint x = x 5+x 6+x 7+3*(x 0 % 2) ∧ (K x + electric x - joint x) % 3 = 0 := by
  obtain ⟨p,t⟩ := h
  norm_num [Fin.sum_univ_succ] at t
  have c := p 3
  have k : 4*K x = 5*high x + 3*low x := by
    have d := p 4
    unfold K low high
    omega
  have q : 2*electric x = -x 0-x 1-x 2+3*x 3 := by
    have a := p 1; have b := p 2
    norm_num [electric,Gauge.charge,Fin.sum_univ_succ,Fin.castAdd]
    omega
  have j : 2*joint x = x 5+x 6+x 7+3*(x 0 % 2) := by
    have e := p 5; have f := p 6; have g := p 7
    unfold joint
    omega
  refine ⟨k,q,j,?_⟩
  unfold high low at k
  omega

def band (n : ℤ) := n = -5 ∨ n = 1 ∨ n = 4

def quadratic : List Weight := (List.finRange 8).flatMap fun i =>
  ((List.finRange 8).filter (i < ·)).flatMap fun j =>
    [(2,2),(2,-2),(-2,2),(-2,-2)].map fun (a,b) k => if k = i then a else if k = j then b else 0

def occupation : List Weight :=
  ((List.range 256).map fun n (i : Fin 8) => if n.testBit i.val then (1:ℤ) else -1).filter
    fun x => decide ((∑ i, x i) % 4 = 0)

def shell := quadratic ++ occupation
def spectrum (f : Weight → ℤ) (levels : List ℤ) :=
  let entries := List.replicate 8 0 ++ shell.map f
  levels.map fun n => entries.count n

/-- Encode the occupation pattern or the two ordered masks (support, positive signs). Strict
increase certifies distinctness with just 239 comparisons. -/
def code (x : Weight) : ℤ :=
  if x 0 % 2 = 1 then ∑ i, if x i = 1 then (2:ℤ)^i.val else 0
  else -∑ i, (if x i = 0 then 0 else if x i > 0 then 257 else 256 : ℤ) * 2^(7-i.val)

theorem covers {x : Weight} (p : Lattice x) (h : ∑ i, x i ^ 2 = 8) : x ∈ shell := by
  rw [shell,List.mem_append]
  by_cases w : x 0 % 2 = 1
  · right
    have pos (i : Fin 8) (_ : i ∈ Finset.univ) : (1:ℤ) ≤ x i ^ 2 := by
      have ne : x i ≠ 0 := by have e := p.1 i; omega
      have := sq_pos_of_ne_zero ne
      omega
    have eq := (Finset.sum_eq_sum_iff_of_le pos).mp (by simp [h])
    have bits : ∀ b : Grade.Bits 8, let n := ∑ i, if b i then (2:ℕ)^i.val else 0
                  n < 256 ∧ ∀ i : Fin 8, n.testBit i.val = b i := by decide +kernel
    obtain ⟨hn,hb⟩ := bits (fun i => decide (x i = 1))
    refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_,List.mem_range.mpr hn,?_⟩,decide_eq_true p.2⟩
    funext i
    rw [hb]
    rcases sq_eq_one_iff.mp (eq i (Finset.mem_univ _)).symm with e|e <;> simp [e]
  · left
    have pts (i : Fin 8) : x i = 0 ∨ x i = 2 ∨ x i = -2 := by
      have e := p.1 i
      have sq : x i ^ 2 ≤ 8 := (Finset.single_le_sum (fun j _ => sq_nonneg (x j))
        (Finset.mem_univ i)).trans_eq h
      have hi : x i < 3 := by nlinarith
      have lo : -3 < x i := by nlinarith
      omega
    let s := Finset.univ.filter (fun i => x i ≠ 0)
    have size : (s.card:ℤ)*4 = 8 := by
      calc
        _ = ∑ _i ∈ s, (4:ℤ) := by simp
        _ = ∑ i, x i ^ 2 := by
          unfold s; rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro i _
          rcases pts i with e|e|e <;> norm_num [e]
        _ = _ := h
    obtain ⟨i,j,lt,e⟩ : ∃ i j, i < j ∧ s = {i,j} := by
      obtain ⟨a,b,ab,d⟩ := Finset.card_eq_two.mp (show s.card = 2 by omega)
      exact (lt_or_gt_of_ne ab).elim (fun r => ⟨_,_,r,d⟩) (fun r => ⟨_,_,r,d.trans (by ext; simp [or_comm])⟩)
    have onPair (k) : x k ≠ 0 ↔ k = i ∨ k = j := by
      have t : k ∈ s ↔ k ∈ ({i,j} : Finset _) := by rw [e]
      simpa [s] using t
    refine List.mem_flatMap.mpr ⟨_,List.mem_finRange i,List.mem_flatMap.mpr
      ⟨_,List.mem_filter.mpr ⟨List.mem_finRange j,decide_eq_true lt⟩,List.mem_map.mpr ⟨(x i,x j),?_,?_⟩⟩⟩
    · have a := (pts i).resolve_left ((onPair i).mpr (.inl rfl))
      have b := (pts j).resolve_left ((onPair j).mpr (.inr rfl))
      rcases a with a|a <;> rcases b with b|b <;> simp [a,b]
    · funext k
      by_cases a : k = i
      · simp [a]
      by_cases b : k = j
      · simp [b,lt.ne']
      simp [a,b,not_ne_iff.mp (mt (onPair k).mp (by simp [a,b]))]

structure Statement : Prop where
  distinct : shell.Nodup
  roots : ∀ x, x ∈ shell ↔ Lattice x ∧ (∑ i, x i ^ 2) = 8
  size : quadratic.length = 112 ∧ occupation.length = 128
  levels : spectrum K [-9,-6,-5,-4,-3,-1,0,1,3,4,5,6,9] = [1,1,27,27,1,27,80,27,1,27,27,1,1]
  cells : spectrum (fun x => 3*(K x % 3) + joint x % 3) [0,1,2,3,4,5,6,7,8] =
    [32,27,27,27,27,27,27,27,27]
  words : ((occupation.map K).filter (fun n => n % 3 == 1)).length = 42 ∧
    ((occupation.map joint).filter (fun n => n % 3 == 2)).length = 48
  energy : ∀ x, Lattice x →
    (4:ℂ) * K x = 2 * (∑ i, Gauge.energy i i * x (i.castAdd 3)) + 5*(x 5 + x 6 + x 7)
  occupation : ∀ b : Grade.Bits 8, joint (fun i => if b i then 1 else -1) =
    Grade.count (fun j : Fin 3 => b (j.natAdd 5))
  turn : ∀ x, Lattice x →
    Grade.omega3 ^ (K x + electric x) = Clock.other Clock.period (-Clock.period) ^ joint x
  combined : ∀ x, Lattice x → ∀ j k,
    Grade.omega3 ^ (K x + spare x j k) = Grade.omega3 ^ (-electric x)
  conserved : ∀ x y z, Lattice x → Lattice y → Lattice z → x+y+z = 0 →
    K x + K y + K z = 0 ∧ electric x + electric y + electric z = 0 ∧ (joint x + joint y + joint z) % 3 = 0
  bands : ∀ x ∈ shell, K x % 3 = 1 ↔ band (K x)
  cubic : ∀ a b c, band a → band b → band c → (a+b+c = 0 ↔ a ≠ b ∧ b ≠ c ∧ c ≠ a)

theorem Statement.threeLevels (s : Statement) :
    spectrum K [-5,1,4] = [27,27,27] ∧ (spectrum K [-5,1,4]).sum = 81 := by
  have h := s.levels
  simp only [spectrum,List.map_cons,List.map_nil,List.cons.injEq] at h
  obtain ⟨_,_,a,_,_,_,_,b,_,c,_⟩ := h
  have levels : spectrum K [-5,1,4] = [27,27,27] := by
    simp only [spectrum,List.map_cons,List.map_nil,List.cons.injEq]
    exact ⟨a,b,c,trivial⟩
  exact ⟨levels,by rw [levels]; rfl⟩

theorem proved (hc : Clock.Facts) (hg : Grade.Facts) : Statement := by
  have eq (a b : ℤ) (h : (a-b)%3 = 0) : Grade.omega3^a = Grade.omega3^b := by
    rw [show a = 3*((a-b)/3)+b by omega, zpow_add₀ (show Grade.omega3 ≠ 0 by
      intro e; have d := hg.root.1; simp [e] at d), zpow_mul, show Grade.omega3^(3:ℤ) = 1 by
        exact hg.root.1, one_zpow, one_mul]
  constructor
  · apply List.Nodup.of_map code
    apply List.Pairwise.nodup (r := (· < ·))
    apply List.IsChain.pairwise
    decide +kernel
  · have ok : ∀ x ∈ shell, Lattice x ∧ (∑ i, x i ^ 2) = 8 := by unfold Lattice; decide +kernel
    exact fun x => ⟨ok x,fun h => covers h.1 h.2⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x h
    have k := (integral h).1
    have e : (4:ℂ) * K x = 5 * (high x:ℂ) + 3 * low x := by exact_mod_cast k
    rw [e]
    norm_num [Gauge.energy, Fin.sum_univ_succ, Matrix.diagonal, Fin.castAdd, high, low]
    ring
  · decide +kernel
  · intro x h
    rw [hc.grading.2]
    exact eq _ _ (integral h).2.2.2
  · intro x h j k
    obtain ⟨_,_,a,b⟩ := integral h
    have p := h.1 (j.natAdd 5)
    apply eq
    unfold spare
    omega
  · intro x y z a b c h
    have e : z = -(x+y) := eq_neg_of_add_eq_zero_right h
    subst z
    obtain ⟨kx,qx,_,jx⟩ := integral a
    obtain ⟨ky,qy,_,jy⟩ := integral b
    obtain ⟨kz,qz,_,jz⟩ := integral c
    simp only [high, low, Pi.add_apply, Pi.neg_apply] at kx ky kz qz
    omega
  · unfold band; decide +kernel
  · unfold band
    omega

end
end Physics.TwoClocks

namespace Physics.Clock
noncomputable section
open Matrix

/-- Complex matrices on the two triplets at gap 5/2. `highReturn` is the joint return restricted to
them. -/
abbrev Six := Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ
def highReturn : Six := diagonal (Sum.elim
  (fun i : Fin 3 => visible period (-period) (i.castAdd 2) (i.castAdd 2))
  (fun _ => other period (-period)))
def triplet : Six := diagonal (Sum.elim (fun _ => 1) (fun _ => 0))

def average (Z : Six) := (1/3 : ℂ) • (1 + Z + Z^2)

theorem recover (c : Clock.Facts) (g : Grade.Facts) :
    average highReturn = triplet ∧ average (highReturn ^ 2) = triplet := by
  have r := g.root
  have z : 1 + Grade.omega3 + Grade.omega3^2 = 0 := by
    apply (mul_eq_zero.mp (show (1+Grade.omega3+Grade.omega3^2)*(Grade.omega3-1) = 0 by
      linear_combination r.1)).resolve_right (sub_ne_zero.mpr r.2)
  have a : Grade.omega3*Grade.omega3* (Grade.omega3*Grade.omega3) = Grade.omega3 := by
    rw [← mul_assoc,← sq,← pow_succ,r.1,one_mul]
  unfold average highReturn triplet
  rw [c.grading.1,c.grading.2]
  simp only [sq,Matrix.diagonal_mul_diagonal,← Matrix.diagonal_one,Matrix.diagonal_add,
    ← Matrix.diagonal_smul,diagonal_injective.eq_iff]
  constructor <;> funext i <;> cases i <;> norm_num [a]
  all_goals linear_combination z

end
end Physics.Clock
