module

public import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
The observer comparison as a functional equation. StepSixMatter supplies
the measured geometry and the field observations from the existing law.
The inputs here are the two real functions in `Fits` and the constants H, k and b.
-/
namespace Physics.StepSix
noncomputable section
set_option maxHeartbeats 1600000

/-- z is the measured probability and u is the squared hyperbolic sine of rapidity. -/
def gap (H k z u : ℝ) : ℝ :=
  3*(k^2-H^2*(1-z^2)) + 2*(z^2+(1-2*H^2)*z*(1-z))*u

/-- An arbitrary positive rest density D and constant pressure ratio b−1.
The same single-valued correction f must work for all events and all boosts. -/
def Fits (H k b : ℝ) (D f : ℝ → ℝ) : Prop :=
  ∀ z : ℝ, 0 < z → z < 1 → ∀ u : ℝ, 0 ≤ u →
    f (D z * (1 + b*u)) = gap H k z u

/-- The independently measured magnetic density at rest. -/
def density (z : ℝ) := 3*z^2/2

/-- Two observers measure the same energy, 3/8. -/
theorem collision (H k : ℝ) :
    density (1/2) * (1 + 4/3*0) = 3/8 ∧
    density (1/4) * (1 + 4/3*(9/4)) = 3/8 ∧
    gap H k (1/4) (9/4) - gap H k (1/2) 0 = 9/8*(1-2*H^2) := by
  unfold density gap
  refine ⟨by norm_num,by norm_num,?_⟩
  ring

variable {H k b : ℝ} {D f : ℝ → ℝ}

/-- At one event the accessible energies form a half-line.
The observations fix an affine function there. -/
private theorem ray (hb : 0 < b) (fit : Fits H k b D f)
    {z : ℝ} (lo : 0 < z) (hi : z < 1) (pos : 0 < D z) :
    ∃ a c : ℝ, (∀ x, D z ≤ x → f x = a*x+c) ∧
      a*D z+c = 3*(k^2-H^2*(1-z^2)) ∧
      a*D z*b = 2*(z^2+(1-2*H^2)*z*(1-z)) := by
  let a := 2*(z^2+(1-2*H^2)*z*(1-z))/(D z*b)
  have slope : a*D z*b = 2*(z^2+(1-2*H^2)*z*(1-z)) := by
    rw [mul_assoc]
    exact div_mul_cancel₀ _ (mul_pos pos hb).ne'
  refine ⟨a,3*(k^2-H^2*(1-z^2))-a*D z,?_,by ring,slope⟩
  intro x hx
  let u := (x-D z)/(D z*b)
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hx) (mul_pos pos hb).le
  have e : D z * (1 + b*u) = x := by
    unfold u
    field_simp
    ring
  rw [← e,fit z lo hi u hu,gap,← slope]
  ring

/-- Any two half-lines share two distinct points. -/
private theorem overlap {d e a c a' c' : ℝ}
    (r : ∀ x, d ≤ x → f x = a*x+c) (s : ∀ x, e ≤ x → f x = a'*x+c') :
    a = a' ∧ c = c' := by
  let t := max d e
  have hd : d ≤ t := le_max_left _ _
  have he : e ≤ t := le_max_right _ _
  have p := (r t hd).symm.trans (s t he)
  have q := (r (t+1) (by linarith)).symm.trans (s (t+1) (by linarith))
  have h : a = a' := by linarith only [p,q]
  rw [h] at p
  exact ⟨h,by linarith only [p]⟩

/-- A positive quadratic density can be made smaller than any positive threshold. -/
private theorem small {y : ℝ} (hy : 0 < y) :
    ∃ z : ℝ, 0 < z ∧ z < 1 ∧ density z ≤ y := by
  let z := min (y/2) (1/2)
  have hz : 0 < z := lt_min (by linarith) (by norm_num)
  have h₁ : z ≤ y/2 := min_le_left _ _
  have h₂ : z ≤ 1/2 := min_le_right _ _
  refine ⟨z,hz,by linarith,?_⟩
  unfold density
  nlinarith [mul_nonneg hz.le (sub_nonneg.mpr h₂)]

/-- For arbitrary f and positive D, the identity fixes the pressure ratio,
clock magnitude and density profile up to a gain. The response on positive
energies is affine with offset 3(k² − H²). -/
theorem classify (hb : 0 < b) (pos : ∀ z, 0 < z → z < 1 → 0 < D z) :
    Fits H k b D f ↔ H^2 = 1/2 ∧ b = 4/3 ∧
      ∃ a : ℝ, 0 < a ∧ (∀ z, 0 < z → z < 1 → a*D z = density z) ∧
        ∀ x, 0 < x → f x = a*x + 3*(k^2-H^2) := by
  constructor
  · intro fit
    obtain ⟨a,c,line,_⟩ := ray hb fit (z := 1/2) (by norm_num) (by norm_num)
      (pos _ (by norm_num) (by norm_num))
    have same (z : ℝ) (lo : 0 < z) (hi : z < 1) :
        (∀ x, D z ≤ x → f x = a*x+c) ∧
        a*D z+c = 3*(k^2-H^2*(1-z^2)) ∧
        a*D z*b = 2*(z^2+(1-2*H^2)*z*(1-z)) := by
      obtain ⟨a',c',l,u,v⟩ := ray hb fit lo hi (pos z lo hi)
      obtain ⟨rfl,rfl⟩ := overlap line l
      exact ⟨l,u,v⟩
    have poly (z : ℝ) (lo : 0 < z) (hi : z < 1) :
        b*(3*(k^2-H^2*(1-z^2))-c) = 2*(z^2+(1-2*H^2)*z*(1-z)) := by
      obtain ⟨_,u,v⟩ := same z lo hi
      rw [← u,add_sub_cancel_right,mul_comm b,v]
    have e := poly (1/4) (by norm_num) (by norm_num)
    have g := poly (1/2) (by norm_num) (by norm_num)
    have j := poly (3/4) (by norm_num) (by norm_num)
    have cal : H^2 = 1/2 := by linarith only [e,g,j]
    rw [cal] at e g
    have pressure : b = 4/3 := by linarith only [e,g]
    rw [pressure] at e
    have zero : c = 3*(k^2-H^2) := by rw [cal]; linarith only [e]
    have profile (z : ℝ) (lo : 0 < z) (hi : z < 1) : a*D z = density z := by
      have base := (same z lo hi).2.1
      rw [zero,cal] at base
      unfold density
      linarith only [base]
    have gain : 0 < a := by
      have h := profile (1/2) (by norm_num) (by norm_num)
      norm_num [density] at h
      by_contra hn
      have n := le_of_not_gt hn
      have upper := mul_nonpos_of_nonpos_of_nonneg n (pos (1/2) (by norm_num) (by norm_num)).le
      linarith
    refine ⟨cal,pressure,a,gain,profile,?_⟩
    intro x hx
    obtain ⟨z,lo,hi,hz⟩ := small (mul_pos gain hx)
    rw [← profile z lo hi] at hz
    rw [(same z lo hi).1 x ((mul_le_mul_iff_right₀ gain).mp hz),zero]
  rintro ⟨cal,rfl,a,gain,profile,line⟩ z lo hi u hu
  have dz := pos z lo hi
  rw [line _ (by positivity),← mul_assoc,profile z lo hi,density,gap,cal]
  ring

/-- For the measured density the gain is fixed by even one event. -/
theorem measured (H k : ℝ) (f : ℝ → ℝ) :
    Fits H k (4/3) density f ↔
    H^2 = 1/2 ∧ ∀ x, 0 < x → f x = x + 3*(k^2-H^2) := by
  rw [classify (by norm_num) (fun z hz _ => by unfold density; positivity)]
  constructor
  · rintro ⟨cal,_,a,_,p,l⟩
    have h := p (1/2) (by norm_num) (by norm_num)
    norm_num [density] at h
    have one : a = 1 := by linarith
    exact ⟨cal,fun x hx => by rw [l x hx,one,one_mul]⟩
  rintro ⟨cal,l⟩
  exact ⟨cal,rfl,1,one_pos,fun _ _ _ => one_mul _,fun x hx => by rw [one_mul,l x hx]⟩

/-- A discontinuous correction can take zero to zero for every k. -/
theorem discontinuous_choice (cal : H^2 = 1/2) (k : ℝ) :
    ∃ f : ℝ → ℝ, f 0 = 0 ∧ Fits H k (4/3) density f := by
  refine ⟨fun x => if x = 0 then 0 else x + 3*(k^2-H^2),by simp,?_⟩
  exact (measured H k _).mpr ⟨cal,fun _ hx => ite_eq_right hx.ne'⟩

/-- Only continuity at the vacuum boundary is needed. -/
theorem vacuum (cont : ContinuousAt f 0) (silent : f 0 = 0) :
    Fits H k (4/3) density f ↔
    H^2 = 1/2 ∧ k^2 = H^2 ∧ ∀ x, 0 ≤ x → f x = x := by
  rw [measured]
  constructor
  · rintro ⟨cal,l⟩
    have equal : Set.EqOn f (fun x => x + 3*(k^2-H^2)) (Set.Ioi 0) := fun x hx => l x hx
    have mem : (0 : ℝ) ∈ closure (Set.Ioi (0 : ℝ)) := by simp [closure_Ioi]
    have lim : ContinuousAt (fun x : ℝ => x + 3*(k^2-H^2)) 0 :=
      continuousAt_id.add continuousAt_const
    have near : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := mem_closure_iff_clusterPt.mp mem
    have z : f 0 = 0 + 3*(k^2-H^2) :=
      tendsto_nhds_unique_of_eventuallyEq (cont.continuousWithinAt (s := Set.Ioi 0))
        lim.continuousWithinAt (equal.eventuallyEq_of_mem self_mem_nhdsWithin)
    have scale : k^2 = H^2 := by linarith
    refine ⟨cal,scale,fun x hx => ?_⟩
    rcases hx.eq_or_lt with e|e
    · subst x; exact silent
    rw [l x e,scale]
    ring
  rintro ⟨cal,scale,l⟩
  exact ⟨cal,fun x hx => by rw [l x hx.le,scale]; ring⟩

open Filter Topology

/-- Small measured energies require small subtractions, uniformly
over observers. The quantifiers compare the two values directly. -/
def Small (H k : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ z : ℝ, 0 < z → z < 1 → ∀ u : ℝ, 0 ≤ u →
    density z * (1 + 4/3*u) < δ → |gap H k z u| < ε

/-- For each fixed rapidity the limit holds for every H when k = H.
`Small` requires a single bound valid at all rapidities. -/
theorem fixed_boost (H u : ℝ) :
    Tendsto (fun z => gap H H z u) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have c : Continuous (fun z => gap H H z u) := by unfold gap; fun_prop
  have e : gap H H 0 u = 0 := by unfold gap; ring
  have lim : Tendsto (fun z => gap H H z u) (𝓝[>] (0 : ℝ)) (𝓝 (gap H H 0 u)) :=
    (c.continuousAt (x := 0)).continuousWithinAt.tendsto
  rw [e] at lim
  exact lim

private theorem path (small : Small H k) (a : ℝ) (ha : 0 ≤ a) :
    3*(k^2-H^2) + 2*(1-2*H^2)*a = 0 := by
  let E := fun z : ℝ => 3*z^2/2 + 2*a*z
  let R := fun z : ℝ => 3*(k^2-H^2*(1-z^2)) + 2*(z+(1-2*H^2)*(1-z))*a
  have ce : Continuous E := by unfold E; fun_prop
  have cr : Continuous R := by unfold R; fun_prop
  have tend : Tendsto R (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨δ,hδ,test⟩ := small ε hε
    have ee : E 0 < δ := by simpa [E] using hδ
    have ev : ∀ᶠ z in 𝓝[>] (0 : ℝ), E z < δ :=
      ((ce.continuousAt (x := 0)).continuousWithinAt (s := Set.Ioi 0)).eventually
        (gt_mem_nhds ee)
    have hi : ∀ᶠ z in 𝓝[>] (0 : ℝ), z < 1 :=
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
    have lo : ∀ᶠ z in 𝓝[>] (0 : ℝ), 0 < z := self_mem_nhdsWithin
    filter_upwards [lo,hi,ev] with z hz hz' h
    have energy : density z * (1 + 4/3*(a/z)) = E z := by
      unfold density E
      field_simp
      ring
    have value : gap H k z (a/z) = R z := by
      unfold gap R
      field_simp
    rw [Real.dist_eq,sub_zero,← value]
    exact test z hz hz' _ (div_nonneg ha hz.le) (energy.trans_lt h)
  have zero : R 0 = 0 := tendsto_nhds_unique
    ((cr.continuousAt (x := 0)).continuousWithinAt (s := Set.Ioi 0)) tend
  unfold R at zero
  linarith only [zero]

/-- The paths u = 0 and u = 1/z force both scales. Conversely the
subtraction equals the observed energy everywhere, giving δ = ε. -/
theorem small_iff (H k : ℝ) : Small H k ↔ H^2 = 1/2 ∧ k^2 = H^2 := by
  constructor
  · intro h
    have a := path h 0 le_rfl
    have b := path h 1 zero_le_one
    constructor <;> linarith
  rintro ⟨cal,scale⟩ ε hε
  refine ⟨ε,hε,?_⟩
  intro z lo _ u hu e
  have eq : gap H k z u = density z * (1 + 4/3*u) := by
    rw [gap,density,scale,cal]
    ring
  rw [eq,abs_of_nonneg (by unfold density; positivity)]
  exact e

end
end Physics.StepSix
