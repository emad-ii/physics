module

public import Derivations.MassSections
public import Derivations.RadialFreedom
public import Derivations.FreeFallTest

@[expose] public section

/-! Same scalar profile, different radial laws.

We feed two explicitly computed positive Gram roots to the existing
one-dimensional Hamiltonian. Neither this spatial identification nor a
position-dependent choice of covariance is an entry of Entailment.run.
The examples test the weaker pointwise requirements only. -/
namespace Physics.RadialFall
noncomputable section
open Foundation.Root Real FreeFallTest MassSections
open DoubletMap (insert Square)
open RadialFreedom (cubic)
open scoped Matrix
set_option maxHeartbeats 1500000

def ray (x : ℝ) := exp x • EightPulse.origin
def mass (d x : ℝ) := √2 * exp (d*x)
def path (d t : ℝ) := -log (cosh (d*t))/d
def impulse (d t : ℝ) := -√2 * tanh (d*t)

theorem pos (d x : ℝ) : 0 < mass d x := by unfold mass; positivity

theorem slope (d x : ℝ) : HasDerivAt (mass d) (d*mass d x) x := by
  refine ((((hasDerivAt_id' x).const_mul d).exp).const_mul (√2)).congr_deriv ?_
  unfold mass
  ring

theorem along {d : ℝ} (hd : 0 < d) (t : ℝ) :
    mass d (path d t) = √2 / cosh (d*t) := by
  unfold mass path
  rw [mul_div_cancel₀ _ hd.ne',exp_neg,exp_log (cosh_pos _),div_eq_mul_inv]

theorem energy {d : ℝ} (hd : 0 < d) (t : ℝ) :
    √((impulse d t)^2 + (mass d (path d t)*1)^2) = √2 := by
  have h := cosh_pos (d*t)
  congr 1
  rw [along hd,impulse,tanh_eq_sinh_div_cosh,mul_one,mul_pow,neg_sq,
    sq_sqrt (by norm_num : (0:ℝ) ≤ 2),div_pow,div_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  field_simp
  linarith [cosh_sq_sub_sinh_sq (d*t)]

theorem flow {d : ℝ} (hd : 0 < d) :
    Flows 1 (fun _ => 1) (mass d) (path d) (impulse d) := by
  intro t
  have h := cosh_pos (d*t)
  have u := (hasDerivAt_id' t).const_mul d
  have z : HasDerivAt (fun s => tanh (d*s)) (d/cosh (d*t)^2) t := by
    simp only [tanh_eq_sinh_div_cosh]
    convert u.sinh.div u.cosh h.ne' using 1
    linear_combination -(d/cosh (d*t)^2) * cosh_sq_sub_sinh_sq (d*t)
  refine ⟨?_,√2 * (d/cosh (d*t)^2),?_,?_⟩
  · unfold profile
    rw [(momentum (pos _ _) one_pos _ _ _ _).deriv,velocity,energy hd]
    refine (((u.cosh.log h.ne').neg).div_const d).congr_deriv ?_
    rw [impulse,tanh_eq_sinh_div_cosh]
    field_simp
  · have p : 0 < (impulse d t)^2 + (mass d (path d t)*1)^2 := by
      have := pos d (path d t)
      positivity
    have dh := (((((slope d (path d t)).mul_const 1).pow 2).const_add
      ((impulse d t)^2)).sqrt p.ne').const_mul 1
    refine ((dh.const_mul 1).add_const 0).congr_deriv ?_
    simp only [Pi.pow_apply]
    rw [energy hd,along hd]
    norm_num
    field_simp
  · exact (z.const_mul (-√2)).congr_deriv (by ring)

theorem release {d : ℝ} (hd : 0 < d) :
    path d 0 = 0 ∧ impulse d 0 = 0 ∧ deriv (path d) 0 = 0 ∧
    HasDerivAt (deriv (path d)) (-d) 0 := by
  have q : impulse d 0 = 0 := by simp [impulse]
  refine ⟨by simp [path],q,?_,?_⟩
  · rw [((flow hd 0).1).deriv,q]
    unfold profile
    rw [(momentum (pos _ _) one_pos _ _ _ _).deriv]
    simp [velocity]
  · have n : HasDerivAt (fun _ : ℝ => (1:ℝ)) (0/1^2) (path d 0) := by
      simpa using hasDerivAt_const (path d 0) (1:ℝ)
    refine (profile_release one_pos (pos d) rfl n (slope d _).differentiableAt
      (flow hd) q).congr_deriv ?_
    rw [reading,(slope d _).deriv]
    have := pos d (path d 0)
    field_simp
    ring

universe u v
variable {L : Type u} {G : Type v} {S : Consequence L G} {y : Table}

theorem roots (r : Entailment.run S y) (H : ℝ) {i j : Fin 3} (ne : i ≠ j) (x : ℝ) :
    let A := SignedMass.paired i j 2
    (insert A (ray x))ᴴ * insert A (ray x) = ((mass 1 x:ℂ)^2) • (1:Square) ∧
    (cubic A (ray x))ᴴ * cubic A (ray x) = ((mass 3 x:ℂ)^2) • (1:Square) := by
  intro A
  have a := DoubletMap.actual r H ne
  have b : Higgs.size (ray x) = exp x ^ 2 :=
    DoubletFlow.size determination.{0,0}.tomography.points.1 _
  have w : mass 1 x ^ 2 = 2*(exp x ^ 2) := by
    rw [mass,one_mul,mul_pow,sq_sqrt (by norm_num)]
  have z : mass 3 x ^ 2 = 2*(exp x ^ 2)^3 := by
    rw [mass,mul_pow,sq_sqrt (by norm_num),show 3*x = x+x+x by ring,exp_add,exp_add]
    ring
  rw [DoubletMap.diagonal a,RadialFreedom.diagonal a,b,← Complex.ofReal_pow,
    ← Complex.ofReal_pow,← Complex.ofReal_pow,w,z]
  push_cast
  exact ⟨rfl,rfl⟩

/-- The same run supports the two pointwise families. The labels coincide
only at zero, where they both carry the adjacent-beat record. -/
theorem compare (r : Entailment.run S y) :
    ∃ A B : ℝ → Single.Cov, ∀ x H,
      Tests y H (A x) (mass 1 x) ∧ Tests y H (B x) (mass 3 x) ∧
      (A x = B x ↔ x = 0) ∧ (BeatMass.Records y.2 H (A x) ↔ x = 0) ∧
      (BeatMass.Records y.2 H (B x) ↔ x = 0) := by
  obtain ⟨A,ha,_⟩ := sections r _ (pos 1)
  obtain ⟨B,hb,_⟩ := sections r _ (pos 3)
  have hy := ((determination.entailment S).complete y |>.mp r).2
  have hz : y.2 ∈ models raw := hy.symm ▸ (determination.{0,0}.direct.answer _).mpr rfl
  obtain ⟨k,_⟩ := ((determination.{u,v}.vacuum.spectrum _ hz 0).1 0).1
  refine ⟨A,B,fun x H => ⟨ha x H,hb x H,?_,?_,?_⟩⟩
  · rw [(sameProbe r (ha x H).label (hb x H).label k).2,mass,mass,mul_right_inj' (by positivity : √2 ≠ 0),exp_eq_exp]
    constructor <;> intro h <;> linarith
  · rw [(ha x H).beat,mass,mul_pow,sq_sqrt (by norm_num),pow_two,← exp_add,
      show (2:ℝ) * exp (1*x+1*x) = 2 ↔ exp (1*x+1*x) = 1 by constructor <;> intro h <;> linarith,
      exp_eq_one_iff]
    constructor <;> intro h <;> linarith
  · rw [(hb x H).beat,mass,mul_pow,sq_sqrt (by norm_num),pow_two,← exp_add,
      show (2:ℝ) * exp (3*x+3*x) = 2 ↔ exp (3*x+3*x) = 1 by constructor <;> intro h <;> linarith,
      exp_eq_one_iff]
    constructor <;> intro h <;> linarith

/-- Two full trajectories on the same static scalar ray. -/
theorem different :
    Flows 1 (fun _ => 1) (mass 1) (path 1) (impulse 1) ∧
    Flows 1 (fun _ => 1) (mass 3) (path 3) (impulse 3) ∧
    path 1 0 = path 3 0 ∧ impulse 1 0 = impulse 3 0 ∧
    deriv (path 1) 0 = deriv (path 3) 0 ∧
    deriv (deriv (path 1)) 0 = -1 ∧ deriv (deriv (path 3)) 0 = -3 ∧
    ¬ ∃ k : ℝ, 0 < k ∧ mass 1 = fun x => k * mass 3 x := by
  have h := release one_pos
  have e := release (by norm_num : (0:ℝ) < 3)
  refine ⟨flow one_pos,flow (by norm_num),h.1.trans e.1.symm,h.2.1.trans e.2.1.symm,
    h.2.2.1.trans e.2.2.1.symm,h.2.2.2.deriv,e.2.2.2.deriv,?_⟩
  intro p
  have d (b : ℝ) : Differentiable ℝ (mass b) := fun x => (slope b x).differentiableAt
  have a := (universal_iff one_pos (pos 1) (pos 3) (d 1) (d 3) (fun _ => 0)).mpr p 0
  rw [reading,reading,(slope _ _).deriv,(slope _ _).deriv] at a
  have u := pos 1 0
  have v := pos 3 0
  field_simp at a
  linarith

end
end Physics.RadialFall
