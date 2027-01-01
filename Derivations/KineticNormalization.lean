module

public import Derivations.ElectroweakMass
public import Derivations.BeatCalibration

@[expose] public section

/-! The recovered block group preserves positive kinetic forms with independent
weights for the hypercharge line and its orthogonal complement. A stronger
normalization across the block boundary singles out the trace ratio. -/
namespace Physics.KineticNormalization
noncomputable section
open Gauge ElectroweakMass Matrix ComplexOrder
set_option maxHeartbeats 1800000

def coord (M : Five) := (Y6 * M).trace / 30
def scaleAxes (a b : ℝ) (M : Five) :=
  (a:ℂ) • M + (((b:ℂ)-a)*coord M) • Y6
def cost (a b : ℝ) (M : Five) : ℝ :=
  ((scaleAxes a b M)ᴴ * scaleAxes a b M).trace.re

theorem scaled (a b : ℝ) (M : Five) :
    coord (scaleAxes a b M) = b * coord M := by
  have e : (Y6 * Y6).trace = 30 := by
    norm_num [Y6,diagonal_mul_diagonal,trace,diag,Fin.sum_univ_succ,hypercharge]
  unfold scaleAxes coord
  rw [mul_add,Matrix.mul_smul,Matrix.mul_smul,trace_add,trace_smul,trace_smul,e]
  simp only [smul_eq_mul]
  ring

theorem positive {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {M : Five} (hm : M ≠ 0) :
    0 < cost a b M := by
  have ne : scaleAxes a b M ≠ 0 := by
    intro z
    have h := scaled a b M
    rw [z,show coord 0 = 0 by simp [coord]] at h
    have m := (mul_eq_zero.mp h.symm).resolve_left (Complex.ofReal_ne_zero.mpr hb.ne')
    rw [scaleAxes,m,mul_zero,zero_smul,add_zero] at z
    exact hm ((smul_eq_zero.mp z).resolve_left (Complex.ofReal_ne_zero.mpr ha.ne'))
  obtain ⟨l,r⟩ := Complex.nonneg_iff.mp
    (Matrix.posSemidef_conjTranspose_mul_self (scaleAxes a b M)).trace_nonneg
  exact lt_of_le_of_ne l (fun h => ne (trace_conjTranspose_mul_self_eq_zero_iff.mp
    (Complex.ext h.symm r.symm)))

theorem central (p : ThermalGauge.Blocks) :
    Y6 * (ThermalGauge.embed p).val = (ThermalGauge.embed p).val * Y6 := by
  have e := (Gauge.facts.split.2 _).mpr
    ((ThermalGauge.blocks_iff (ThermalGauge.embed p)).mpr ⟨p,rfl⟩)
  change diagonal (fun i => (hypercharge i:ℂ)) * _ = _ * diagonal (fun i => (hypercharge i:ℂ))
  rw [← Gauge.facts.scale.2,Matrix.smul_mul,Matrix.mul_smul,sub_mul,mul_sub,
    Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,e]

/-- Invariance for all block unitaries, hence also their determinant-one subgroup. -/
theorem invariant (p : ThermalGauge.Blocks) (a b : ℝ) (M : Five) :
    let U := (ThermalGauge.embed p).val
    cost a b (U * M * Uᴴ) = cost a b M := by
  let U := (ThermalGauge.embed p).val
  have l : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp (ThermalGauge.embed p).property
  have r : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp (ThermalGauge.embed p).property
  have c : Y6 * U = U * Y6 := central p
  have e (X : Five) : (U * X * Uᴴ).trace = X.trace := by
    rw [Matrix.trace_mul_cycle,l,one_mul]
  have z : coord (U * M * Uᴴ) = coord M := by
    unfold coord
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,c,Matrix.mul_assoc U Y6 M,e]
  have k : scaleAxes a b (U * M * Uᴴ) = U * scaleAxes a b M * Uᴴ := by
    rw [scaleAxes,scaleAxes,z,mul_add,add_mul,Matrix.mul_smul,Matrix.mul_smul,
      Matrix.smul_mul,Matrix.smul_mul,← c,Matrix.mul_assoc Y6,r,mul_one]
  change cost a b (U*M*Uᴴ) = _
  rw [cost,cost,k,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose]
  have red (X : Five) : U * (Xᴴ * Uᴴ) * (U * X * Uᴴ) = U * (Xᴴ * X) * Uᴴ := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U,l,one_mul]
  rw [red,e]

def weakAxis (g : ℝ) : Five := diagonal ![0,0,0,(g:ℂ)/2,-(g:ℂ)/2]
def hyperAxis (h : ℝ) : Five := diagonal fun i => (h:ℂ)/6 * (hypercharge i:ℂ)

theorem axes (g h : ℝ) :
    generator Y6 g h 0 0 1 0 = weakAxis g ∧ generator Y6 g h 0 0 0 1 = hyperAxis h := by
  constructor
  · simp [generator,weak,← diagonal_smul,weakAxis]
    intro i
    fin_cases i <;> simp [neg_div]
  · ext i j
    by_cases e : i = j
    · subst j
      fin_cases i <;> simp [generator,weak,Y6,hyperAxis]
    · simp [generator,weak,Y6,diagonal,e,hyperAxis]

private theorem diagonal_cost (a b : ℝ) (x : Fin 5 → ℝ) :
    cost a b (diagonal fun i => (x i : ℂ)) =
      ∑ i, (a*x i + (b-a)*((∑ j, (hypercharge j:ℝ)*x j)/30)*hypercharge i)^2 := by
  let c := (∑ j, (hypercharge j:ℝ)*x j)/30
  let z (i : Fin 5) := a*x i + (b-a)*c*hypercharge i
  have q : coord (diagonal fun i => (x i:ℂ)) = (c:ℂ) := by
    unfold coord c Y6
    rw [diagonal_mul_diagonal,trace_diagonal]
    push_cast
    rfl
  have e : scaleAxes a b (diagonal fun i => (x i:ℂ)) = diagonal fun i => (z i:ℂ) := by
    rw [scaleAxes,q,Y6,← diagonal_smul,← diagonal_smul,diagonal_add]
    congr 1
    funext i
    simp [z]
  have t : (diagonal fun i => (z i:ℂ))ᴴ = diagonal fun i => (z i:ℂ) := by
    ext i j
    by_cases h : i = j <;> simp [conjTranspose_apply,h,Ne.symm]
  rw [cost,e,t,diagonal_mul_diagonal,trace_diagonal,Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ => by simp [z,c,pow_two]

theorem neutral (a b g h : ℝ) :
    cost a b (weakAxis g) = a^2*g^2/2 ∧ cost a b (hyperAxis h) = 5*b^2*h^2/6 := by
  have w : weakAxis g = diagonal (fun i => ((![0,0,0,g/2,-g/2] : Fin 5 → ℝ) i : ℂ)) := by
    unfold weakAxis
    congr 1
    funext i
    fin_cases i <;> simp
  have y : hyperAxis h = diagonal (fun i => ((h/6*(hypercharge i:ℝ) : ℝ) : ℂ)) := by
    simp [hyperAxis]
  rw [w,y,diagonal_cost,diagonal_cost]
  constructor <;> norm_num [Fin.sum_univ_succ,hypercharge] <;> ring

def mixed : Five := diagonal fun i => ((![1,0,0,0,-1] : Fin 5 → ℝ) i : ℂ)

theorem exchange (a b : ℝ) :
    cost a b mixed = cost a b (weakAxis 2) ↔ a^2 = b^2 := by
  have m : cost a b mixed = (7*a^2+5*b^2)/6 := by
    rw [mixed,diagonal_cost]
    norm_num [Fin.sum_univ_succ,hypercharge]
    ring
  rw [m,(neutral a b 2 0).1]
  constructor <;> intro e <;> linarith

def Normalized (a b g h : ℝ) : Prop :=
  cost a b (weakAxis g) = 1 ∧ cost a b (hyperAxis h) = 1

theorem normalize {g h : ℝ} (hg : 0 < g) (hh : 0 < h) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ Normalized a b g h := by
  refine ⟨Real.sqrt 2/g,Real.sqrt (6/5)/h,by positivity,by positivity,?_⟩
  rw [Normalized,(neutral _ _ g h).1,(neutral _ _ g h).2,div_pow,div_pow,
      Real.sq_sqrt (by norm_num),Real.sq_sqrt (by norm_num)]
  constructor <;> field_simp

theorem ratio {a b g h : ℝ} (ha : 0 < a) (hg : 0 < g) (hh : 0 < h)
    (n : Normalized a b g h) :
    sinW g h ^ 2 = 3/8 ↔ cost a b mixed = cost a b (weakAxis 2) := by
  rw [calibrated_iff hg,trace_iff,exchange]
  rw [Normalized,(neutral a b g h).1,(neutral a b g h).2] at n
  have z : a^2*(3*g^2-5*h^2) = (b^2-a^2)*(5*h^2) := by linarith [n.1,n.2]
  rw [← sub_eq_zero,← mul_eq_zero_iff_left (by positivity : a^2 ≠ 0),z,
    mul_eq_zero_iff_right (by positivity : 5*h^2 ≠ 0),sub_eq_zero,eq_comm]

/-- A real quadratic form on the diagonal coordinates. Only its restriction
to the traceless hyperplane enters the following calculation. -/
def form (Q : Matrix (Fin 5) (Fin 5) ℝ) (x : Fin 5 → ℝ) :=
  ∑ i, ∑ j, x i * Q i j * x j

/-- This sufficient condition need not assume a particular two-weight form.
All slot differences must have the same squared length, including differences
that cross the colour/weak split. -/
theorem all_pairs (Q : Matrix (Fin 5) (Fin 5) ℝ) {d : ℝ} (hd : 0 < d)
    (e : ∀ i j, i ≠ j → Q i i + Q j j - Q i j - Q j i = d)
    (g h : ℝ) (hg : 0 < g) :
    g^2 * form Q ![0,0,0,1/2,-1/2] =
      h^2 * form Q (fun i => (hypercharge i:ℝ)/6) ↔ sinW g h ^ 2 = 3/8 := by
  have w : form Q ![0,0,0,1/2,-1/2] = d/4 := by
    norm_num [form,Fin.sum_univ_succ]
    linarith [e 3 4 (by decide)]
  have y : form Q (fun i => (hypercharge i:ℝ)/6) = 5*d/12 := by
    norm_num [form,Fin.sum_univ_succ,hypercharge]
    linarith [e 0 1 (by decide), e 0 2 (by decide), e 0 3 (by decide), e 0 4 (by decide),
      e 1 2 (by decide), e 1 3 (by decide), e 1 4 (by decide),
      e 2 3 (by decide), e 2 4 (by decide), e 3 4 (by decide)]
  rw [w,y,calibrated_iff hg,trace_iff]
  rw [show g^2*(d/4) = 3*g^2*(d/12) by ring,
      show h^2*(5*d/12) = 5*h^2*(d/12) by ring]
  exact mul_left_inj' (by positivity : d/12 ≠ 0)

open Foundation.Root Single Equilibrium.Heat
universe u v
variable {L : Type u} {G : Type v} {S : Consequence L G}
  {y : (ℝ → Trial) × AllScales}

theorem freedom (r : Entailment.run S y) (H : ℝ) (t : Temp)
    {s : ℝ} (lo : 0 < s) (hi : s < 1) :
    ∃ g h a b : ℝ, 0 < g ∧ 0 < h ∧ 0 < a ∧ 0 < b ∧ g^2+h^2 = 1 ∧ sinW g h ^2 = s ∧
      Spectrum (ThermalGauge.chargeMatrix (ThermalGauge.correlation (y.2.2 H) t)) (1/2) g h ∧
      Normalized a b g h ∧ (∀ M : Five, M ≠ 0 → 0 < cost a b M) ∧
      (∀ (p : ThermalGauge.Blocks) (M : Five), let U := (ThermalGauge.embed p).val
        cost a b (U*M*Uᴴ) = cost a b M) := by
  obtain ⟨g,h,hg,hh,e,f,k⟩ := ElectroweakMass.freedom r H t lo hi
  obtain ⟨a,b,ha,hb,n⟩ := normalize hg hh
  exact ⟨g,h,a,b,hg,hh,ha,hb,e,f,k,n,fun _ => positive ha hb,fun p => invariant p a b⟩

end
end Physics.KineticNormalization
