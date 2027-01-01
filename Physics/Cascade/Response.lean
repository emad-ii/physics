module

public import Physics.Cascade.Gauge
public import Physics.Thermal.Response

@[expose] public section

/-! ## Occupation response on the five marked fields -/
namespace Physics.Response
noncomputable section
open FieldTheory.Vacuum FieldTheory.Vacuum.WeylOccupation FieldTheory.Vacuum.WeylBasis FieldTheory.Vacuum.ModeReadings
open FieldTheory.Vacuum.ConcreteWeyl FieldTheory.Vacuum.FieldEvolution FieldTheory.Vacuum.GlobalOccupation
open Equilibrium.Heat
open Physics.Affine (normalized)
open Physics.Gauge (Five W)
open scoped Matrix
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 150000

def gap5 : Fin 5 → ℝ := ![5/2,5/2,5/2,3/2,3/2]

private theorem eigen (a : Affine.Facts) (i : Fin 5) :
    Eigen fieldEvolution (normalized i) (-gap5 i) := by
  have e : dirac (Affine.mode i) = ((-gap5 i:ℝ):ℂ) • Affine.mode i := by
    rw [(a.eigen i).1]
    fin_cases i <;> norm_num [gap5]
  intro t
  let f := embed ((‖FrameBoost.ev 1‖:ℂ)⁻¹ • Affine.mode i)
  have k : physicalEvolution t f = Evolution.phase (-gap5 i) t • f := by
    apply completedBasis.repr.injective
    have h : completedBasis.repr (physicalEvolution t f) =
        Evolution.act omega t (completedBasis.repr f) := completedBasis.repr.apply_symm_apply _
    rw [h,map_smul]
    apply lp.ext
    funext j
    rw [Evolution.act_apply]
    change _ = Evolution.phase (-gap5 i) t * (completedBasis.repr f) j
    by_cases w : omega j = -gap5 i
    · rw [w]
    rw [HilbertBasis.repr_apply_apply]
    simp only [f,map_smul,inner_smul_right (𝕜:=ℂ),Physics.Affine.orth j e w,mul_zero]
  apply Subtype.ext
  change (fieldEvolution t ⟨physicalField f,physicalField_mem f⟩ : Operators) =
    Evolution.phase (-gap5 i) t • physicalField f
  rw [implements_physicalEvolution,k,map_smul]

/-- The product of the marked field i with the adjoint of the marked field j. The five marked fields
have frequencies -5/2 and -3/2. -/
def pair (i j : Fin 5) := normalized i * star (normalized j)
def count (M : Five) := ∑ i, ∑ j, M i j • pair i j
def occ (b e : ℝ) := 1 / (1 + Real.exp (b*e))

private theorem expected (a : Affine.Facts) {b : ℝ} (hb : 0 < b) (i j : Fin 5) :
    state b (pair i j) = if i=j then (occ b (gap5 i) : ℂ) else 0 := by
  have h := (tested hb).2 _ _ (eigen a i) (star (normalized j))
  rw [show star (normalized j) * normalized i =
    (if i=j then 1 else 0) - normalized i * star (normalized j) from eq_sub_of_add_eq' (a.car i j).2,
    map_sub,rate, mul_neg,neg_neg] at h
  unfold pair
  split
  · next e =>
    rw [ite_eq_left e,(tested hb).1] at h
    rw [occ,Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_one]
    apply (eq_div_iff (by exact_mod_cast
      (show 1+Real.exp (b*gap5 i) ≠ 0 by positivity))).mpr
    linear_combination -h
  · next e =>
    rw [ite_eq_right e,map_zero] at h
    exact (mul_eq_zero.mp (show ((1 + Real.exp (b*gap5 i) : ℝ):ℂ) *
      state b (normalized i * star (normalized j)) = 0 by rw [Complex.ofReal_add, Complex.ofReal_one]; linear_combination -h)).resolve_left
      (by exact_mod_cast (show 1+Real.exp (b*gap5 i) ≠ 0 by positivity))

private theorem bracket (a : Affine.Facts) (i j k l : Fin 5) :
    pair i j * pair k l - pair k l * pair i j =
      (if j=k then pair i l else 0) - (if i=l then pair k j else 0) := by
  have swap (x y : Fin 5) : star (normalized y) * normalized x =
      (if y=x then 1 else 0) - normalized x * star (normalized y) := by
    simp only [eq_sub_of_add_eq' (a.car x y).2, show y=x ↔ x=y from eq_comm]
  have anti : star (normalized l) * star (normalized j) =
      -(star (normalized j) * star (normalized l)) := by
    simpa only [star_mul,star_neg] using congrArg star (eq_neg_of_add_eq_zero_left (a.car j l).1)
  have expand (x y p q : Fin 5) : pair x y * pair p q =
      (if y=p then pair x q else 0) - (normalized x * normalized p) *
      (star (normalized y) * star (normalized q)) := by
    rw [pair,pair,mul_assoc,← mul_assoc (star _),swap,sub_mul,mul_sub,
      mul_assoc,mul_assoc (normalized x) (normalized p)]
    split <;> simp [pair]
  rw [expand,expand,eq_neg_of_add_eq_zero_left (a.car k i).1,anti,neg_mul_neg]
  simp only [show i=l ↔ l=i from eq_comm]
  abel

private theorem reduce (a : Affine.Facts) {b : ℝ} (hb : 0 < b) (M N : Five) (t : ℝ) :
    kernel fieldEvolution (state b) (count M) (count N) t =
    ∑ i, ∑ j, M i j * (N j i * Evolution.phase (gap5 i-gap5 j) t *
      ((occ b (gap5 i):ℂ) - occ b (gap5 j))) := by
  have term (i j k l : Fin 5) :
      state b (pair i j * pair k l - pair k l * pair i j) =
      if j=k then (if i=l then ((occ b (gap5 i):ℂ) - occ b (gap5 j)) else 0) else 0 := by
    rw [bracket a]
    by_cases c : j=k <;> by_cases d : i=l
    · subst j; subst i; simp [expected a hb]
    · subst j; simp [d,expected a hb]
    · subst i; simp [c,Ne.symm c,expected a hb]
    · simp [c,d]
  have move (k l) : fieldEvolution t (pair k l) = Evolution.phase (gap5 l-gap5 k) t • pair k l := by
    have e := spectral_mul (eigen a k) (spectral_star (eigen a l)) t
    rwa [neg_neg,add_comm,← sub_eq_add_neg] at e
  have one (i j) :
      state b (pair i j * fieldEvolution t (count N) - fieldEvolution t (count N) * pair i j) =
      N j i * Evolution.phase (gap5 i-gap5 j) t * ((occ b (gap5 i):ℂ) - occ b (gap5 j)) := by
    simp only [count,map_sum,map_smul,move,Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib,
      smul_smul,smul_mul_assoc,mul_smul_comm,← smul_sub,term,smul_eq_mul]
    simp [mul_ite]
  unfold kernel
  rw [count]
  simp only [Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib,smul_mul_assoc,
    mul_smul_comm,← smul_sub,map_sum,map_smul,smul_eq_mul,one]

def amplitude (b : ℝ) := (17/18:ℝ) * (occ b (3/2) - occ b (5/2))

private theorem response (a : Affine.Facts) (g : Gauge.Facts) {b : ℝ} (hb : 0 < b)
    {z} (hz : Gauge.unitPoint z) (t : ℝ) :
    Complex.I * kernel fieldEvolution (state b)
      (count (Gauge.P z)) (count (1-Gauge.P z)) t = ((amplitude b * Real.sin t:ℝ):ℂ) := by
  let P := Gauge.P z
  let C := Connection.comm W P
  let d : ℂ := (occ b (3/2) : ℂ) - occ b (5/2)
  let r := fun i j => P i j * ((1-P) j i * Evolution.phase (gap5 i-gap5 j) t *
    ((occ b (gap5 i):ℂ) - occ b (gap5 j)))
  have skew : Cᴴ = -C := by
    have w : Wᴴ = W := by simp [Gauge.W]
    simp [C,Connection.comm,P,w,(g.spectrum hz).hermitian]
  have bands (i : Fin 5) : (gap5 i=5/2 ∧ Gauge.w i=0) ∨ (gap5 i=3/2 ∧ Gauge.w i=1) := by
    fin_cases i <;> norm_num [gap5,Gauge.w]
  have one (i j : Fin 5) :
      Complex.I * (r i j + r j i) = 2*d*(Real.sin t:ℂ) * (Cᴴ i j * C j i) := by
    rw [skew]
    by_cases e : i=j
    · subst j
      simp [r,C,Connection.comm,g.split.1,Matrix.diagonal_mul,Matrix.mul_diagonal,mul_comm]
    rcases bands i with ⟨u,v⟩|⟨u,v⟩ <;> rcases bands j with ⟨m,n⟩|⟨m,n⟩ <;>
      simp only [r,C,Connection.comm,g.split.1,Matrix.diagonal_mul,Matrix.mul_diagonal,
        Matrix.neg_apply,Matrix.sub_apply,Matrix.one_apply,e,Ne.symm e,ite_false,
        u,v,m,n,d] <;> simp only [Evolution.phase, Complex.exp_ofReal_mul_I] <;> norm_num <;>
      ring_nf <;> simp [Complex.I_sq]
    ring
  have h := congrArg (fun f : Fin 5 → Fin 5 → ℂ => ∑ i, ∑ j, f i j)
    (funext fun i => funext fun j => one i j)
  have sw : (∑ i, ∑ j, r j i) = ∑ i, ∑ j, r i j := Finset.sum_comm
  have tr : (∑ i, ∑ j, Cᴴ i j * C j i) = 17/18 := by
    simpa only [Matrix.trace,Matrix.diag,Matrix.mul_apply] using (g.spectrum hz).response
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, sw, tr] at h
  rw [reduce a hb]
  change Complex.I * (∑ i, ∑ j, r i j) = _
  unfold amplitude
  rw [Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_div,
    Complex.ofReal_ofNat,Complex.ofReal_ofNat]
  unfold d at h
  linear_combination h / 2

structure Facts (p : Profile) : Prop where
  adjoint : ∀ M, star (count M) = count Mᴴ
  half : ∀ {z}, Gauge.unitPoint z →
    Gauge.P z * (1-Gauge.P (-z)) * Gauge.P z =
      Gauge.N z + (8/9:ℂ) • (Gauge.P z-Gauge.N z)
  kernel : ∀ (b : Temp) {z}, Gauge.unitPoint z → ∀ t : ℝ,
    Complex.I * Equilibrium.Heat.kernel p.flow (p.family b)
      (count (Gauge.P z)) (count (1-Gauge.P z)) t = ((amplitude b.val * Real.sin t:ℝ):ℂ)
  pulse : ∀ (b : Temp) {z}, Gauge.unitPoint z →
    0 < amplitude b.val ∧ HasDerivAt (fun s => p.family b
      (Equilibrium.Heat.pulse (count (Gauge.P z)) (p.flow (Real.pi/2) (count (1-Gauge.P z))) s))
      (amplitude b.val : ℂ) 0

theorem facts (a : Affine.Facts) (g : Gauge.Facts) : Facts resolved := by
  refine ⟨?_,?_,fun b _ u t => response a g b.property u t,?_⟩
  · intro M
    simp only [count,star_sum,star_smul,pair,star_mul,star_star,Matrix.conjTranspose_apply]
    exact Finset.sum_comm
  · intro z u
    rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,(g.spectrum u).projection,(g.half u).1,Gauge.atHalf]
    module
  · intro b z u
    constructor
    · apply mul_pos (by norm_num : (0:ℝ) < 17/18) (sub_pos.mpr _)
      exact one_div_lt_one_div_of_lt (by positivity)
        (add_lt_add_right (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left (by norm_num) b.property)) _)
    · have r := response a g b.property u (Real.pi/2)
      rw [Real.sin_pi_div_two,mul_one] at r
      rw [← r]
      exact observed _ _ _

end
end Physics.Response

/-! ## Mass and temperature on the same two lines -/
namespace Physics.Response
noncomputable section
open Matrix Physics.Gauge Equilibrium.Heat
set_option maxHeartbeats 1200000

def neutral (b : ℝ) := (occ b (3/2) + occ b (5/2)) / 2
def charged (b : ℝ) := (occ b (3/2) + 2*occ b (5/2)) / 3

private theorem mean (a : Affine.Facts) (g : Gauge.Facts) (b : Temp) (M : Five) :
    state b.val (count M) = (occ b.val (5/2) : ℂ) * M.trace +
      ((occ b.val (3/2) : ℂ) - occ b.val (5/2)) * (M*W).trace := by
  simp only [count,map_sum,map_smul,Physics.Response.expected a b.property,smul_eq_mul,mul_ite,mul_zero,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true,g.split.1]
  norm_num [trace,diag,Matrix.mul_diagonal,Fin.sum_univ_succ,gap5,w]
  ring

private theorem lines (a : Affine.Facts) (g : Gauge.Facts) (b : Temp) {z} (h : unitPoint z) :
    state b.val (count (N z)) = (neutral b.val : ℂ) ∧
    state b.val (count (P z - N z)) = (charged b.val : ℂ) := by
  have v := g.spectrum h
  obtain ⟨G,hG,_,_,p,_⟩ := v.adapted
  have u : G * Gᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp (mem_specialUnitaryGroup_iff.mp hG).1
  have tp : (P z).trace = 2 := by
    have e := congrArg Matrix.trace p
    rw [Matrix.mul_assoc,trace_mul_comm,Matrix.mul_assoc,u,Matrix.mul_one,g.split.1] at e
    norm_num [trace,diag,Fin.sum_univ_succ,w] at e ⊢
    exact e
  have tr : (R z).trace = 5 := by
    rw [R,trace_mul_comm,v.evaluation,trace_sub,trace_smul,smul_eq_mul]
    have e : (line z).trace = 1 := h
    rw [e]
    norm_num
  have tw : (R z*W).trace = 2 := by
    rw [W,← Matrix.mul_assoc,trace_mul_comm,← Matrix.mul_assoc,v.reconstruct,Physics.Gauge.right]
    norm_num
  have tpw : (P z*W).trace = 5/6 := by
    rw [v.recover,trace_sub,trace_smul,trace_smul,smul_eq_mul,smul_eq_mul,
      trace_mul_comm (P z * W),← Matrix.mul_assoc,v.projection,tp] at tr
    linear_combination -tr / 6
  have n : N z = (3:ℂ) • P z - R z := by rw [g.recoverR z]; module
  rw [mean a g,mean a g,n]
  simp only [Matrix.sub_mul,Matrix.smul_mul,trace_sub,trace_smul,tp,tpw,tr,tw,
    smul_eq_mul,neutral,charged,Complex.ofReal_div,Complex.ofReal_mul,
    Complex.ofReal_add,Complex.ofReal_ofNat]
  constructor <;> ring

structure Readout (p : Profile) : Prop where
  precision : ∀ {z}, unitPoint z → ∀ b s : ℂ, P z * (b • (s • (1:Five) + (4:ℂ) • (1-W))) * P z =
    (b*(s+2)) • N z + (b*(s+8/3)) • (P z - N z)
  shift : ∀ b s : ℝ, 0 < b → 0 < s → 2 / (3 * (b*(s+8/3) / (b*(s+2)) - 1)) - 2 = s
  means : ∀ b : Temp, ∀ {z}, unitPoint z → p.family b (count (N z)) = (neutral b.val : ℂ) ∧
    p.family b (count (P z - N z)) = (charged b.val : ℂ)
  temperature : StrictAnti neutral ∧ StrictAnti charged
  recover : ∀ b, occ b (3/2) = 4*neutral b - 3*charged b ∧
    occ b (5/2) = 3*charged b - 2*neutral b ∧ amplitude b = 17/3*(neutral b-charged b)

theorem readout (a : Affine.Facts) (g : Gauge.Facts) : Readout resolved := by
  have dec (e : ℝ) (h : 0 < e) : StrictAnti (fun b => occ b e) := by
    intro b c k
    exact one_div_lt_one_div_of_lt (by positivity)
      (add_lt_add_right (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right k h)) _)
  refine ⟨?_,?_,fun b _ h => lines a g b h,⟨?_,?_⟩,?_⟩
  · intro z h b s
    rw [(g.half h).2.2,(g.half h).1]
    module
  · intro b s hb hs
    have e : b*(s+8/3) / (b*(s+2)) - 1 = 2/(3*(s+2)) := by field_simp; ring
    rw [e]
    field_simp
    ring
  · intro b c h
    exact div_lt_div_of_pos_right (add_lt_add (dec (3/2) (by norm_num) h)
      (dec (5/2) (by norm_num) h)) (by norm_num)
  · intro b c h
    exact div_lt_div_of_pos_right (add_lt_add (dec (3/2) (by norm_num) h)
      (mul_lt_mul_of_pos_left (dec (5/2) (by norm_num) h) (by norm_num))) (by norm_num)
  · intro b
    unfold amplitude neutral charged
    exact ⟨by ring,by ring,by ring⟩

end
end Physics.Response

/-! ## Finite occupation response at arbitrary strength and time -/
namespace Physics.Response
noncomputable section
open FieldTheory.Vacuum.WeylOccupation Equilibrium.Heat NormedSpace
open Gauge (Five)
open scoped Matrix Matrix.Norms.Operator
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000

private theorem count_comm (a : Affine.Facts) (M N : Five) :
    count M * count N - count N * count M = count (Connection.comm M N) := by
  have one (i j) : pair i j * count N - count N * pair i j =
      (∑ l, N j l • pair i l) - ∑ k, N k i • pair k j := by
    simp only [count, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
      smul_mul_assoc, mul_smul_comm, ← smul_sub, bracket a]
    simp [smul_sub,smul_ite,Finset.sum_sub_distrib,Finset.sum_ite_irrel]
  rw [show count M = ∑ i, ∑ j, M i j • pair i j from rfl]
  simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
    smul_mul_assoc, mul_smul_comm, ← smul_sub, one]
  simp only [count, Connection.comm, Matrix.sub_apply, Matrix.mul_apply, sub_smul,
    smul_sub, Finset.smul_sum, smul_smul, Finset.sum_smul, Finset.sum_sub_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  · rw [Finset.sum_comm (f := fun i j => ∑ k, (N i k * M k j) • pair i j)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    simp only [mul_comm]

/-- A finite pulse by an occupation projection acts by the same rotation on the five modes. -/
private theorem pulse_count (a : Affine.Facts) (c : Connection.Facts) {P : Five}
    (p : P*P=P) (M : Five) (s : ℝ) :
    Equilibrium.Heat.pulse (count P) (count M) s = count (Connection.orbit P M s) := by
  let L : Five →ₗ[ℂ] FieldAlgebra := {
    toFun := count
    map_add' := by intro X Y; simp [count,add_smul,Finset.sum_add_distrib]
    map_smul' := by intro r X; simp [count,Finset.smul_sum,smul_smul] }
  let B := Complex.I • count P
  let X := fun t => count (Connection.orbit P M t)
  let f := fun t : ℝ => exp (t • (-B)) * X t * exp (t • B)
  have d (t : ℝ) : HasDerivAt f 0 t := by
    have h := (L.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (c.time p M t)
    change HasDerivAt X (L (Complex.I • Connection.comm P (Connection.orbit P M t))) t at h
    rw [map_smul] at h
    change HasDerivAt X (Complex.I • count (Connection.comm P (Connection.orbit P M t))) t at h
    rw [← count_comm a, smul_sub, ← smul_mul_assoc, ← mul_smul_comm] at h
    change HasDerivAt X (B * X t - X t * B) t at h
    have k := ((hasDerivAt_exp_smul_const (-B) t).fun_mul h).fun_mul (hasDerivAt_exp_smul_const' B t)
    simpa only [f,mul_neg,neg_mul,mul_add,mul_assoc,sub_eq_add_neg,neg_add_cancel_left,neg_add_cancel] using k
  have e := is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) 0 s
  have z : X 0 = count M := by simp [X, Connection.orbit, Connection.phase]
  have u : exp (s • B) * exp (s • (-B)) = 1 := by
    have ball (x : FieldAlgebra) : x ∈ Metric.eball 0 (expSeries ℝ FieldAlgebra).radius :=
      (expSeries_radius_eq_top ℝ FieldAlgebra).symm ▸ edist_lt_top _ _
    rw [smul_neg, ← exp_add_of_commute_of_mem_ball (Commute.refl _).neg_right (ball _) (ball _),
      add_neg_cancel, exp_zero]
  simp only [f,zero_smul,exp_zero,z,one_mul,mul_one] at e
  change exp (s • B) * count M * exp (s • (-B)) = X s
  rw [e,← mul_assoc,← mul_assoc,u,one_mul,mul_assoc,u,mul_one]

end
end Physics.Response

namespace Physics.Response
noncomputable section
open FieldTheory.Vacuum FieldTheory.Vacuum.FieldEvolution
open Equilibrium.Heat Physics.Gauge
open scoped Matrix
set_option maxHeartbeats 950000

theorem later (a : Affine.Facts) (g : Gauge.Facts) (M : Five) (t : ℝ) :
    fieldEvolution t (count (1-M)) = count (1-Connection.orbit W M (-t)) := by
  have move (k l) : fieldEvolution t (pair k l) = Evolution.phase (gap5 l-gap5 k) t • pair k l := by
    have e := spectral_mul (eigen a k) (spectral_star (eigen a l)) t
    rwa [neg_neg,add_comm,← sub_eq_add_neg] at e
  have ph (r : ℝ) : Connection.phase W r =
      Matrix.diagonal (fun i => Complex.exp (↑(r * (5/2-gap5 i)) * Complex.I)) := by
    rw [Connection.phase,g.split.1]
    ext i j
    by_cases e : i=j
    · subst j
      fin_cases i <;> norm_num [gap5,w,Matrix.one_apply]
    simp [e]
  simp only [count,map_sum,map_smul,move,smul_smul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Connection.orbit,ph,ph,Matrix.sub_apply,Matrix.sub_apply,Matrix.mul_diagonal,Matrix.diagonal_mul,
    mul_right_comm _ (M i j),← Complex.exp_add,sub_mul]
  have eq : Complex.exp (↑(-t * (5/2-gap5 i)) * Complex.I + ↑(- -t * (5/2-gap5 j)) * Complex.I) =
      Evolution.phase (gap5 j-gap5 i) t := by
    unfold Evolution.phase
    congr 1
    push_cast
    ring
  rw [eq,Matrix.one_apply]
  by_cases u : i=j
  · subst j; simp [Evolution.phase]
  simp [u,mul_comm]
end
end Physics.Response

namespace Physics.Response
noncomputable section
open Matrix Physics.Gauge
set_option maxHeartbeats 320000

private theorem moments (g : Gauge.Facts) {z : Gauge.Pair} (hz : Gauge.unitPoint z) :
    let A := P z * W
    A.trace = 5/6 ∧ (A*A).trace = 13/36 ∧ (A*A*A).trace = 35/216 := by
  let p := P z
  let A := p * W
  let D := A * p
  let d : Fin 5 → ℂ := ![0,0,0,1/3,1/2]
  have v := g.spectrum hz
  obtain ⟨G,hG,_,r,y,_⟩ := v.adapted
  have u : G * Gᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp (mem_specialUnitaryGroup_iff.mp hG).1
  have k : Gᴴ * D * G = diagonal d := by
    have e := r
    rw [v.recover,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.mul_smul,
      Matrix.smul_mul,Matrix.smul_mul,y.trans g.split.1] at e
    change (5:ℂ) • diagonal w - (6:ℂ) • (Gᴴ*D*G) = _ at e
    have a : (5:ℂ) • diagonal w - (6:ℂ) • diagonal d = diagonal ![(0:ℂ),0,0,3,2] := by
      rw [← Matrix.diagonal_smul,← Matrix.diagonal_smul,Matrix.diagonal_sub,Matrix.diagonal_injective.eq_iff]
      funext i
      fin_cases i <;> norm_num [w,d]
    exact smul_right_injective Five (by norm_num : (6:ℂ) ≠ 0) (sub_right_inj.mp (e.trans a.symm))
  have mul (X Y : Five) : Gᴴ * (X*Y) * G = (Gᴴ*X*G) * (Gᴴ*Y*G) := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc G,u,one_mul]
  have tr (X : Five) : X.trace = (Gᴴ * X * G).trace := by
    rw [trace_mul_comm (_*_),← Matrix.mul_assoc,u,one_mul]
  have pa : p*A = A := by unfold A p; rw [← Matrix.mul_assoc,v.projection]
  have e (X : Five) (h : p*X = X) : X.trace = (X*p).trace := by rw [trace_mul_comm X,h]
  have b : p*(A*A) = A*A := by rw [← Matrix.mul_assoc,pa]
  have c : p*(A*A*A) = A*A*A := by rw [← Matrix.mul_assoc,b]
  change A.trace = _ ∧ (A*A).trace = _ ∧ (A*A*A).trace = _
  have b' : D*D = A*A*p := by
    unfold D
    rw [← Matrix.mul_assoc,Matrix.mul_assoc A p A,pa]
  have c' : D*D*D = A*A*A*p := by
    rw [b']
    unfold D
    rw [← Matrix.mul_assoc,Matrix.mul_assoc (A*A) p A,pa]
  rw [e A pa,e _ b,e _ c,← b',← c',tr D,tr (D*D),tr (D*D*D),mul D D,mul (D*D),mul D D,k]
  norm_num [Matrix.diagonal_mul_diagonal,trace_diagonal,d,Fin.sum_univ_succ]

def step (s : ℝ) := Clock.phase s - 1

private theorem phase_step (p : Five) (t : ℝ) :
    Connection.phase p t = 1 + step t • p := by
  unfold Connection.phase step Clock.phase
  rw [sub_smul,one_smul]
  abel

private theorem turn (t : ℝ) :
    step t * step (-t) = -(step t + step (-t)) := by
  have e : Clock.phase t * Clock.phase (-t) = 1 := by
    simp [Clock.phase,← Complex.exp_add]
  unfold step
  linear_combination e

private theorem pulse_trig (t u : ℝ) :
    -(step u * step t + step (-u) * step (-t)) * (17/36) +
      (step u + step (-u)) * (step t + step (-t)) * (43/216) =
      ((17/18*Real.sin u*Real.sin t - 4/27*(1-Real.cos u)*(1-Real.cos t) : ℝ) : ℂ) := by
  simp only [step,Clock.phase,Complex.exp_ofReal_mul_I,Real.sin_neg,Real.cos_neg]
  push_cast
  linear_combination (-17/18 : ℂ)*Complex.sin u*Complex.sin t*Complex.I_sq

private theorem finiteTrace (g : Gauge.Facts) {z : Gauge.Pair} (hz : Gauge.unitPoint z) (t u : ℝ) :
    let X := 1 - Connection.orbit W (P z) (-t)
    let Y := Connection.orbit (P z) X u - X
    Y.trace = 0 ∧ (Y*W).trace =
      ((17/18 * Real.sin u * Real.sin t - 4/27 * (1-Real.cos u) * (1-Real.cos t) : ℝ) : ℂ) := by
  intro X Y
  have p := (g.spectrum hz).projection
  have w : W*W = W := by
    rw [g.split.1,Matrix.diagonal_mul_diagonal,Matrix.diagonal_injective.eq_iff]
    funext i
    fin_cases i <;> norm_num [Gauge.w]
  have inv : Connection.phase (P z) (-u) * Connection.phase (P z) u = 1 := by
    rw [phase_step,phase_step,Matrix.add_mul,Matrix.one_mul,Matrix.mul_add,
      Matrix.mul_one,Matrix.smul_mul,Matrix.mul_smul,p,smul_smul,mul_comm (step (-u)),turn,
      neg_smul,add_smul]
    abel
  constructor
  · unfold Y Connection.orbit
    rw [trace_sub,trace_mul_comm (_*_),← Matrix.mul_assoc,inv,one_mul,sub_self]
  obtain ⟨a,b,c⟩ := moments g hz
  rw [← Matrix.mul_assoc] at b
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc] at c
  have pw : (W * P z * W).trace = 5/6 := by
    rw [trace_mul_comm (_*_),← Matrix.mul_assoc,w,trace_mul_comm,a]
  have pwpw : (W * P z * W * P z * W).trace = 13/36 := by
    rw [trace_mul_comm (_*_),← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,w,
      Matrix.mul_assoc,Matrix.mul_assoc,trace_mul_comm W,← Matrix.mul_assoc,b]
  have pp (Q : Five) : Q * P z * P z = Q * P z := by rw [Matrix.mul_assoc,p]
  have ww (Q : Five) : Q * W * W = Q * W := by rw [Matrix.mul_assoc,w]
  have h : (Y*W).trace =
      step u * (P z * X * W).trace + step (-u) * (X * P z * W).trace +
      (step u * step (-u)) * (P z * X * P z * W).trace := by
    unfold Y Connection.orbit
    simp only [phase_step,Matrix.add_mul,Matrix.mul_add,Matrix.sub_mul,Matrix.one_mul,
      Matrix.mul_one,Matrix.smul_mul,Matrix.mul_smul,trace_add,trace_sub,trace_smul,smul_eq_mul]
    ring
  rw [h,turn,← pulse_trig]
  simp only [X,Connection.orbit,phase_step,neg_neg,Matrix.add_mul,Matrix.mul_add,Matrix.mul_sub,
    Matrix.sub_mul,Matrix.one_mul,Matrix.mul_one,Matrix.smul_mul,Matrix.mul_smul,← Matrix.mul_assoc,
    pp,ww,p,trace_add,trace_sub,trace_smul,smul_eq_mul,a,b,c,pw,pwpw]
  linear_combination -(step u + step (-u)) * (43/216) * turn t

end
end Physics.Response

namespace Physics.Response
noncomputable section
open Physics.Gauge Equilibrium.Heat
open FieldTheory.Vacuum.FieldEvolution
open Real (pi)

def contrast (b : Temp) := occ b.val (3/2) - occ b.val (5/2)

def changeOfMean (p : Profile) (b : Temp) (z : Gauge.Pair) (u t : ℝ) :=
  let X := p.flow t (count (1-P z))
  p.family b (pulse (count (P z)) X u) - p.family b X

structure PulseFacts (p : Profile) : Prop where
  exact : ∀ (b : Temp) {z}, unitPoint z → ∀ u t : ℝ, changeOfMean p b z u t =
    (↑(contrast b * (17/18*Real.sin u*Real.sin t - 4/27*(1-Real.cos u)*(1-Real.cos t))) : ℂ)
  readings : ∀ (b : Temp) {z}, unitPoint z →
    0 < contrast b ∧
    changeOfMean p b z (pi/2) (pi/2) = 43 * (contrast b : ℂ)/54 ∧
    changeOfMean p b z (-(pi/2)) (pi/2) = -59 * (contrast b : ℂ)/54 ∧
    changeOfMean p b z pi pi = -32 * (contrast b : ℂ)/54
  /-- The two quarter-turn measurements determine the unordered squared principal cosines. -/
  inverse : ∀ (b : Temp) {z}, unitPoint z → ∀ r s : ℝ,
    let A := 2 * (r*(1-r) + s*(1-s))
    let B := 2 * (r*(1-r)*(1-2*r) + s*(1-s)*(1-2*s))
    (changeOfMean p b z (pi/2) (pi/2) = (↑(contrast b * (A-B)) : ℂ) ∧
     changeOfMean p b z (-(pi/2)) (pi/2) = (↑(contrast b * (-A-B)) : ℂ)) ↔
      (r = 1/3 ∧ s = 1/2) ∨ (r = 1/2 ∧ s = 1/3)

theorem pulseFacts (a : Affine.Facts) (g : Gauge.Facts) (c : Connection.Facts) :
    PulseFacts resolved := by
  have calcMean (b : Temp) {z} (h : unitPoint z) (u t : ℝ) : changeOfMean resolved b z u t =
      (↑(contrast b * (17/18*Real.sin u*Real.sin t - 4/27*(1-Real.cos u)*(1-Real.cos t))) : ℂ) := by
    let X := 1 - Connection.orbit W (P z) (-t)
    change state b.val (pulse _ (fieldEvolution t _) _) - state b.val (fieldEvolution t _) = _
    rw [later a g,pulse_count a c (g.spectrum h).projection]
    have sub (Y : Five) : count Y - count X = count (Y-X) := by
      simp only [count, Matrix.sub_apply, sub_smul,Finset.sum_sub_distrib]
    rw [← map_sub,sub,mean a g]
    obtain ⟨tr,tw⟩ := finiteTrace g h t u
    rw [tr,tw,mul_zero,zero_add,Complex.ofReal_mul,contrast,Complex.ofReal_sub (occ _ _) (occ _ _)]
  have pos (b : Temp) : 0 < contrast b := by
    apply sub_pos.mpr
    exact one_div_lt_one_div_of_lt (by positivity)
      (add_lt_add_right (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left (by norm_num) b.property)) _)
  refine ⟨fun b _ h u t => calcMean b h u t,?_,?_⟩
  · intro b z h
    refine ⟨pos b,?_⟩
    rw [calcMean b h,calcMean b h,calcMean b h]
    refine ⟨?_,?_,?_⟩ <;> push_cast <;> norm_num <;> ring
  intro b z h r s A B
  rw [calcMean b h,calcMean b h]
  simp only [Real.sin_neg,Real.cos_neg,Real.sin_pi_div_two,Real.cos_pi_div_two,
    Complex.ofReal_inj,mul_right_inj' (pos b).ne']
  constructor
  · rintro ⟨p,q⟩
    have a : A = 17/18 := by linarith
    have c : B = 4/27 := by linarith
    have u : r+s = 5/6 := by
      have e : (r+s-5/6)*(2*(r+s-13/12)^2+7/8) = 0 := by
        unfold A at a
        unfold B at c
        linear_combination -3*(r+s-1)*a - c
      exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right (by positivity))
    have f : (r-1/3)*(r-1/2) = 0 := by
      unfold A at a
      rw [show s = 5/6-r by linarith] at a
      linarith
    rcases mul_eq_zero.mp f with k|k
    · exact .inl ⟨sub_eq_zero.mp k,by linarith⟩
    · exact .inr ⟨sub_eq_zero.mp k,by linarith⟩
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> norm_num [A,B]
end
end Physics.Response

namespace Physics.Response
noncomputable section
open Physics.Gauge Equilibrium.Heat
open Real (pi)
def Prediction (p : Profile) : Prop := ∀ (b : Temp) {z}, unitPoint z →
    changeOfMean p b z pi pi =
      -(32/9:ℂ) * (p.family b (count (N z)) - p.family b (count (P z - N z)))

theorem prediction {p : Profile} (r : Readout p) (f : PulseFacts p) : Prediction p := by
  intro b z h
  obtain ⟨n,c⟩ := r.means b h
  rw [(f.readings b h).2.2.2,n,c,contrast,neutral,charged]
  push_cast
  ring
end
end Physics.Response
