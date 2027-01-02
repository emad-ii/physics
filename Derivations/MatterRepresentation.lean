module

public import Derivations.MatterPairing

@[expose] public section

/-! # The thermal group on the signed kernel

The diagonal action uses the occupation normalization. A traceless
generator gives the original phases at twice the angle. Preservation
of the signed contraction together with the thermal correlation
identifies the group on the five modes.
-/

namespace Physics.MatterAction
noncomputable section
open Matrix ThermalGauge Pairing DeterminantOne OccupationKernel
open scoped Matrix
variable {i j : Fin 3}

def nullSpace (i j : Fin 3) : Submodule ℂ Matter :=
  LinearMap.ker (Matrix.toLin' (orderedForm i j))

theorem Chart.invariant (d : Chart i j) (h : i ≠ j) (x : S32) :
    ∀ f ∈ nullSpace i j, d.action (embed x.val) f ∈ nullSpace i j :=
  (d.stabilizer h _).mpr ((determinant x.val).trans ((mem_S32 x.val).mp x.property))

def Chart.onKernel (d : Chart i j) (h : i ≠ j) : S32 →* Module.End ℂ (nullSpace i j) where
  toFun x := (d.action (embed x.val)).restrict (d.invariant h x)
  map_one' := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    change d.action (embed 1) f.val = f.val
    simp
  map_mul' x y := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    change d.action (embed (x.val*y.val)) f.val =
      d.action (embed x.val) (d.action (embed y.val) f.val)
    rw [map_mul,map_mul,Module.End.mul_apply]

/-- The unconstrained dual copy detects the whole matrix. -/
theorem faithful {u v : U 5} (e : ∀ x, Graph x → act u x = act v x) : u = v := by
  have c : contragredient u = contragredient v := by
    apply Matrix.mulVec_injective
    funext w a
    let x : Vector
      | (0,.inr (.inl r)) => w r
      | _ => 0
    have hx : Graph x :=
      ⟨fun k _ => by fin_cases k <;> rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
    exact congrFun (e x hx) (dual 0 a)
  exact inv_injective (Subtype.ext (Matrix.transpose_injective c))

theorem Chart.faithful (d : Chart i j) (h : i ≠ j) :
    Function.Injective (d.onKernel h) := by
  intro p q e
  apply Subtype.ext
  apply embed_injective
  apply MatterAction.faithful
  intro x hx
  obtain ⟨f,rfl⟩ := d.encode.surjective x
  have hf : f ∈ nullSpace i j := (d.graph h f).mpr hx
  have eq : d.action (embed p.val) f = d.action (embed q.val) f :=
    congrArg (fun T : Module.End ℂ (nullSpace i j) => (T ⟨f,hf⟩).val) e
  rw [← d.intertwines, ← d.intertwines, eq]

open Complex (I)

private theorem dual_turn (m : Index → ℝ) :
    contragredient (turn m) = diagonal fun k => Complex.exp (-(m k * I)) := by
  change ((turn m).valᴴ)ᵀ = _
  rw [Matrix.conjTranspose_transpose]
  ext a b
  by_cases e : a = b
  · subst b
    simp [turn,← Complex.exp_conj]
  · simp [turn,e]

private theorem unit_charge (m : Index → ℝ) (a : Index) : charge m (unit a) = m a := by
  simp [charge,unit,Pi.single_apply]

theorem act_diagonal (m : Index → ℝ) (x : Vector) (s : Site) :
    act (turn m) x s = Complex.exp (charge m (weight s) * I) * x s := by
  rcases s with ⟨k,a|a|a|p|b⟩
  · simp [act,turn,weight,unit_charge,vector,mulVec_diagonal]
  · have q : charge m (-unit a) = -m a := by
      rw [← unit_charge m a]
      simp [charge]
    simp [act,dual_turn,weight,q,dual,mulVec_diagonal]
  · have q : charge m (1 - unit a) = (∑ k, m k) - m a := by
      rw [← unit_charge m a]
      simp [charge,mul_sub,Finset.sum_sub_distrib]
    simp only [act,complementary,Matrix.smul_mulVec,Pi.smul_apply,smul_eq_mul,dual_turn,
      weight,q,fourth,turn_det,mulVec_diagonal,Function.comp_apply]
    rw [Complex.ofReal_sub,sub_mul,sub_eq_add_neg,Complex.exp_add,mul_assoc]
  · have q : charge m (unit p.val.1 + unit p.val.2) = m p.val.1 + m p.val.2 := by
      rw [← unit_charge m p.val.1,← unit_charge m p.val.2]
      simp [charge,mul_add,Finset.sum_add_distrib]
    simp [act,turn,weight,q,second,wedge,upper,diagonal_transpose,diagonal_mul,
      mul_diagonal,alternating,p.property,add_mul,Complex.exp_add]
    ring
  · simp [act,weight,charge]

theorem Chart.diagonal (d : Chart i j) (m : Index → ℝ) (f : Matter) (a : Addr) :
    d.action (turn m) f a =
      Complex.exp (charge m (occupation (KernelSymmetry.weights i j a)) * I) * f a := by
  have e := congrFun (d.intertwines (turn m) f) (d.place a)
  rw [act_diagonal,d.weigh] at e
  simp only [Chart.encode,LinearEquiv.coe_mk,LinearMap.coe_mk,AddHom.coe_mk,
    d.place.symm_apply_apply,Pi.mul_apply] at e
  have nz : alignment i j a ≠ 0 := by
    have e := d.square a
    rintro h
    simp [h] at e
  exact mul_left_cancel₀ nz (e.trans (mul_left_comm _ _ _))

theorem Chart.original (d : Chart i j) (m : Index → ℝ) (t : ∑ k, m k = 0) (f : Matter) :
    d.action (turn ((2 : ℝ) • m)) f = KernelSymmetry.phases i j m * f := by
  funext a
  rw [d.diagonal,Pi.mul_apply,KernelSymmetry.phases]
  have rawEq : raw (d.place a) = KernelSymmetry.weights i j a := congrArg Prod.snd (d.labels a)
  rw [← rawEq,normalize]
  suffices e : charge m (raw (d.place a)) = charge ((2 : ℝ) • m) (weight (d.place a)) by rw [e]
  generalize d.place a = s
  let z : ℤ := 2 * weight s 0 - raw s 0
  have step (k : Index) : raw s k = 2 * weight s k - z := by
    simp only [z,raw]
    omega
  simp only [charge,step,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Pi.smul_apply,smul_eq_mul,
    mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,t,zero_mul,sub_zero]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The original phases and the action have the same stabilizer. -/
theorem Chart.direction (d : Chart i j) (h : i ≠ j) (m : Index → ℝ) :
    (∀ t : ℝ, Preserves i j (d.action (turn (t • m)))) ↔ Matches i j m := by
  simp only [d.stabilizer h,← KernelSymmetry.diagonal h]
  rw [KernelSymmetry.direction h, cancellation h]

universe u v

theorem fromSolution {L : Type u} {G : Type v} {S : Foundation.Root.Consequence L G}
    {y : (ℝ → Trial) × AllScales} (r : Comparison.run S y) (H : ℝ) (b : Equilibrium.Heat.Temp)
    (h : i ≠ j) (u : U 5) :
    let C := correlation (y.2.2 H) b
    u ∈ stabilizer C ∧ Isometry i j ((chart h).action u) ↔ ∃! p : S32, embed p.val = u := by
  let d := chart h
  intro C
  have k : u ∈ stabilizer C ∧ Isometry i j (d.action u) ↔ u ∈ special C := by
    rw [d.isometry h,d.stabilizer h,special,Subgroup.mem_inf,MonoidHom.mem_ker,det_val]
  rw [k]
  obtain ⟨e,a⟩ := (ThermalGauge.fromSolution r H b).determinantOne
  constructor
  · intro hu
    obtain ⟨p,q⟩ := e.surjective ⟨u,hu⟩
    have ep := (a p).symm.trans (congrArg Subtype.val q)
    exact ⟨p,ep,fun t eq => Subtype.ext (embed_injective (eq.trans ep.symm))⟩
  · rintro ⟨p,rfl,_⟩
    rw [← a p]
    exact (e p).property

end
end Physics.MatterAction
