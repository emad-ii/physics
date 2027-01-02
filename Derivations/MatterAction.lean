module

public import Derivations.MatterChart

@[expose] public section

/-! # The action on all 81 matter coordinates

At each clock level, the five vector coordinates transform by U and
the dual coordinates by inverse transpose. The fourth exterior power uses
signed four-row minors and the second exterior power uses the upper
triangle of an alternating matrix. Two coordinates are fixed.
-/

namespace Physics.MatterAction
noncomputable section
open Matrix ThermalGauge Pairing Gauge
open scoped Matrix
set_option maxHeartbeats 900000

def alternating (x : Edge → ℂ) : Five := Matrix.of fun i j =>
  if p : i < j then x ⟨(i,j),p⟩ else if q : j < i then -x ⟨(j,i),q⟩ else 0

def upper (X : Five) (a : Edge) := X a.val.1 a.val.2

private theorem recover (x : Edge → ℂ) : upper (alternating x) = x := by
  funext a
  simp [upper,alternating,a.property]

private theorem skew_alt (x : Edge → ℂ) : (alternating x)ᵀ = -alternating x := by
  ext i j
  rcases lt_trichotomy i j with h|rfl|h
  · simp [alternating,h,h.not_gt]
  · simp [alternating]
  · simp [alternating,h,h.not_gt]

private theorem whole {X : Five} (s : Xᵀ = -X) : alternating (upper X) = X := by
  ext i j
  have a : X j i = -X i j := congrFun (congrFun s i) j
  rcases lt_trichotomy i j with h|rfl|h
  · simp [alternating,upper,h]
  · simp [alternating]
    linear_combination -a/2
  · simp [alternating,upper,h,h.not_gt,a]

def wedge (U : Five) (x : Edge → ℂ) := upper (U * alternating x * Uᵀ)

private theorem lift_wedge (U : Five) (x : Edge → ℂ) :
    alternating (wedge U x) = U * alternating x * Uᵀ := by
  apply whole
  rw [transpose_mul,transpose_mul,transpose_transpose,skew_alt,neg_mul,mul_neg,Matrix.mul_assoc]

private theorem wedge_mul (U V : Five) (x : Edge → ℂ) :
    wedge (U * V) x = wedge U (wedge V x) := by
  calc
    _ = upper (U * (V * alternating x * Vᵀ) * Uᵀ) := by
      simp only [wedge,transpose_mul,Matrix.mul_assoc]
    _ = _ := by rw [← lift_wedge]; rfl

private theorem wedge_add (U : Five) (x y : Edge → ℂ) :
    wedge U (x+y) = wedge U x + wedge U y := by
  have e : alternating (x+y) = alternating x + alternating y := by
    ext a b
    simp only [alternating,of_apply,Pi.add_apply,Matrix.add_apply]
    split_ifs <;> simp [add_comm]
  funext a
  simp only [wedge,upper,e,Matrix.mul_add,Matrix.add_mul,Matrix.add_apply,Pi.add_apply]

private theorem wedge_smul (U : Five) (c : ℂ) (x : Edge → ℂ) :
    wedge U (c • x) = c • wedge U x := by
  have e : alternating (c • x) = c • alternating x := by
    ext a b
    simp only [alternating,of_apply,Pi.smul_apply,Matrix.smul_apply]
    split_ifs <;> simp
  funext a
  simp only [wedge,upper,e,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_apply,Pi.smul_apply]

def contragredient : U 5 →* Five where
  toFun u := (u⁻¹).valᵀ
  map_one' := by rw [inv_one]; exact transpose_one
  map_mul' u v := by rw [_root_.mul_inv_rev]; exact transpose_mul (v⁻¹).val (u⁻¹).val

/-- Exterior degree four in the basis of oriented complements. -/
def cofactors : U 5 →* Five where
  toFun u := u.val.adjugateᵀ
  map_one' := by change (1 : Five).adjugateᵀ = 1; simp
  map_mul' u v := by
    change (u.val * v.val).adjugateᵀ = u.val.adjugateᵀ * v.val.adjugateᵀ
    rw [adjugate_mul_distrib,transpose_mul]

theorem minors (u : U 5) (a b : Index) :
    cofactors u a b =
      (-1) ^ (a.val + b.val) * (u.val.submatrix a.succAbove b.succAbove).det :=
  by
    change u.val.adjugate b a = _
    rw [adjugate_fin_succ_eq_det_submatrix (n := 4)]

theorem complementary (u : U 5) : cofactors u = u.val.det • contragredient u := by
  have inv : u.val * (u⁻¹).val = 1 := congrArg Subtype.val (mul_inv_cancel u)
  change u.val.adjugateᵀ = u.val.det • (u⁻¹).valᵀ
  rw [← transpose_smul]
  apply congrArg Matrix.transpose
  calc
    _ = u.val.adjugate * (u.val * (u⁻¹).val) := by rw [inv,mul_one]
    _ = _ := by rw [← Matrix.mul_assoc,adjugate_mul,Matrix.smul_mul,Matrix.one_mul]

def act (u : U 5) (x : Vector) : Vector
  | (k,.inl a) => (u.val *ᵥ (x ∘ vector k)) a
  | (k,.inr (.inl a)) => (contragredient u *ᵥ (x ∘ dual k)) a
  | (k,.inr (.inr (.inl a))) => (cofactors u *ᵥ (x ∘ fourth k)) a
  | (k,.inr (.inr (.inr (.inl p)))) => wedge u.val (x ∘ second k) p
  | (k,.inr (.inr (.inr (.inr b)))) => x (k,.inr (.inr (.inr (.inr b))))

theorem act_add (u : U 5) (x y : Vector) : act u (x+y) = act u x + act u y := by
  have restrict {A : Type} (t : A → Site) : (x+y) ∘ t = (x ∘ t) + (y ∘ t) := rfl
  funext ⟨k,r⟩
  rcases r with a|a|a|p|b <;>
    simp only [act,Pi.add_apply,restrict,Matrix.mulVec_add,wedge_add]

theorem act_smul (u : U 5) (c : ℂ) (x : Vector) : act u (c • x) = c • act u x := by
  have restrict {A : Type} (t : A → Site) : (c • x) ∘ t = c • (x ∘ t) := rfl
  funext ⟨k,r⟩
  rcases r with a|a|a|p|b <;>
    simp only [act,Pi.smul_apply,restrict,Matrix.mulVec_smul,wedge_smul]

theorem act_one (x : Vector) : act 1 x = x := by
  funext ⟨k,r⟩
  rcases r with a|a|a|p|b <;> simp [act,wedge,recover,dual,vector,fourth,second]

theorem act_mul (u v : U 5) (x : Vector) :
    act (u*v) x = act u (act v x) := by
  have uv : (u*v).val = u.val*v.val := rfl
  funext ⟨k,r⟩
  rcases r with a|a|a|p|b
  · change ((u*v).val *ᵥ (x ∘ vector k)) a = (u.val *ᵥ v.val *ᵥ (x ∘ vector k)) a
    rw [uv,mulVec_mulVec]
  · change (contragredient (u*v) *ᵥ (x ∘ dual k)) a =
      (contragredient u *ᵥ contragredient v *ᵥ (x ∘ dual k)) a
    rw [map_mul,mulVec_mulVec]
  · change (cofactors (u*v) *ᵥ (x ∘ fourth k)) a =
      (cofactors u *ᵥ cofactors v *ᵥ (x ∘ fourth k)) a
    rw [map_mul,mulVec_mulVec]
  · exact congrFun (wedge_mul u.val v.val (x ∘ second k)) p
  · rfl

def representation : U 5 →* Module.End ℂ Vector where
  toFun u := { toFun := act u, map_add' := act_add u, map_smul' := act_smul u }
  map_one' := LinearMap.ext act_one
  map_mul' u v := LinearMap.ext (act_mul u v)

/-- The two copies linked by the contraction transform by the same
dual action, with one additional determinant on the fourth exterior power. -/
theorem graph_stable (u : U 5) :
    (∀ x, Graph x → Graph (act u x)) ↔ u.val.det = 1 := by
  constructor
  · intro p
    let x : Vector
      | (2, .inr (.inl _)) => 1
      | (0, .inr (.inr (.inl _))) => 1
      | _ => 0
    have hx : Graph x := ⟨fun k _ => by fin_cases k <;> rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
    let y := contragredient u *ᵥ (1 : Index → ℂ)
    have e : u.val.det • y = (1 : ℂ) • y := by
      rw [one_smul]
      change u.val.det • (contragredient u *ᵥ (1 : Index → ℂ)) = _
      rw [← Matrix.smul_mulVec,← complementary]
      exact funext (p x hx).2.2.2
    have nz : y ≠ 0 := by
      intro h
      have t := congrArg (fun z => contragredient u⁻¹ *ᵥ z) h
      change contragredient u⁻¹ *ᵥ contragredient u *ᵥ (1 : Index → ℂ) =
        contragredient u⁻¹ *ᵥ 0 at t
      rw [mulVec_mulVec,← map_mul,inv_mul_cancel,map_one,one_mulVec,mulVec_zero] at t
      exact one_ne_zero t
    exact (smul_left_inj nz).mp e
  · rintro h x ⟨v,d,f,e⟩
    have v0 (k : Fin 3) : x ∘ vector k = 0 := funext (v k)
    have d0 : x ∘ dual 1 = 0 := funext d
    have f0 : x ∘ fourth 1 = 0 := funext f
    have paired : x ∘ fourth 0 = x ∘ dual 2 := funext e
    refine ⟨fun k a => ?_,fun a => ?_,fun a => ?_,fun a => ?_⟩
    · change (u.val *ᵥ (x ∘ vector k)) a = 0
      rw [v0,mulVec_zero]; rfl
    · change (contragredient u *ᵥ (x ∘ dual 1)) a = 0
      rw [d0,mulVec_zero]; rfl
    · change (cofactors u *ᵥ (x ∘ fourth 1)) a = 0
      rw [f0,mulVec_zero]; rfl
    · change (cofactors u *ᵥ (x ∘ fourth 0)) a =
        (contragredient u *ᵥ (x ∘ dual 2)) a
      rw [paired,complementary,h,one_smul]

variable {i j : Fin 3}

def Chart.action (d : Chart i j) : U 5 →* Module.End ℂ Matter where
  toFun u := d.encode.symm.toLinearMap.comp ((representation u).comp d.encode.toLinearMap)
  map_one' := by
    apply LinearMap.ext
    intro f
    change d.encode.symm (representation 1 (d.encode f)) = f
    simp
  map_mul' u v := by
    apply LinearMap.ext
    intro f
    change d.encode.symm (representation (u*v) (d.encode f)) =
      d.encode.symm (representation u (d.encode (d.encode.symm (representation v (d.encode f)))))
    rw [map_mul,d.encode.apply_symm_apply]
    rfl

def Preserves (i j : Fin 3) (T : Module.End ℂ Matter) : Prop :=
  ∀ f, orderedForm i j *ᵥ f = 0 → orderedForm i j *ᵥ T f = 0

theorem Chart.intertwines (d : Chart i j) (u : U 5) (f : Matter) :
    d.encode (d.action u f) = act u (d.encode f) :=
  d.encode.apply_symm_apply _

theorem Chart.stabilizer (d : Chart i j) (h : i ≠ j) (u : U 5) :
    Preserves i j (d.action u) ↔ u.val.det = 1 := by
  rw [← graph_stable]
  unfold Preserves
  simp only [d.graph h,d.intertwines]
  constructor
  · intro p x
    obtain ⟨f,rfl⟩ := d.encode.surjective x
    exact p f
  · exact fun p f => p (d.encode f)

end
end Physics.MatterAction
