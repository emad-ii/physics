module

public import Reflection.Quotient

@[expose] public section

/-! # Static identification and generator obstruction

The basis is indexed by i,j as in EightBridge. The generator comparison
concerns constant intertwiners on the input block. -/
namespace Return.Quotient
noncomputable section
open Physics Physics.Pairing Physics.EightMaxwell
open scoped Matrix
set_option maxHeartbeats 1900000
set_option maxRecDepth 4000

def labels {i j : Fin 3} (h : i ≠ j) : Fin 3 ≃ Fin 3 :=
  Equiv.ofBijective _ (determination.{0,0}.mixed.spare i j h)

def arrange (g : Fin 3 ≃ Fin 3) : (I₀ × I₀) ≃ₗ[ℂ] (Into × Out) where
  toFun v := (Matrix.of fun a f => v.1 (g.symm f,a),Matrix.of fun f a => v.2 (g.symm f,a))
  invFun w := (fun u => w.1 u.2 (g u.1),fun u => w.2 (g u.1) u.2)
  left_inv v := by ext u <;> simp
  right_inv w := by ext p q <;> simp
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl

abbrev Part (i j : Fin 3) := X ⧸ radical (EightBridge.coupling i j)

def blocks {i j : Fin 3} (h : i ≠ j) : Part i j ≃ₗ[ℂ] (Into × Out) :=
  (iso (gram h)).trans (arrange (labels h))

theorem read_blocks {i j : Fin 3} (h : i ≠ j) (x : X) (k : Fin 3) (a : Fin 5) :
    (blocks h (Submodule.Quotient.mk x)).1 a (EightBridge.slot i j k) = x (.inl (k,a)) ∧
    (blocks h (Submodule.Quotient.mk x)).2 (EightBridge.slot i j k) a =
      ((EightBridge.coupling i j)ᵀ *ᵥ (x ∘ Sum.inr)) (k,a) := by
  rw [blocks,LinearEquiv.trans_apply,iso_mk]
  change (x ∘ Sum.inl) ((labels h).symm (labels h k),a) = _ ∧
    ((EightBridge.coupling i j)ᵀ *ᵥ (x ∘ Sum.inr)) ((labels h).symm (labels h k),a) = _
  rw [Equiv.symm_apply_apply]
  exact ⟨rfl,rfl⟩

/-- Once the signed coupling fixes the quotient coordinates, the
measurement records determine a unique linear equivalence. -/
theorem maxwell {i j : Fin 3} (h : i ≠ j) :
    ∃! e : EightMaxwell.Vector ≃ₗ[ℂ] (Visible × Part i j),
    ∀ Z v w, records (EightCurrent.assemble (blocksOf (v,blocks h w))) (decode 0 Z) ↔
        (v,w) = e Z := by
  obtain ⟨f,hf⟩ := determination.{0,0}.transport.split
  let t := (LinearEquiv.refl ℂ Visible).prodCongr (blocks h)
  let e := f.trans t.symm
  have p (Z v w) : records (EightCurrent.assemble (blocksOf (v,blocks h w))) (decode 0 Z) ↔
      (v,w) = e Z := by
    rw [hf]
    change t (v,w) = f Z ↔ (v,w) = t.symm (f Z)
    exact t.eq_symm_apply.symm
  refine ⟨e,p,?_⟩
  intro g hg
  apply LinearEquiv.ext
  intro Z
  exact (p Z (g Z).1 (g Z).2).mp ((hg Z (g Z).1 (g Z).2).mpr rfl)

/-- For i ≠ j, the skew matrix of `EightBridge.coupling i j` equals the matrix `skew (1-P)` of the
neutral pairing after one permutation of the 81 addresses and one sign at each address, applied to
both rows and columns. -/
theorem same_pairing {i j : Fin 3} (h : i ≠ j) :
    ∃ (p : Addr ≃ Addr) (s : Addr → ℂ), (∀ u, s u^2 = 1) ∧
      ∀ u v, skewBlock (EightBridge.coupling i j) u v =
        s u * skew (1-P) (p u) (p v) * s v := by
  obtain ⟨d,t,b⟩ := determination.{0,0}.signedContraction i j h
  let p : Input → Input := fun u => (u.1,EightBridge.address u.1 u.2)
  have hp : Function.Bijective p := by
    apply _root_.Finite.injective_iff_bijective.mp
    unfold Function.Injective p
    decide +kernel
  let g := Equiv.sumCongr (Equiv.ofBijective p hp) (Equiv.refl Output)
  let v : Input → ℂ := fun u => d (.inl (p u)) * (EightBridge.clockSign i j u.1 u.2 : ℂ)
  let w : Output → ℂ := fun a => d (.inr a)
  have cross (a : Output) (u : Input) :
      EightBridge.coupling i j a u = w a * extended (1-P) a (p u) * v u := by
    have eq := (determination.{0,0}.mixed.incoming i j h u.1 u.2).1
    simp only [EightBridge.coupling,eq,b,skew,Matrix.fromBlocks_apply₂₁,w,v,p,mul_assoc]
  refine ⟨g,Sum.elim v w,?_,?_⟩
  · rintro (u|a)
    · have s : ∀ x y k a, EightBridge.clockSign x y k a ^ 2 = 1 := by decide +kernel
      simp only [Sum.elim_inl,v,mul_pow,t,one_mul,← Int.cast_pow,s,Int.cast_one]
    · exact t _
  · rintro (u|a) (z|b')
    · change (0 : ℂ) = v u * 0 * v z
      simp
    · change -EightBridge.coupling i j b' u = v u * (-extended (1-P) b' (p u)) * w b'
      rw [cross]
      ring
    · exact cross a z
    · change (0 : ℂ) = w a * 0 * w b'
      simp

def mixedRate (u : Input) : ℂ := (TwoClocks.K (EightBridge.mixed u.1 u.2) : ℂ)
def inputRate (r : Fin 21 → ℝ) (u : Input) : ℂ :=
  Transfer.generator r (.inl u) (.inl u)

/-- No nonzero constant matrix intertwines these two generators. -/
theorem fixed_clock (r : Fin 21 → ℝ) (B : Matrix Input Input ℂ)
    (eq : Matrix.diagonal (inputRate r) * B = B * Matrix.diagonal mixedRate) : B = 0 := by
  ext u v
  have e := congrFun (congrFun eq u) v
  rw [Matrix.diagonal_mul,Matrix.mul_diagonal] at e
  have diff : inputRate r u ≠ mixedRate v := by
    have p := (determination.{0,0}.mixed.readings v.1 v.2).2.2.2.1
    unfold inputRate mixedRate
    rw [p]
    rcases u with ⟨a,b⟩
    fin_cases a <;> split <;> norm_num [Transfer.generator,Pairing.K]
  exact (mul_eq_zero.mp (show (inputRate r u - mixedRate v) * B u v = 0 by
    rw [sub_mul,e,mul_comm,sub_self])).resolve_left (sub_ne_zero.mpr diff)

#print axioms maxwell
#print axioms same_pairing
#print axioms fixed_clock
end
end Return.Quotient
