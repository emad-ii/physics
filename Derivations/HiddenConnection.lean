module

public import Derivations.HiddenTransport
import Batteries.Tactic.OpenPrivate
import all Derivations.CurvatureJet
import all Derivations.PatchConnection

@[expose] public section

/-! Transport the nine coordinates hidden from the currents along a frame axis using the given
connection. Field times and observer rapidity are separate variables. -/
open private Physics.CurvatureJet.algebraic_adjust Physics.CurvatureJet.ricci_adjust
  Physics.CurvatureJet.stationary from Derivations.CurvatureJet
open private Physics.PatchConnection.ofPatch from Derivations.PatchConnection

namespace Physics.HiddenConnection
noncomputable section
open EightCurrent TraceResponse HiddenTransport Single
open FieldTheory.Cartan FieldTheory.Cartan.Contractions FieldTheory.Cartan.FieldVacuum
open scoped Matrix
set_option maxHeartbeats 3400000

/-- Rotations and boosts in the original three complex coordinates. -/
def W (G : Tensor) : Three := fun i j =>
  (Stress.spatial G i j : ℂ) - Complex.I * Stress.cross (Stress.flow G) i j

def act (G T : Tensor) : Tensor := fun a b =>
  ∑ m, sign m * (G a m * T m b + G b m * T a m)

private theorem action {G T : Tensor} (sk : ∀ i j, G i j = -G j i)
    (s : ∀ i j, T i j = T j i) (t : T 1 1 + T 2 2 + T 3 3 = T 0 0) :
    Stress.encode (act G T) = W G * Stress.encode T + Stress.encode T * (W G)ᴴ := by
  have z (i : Idx) : G i i = 0 := by linarith [sk i i]
  ext i j
  all_goals
    fin_cases i <;> fin_cases j <;>
      norm_num [Stress.encode,W,Stress.cross,Stress.flow,Stress.spatial,act,
        Matrix.mul_apply,Fin.sum_univ_three,Fin.sum_univ_four,sign,z,← t,
        sk 1 0,sk 2 0,sk 3 0,sk 2 1,sk 3 1,sk 3 2,
        s 1 0,s 2 0,s 3 0,s 2 1,s 3 1,s 3 2,Complex.div_re,Complex.div_im,
        Complex.normSq_apply] <;> ring_nf <;> simp only [Complex.I_sq] <;> ring

private theorem trace_act {G T : Tensor} (sk : ∀ i j, G i j = -G j i) :
    tr (act G T) = 0 := by
  have z (i : Idx) : G i i = 0 := by linarith [sk i i]
  norm_num [tr,act,sign,Fin.sum_univ_four,z,sk 1 0,sk 2 0,sk 3 0,sk 2 1,sk 3 1,sk 3 2]
  ring

theorem rotation {G : Tensor} (sk : ∀ i j, G i j = -G j i) {R : Curvature} (r : Algebraic R) :
    block (Physics.CurvatureJet.adjust R G) = W G * block R + block R * (W G)ᴴ := by
  let T := NullData.remove (curvatureRicci R)
  have e : curvatureRicci (Physics.CurvatureJet.adjust R G) = act G T := by
    funext a b
    rw [Physics.CurvatureJet.ricci_adjust R sk]
    have z := Physics.CurvatureJet.stationary (tr (curvatureRicci R)/4) sk a b
    unfold act T NullData.remove
    rw [← sub_zero (∑ m, _),← z,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro m _
    ring
  have u : NullData.remove (act G T) = act G T := by
    funext i j
    rw [NullData.remove,trace_act sk,zero_div,zero_mul,sub_zero]
  have d := determination.{0,0}.eightCurrent
  obtain ⟨s,t⟩ := Stress.necessary d (MatterDuality.inverse d r).2.1
  rw [encoded (Physics.CurvatureJet.algebraic_adjust r G),e,u,encoded r]
  exact action sk s t

def readMap := NullData.read.comp invisibleMap

private theorem faithful : Function.Injective readMap := NullData.bijective.1

private theorem back (R : Curvature) : readMap (block R) = MatterDuality.data R := by
  obtain ⟨D,h⟩ := NullData.bijective.2 (MatterDuality.data R)
  unfold block
  rw [← h]
  change readMap (NullData.decode (NullData.read (K D))) = readMap D
  rw [NullData.inverse]

def linear (i j : Fin 3) : Curvature →ₗ[ℝ] ℂ where
  toFun R := block R i j
  map_add' R S := by
    have u : block (R+S) = block R + block S := by
      apply faithful
      rw [map_add,back,back,back]
      funext a
      simp only [MatterDuality.data,NullData.flux,curvatureRicci,Pi.add_apply,
        mul_add,Finset.sum_add_distrib,Complex.ofReal_add]
    rw [u]; rfl
  map_smul' c R := by
    have u : block (c • R) = (c : ℂ) • block R := by
      apply faithful
      rw [map_smul,back,back]
      funext a
      simp only [MatterDuality.data,NullData.flux,curvatureRicci,Pi.smul_apply,
        smul_eq_mul,mul_left_comm _ c,← Finset.mul_sum,Complex.ofReal_mul]
    rw [u]
    exact Complex.real_smul.symm


/-- Differentiate the same matrix-valued measurement at neighbouring events. -/
def rate (E : Frame) (Γ : Connection) (x : Point) (e : Idx) : Three :=
  Matrix.of fun i j =>
    fderiv ℝ (fun y => block (curvature E Γ y) i j) x (axis E e x)

def covariant (E : Frame) (Γ : Connection) (x : Point) (e : Idx) : Three :=
  let D := block (curvature E Γ x)
  let L := W (Γ x e)
  rate E Γ x e - (L * D + D * Lᴴ)

theorem derivative {v : Patch} (g : regular v) (l : Set.EqOn v.Γ (levi v.E) v.U)
    {x : Point} (hx : x ∈ v.U)
    (d : ∀ a b i j, DifferentiableAt ℝ (fun y => curvature v.E v.Γ y a b i j) x)
    (e : Idx) : covariant v.E v.Γ x e = block (CurvatureJet.jet v.E v.Γ x e) := by
  let R := curvature v.E v.Γ
  let V := axis v.E e x
  have diff : DifferentiableAt ℝ R x :=
    differentiableAt_pi.mpr fun a => differentiableAt_pi.mpr fun b =>
      differentiableAt_pi.mpr fun i => differentiableAt_pi.mpr fun j => d a b i j
  have z (a b i j : Idx) : fderiv ℝ (fun y => R y a b i j) x V = fderiv ℝ R x V a b i j := by
    have da := differentiableAt_pi.mp diff a
    have db := differentiableAt_pi.mp da b
    have di := differentiableAt_pi.mp db i
    rw [fderiv_apply di j,fderiv_apply db i,fderiv_apply da b,fderiv_apply diff a]
    rfl
  have j : CurvatureJet.jet v.E v.Γ x e =
      fderiv ℝ R x V - Physics.CurvatureJet.adjust (R x) (v.Γ x e) := by
    funext a b i j
    exact congrArg (· - _) (z a b i j)
  have u := rotation (g.2.2.1 x hx e) (Physics.PatchConnection.ofPatch g l hx)
  unfold covariant
  dsimp only
  rw [← u,j]
  ext i k
  let c := (linear i k).toContinuousLinearMap
  change fderiv ℝ (c ∘ R) x V - c (Physics.CurvatureJet.adjust (R x) (v.Γ x e)) =
    c (fderiv ℝ R x V - _)
  rw [map_sub,fderiv_comp x c.differentiableAt diff,c.fderiv]
  rfl

end
end Physics.HiddenConnection
