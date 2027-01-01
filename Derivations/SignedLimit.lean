module

public import Derivations.ClockProjection
import Batteries.Tactic.OpenPrivate
import all Derivations.Dirac

@[expose] public section

/-! A product limit of the even and odd parts of one free phase. The finite measurement uses the two
opposite charge columns of the evolved signed map. -/
open private Physics.Dirac.eigen Physics.Dirac.split from Derivations.Dirac
namespace Physics.SignedLimit
noncomputable section
open FieldTheory.Vacuum.Evolution
open Complex (I)
open Filter Topology
set_option maxHeartbeats 1600000

def even (z : ℂ) := (z + star z) / 2
def odd (z : ℂ) := (z - star z) / 2

def weight (e : ℝ) (u : ℝ) :=
  even (phase 1 u) + odd (phase 1 u) * (e:ℂ)

private theorem scalar_limit (g : ℝ → ℂ) (g₀ : g 0 = 1) {d : ℂ}
    (dg : HasDerivAt g d 0) (t : ℝ) :
    Tendsto (fun n : ℕ => (g (t/n))^n) atTop (𝓝 (Complex.exp ((t:ℂ)*d))) := by
  have f : HasDerivAt (fun s : ℝ => g (t*s)) (t • d) 0 := by
    have D : HasDerivAt g d (t*0) := by simpa
    simpa using! D.scomp 0 ((hasDerivAt_id' (0:ℝ)).const_mul t)
  have h := f.tendsto_slope_zero_right.comp
    (tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have L : Tendsto (fun n : ℕ => (n:ℂ)*(g (t/n)-1)) atTop (𝓝 ((t:ℂ)*d)) := by
    simpa [Function.comp_def,Complex.real_smul,g₀,div_eq_mul_inv] using h
  simpa using Complex.tendsto_one_add_pow_exp_of_tendsto (g := fun n => g (t/n)-1) L

theorem weight_limit (e t : ℝ) :
    Tendsto (fun n : ℕ => weight e (t/n)^n) atTop (𝓝 (phase e t)) := by
  have val : weight e 0 = 1 := by norm_num [weight,even,odd,phase_zero]
  have d := Coherence.rate 1 0
  have dc : HasDerivAt (fun s => star (phase 1 s)) (star (-(↑(1:ℝ):ℂ) * I * phase 1 0)) 0 :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 d
  have f : HasDerivAt (weight e) (-(e:ℂ)*I) 0 := by
    convert ((d.add dc).div_const 2).add (((d.sub dc).div_const 2).mul_const (e:ℂ)) using 1
    · rfl
    simp [phase_zero]
    ring
  rw [phase,show (↑(-(t*e)):ℂ) * I = t * (-(e:ℂ)*I) by push_cast; ring]
  exact scalar_limit _ val f t

section
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

def transfer (K : V →ₗ[ℂ] V) (z : ℂ) (w : V) :=
  even z • w + odd z • K w

theorem eigen_limit {K : V →ₗ[ℂ] V} {w : V} {e : ℝ} (eig : K w = (e:ℂ) • w) (t : ℝ) :
    Tendsto (fun n : ℕ => (transfer K (phase 1 (t/n)))^[n] w) atTop
      (𝓝 (phase e t • w)) := by
  have a (s : ℝ) (n : ℕ) : (transfer K (phase 1 s))^[n] w = weight e s ^ n • w := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply',ih,transfer,map_smul,eig,pow_succ,weight]
      module
  simp only [a]
  exact (weight_limit e t).smul tendsto_const_nhds

/-- Both energy signs for arbitrary data on any eigenspace of the square. -/
theorem limit {K : V →ₗ[ℂ] V} {w : V} {e : ℝ} (ne : e ≠ 0)
    (sq : K (K w) = (e:ℂ)^2 • w) (t : ℝ) :
    Tendsto (fun n : ℕ => (transfer K (phase 1 (t/n)))^[n] w) atTop
      (𝓝 (Dirac.evolve K e t w)) := by
  have a := eigen_limit (Physics.Dirac.eigen ne sq) t
  have b := eigen_limit (Physics.Dirac.eigen (B:=K) (x:=w) (neg_ne_zero.mpr ne)
    (by rw [Complex.ofReal_neg,neg_sq]; exact sq)) t
  have add (z : ℂ) (n : ℕ) (x y : V) :
      (transfer K z)^[n] (x+y) = (transfer K z)^[n] x + (transfer K z)^[n] y := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply',Function.iterate_succ_apply']
      simp only [transfer,map_add]
      module
  refine (a.add b).congr' (Eventually.of_forall fun n => ?_)
  rw [← add,Physics.Dirac.split]

end

open SignedMass DoubletMap Coherence Foundation.Root
open scoped Matrix Kronecker
abbrev In := Pairing.Input × Fin 2
abbrev Out := Pairing.Output × Fin 2
abbrev Space := (In → ℂ) × (Out → ℂ)

/-- Orient the second column by its opposite charge, then take the odd part of the two
doublet measurements. -/
def oriented (A : V) (w : Gauge.Pair) (p : ℂ) : DoubletMap.Map :=
  (2:ℂ)⁻¹ • ((insert A (p • w) - insert A (star p • w)) *
    ((1:F) ⊗ₖ Matrix.diagonal ![(1:ℂ),-1]))

theorem odd_map (A : V) (w : Gauge.Pair) (p : ℂ) :
    oriented A w p = odd p • insert A w := by
  have col : (Matrix.diagonal ![p,star p] - Matrix.diagonal ![star p,star (star p)]) *
      Matrix.diagonal ![(1:ℂ),-1] = (p-star p) • (1:Gauge.Two) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have sub (x y : Gauge.Two) : (1:F) ⊗ₖ (x-y) = (1:F) ⊗ₖ x - (1:F) ⊗ₖ y := by
    ext i j
    simp [Matrix.kroneckerMap_apply,mul_sub]
  rw [oriented,DoubletMap.phase,DoubletMap.phase,← Matrix.mul_sub,← sub,
      Matrix.mul_assoc,← Matrix.mul_kronecker_mul,Matrix.one_mul,col,Matrix.kronecker_smul,
      Matrix.one_kronecker_one,Matrix.mul_smul,Matrix.mul_one,smul_smul,odd]
  module

def generator (Y : DoubletMap.Map) : Space →ₗ[ℂ] Space where
  toFun v := (v.1 + Yᴴ *ᵥ v.2, Y *ᵥ v.1 - v.2)
  map_add' u v := by
    simp only [Prod.fst_add,Prod.snd_add,Matrix.mulVec_add,Prod.mk_add_mk]
    exact Prod.ext (add_add_add_comm _ _ _ _) (add_sub_add_comm _ _ _ _ )
  map_smul' a u := by
    simp [Matrix.mulVec_smul,smul_add,smul_sub]

theorem signed (A : V) (w : Gauge.Pair) (p : ℂ) (v : Space) :
    transfer (generator (insert A w)) p v =
    (p • v.1 - (oriented A w p)ᴴ *ᵥ v.2, oriented A w p *ᵥ v.1 + star p • v.2) := by
  rw [odd_map,Matrix.conjTranspose_smul,Matrix.smul_mulVec,Matrix.smul_mulVec]
  have k : star (odd p) = -odd p := by simp [odd,star_div₀]; ring
  rw [k]
  apply Prod.ext <;> simp only [transfer,generator,LinearMap.coe_mk,AddHom.coe_mk,
    Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,even,odd] <;> module

end
end Physics.SignedLimit
