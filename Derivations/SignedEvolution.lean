module

public import Derivations.SignedLimit

@[expose] public section

/-! The signed transfer on the entire rectangular packet. No frequency
argument enters the finite observation. Its two spectral scales follow
from the calibrated Gram and the orthogonal output complement. -/
namespace Physics.SignedLimit
noncomputable section
open Foundation.Root Coherence SignedMass
open DoubletMap (insert Square)
open FieldTheory.Vacuum.Evolution (phase)
open FieldTheory.Vacuum.WeylBasis (Mode)
open RotatedTransport (delta)
open Filter Topology
open scoped Matrix
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000

def packet (Y : DoubletMap.Map) (v : Space) : Space :=
  (v.1, (2:ℂ)⁻¹ • (Y *ᵥ (Yᴴ *ᵥ v.2)))

def evolution (Y : DoubletMap.Map) (v : Space) (t : ℝ) :=
  Dirac.evolve (generator Y) (Real.sqrt 3) t (packet Y v) +
    phase (-1) t • (v - packet Y v)

theorem bands {Y : DoubletMap.Map} (g : Yᴴ * Y = (2:ℂ) • (1:Square)) (v : Space) :
    generator Y (generator Y (packet Y v)) = ((Real.sqrt 3:ℝ):ℂ)^2 • packet Y v ∧
    generator Y (v - packet Y v) = ((-1:ℝ):ℂ) • (v - packet Y v) := by
  have k (w : In → ℂ) : Yᴴ *ᵥ (Y *ᵥ w) = (2:ℂ) • w := by
    rw [Matrix.mulVec_mulVec,g,Matrix.smul_mulVec,Matrix.one_mulVec]
  rw [← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
  push_cast
  constructor <;> apply Prod.ext <;>
    simp only [generator,LinearMap.coe_mk,AddHom.coe_mk,packet,Prod.fst_sub,Prod.snd_sub,
      Prod.smul_fst,Prod.smul_snd,Matrix.mulVec_sub,Matrix.mulVec_add,Matrix.mulVec_smul,
      Matrix.mulVec_zero,sub_self,k] <;> module

theorem packet_limit {Y : DoubletMap.Map} (g : Yᴴ * Y = (2:ℂ) • (1:Square)) (v : Space) :
    evolution Y v 0 = v ∧
    (∀ t, HasDerivAt (evolution Y v) ((-Complex.I) • generator Y (evolution Y v t)) t) ∧
    ∀ t, Tendsto (fun n : ℕ => (transfer (generator Y) (phase 1 (t/n)))^[n] v) atTop
      (𝓝 (evolution Y v t)) := by
  obtain ⟨sq,rest⟩ := bands g v
  have ne : Real.sqrt 3 ≠ 0 := by positivity
  obtain ⟨init,d,_⟩ := Dirac.evolution ne sq
  refine ⟨by rw [evolution,init,FieldTheory.Vacuum.Evolution.phase_zero,one_smul]; abel,?_,?_⟩
  · intro t
    convert (d t).add ((Coherence.rate (-1) t).smul_const (v-packet Y v)) using 1
    · rfl
    rw [evolution,map_add,map_smul,rest]
    push_cast
    module
  intro t
  have add (z : ℂ) (n : ℕ) (x y : Space) :
      (transfer (generator Y) z)^[n] (x+y) = (transfer (generator Y) z)^[n] x +
        (transfer (generator Y) z)^[n] y := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply',Function.iterate_succ_apply']
      simp only [transfer,map_add]
      module
  refine ((limit ne sq t).add (eigen_limit rest t)).congr' (Eventually.of_forall fun n => ?_)
  rw [← add,add_sub_cancel]

universe u v
variable {L : Type u} {G : Type v} {S : Consequence L G} {y : (ℝ → Trial) × AllScales}
  {i j : Mode} {p : ℝ → ℂ} {h : ℝ} {l k : Fin 3} {w : Gauge.Pair}

def finite (A : V) (w : Gauge.Pair) (p : ℝ → ℂ) (t : ℝ) (v : Space) (n : ℕ) :=
  let z := p (t/n)
  let D := oriented A w z
  (fun u : Space => (z • u.1 - Dᴴ *ᵥ u.2, D *ᵥ u.1 + star z • u.2))^[n] v

theorem finite_eq (A : V) (w : Gauge.Pair) (p : ℝ → ℂ) (t : ℝ) (v : Space) (n : ℕ) :
    finite A w p t v n = (transfer (generator (insert A w)) (p (t/n)))^[n] v := by
  rw [finite,funext (signed A w (p (t/n)))]

theorem gram (r : Entailment.run S y) (h : ℝ) (lk : l ≠ k) (unit : Gauge.unitPoint w) :
    let Y := insert (paired l k 2) w
    Yᴴ * Y = (2:ℂ) • (1:Square) :=
  (DoubletFlow.diagonal (DoubletMap.actual r h lk) unit 0).2.1

theorem fromRun (r : Entailment.run S y) (d : delta i j = 1) (read : Reads y.2 h i j p)
    (lk : l ≠ k) (unit : Gauge.unitPoint w) (v : Space) :
    let A := paired l k 2
    let Y := insert A w
    evolution Y v 0 = v ∧
    (∀ t, HasDerivAt (evolution Y v) ((-Complex.I) • generator Y (evolution Y v t)) t) ∧
    ∀ t, Tendsto (finite A w p t v) atTop (𝓝 (evolution Y v t)) := by
  rw [ClockProjection.identify r d read]
  intro A Y
  obtain ⟨a,b,c⟩ := packet_limit (gram r h lk unit) v
  refine ⟨a,b,fun t => ?_⟩
  simp_rw [funext (finite_eq A w (phase 1) t v)]
  exact c t

/-- Every fixed function of the instantaneous free flow returns to its initial value at 4π. The
massive phase at frequency √3 fails this identity. -/
theorem no_direct (r : Entailment.run S y) (h : ℝ) :
    ¬ ∃ F : (FieldTheory.Vacuum.WeylOccupation.FieldAlgebra ≃⋆ₐ[ℂ]
      FieldTheory.Vacuum.WeylOccupation.FieldAlgebra) → ℂ,
      ∀ t, F ((y.2.2 h).flow t) = phase (Real.sqrt 3) t := by
  rintro ⟨F,f⟩
  have c : Consequences y.2 := by
    rw [((determination.entailment S).complete y |>.mp r).2]
    exact determination.{0,0}.direct.physics _ ((determination.{0,0}.direct.answer _).mpr rfl)
  have e := congrArg F (c.period h 0)
  rw [f,f,zero_add,FieldTheory.Vacuum.Evolution.phase_zero,phase] at e
  obtain ⟨m,hm⟩ := Complex.exp_eq_one_iff.mp e
  have q : (m:ℝ) = -2*Real.sqrt 3 := by
    apply Complex.ofReal_injective
    apply mul_right_cancel₀ (show (2:ℂ) * Real.pi * Complex.I ≠ 0 by
      exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
    rw [Complex.ofReal_intCast,← hm]
    push_cast
    ring
  have lo : (-4:ℝ) < m := by
    rw [q]; nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),Real.sqrt_nonneg 3]
  have hi : (m:ℝ) < -3 := by
    rw [q]; nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),Real.sqrt_nonneg 3]
  have u : (-4:ℤ) < m := by exact_mod_cast lo
  have v : m < (-3:ℤ) := by exact_mod_cast hi
  omega

end
end Physics.SignedLimit
