module

public import Derivations.CrossChecks

@[expose] public section

/-! Read the complex coefficient only after the two-mode operator evolves.
The sign of the quadrature is retained. The rotating doublet and its
signed map use the same time as the field automorphism. -/
namespace Physics.Coherence
noncomputable section
open Foundation.Root FieldTheory.Vacuum FieldTheory.Vacuum.WeylBasis
open FieldTheory.Vacuum.WeylOccupation FieldTheory.Vacuum.FieldEvolution
open Evolution RotatedTransport Equilibrium.Heat
open Gauge (Pair unitPoint)
open SignedMass DoubletMap
open scoped Matrix Kronecker
open Complex (I)
set_option maxHeartbeats 1100000
universe u v
variable {L : Type u} {G : Type v} {S : Consequence L G} {y : (ℝ → Trial) × AllScales}
    {i j : Mode}

def Reads (z : AllScales) (h : ℝ) (i j : Mode) (p : ℝ → ℂ) :=
  ∀ t, (z.2 h).flow t (hop i j) = p t • hop i j

theorem unique (r : Entailment.run S y) (h : ℝ) (ne : i ≠ j) (p : ℝ → ℂ) :
    Reads y.2 h i j p ↔ p = Evolution.phase (delta i j) := by
  have nz : hop i j ≠ 0 := by
    intro z
    have e : hop j i = 0 := by simpa [hop,star_mul] using congrArg star z
    exact distinct ne (by simp [contrast,z,e])
  have a : Reads y.2 h i j (Evolution.phase (delta i j)) := by
    intro t
    rw [((determination.entailment S).complete y |>.mp r).2]
    change fieldEvolution t (hop i j) = _
    rw [hop,spectral_mul (spectral_star (lower_spectrum i)) (lower_spectrum j) t,
      show -gap i + gap j = delta i j by unfold RotatedTransport.delta; ring]
  exact ⟨fun e => funext fun t => (smul_left_inj nz).mp ((e t).symm.trans (a t)),by rintro rfl; exact a⟩

theorem available (r : Entailment.run S y) (h : ℝ) :
    ∃ i j : Mode, delta i j = 1 ∧ ∃! p, Reads y.2 h i j p := by
  obtain ⟨i,j,d,_⟩ := CrossChecks.clock r h
  rw [BeatMass.visible_eq] at d
  have ne : i ≠ j := by rintro rfl; simp [RotatedTransport.delta] at d
  exact ⟨i,j,d,_,(unique r h ne _).mpr rfl,fun p => (unique r h ne p).mp⟩

def rotate (p : ℝ → ℂ) (w : Pair) (t : ℝ) := p t • w

theorem rate (d t : ℝ) :
    HasDerivAt (Evolution.phase d) ((-(d:ℂ)*I)*Evolution.phase d t) t := by
  simpa using mode_derivative d t 1

theorem jets (d t : ℝ) (w : Pair) :
    let f := rotate (Evolution.phase d) w
    HasDerivAt f ((-(d:ℂ)*I) • f t) t ∧
    HasDerivAt (fun s => (-(d:ℂ)*I) • f s) ((-(d:ℂ)^2) • f t) t := by
  intro f
  have a : HasDerivAt f ((-(d:ℂ)*I) • f t) t := by
    simpa only [f,rotate,smul_smul] using! (rate d t).smul_const w
  refine ⟨a,?_⟩
  have e : (-(d:ℂ)*I)*(-(d:ℂ)*I) = -(d:ℂ)^2 := by
    rw [mul_mul_mul_comm,Complex.I_mul_I]; ring
  simpa only [smul_smul,e] using! a.const_smul (-(d:ℂ)*I)

theorem size (d t : ℝ) (w : Pair) :
    Higgs.size (rotate (Evolution.phase d) w t) = Higgs.size w := by
  simp [rotate,Higgs.size,Complex.normSq_eq_norm_sq,norm_phase]

/-- The spin Laplacian and the measured beat determine precisely which
orbits satisfy the cubic equation. Neither the radius nor the gap is supplied. -/
theorem balance (r : Entailment.run S y) {h : ℝ} (ne : i ≠ j)
    {p : ℝ → ℂ} (read : Reads y.2 h i j p) (w : Pair) (t : ℝ) :
    let d := delta i j
    let f := rotate p w
    HasDerivAt f ((-(d:ℂ)*I) • f t) t ∧
    HasDerivAt (fun s => (-(d:ℂ)*I) • f s) ((-(d:ℂ)^2) • f t) t ∧
    (Higgs.balance BeforeProjection.energy (f t) ((-(d:ℂ)^2) • f t) ↔
      w = 0 ∨ Higgs.size w = d^2 + 1/4) := by
  rw [(unique r h ne p).mp read]
  intro d f
  refine ⟨(jets d t w).1,(jets d t w).2,?_⟩
  have nz : Evolution.phase d t ≠ 0 := Complex.exp_ne_zero _
  rw [DoubletFlow.balance,show Higgs.size (f t) = _ from size d t w,
    ← Complex.coe_smul,← add_smul,smul_eq_zero]
  have e : -(d:ℂ)^2 + ↑(Higgs.size w - 1 / 4) = 0 ↔ Higgs.size w = d^2 + 1/4 := by
    rw [neg_add_eq_zero,← Complex.ofReal_pow,Complex.ofReal_inj]
    constructor <;> intro h <;> linarith
  rw [e,or_comm,show f t = 0 ↔ w = 0 by exact smul_eq_zero.trans (or_iff_right nz)]

/-- The two columns continue to rotate in opposite senses while every
equal-time Gram entry remains fixed. -/
theorem columns (r : Entailment.run S y) {h : ℝ} (ne : i ≠ j)
    {p : ℝ → ℂ} (read : Reads y.2 h i j p) {l k : Fin 3} (lk : l ≠ k) (w : Pair) (t : ℝ) :
    let A := paired l k 2
    let Y := fun s => insert A (rotate p w s)
    Y t = insert A w * ((1:F) ⊗ₖ Matrix.diagonal ![p t,star (p t)]) ∧
    (Y t)ᴴ * Y t = (2*(Higgs.size w:ℂ)) • (1:Square) ∧
    ∀ a b, ((insert A EightPulse.origin)ᴴ * Y t) (a,b) (a,0) / 2 = p t * w b := by
  have g := DoubletMap.actual r h lk
  intro A Y
  refine ⟨DoubletMap.phase _ _ _,?_,fun a b => DoubletMap.recover g _ b a⟩
  unfold Y A
  rw [DoubletMap.diagonal g,(unique r h ne p).mp read,size]

end
end Physics.Coherence
