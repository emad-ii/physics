module

public import Derivations.BeatMass
public import Derivations.StaticCylinder
import Batteries.Tactic.OpenPrivate
import all Physics.Cascade.EightCurrent

@[expose] public section

/-! Charge, frequency and the gravitational source in the rotating family.
Rotation is performed on the two polynomial spinors themselves. Evaluation
and the Dirac action then agree with those at the transported event. -/
open private Physics.EightCurrent.chart_onto from Physics.Cascade.EightCurrent

namespace Physics.RotatedPair
noncomputable section
open Gauge FieldTheory.Vacuum FieldTheory.Vacuum.Geometry ConcreteWeyl
open SpinOrbit SpinProjection
open Physics.Affine (atPoint)
open Complex (I)
open scoped Matrix

def mode (v : Pair) : Spinor := v 0 • up + v 1 • down
def point (v : Pair) (x : FrameBoost.S) := rotate (Affine.chart x.val) v

theorem evaluated (a : Affine.Facts) (v : Pair) (x : FrameBoost.S) :
    dirac (mode v) = (3/2:ℂ) • mode v ∧ atPoint x (mode v) = point v x := by
  obtain ⟨p,q,e,f⟩ := branches a x
  constructor
  · rw [mode,map_add,map_smul,map_smul,p,q]
    module
  rw [mode,map_add,map_smul,map_smul,e,f]
  rfl

def weylAt (v : Pair) (q : ℂ) (ψ : ℝ → Spinor) (t : ℝ) (x : FrameBoost.S) :=
  let M := I • Affine.triplet (potential (point v x))
  HasDerivAt (fun s => atPoint x (ψ s))
    ((-I) • (atPoint x (dirac (ψ t)) - q • (M *ᵥ atPoint x (ψ t)))) t

def pairCurrent (v : Pair) (x : FrameBoost.S) (ω t : ℝ) :=
  line (atPoint x (wave (mode v) ω t)) - line (atPoint x (wave (mode (Affine.mate v)) ω t))

def Solves (v : Pair) (x : FrameBoost.S) (u q : ℂ) (ω t : ℝ) : Prop :=
  SpinOrbit.Equation v (Affine.chart x.val) u ∧
  q • pairCurrent v x ω t = EightCurrent.observe (generator v) u (Affine.chart x.val) ∧
  weylAt v q (wave (mode v) ω) t x ∧ weylAt v (-q) (wave (mode (Affine.mate v)) ω) t x

private theorem move {v : Pair} {x p : FrameBoost.S} (e : Affine.chart p.val = point v x)
    {f g : Spinor} (j : atPoint x f = atPoint p g)
    (d : dirac f = (3/2:ℂ) • f) (h : dirac g = (3/2:ℂ) • g) (q : ℂ) (ω t : ℝ) :
    weylAt v q (wave f ω) t x ↔ weyl q (wave g ω) t p := by
  simp only [weylAt,weyl,response,wave,map_smul,d,h,j,e]

open Foundation.Root
universe u v
variable {L : Type u} {G : Type v} {S : Consequence L G}
    {y : (ℝ → Trial) × AllScales}

theorem fromRun (r : Entailment.run S y) {v : Pair} (hv : unitPoint v) (x : FrameBoost.S)
    {u : ℂ} (hu : u * star u = 1) (q : ℂ) (ω t : ℝ) :
    Solves v x u q ω t ↔ q = 1 ∧ ω = BeatMass.visible := by
  have c : Consequences y.2 := by
    rw [((determination.entailment S).complete y |>.mp r).2]
    exact determination.{0,0}.direct.physics _ ((determination.{0,0}.direct.answer _).mpr rfl)
  have a := c.affine
  obtain ⟨p,e⟩ := Physics.EightCurrent.chart_onto (point v x) (unit (a.unit x) hv)
  obtain ⟨d,h,j,k⟩ := branches a p
  obtain ⟨du,ju⟩ := evaluated a v x
  obtain ⟨dd,jd⟩ := evaluated a (Affine.mate v) x
  have eq : atPoint x (mode v) = atPoint p up := by rw [ju,j,e]
  have em : atPoint x (mode (Affine.mate v)) = atPoint p down := by
    rw [jd,k,e,point,point,SpinOrbit.partner]
  have cur : pairCurrent v x ω t = current p ω t := by
    simp only [pairCurrent,current,wave,map_smul,eq,em]
  have obs : EightCurrent.observe (generator v) u (Affine.chart x.val) =
      MaxCurrent.lifted Y (Affine.chart p.val) := by
    rw [lifted determination.{u,v}.events c.gauge hv (a.unit x) hu,
      compressed c.gauge (a.unit p),e]
    rfl
  have mx := ((SpinOrbit.fromRun r x).1 v hv).2.2.1 u hu
  rw [Solves,cur,obs,coefficient a c.gauge,move e eq du d,move e em dd h,BeatMass.visible_eq]
  obtain ⟨plus,minus⟩ := frequencies a p ω t
  constructor
  · rintro ⟨_,rfl,b,_⟩
    exact ⟨rfl,plus.mp b⟩
  rintro ⟨rfl,f⟩
  exact ⟨mx,rfl,plus.mpr f,minus.mpr f⟩

/-- A single eight-mode coefficient from two complementary embeddings of the five modes carries the
entire cylinder response. The stress is covariant in the moment convention and mixed in the coframe
equation. -/
theorem source (r : Entailment.run S y) {v : Pair} (hv : unitPoint v)
    (p : FieldTheory.Cartan.FieldVacuum.Point) (t : ℝ) (x : FrameBoost.S) :
    let M := (1/8:ℂ) • (generator v + generator (Affine.mate v))
    let G := Gravity.einsteinTensor StaticCylinder.patch (Real.sqrt (1/2)) p
    EventMoments.ReadsAt M t x (fun i j => if i = 0 then -G i j else G i j) := by
  have c : Consequences y.2 := by
    rw [((determination.entailment S).complete y |>.mp r).2]
    exact determination.{0,0}.direct.physics _ ((determination.{0,0}.direct.answer _).mpr rfl)
  intro M G
  have eq : M = EightCurrent.K ((-1/4:ℂ) • 1) := by
    rw [show M = _ from congrArg ((1/8:ℂ) • ·) (opposite c.gauge hv)]
    change (1/8:ℂ) • EightCurrent.invisibleMap _ = EightCurrent.invisibleMap _
    rw [← map_smul,smul_smul]
    norm_num
  rw [eq]
  have val : (fun i j => if i = 0 then -G i j else G i j) =
      fun i j => ∑ k, Stress.magneticForm (B (StaticCylinder.spinor p) k) i j := by
    funext i j
    simp only [G,StaticCylinder.realized,StaticCylinder.total]
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [SpinOrbit.stress,Stress.magneticForm,Finset.sum_neg_distrib]
  rw [val]
  exact RotationTests.total c.affine determination.{u,v}.eightCurrent (StaticCylinder.unit p) t x

end
end Physics.RotatedPair
