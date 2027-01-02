module

public import Limits.OneCorrelation
public import Limits.BellRun

@[expose] public section

/- Identify the spectral statistic directly from the planes of any solution.
The eight spinors are the functions used for the actual current readings. -/
namespace Physics.CurrentPurity
noncomputable section
open EightCurrent Matrix
open scoped ComplexOrder
open EventPairs (Signal)
open Complex (I)
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 140000

open FieldTheory.Vacuum FieldTheory.Vacuum.ConcreteWeyl Single Equilibrium.Heat
open Foundation.Root
universe u v

theorem present (j : Fin 8) : Affine.eight j ≠ 0 := by
  intro hj
  have inj := EventPairs.complete.mp
    ((EventPairs.four 0 EventPairs.axes).mpr EventPairs.independent)
  have q : EventPairs.field (EventPairs.atTime 0 EventPairs.axes) (Pi.single j 1) =
      EventPairs.field (EventPairs.atTime 0 EventPairs.axes) 0 := by
    funext k
    rw [EventPairs.field, EventPairs.field,Matrix.mulVec_zero,Matrix.mulVec_single_one]
    funext i
    simp [EventPairs.atTime,waves,hj]
  have h := congrFun (inj q) j
  simp at h

abbrev Spectrum := Fin 8 → ℝ

def reads (z : AllScales) (h : ℝ) (ω : Spectrum) :=
  ∀ j, PlaneRead.generator (z.1 h).planes (Affine.eight j) = (ω j:ℂ) • Affine.eight j

theorem frequency_iff {z : AllScales} (d : Derived z) (h : ℝ) (ω : Spectrum) :
    reads z h ω ↔ ω = frequency := by
  constructor
  · intro g
    funext j
    have r := g j
    rw [d.base.spin,determination.{0,0}.eightCurrent.eigen] at r
    exact Complex.ofReal_injective ((smul_left_injective ℂ (present j)) r.symm)
  · rintro rfl j
    rw [d.base.spin,determination.{0,0}.eightCurrent.eigen]

def value (ω : Spectrum) (M : Eight) : ℝ := ∑ j, |ω j| * (M j j).re

structure Recovery (z : AllScales) : Prop where
  pair : ∀ h, ∃! ω : Spectrum, reads z h ω
  least : ∀ h ω, reads z h ω → ∀ w : Signal, ∀ M : Eight,
    M.PosSemidef → Same M (outer w) → (value ω M ≤ value ω (outer w) ↔ M = outer w)
  correlation : ∀ h ω, reads z h ω → ∀ (t : ℝ) (x : EventPairs.Site) (M N : Eight),
    Same M N → scalar t x M - scalar t x N = -2 * (value ω M - value ω N)

theorem recovered {z : AllScales} (d : Derived z) : Recovery z where
  pair h := ⟨frequency,(frequency_iff d h _).mpr rfl,fun _ e => (frequency_iff d h _).mp e⟩
  least h ω e := by
    obtain rfl := (frequency_iff d h ω).mp e
    exact fun _ _ p r => minimum _ p r
  correlation h ω e := by
    obtain rfl := (frequency_iff d h ω).mp e
    exact fun _ _ _ _ h => change_scalar _ _ h

theorem from_inference {L : Type u} {G : Type v} (S : Consequence L G) :
    S.MU ↔ ∃! y, Comparison.run S y ∧ Derived y.2 ∧ ModeBell.Predictions y.2 ∧ Recovery y.2 := by
  rw [ModeBell.from_inference]
  apply existsUnique_congr
  intro y
  exact and_congr_right fun _ => and_congr_right fun d =>
    (and_iff_left (recovered d)).symm

end
end Physics.CurrentPurity
