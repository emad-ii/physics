module

public import Derivations.TidalScan
public import Derivations.TidalSample
import Batteries.Tactic.OpenPrivate
import all Derivations.MatterDuality
import all Derivations.PatchConnection

@[expose] public section

/-! Ten Ricci measurements and ten tidal measurements determine the full curvature at any one
nonzero rapidity. For local solutions of Einstein’s vacuum equations at the same scale, the ten
tidal measurements suffice. -/
open private Physics.MatterDuality.symm from Derivations.MatterDuality
open private Physics.PatchConnection.ofPatch from Derivations.PatchConnection

namespace Physics.TidalObservers
noncomputable section
open FieldTheory.Cartan FieldTheory.Cartan.Contractions FieldTheory.Cartan.FieldVacuum
open TidalScan TidalSample TraceResponse
open NullData (direction)
open Real (sinh cosh)
open scoped Matrix
set_option maxHeartbeats 1800000

-- Direction indices 0, 2 and 4 are the positive axes.
def pack (R : Curvature) (B : Fin 9 → Idx → Idx → ℝ) : Values :=
  ![scan R (direction 0) 0 1 1, scan R (direction 0) 0 1 2, scan R (direction 0) 0 1 3,
    scan R (direction 0) 0 2 2, scan R (direction 0) 0 2 3,
    B 0 2 2, B 0 2 3, B 2 3 3, B 2 3 1, B 4 1 1]

def infinitesimal (R : Curvature) : Values :=
  pack R fun a i j => deriv (fun t => scan R (direction a) t i j) 0

def differences (R : Curvature) (s : ℝ) : Values :=
  pack R fun a i j => (scan R (direction a) s i j - scan R (direction a) (-s) i j) /
    (2*sinh s*cosh s)

def finite (R : Curvature) (s : ℝ) : Values :=
  pack R fun a i j => scan R (direction a) s i j

theorem derivatives (R : Curvature) : infinitesimal R = sample R := by
  have d (a : Fin 9) (i j : Idx) : deriv (fun t => scan R (direction a) t i j) 0 =
      ObserverData.oddPart (slot R i j) (direction a) :=
    (ObserverData.derivatives _ _).1
  unfold infinitesimal pack
  simp only [d]
  simp only [scan,ObserverData.rest]
  funext i
  fin_cases i <;> norm_num [sample,TidalSample.slope,slot,ObserverData.oddPart,direction,Fin.sum_univ_three]

/-- Opposite boosts give the derivative exactly at any nonzero rapidity. -/
theorem central (R : Curvature) {s : ℝ} (hs : s ≠ 0) : differences R s = sample R := by
  have z := Real.sinh_ne_zero.mpr hs
  have c := Real.cosh_pos s
  have eq (a : Fin 9) (i j : Idx) :
      (scan R (direction a) s i j - scan R (direction a) (-s) i j) / (2*sinh s*cosh s) =
        deriv (fun t => scan R (direction a) t i j) 0 := by
    rw [div_eq_iff (by positivity)]
    change _ = ObserverData.slope (slot R i j) (direction a) * _
    simp only [scan,ObserverData.shape,Real.sinh_neg,Real.cosh_neg,(ObserverData.derivatives _ _).1]
    ring
  rw [← derivatives]
  unfold differences infinitesimal
  exact congrArg (pack R) (funext fun a => funext fun i => funext fun j => eq a i j)

def boost (s A M D : ℝ) := A + sinh s*cosh s*M + sinh s^2*(A+D)

private theorem expansion (R : Curvature) (s : ℝ) :
    finite R s =
    ![R 1 0 1 0, R 1 0 2 0, R 1 0 3 0, R 2 0 2 0, R 2 0 3 0,
      boost s (R 2 0 2 0) (TidalSample.slope R 1 2 2) (R 2 1 2 1),
      boost s (R 2 0 3 0) (TidalSample.slope R 1 2 3) (R 2 1 3 1),
      boost s (R 3 0 3 0) (TidalSample.slope R 2 3 3) (R 3 2 3 2),
      boost s (R 3 0 1 0) (TidalSample.slope R 2 3 1) (R 3 2 1 2),
      boost s (R 1 0 1 0) (TidalSample.slope R 3 1 1) (R 1 3 1 3)] := by
  funext i
  fin_cases i <;>
    norm_num [finite,pack,scan,ObserverData.shape,ObserverData.evenPart,ObserverData.oddPart,
      direction,slot,boost,TidalSample.slope,Fin.sum_univ_three]

/-- Ricci and the five rest entries determine the even part of each transverse measurement. One
boost gives the remaining odd part. -/
theorem single {R S : Curvature} (r : Algebraic R) (q : Algebraic S)
    (c : curvatureRicci R = curvatureRicci S) {s : ℝ} (hs : s ≠ 0) :
    finite R s = finite S s ↔ R = S := by
  constructor
  · intro e
    rw [expansion,expansion] at e
    have a : R 1 0 1 0 = S 1 0 1 0 := congrFun e 0
    have b : R 1 0 2 0 = S 1 0 2 0 := congrFun e 1
    have d : R 1 0 3 0 = S 1 0 3 0 := congrFun e 2
    have f : R 2 0 2 0 = S 2 0 2 0 := congrFun e 3
    have g : R 2 0 3 0 = S 2 0 3 0 := congrFun e 4
    have p : R 3 0 3 0 = S 3 0 3 0 ∧ R 3 0 1 0 = S 3 0 1 0 ∧
        R 2 1 2 1 = S 2 1 2 1 ∧ R 2 1 3 1 = S 2 1 3 1 ∧ R 3 2 3 2 = S 3 2 3 2 ∧
        R 3 2 1 2 = S 3 2 1 2 ∧ R 1 3 1 3 = S 1 3 1 3 := by
      rw [← recover r,← recover q,c]
      norm_num [decode,Physics.TidalSample.blocks,Physics.TidalSample.orientation,
        Physics.TidalSample.plane,sample,a,b,d,f,g]
    obtain ⟨p0,p1,p2,p3,p4,p5,p6⟩ := p
    have t (A M N D : ℝ) : boost s A M D = boost s A N D ↔ M = N := by
      have z : sinh s*cosh s ≠ 0 := mul_ne_zero (Real.sinh_ne_zero.mpr hs) (Real.cosh_pos s).ne'
      simp only [boost,add_left_inj,add_right_inj,mul_right_inj' z]
    apply (TidalSample.complete r q).mp
    refine ⟨c,?_⟩
    have j := congrFun e 5; have k := congrFun e 6; have l := congrFun e 7
    have m := congrFun e 8; have n := congrFun e 9
    norm_num [a,f,g,p0,p1,p2,p3,p4,p5,p6,t] at j k l m n
    simp only [sample,a,b,d,f,g,j,k,l,m,n]
  · rintro rfl; rfl

theorem complete {R S : Curvature} (r : Algebraic R) (q : Algebraic S)
    {s : ℝ} (hs : s ≠ 0) :
    curvatureRicci R 0 0 = curvatureRicci S 0 0 ∧
    ObserverInverse.changes (curvatureRicci R) s = ObserverInverse.changes (curvatureRicci S) s ∧
    finite R s = finite S s ↔ R = S := by
  constructor
  · rintro ⟨a,b,f⟩
    have c := (ObserverInverse.anchor (Physics.MatterDuality.symm r)
      (Physics.MatterDuality.symm q) hs).mp ⟨a,b⟩
    exact (single r q c hs).mp f
  · rintro rfl; exact ⟨rfl,rfl,rfl⟩

theorem retained {z : AllScales} (geo : GeometryFacts z) {H : ℝ} {v w : Single.Patch}
    (hv : v ∈ (z.1 H).patches) (hw : w ∈ (z.1 H).patches)
    {x y : Point} (hx : x ∈ v.U) (hy : y ∈ w.U) {s : ℝ} (hs : s ≠ 0) :
    finite (curvature v.E v.Γ x) s = finite (curvature w.E w.Γ y) s ↔
      curvature v.E v.Γ x = curvature w.E w.Γ y := by
  refine single (Physics.PatchConnection.ofPatch ((geo.fields H v).mp hv).choose
    (geo.connection H v hv) hx) (Physics.PatchConnection.ofPatch ((geo.fields H w).mp hw).choose
    (geo.connection H w hw) hy) ?_ hs
  funext i j
  rw [geo.ricci H v hv x hx i j,geo.ricci H w hw y hy i j]

end
end Physics.TidalObservers
