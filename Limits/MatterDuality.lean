module

public import Limits.PatchConnection
public import Limits.NullEinstein
import Batteries.Tactic.OpenPrivate
import all Limits.TraceResponse
import all Limits.PatchConnection

@[expose] public section

/-! The defect between rotating the internal and spacetime planes is exactly the information in the
nine null measurements. One additional scalar then characterizes the full Einstein equation for a
trace-free source. -/
open private Physics.TraceResponse.shift Physics.TraceResponse.sym from Limits.TraceResponse
open private Physics.PatchConnection.ofPatch from Limits.PatchConnection
namespace Physics.MatterDuality
noncomputable section
open TraceResponse PatchConnection EightCurrent
open FieldTheory.Cartan FieldTheory.Cartan.Contractions FieldTheory.Cartan.FieldVacuum
open scoped Matrix
set_option maxHeartbeats 1300000

def defect (R : Curvature) := internal R - dual R

def data (R : Curvature) : NullData.Data :=
  fun a => NullData.flux (curvatureRicci R) (NullData.direction a)

private theorem sub {R K : Curvature} (r : Algebraic R) (k : Algebraic K) :
    Algebraic (R-K) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro a b i j
    simp only [Pi.sub_apply]
    rw [r.1 a b,k.1 a b]; ring
  · intro a b i j
    simp only [Pi.sub_apply]
    rw [r.2.1 a b i j,k.2.1 a b i j]; ring
  · intro a b i j
    simp only [Pi.sub_apply]
    rw [r.2.2.1 a b i j,k.2.2.1 a b i j]
  intro a i j l
  have x := r.2.2.2 a i j l
  have y := k.2.2.2 a i j l
  simp only [bianchiRow,Pi.sub_apply] at *
  linear_combination x-y

private theorem symm {R : Curvature} (r : Algebraic R) (a b : Idx) :
    curvatureRicci R a b = curvatureRicci R b a := by
  unfold curvatureRicci
  exact Finset.sum_congr rfl fun i _ => by rw [r.2.2.1 i a i b]

theorem equivalent (d : EightCurrent.Facts) {R K : Curvature}
    (r : Algebraic R) (k : Algebraic K) :
    defect R = defect K ↔ data R = data K := by
  have s : internal (R-K) = internal R - internal K := by
    funext a b i j
    simp only [internal,PlaneDuality.internal,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
  have t : dual (R-K) = dual R - dual K := by
    funext a b i j
    simp only [dual,PlaneDuality.dual,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
  have e : defect R = defect K ↔ internal (R-K) = dual (R-K) := by
    rw [s,t,defect,defect]
    rw [← sub_eq_zero,show internal R - dual R - (internal K - dual K) =
      internal R - internal K - (dual R - dual K) by abel,sub_eq_zero]
  have diff : curvatureRicci (R-K) = curvatureRicci R - curvatureRicci K := by
    funext i j
    simp only [curvatureRicci,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
  rw [e,dual_iff (sub r k)]
  simp only [data,funext_iff,Complex.ofReal_inj]
  rw [NullData.residual d (symm r) (symm k)]
  simp only [tracePart,PlaneDuality.tracePart,mixedRicci,diff,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib,tr]

theorem source (d : EightCurrent.Facts) {R : Curvature} (r : Algebraic R)
    {M : Eight} {T : Tensor} (t : Physics.Stress.Reads M T) :
    defect R = defect (lift T) ↔ data R = NullData.read M := by
  have w := Physics.Stress.necessary d t
  have a : TraceResponse.Stress T :=
    (Physics.Stress.characterization d _).mp (Physics.Stress.unique d _ w.1 w.2)
  have h : data (lift T) = NullData.read M := by
    funext i
    rw [data,rightInverse a]
    exact (NullData.light d t _).symm
  rw [equivalent d r (algebraic w.1),h]

theorem einstein (d : EightCurrent.Facts) (H : ℝ) {R : Curvature} (r : Algebraic R)
    {M : Eight} {T : Tensor} (t : Physics.Stress.Reads M T) :
    response H R = T ↔ tr (curvatureRicci R) = 12*H^2 ∧ defect R = defect (lift T) := by
  rw [source d r t,NullData.einstein d H R (symm r) t,funext_iff]
  rfl

/-- The inverse is a signed coefficient. It recovers precisely the entries of the three-by-three
block in the space of matrices hidden from the currents. -/
def recover (R : Curvature) : Eight := K (NullData.decode (data R))

theorem inverse (d : EightCurrent.Facts) {R : Curvature} (r : Algebraic R) :
    (recover R)ᴴ = recover R ∧ Physics.Stress.Reads (recover R) (NullData.remove (curvatureRicci R)) ∧
    NullData.read (recover R) = data R ∧
    ∀ M : Eight, silent M → (NullData.read M = data R ↔ M = recover R) := by
  have q : TraceResponse.Stress (NullData.remove (curvatureRicci R)) := by
    constructor
    · intro i j
      rw [NullData.remove,NullData.remove,symm r i j,Physics.TraceResponse.sym i j]
    · unfold NullData.remove
      rw [Physics.TraceResponse.shift]
      ring
  obtain ⟨M,⟨h,t⟩,_⟩ := (Physics.Stress.characterization d _).mpr q
  have u : NullData.read M = data R := by
    funext a
    change NullData.sample M (NullData.direction a) = _
    rw [NullData.light d t]
    unfold NullData.remove
    rw [NullData.blind _ _ (NullData.unit a)]
    rfl
  have unique (N : Eight) (s : silent N) (e : NullData.read N = data R) : N = recover R := by
    obtain ⟨D,rfl,_⟩ := (d.reduction.kernel _).mp ((d.physical _).mp s)
    rw [recover,← e,NullData.inverse]
  have v := unique _ t.1 u
  rw [← v]
  exact ⟨h,t,u,fun N a => ⟨fun b => (unique N a b).trans v.symm,fun eq => eq.symm ▸ u⟩⟩

theorem same_source (d : EightCurrent.Facts) {R K : Curvature} (r : Algebraic R) (k : Algebraic K) :
    defect R = defect K ↔ recover R = recover K := by
  rw [equivalent d r k]
  exact ⟨fun h => by rw [recover,recover,h],fun h => by
    rw [← (inverse d r).2.2.1,← (inverse d k).2.2.1,h]⟩

open Foundation.Root Single
universe u v

/-- A local geometry belongs to the solution table at scale H exactly when it is regular, its
connection agrees on its domain with the Levi-Civita connection of its frame, and at every point the
nine null measurements of its Ricci tensor vanish and its scalar curvature is 12H². -/
theorem retained {L : Type u} {G : Type v} {S : Consequence L G}
    {y : (ℝ → Trial) × AllScales} (r : Entailment.run S y) (H : ℝ) (p : Patch) :
    p ∈ (y.2.1 H).patches ↔ regular p ∧ Set.EqOn p.Γ (levi p.E) p.U ∧
      ∀ x ∈ p.U, data (curvature p.E p.Γ x) = 0 ∧ scalarCurvature p x = 12*H^2 := by
  rw [PatchConnection.retained_iff r]
  have z : Algebraic 0 := by
    simp [Algebraic,SkewLeft,SkewRight,bianchiRow]
  have u : defect 0 = 0 := by
    funext a b i j
    simp [defect,internal,dual,PlaneDuality.internal,PlaneDuality.dual]
  have v : data 0 = 0 := by
    funext a
    simp [data,NullData.flux,curvatureRicci]
  refine and_congr_right fun g => and_congr_right fun l => forall_congr' fun x =>
    forall_congr' fun hx => and_congr_left' ?_
  have e := equivalent determination.{u,v}.eightCurrent (Physics.PatchConnection.ofPatch g l hx) z
  rwa [u,v,defect,sub_eq_zero] at e

end
end Physics.MatterDuality
