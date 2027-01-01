module

public import Derivations.AmbientOrbit
public import Derivations.TidalOrbit
public import Derivations.EventMoments

@[expose] public section

/-! One scalar field correlation serves all events, all six signed matchings and all three
directions of the moving Hopf triad. The overall scale of the three magnetic lifts is tested against
`Joint.difference`, the difference of the signed current and the five-mode current. -/
namespace Physics.RotationTests
noncomputable section
open EightCurrent SpinOrbit AmbientOrbit
open Gauge (Pair unitPoint)
open Foundation.Root
open scoped Matrix
set_option maxHeartbeats 1800000

def basis (z : Pair) : Three := fun a i => B z a i

theorem orthogonal {z : Pair} (hz : unitPoint z) :
    basis z * (basis z)ᴴ = 1 := by
  ext i j
  have e := congrArg Complex.ofReal (orthonormal hz i j)
  simp only [dotProduct,Complex.ofReal_sum,Complex.ofReal_mul,apply_ite Complex.ofReal,
    Complex.ofReal_one,Complex.ofReal_zero] at e
  simpa only [Matrix.mul_apply,basis,Matrix.conjTranspose_apply,Complex.star_def,
    Complex.conj_ofReal,Matrix.one_apply] using e

theorem transported (b : EightBridge.Facts) (z : Pair) {i j : Fin 3} (h : i ≠ j) :
    (basis z)ᴴ * SlotOrbit.gramLine i j * basis z =
      magneticLine (B z (EightBridge.slot i j 1)) := by
  rw [SlotOrbit.transported b h,BeforeProjection.axis]
  ext f g
  rw [entry]
  generalize EightBridge.slot i j 1 = a
  fin_cases a <;> simp [Matrix.mul_apply,Matrix.single_apply,Fin.sum_univ_three,basis]

def sumBlocks (z : Pair) : Three := ∑ a, Stress.encode (Stress.magneticForm (B z a))

theorem sum {z : Pair} (hz : unitPoint z) :
    sumBlocks z = (-1/4:ℂ) • (1:Three) := by
  ext i j
  have e := congrArg Complex.ofReal (complete hz i j)
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,apply_ite Complex.ofReal,
    Complex.ofReal_one,Complex.ofReal_zero] at e
  rw [sumBlocks,Matrix.sum_apply]
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,
    (Stress.magnetic _).2.2,← Finset.sum_div,Finset.sum_neg_distrib,e]
  split <;> ring

/-- At every ambient argument, compare the sum of the three magnetic lifts to the difference between
the signed current and the five-mode current. The origin alone fixes the common factor. -/
theorem coefficient (g : Gauge.Facts) {z : Pair} (hz : unitPoint z) (c : ℂ) :
    (∀ w, observe (K (c • sumBlocks z)) 1 w = Joint.difference w) ↔ c = -4 := by
  rw [sum hz,smul_smul]
  constructor
  · intro h
    have e := congrArg (fun M : Gauge.Two => M 0 0) (h 0)
    rw [extension,Moments.lost_temporal,Joint.off_event g] at e
    norm_num [low,Matrix.trace,Fin.sum_univ_three,Higgs.size] at e
    linear_combination 4*e/3
  · rintro rfl w
    rw [(Joint.mismatch g w).1,show (-4:ℂ)*(-1/4) = 1 by norm_num,one_smul]

theorem opposite_sum (g : Gauge.Facts) {z v : Pair} (hz : unitPoint z) (hv : unitPoint v) :
    generator v + generator (Affine.mate v) = K ((8:ℂ) • sumBlocks z) := by
  rw [opposite g hv,sum hz,smul_smul]
  norm_num

/-- At every time t and event x the coefficient `K` of -1/4 times the identity has as its first
moments the sum of the three magnetic stresses of the triad. The triad may be taken at any unit
spinor z. -/
theorem total (a : Affine.Facts) (d : EightCurrent.Facts) {z : Pair} (hz : unitPoint z)
    (t : ℝ) (x : FrameBoost.S) :
    EventMoments.ReadsAt (K ((-1/4:ℂ) • 1)) t x
      (fun i j => ∑ k, Stress.magneticForm (B z k) i j) := by
  rw [EventMoments.reads_iff a d,← sum hz]
  let F : Stress.Form := fun i j => ∑ k, Stress.magneticForm (B z k) i j
  have sym (i j) : F i j = F j i := Finset.sum_congr rfl
    (fun k _ => (Stress.magnetic (B z k)).1 i j)
  have tr : F 1 1 + F 2 2 + F 3 3 = F 0 0 := by
    unfold F
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => (Stress.magnetic _).2.1
  have eq : sumBlocks z = Stress.encode F := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sumBlocks,Stress.encode,F,Stress.spatial,Stress.flow,Stress.cross,
        Fin.sum_univ_three] <;> ring
  rw [eq]
  exact Stress.decode d F sym tr

universe u v
def AllFrames (law : AllScales) (H : ℝ) : Prop :=
  ∃! C : Single.Cov, C ∈ (law.1 H).scalars ∧ VacuumScalar.adjacent C ∧
    ∀ z, unitPoint z →
      (∀ c : ℂ, (∀ w, observe (K (c • sumBlocks z)) 1 w = Joint.difference w) ↔ c = -4) ∧
      ∀ i j : Fin 3, i ≠ j →
        let D := (basis z)ᴴ * SlotOrbit.gramLine i j * basis z
        let T := Stress.magneticForm (B z (EightBridge.slot i j 1))
        D = (-4:ℂ) • Stress.encode T ∧
        (∀ t x, EventMoments.ReadsAt (K (Stress.encode T)) t x T) ∧
        silent (K D) ∧ EightPulse.decode (EightPulse.read (K D)) = D ∧
        (∀ k m, SignedMass.Match C k m ↔ m^2 = -(Moments.energy (K D)).re) ∧
        (∀ V, Primitive (K D) V ↔ V = BeforeProjection.energy) ∧
        ∀ w, unitPoint w →
          HasDerivAt (fun s : ℝ => force (K D) (w + s • w)) ((2:ℝ) • w) 0

theorem fromRun {L : Type u} {G : Type v} {S : Consequence L G}
    {y : (ℝ → Trial) × AllScales} (r : Entailment.run S y) (H : ℝ) : AllFrames y.2 H := by
  let d := determination.{u,v}
  have hz : y.2 ∈ models raw := by
    rw [((d.entailment S).complete y |>.mp r).2]
    exact (d.direct.answer _).mpr rfl
  have c := d.direct.physics _ hz
  obtain ⟨C,⟨hc,adj,modes,_⟩,_⟩ := SignedMass.fromRun r H
  have one := (d.vacuum.spectrum _ hz H).2.2.1
  refine ⟨C,⟨hc,adj,fun z h => ⟨coefficient c.gauge h,?_⟩⟩,
    fun C' e => one.unique ⟨e.1,e.2.1⟩ ⟨hc,adj⟩⟩
  intro i j ne D T
  have eq := transported d.mixed z ne
  have n : Normalized (K D) := by
    unfold D
    rw [eq]
    exact magnetic d.eightCurrent (by simp [orthonormal h])
  have en := ((rest d.eightCurrent _).mp n).1
  refine ⟨eq,?_,Stress.hidden d.eightCurrent _,d.tomography.inverse _,?_,response d.tomography n⟩
  · intro t x
    have m := Stress.magnetic (B z (EightBridge.slot i j 1))
    rw [EventMoments.reads_iff c.affine d.eightCurrent]
    exact Stress.decode d.eightCurrent T m.1 m.2.1
  simpa [en] using modes

end
end Physics.RotationTests
