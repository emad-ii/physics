module

public import Derivations.EventMoments
public import Determination
import Batteries.Tactic.OpenPrivate
import all Physics.Cascade.Affine
import all Derivations.EventMoments

@[expose] public section

/-! The nine directions hidden from the currents in the full CAR algebra, before evaluating on a
diagonal or forming a metric. The flow acts on both factors, independently of the choice of state. -/
open private Physics.Affine.exchange8 from Physics.Cascade.Affine
open private Physics.EventMoments.phase_commute Physics.EventMoments.phase_unit from Derivations.EventMoments

namespace Physics.HiddenAlgebra
noncomputable section
open EightCurrent EventMoments Foundation.Root Filter Topology
open FieldTheory.Vacuum FieldTheory.Vacuum.ConcreteWeyl FieldTheory.Vacuum.WeylOccupation
open FieldTheory.Vacuum.FieldEvolution
open Physics.Affine (allModes)
open scoped Matrix
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 180000
local notation "𝒜" => FieldAlgebra
universe u v
variable {L : Type u} {G : Type v} {S : Consequence L G}
    {y : (ℝ → Trial) × AllScales}

def quadratic (M : Eight) : 𝒜 :=
  ∑ i, ∑ j, M i j • (allModes i * star (allModes j))

private theorem move (i j k : Fin 8) :
    allModes i * star (allModes j) * allModes k -
      allModes k * (allModes i * star (allModes j)) =
      if k = j then allModes i else 0 := by
  rw [mul_assoc,← mul_assoc (allModes k),eq_neg_of_add_eq_zero_left (Physics.Affine.exchange8 k i).1,
    neg_mul,sub_neg_eq_add,mul_assoc,← mul_add,add_comm,(Physics.Affine.exchange8 k j).2]
  split <;> simp

theorem column (M : Eight) (k : Fin 8) :
    quadratic M * allModes k - allModes k * quadratic M =
    ∑ i, M i k • allModes i := by
  simp only [quadratic,Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib,
    smul_mul_assoc,mul_smul_comm,← smul_sub,move]
  simp [smul_ite]

theorem coefficient (M : Eight) (l k : Fin 8) :
    let c := quadratic M * allModes k - allModes k * quadratic M
    c * star (allModes l) + star (allModes l) * c = M l k • (1:𝒜) := by
  dsimp only
  simp only [column,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib,
    smul_mul_assoc,mul_smul_comm,← smul_add,fun i => (Physics.Affine.exchange8 i l).2]
  simp [smul_ite]

theorem faithful : Function.Injective quadratic := by
  intro M N e
  ext l k
  have a := coefficient M l k
  rw [e] at a
  have f := congrArg completedWeylState (a.symm.trans (coefficient N l k))
  have one : completedWeylState (1:𝒜) = 1 := GlobalOccupation.vacuumState_one
  simpa only [map_smul,one,smul_eq_mul,mul_one] using f

theorem letter (r : Entailment.run S y) (h t : ℝ) (i : Fin 8) :
    (y.2.2 h).flow t (allModes i) =
      Evolution.phase (frequency i) t • allModes i := by
  rw [((determination.entailment S).complete y |>.mp r).2]
  change fieldEvolution t (allModes i) = _
  rw [Affine.allModes,map_smul,ModeReadings.field_smul,map_smul,smul_comm]
  congr 1
  apply Subtype.ext
  exact (implements_physicalEvolution t (embedIsometry (Affine.eight i))).trans
    ((congrArg physicalField (Single.eigen_phase _ _ (determination.{u,v}.eightCurrent.eigen i) t)).trans
      (map_smul physicalField _ _))

theorem evolution (r : Entailment.run S y) (h t : ℝ) (M : Eight) :
    (y.2.2 h).flow t (quadratic M) = quadratic (phases t * M * (phases t)ᴴ) := by
  simp only [quadratic,map_sum,map_smul,map_mul,map_star,letter r,star_smul,smul_mul_assoc,
    mul_smul_comm,smul_smul,phases,Matrix.diagonal_conjTranspose,Matrix.diagonal_mul,
    Matrix.mul_diagonal]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  congr 1
  simp only [Pi.star_apply]
  ring

theorem stationary (r : Entailment.run S y) (h t : ℝ) (D : Three) :
    (y.2.2 h).flow t (quadratic (K D)) = quadratic (K D) := by
  rw [evolution r,Physics.EventMoments.phase_commute,Matrix.mul_assoc,Physics.EventMoments.phase_unit,Matrix.mul_one]

theorem full (r : Entailment.run S y) (h t : ℝ) (M : Eight) :
    silent M ↔ ∃! D, (y.2.2 h).flow t (quadratic M) = quadratic (K D) := by
  have c := determination.{u,v}.eightCurrent
  have e (D : Three) : (y.2.2 h).flow t (quadratic M) = quadratic (K D) ↔ M = K D := by
    rw [← stationary r h t D]
    exact ⟨fun a => faithful (((y.2.2 h).flow t).injective a), fun a => by rw [a]⟩
  simp only [e,c.physical,c.reduction.kernel]

theorem limit_constant (r : Entailment.run S y) (h : ℕ → ℝ) (clock : ℕ → ℝ → ℝ)
    (read : ℕ → (Three → 𝒜) → ℝ) (f : ℝ → ℝ)
    (lim : ∀ t, Tendsto (fun k => read k (fun D =>
      (y.2.2 (h k)).flow (clock k t) (quadratic (K D)))) atTop (𝓝 (f t))) :
    ∀ t s, f t = f s := by
  simp only [stationary r] at lim
  exact fun t s => tendsto_nhds_unique (lim t) (lim s)

theorem scalar_square : K 1 * K 1 + (2:ℂ) • K 1 = (3:ℂ) • (1:Eight) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [K,low,Matrix.trace,Matrix.one_apply,Matrix.mul_apply,Fin.sum_univ_succ]

theorem generator : (4:ℂ) • omega + K 1 = (-9:ℂ) • (1:Eight) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [omega,frequency,K,low,Matrix.trace,Matrix.one_apply,Matrix.diagonal,Fin.sum_univ_succ]

end
end Physics.HiddenAlgebra
