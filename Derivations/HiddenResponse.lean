module

public import Derivations.ThermalTrace
public import Derivations.RelativeFlow
import Batteries.Tactic.OpenPrivate
import all Derivations.TraceResponse

@[expose] public section

/-! The field automorphisms determine a two-time product. A thermal
measurement and the first moments give a real tensor. The comparison
characterizes, at each point, the curvature arrays with that response. -/
open private Physics.TraceResponse.shift Physics.TraceResponse.sym from Derivations.TraceResponse

namespace Physics.HiddenResponse
noncomputable section
open EightCurrent HiddenAlgebra MatterDuality TraceResponse Foundation.Root
open FieldTheory.Vacuum FieldTheory.Vacuum.WeylOccupation
open Equilibrium.Heat (Temp)
open FieldTheory.Cartan FieldTheory.Cartan.Contractions
open Physics.Affine (allModes)
open scoped Matrix
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
universe u v
variable {L : Type u} {G : Type v} {S : Consequence L G} {y : (ℝ → Trial) × AllScales}

def product (z : AllScales) (h s t : ℝ) (M : Eight) : FieldAlgebra :=
  ∑ i, ∑ j, M i j • ((z.2 h).flow s (allModes i) * star ((z.2 h).flow t (allModes j)))

theorem transport (r : Entailment.run S y) (h s t : ℝ) (M : Eight) :
    product y.2 h s t M = quadratic (RelativeFlow.transport M s t) := by
  simp only [product,quadratic,RelativeFlow.transport,letter r,star_smul,smul_mul_assoc,
    mul_smul_comm,smul_smul,EventMoments.phases,Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul,Matrix.mul_diagonal,Pi.star_apply]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  congr 1
  ring

/-- Before any point evaluation, the field products fix the full
two-time matrix in both directions. -/
theorem unique (r : Entailment.run S y) (h : ℝ) (M : Eight) (F : ℝ → ℝ → Eight) :
    (∀ s t, product y.2 h s t M = quadratic (F s t)) ↔ F 0 0 = M ∧ ∀ s t i j,
      HasDerivAt (fun u => F u t i j) ((-(frequency i : ℂ) * Complex.I) * F s t i j) s ∧
      HasDerivAt (fun u => F s u i j) (((frequency j : ℂ) * Complex.I) * F s t i j) t := by
  rw [← RelativeFlow.transport_iff]
  simp only [transport r,faithful.eq_iff,funext_iff]
  exact ⟨fun a s t => (a s t).symm,fun a s t => (a s t).symm⟩

def predicted (z : AllScales) (h t : ℝ) (b : Temp) (M : Eight) (T : Tensor) : Tensor :=
  fun i j => T i j - ThermalTrace.reading z h t b M * lorentzMetric i j

/-- Construct a curvature representative for all nine directions.
The only free geometric label is the comparison scale. -/
def representative (k : ℝ) (T : Tensor) : Curvature :=
  lift (fun i j => T i j - (-(T 0 0/3 + k^2))*lorentzMetric i j)

theorem section_of (k : ℝ) {M : Eight} {T : Tensor} (t : Physics.Stress.Reads M T) :
    let R := representative k T
    Algebraic R ∧ recover R = M ∧ curvatureRicci R 0 0 = -3*k^2 ∧
      response k R = fun i j => T i j - T 0 0 * lorentzMetric i j := by
  have d := determination.{0,0}.eightCurrent
  have p := Physics.Stress.necessary d t
  have q : TraceResponse.Stress T := (Physics.Stress.characterization d _).mp
    (Physics.Stress.unique d T p.1 p.2)
  have a : Algebraic (representative k T) :=
    algebraic (fun i j => by rw [p.1 i j,Physics.TraceResponse.sym i j])
  have c : curvatureRicci (representative k T) =
      fun i j => T i j - (-(T 0 0 + 3*k^2))*lorentzMetric i j := by
    funext i j
    rw [representative,ricci,Physics.TraceResponse.shift,q.2]
    ring
  refine ⟨a,?_,?_,?_⟩
  · symm
    apply ((MatterDuality.inverse d a).2.2.2 M t.1).mp
    funext i
    rw [data,c,NullData.blind _ _ (NullData.unit i)]
    exact NullData.light d t _
  · rw [c]
    norm_num [lorentzMetric,FieldTheory.Cartan.lorentzSign]
  funext i j
  rw [response,reverseTrace,c,Physics.TraceResponse.shift,q.2]
  ring

/-- The normalized thermal measurement supplies precisely the metric coefficient for the original
timelike comparison. No other coefficient occurs with the same two
measurements. -/
theorem classify (r : Entailment.run S y) (h t k : ℝ) (b : Temp)
    {M : Eight} {T : Tensor} (m : Physics.Stress.Reads M T) :
    tr (predicted y.2 h t b M T) = -4 * ThermalTrace.reading y.2 h t b M ∧
    ∀ R, Algebraic R → (response k R = predicted y.2 h t b M T ↔
      recover R = M ∧ curvatureRicci R 0 0 = -3*k^2) := by
  have d := determination.{u,v}.eightCurrent
  have u : ThermalTrace.reading y.2 h t b M = T 0 0 := by
    obtain ⟨D,e,_⟩ := (d.reduction.kernel _).mp ((d.physical _).mp m.1)
    have w := m.2.1
    rw [e] at w ⊢
    rw [ThermalTrace.read r,w,Complex.ofReal_re]
  have p := Physics.Stress.necessary d m
  have q : TraceResponse.Stress T := (Physics.Stress.characterization d _).mp
    (Physics.Stress.unique d T p.1 p.2)
  constructor
  · unfold predicted
    rw [Physics.TraceResponse.shift,q.2]
    ring
  intro R a
  obtain ⟨v,f,g,w⟩ := section_of k m
  unfold predicted
  rw [u,← w,TraceReading.complete k a v,f,g]

/-- For each Hermitian coefficient hidden from the currents, the first moments determine a unique
stress tensor. The thermal measurement gives its response trace. The recovered block and timelike
Ricci component characterize all algebraic curvatures with that response. -/
theorem fromRun (r : Entailment.run S y) (h t k : ℝ) (b : Temp)
    (M : Eight) (herm : Mᴴ = M) (silentM : silent M) :
    ∃! T : Tensor, Physics.Stress.Reads M T ∧
      tr (predicted y.2 h t b M T) = -4 * ThermalTrace.reading y.2 h t b M ∧
      ∀ R, Algebraic R → (response k R = predicted y.2 h t b M T ↔
        recover R = M ∧ curvatureRicci R 0 0 = -3*k^2) := by
  obtain ⟨T,m,u⟩ := Physics.Stress.real_slice determination.{u,v}.eightCurrent M herm silentM
  exact ⟨T,⟨m,classify r h t k b m⟩,fun X a => u X a.1⟩

/-- One ordered thermal correlation measures a single matrix entry. The division uses the
single-mode occupation fixed by detailed balance. -/
def probe (z : AllScales) (h : ℝ) (b : Temp) (X : FieldAlgebra) : Eight := fun i j =>
  (z.2 h).family b ((X * allModes j - allModes j * X) * star (allModes i)) /
    (ThermalTrace.occupation (-frequency i) b.val : ℂ)

theorem calibrated (r : Entailment.run S y) (h : ℝ) (b : Temp) (M : Eight) :
    probe y.2 h b (quadratic M) = M := by
  ext i j
  have nz : (ThermalTrace.occupation (-frequency i) b.val : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]
    unfold ThermalTrace.occupation
    positivity
  simp [probe,column,Finset.sum_mul,map_sum,map_smul,ThermalTrace.pair r,
    mul_ite,nz]

theorem observed (r : Entailment.run S y) (h s t : ℝ) (b : Temp) (M : Eight) :
    probe y.2 h b (product y.2 h s t M) = RelativeFlow.transport M s t := by
  rw [transport r,calibrated r]

end
end Physics.HiddenResponse
