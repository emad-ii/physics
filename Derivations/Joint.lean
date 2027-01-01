module

public import Derivations.Stress
public import Derivations.ResolvedTransport
public import Derivations.Horizons

@[expose] public section

/-! Compare two independently defined currents *before* restricting to the event manifold. The
trace-free signed pair and the hypercharge of the five-mode Hamiltonian agree exactly on that
manifold. -/
namespace Physics.Joint
noncomputable section
open SpinProjection EightCurrent BeforeProjection
open Gauge (Pair Two unitPoint)
open FieldTheory.Vacuum.Geometry FieldTheory.Vacuum.ConcreteWeyl
open Foundation.Root
open scoped Matrix
set_option maxHeartbeats 1800000

def difference (z : Pair) := signed z - MaxCurrent.lifted Y z

theorem off_event (g : Gauge.Facts) (z : Pair) :
    difference z = (3:ℂ) • (((Higgs.size z:ℂ)-1) • (1 : Two)) := by
  rw [difference,(SpinProjection.source g).1]
  have h : (Higgs.size z:ℂ) = z 0 * star (z 0) + z 1 * star (z 1) := by
    rw [Higgs.size,Complex.ofReal_add,Complex.star_def,Complex.mul_conj,Complex.mul_conj]
  rw [h]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [signed,Gauge.line,MaxCurrent.lifted,Gauge.hypercharge,Gauge.T,Matrix.diagonal,
      Matrix.mul_apply,Matrix.one_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,
      Affine.mate,clifford,spinA,spinB,spinC,Complex.star_def] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

theorem mismatch (g : Gauge.Facts) (z : Pair) :
    difference z = observe (K 1) 1 z ∧
    (MaxCurrent.lifted Y z = signed z ↔ unitPoint z) ∧
    ∀ k, difference z *ᵥ z = (3:ℂ) • response k z := by
  have sum : (1:Three) = axis 0 + axis 1 + axis 2 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [axis,Matrix.single_apply]
  constructor
  · have e : K 1 = hidden 0 + hidden 1 + hidden 2 := by
      change invisibleMap 1 = invisibleMap _ + invisibleMap _ + invisibleMap _
      rw [sum,map_add,map_add]
    rw [e]
    have add (U V : Eight) : observe (U+V) 1 z = observe U 1 z + observe V 1 z := by
      simp only [observe,Matrix.mul_add,Matrix.add_mul]
    rw [add,add,compression,compression,compression,off_event g]
    module
  constructor
  · rw [eq_comm,← sub_eq_zero,← difference,off_event g,smul_eq_zero,
      or_iff_right (by norm_num : (3:ℂ) ≠ 0),smul_eq_zero,or_iff_left one_ne_zero,
      sub_eq_zero,Complex.ofReal_eq_one,unit_iff]
  · intro k
    rw [off_event g,Matrix.smul_mulVec,BeforeProjection.response,compression]

/-- The full discrepancy sums contributions from the three complementary modes. Each contributes
energy −2 and radial eigenvalue 2, giving totals of −6 and 6. -/
theorem total (g : Gauge.Facts) {z : Pair} (hz : unitPoint z) :
    Moments.energy (K 1) = -6 ∧
    HasDerivAt (fun t : ℝ => difference (z + t • z) *ᵥ (z + t • z)) ((6:ℝ) • z) 0 := by
  constructor
  · rw [Moments.lost_energy]
    norm_num [Matrix.trace,Fin.sum_univ_three]
  · have e : (fun t : ℝ => difference (z + t • z) *ᵥ (z + t • z)) =
        fun t : ℝ => (3:ℝ) • response 0 (z + t • z) := by
      funext t
      rw [(mismatch g _).2.2 0,show (3:ℂ) = ((3:ℝ):ℂ) by norm_num,Complex.coe_smul]
    rw [e,show (6:ℝ) • z = (3:ℝ) • (2:ℝ) • z by rw [smul_smul]; norm_num]
    exact (radial 0 hz).const_smul (3:ℝ)

universe u v

/-- For matching (0,1), the component among the three complementary modes that carries the extra
contraction strength is −4 times the matrix D encoding the magnetic stress T at the reference event,
and `K` D gives T. The law at scale H has exactly one adjacent scalar field correlation with the
listed properties. Its squared mass is minus the energy of this component. The full discrepancy
between the signed pair and the projected hypercharge has energy −6 and radial eigenvalue 6 on unit
spinors. -/
def Alignment (law : AllScales) (H : ℝ) : Prop :=
    let T := Stress.magneticForm (magnetic Moments.pole)
    let D := Stress.encode T
    let f := EightBridge.slot 0 1 1
    let M := hidden f
    ∃! C : Single.Cov, C ∈ (law.1 H).scalars ∧ VacuumScalar.adjacent C ∧
      (∀ k m, SignedMass.Match C k m ↔ m^2 = -(Moments.energy M).re) ∧
      (∀ a b, SignedMass.excess 0 1 a b =
        -4 * D (EightBridge.slot 0 1 a) (EightBridge.slot 0 1 b)) ∧
      Stress.Reads (K D) T ∧ EightPulse.decode (EightPulse.read M) = (-4:ℂ) • D ∧
      (∀ z, difference z = observe (K 1) 1 z ∧
        (MaxCurrent.lifted Y z = signed z ↔ unitPoint z) ∧
        difference z *ᵥ z = (3:ℂ) • response f z) ∧
      (∀ z, unitPoint z → Moments.energy (K 1) = -6 ∧
        HasDerivAt (fun t : ℝ => difference (z + t • z) *ᵥ (z + t • z)) ((6:ℝ) • z) 0) ∧
      ∀ V, Primitive f V ↔ V = BeforeProjection.energy

theorem alignment {L : Type u} {G : Type v} {S : Consequence L G}
    {y : (ℝ → Trial) × AllScales} (r : Entailment.run S y) (H : ℝ) : Alignment y.2 H := by
  unfold Alignment
  intro T D f M
  let d := determination.{u,v}
  obtain ⟨C,⟨hc,adj,matchMode,_,all⟩,_⟩ := SignedMass.fromRun r H
  have hz : y.2 ∈ models raw := by
    rw [((d.entailment S).complete y |>.mp r).2]
    exact (d.direct.answer _).mpr rfl
  have one := (d.vacuum.spectrum _ hz H).2.2.1
  have eq : axis f = (-4:ℂ) • D := by
    rw [show D = _ from Stress.pole_axis,smul_smul]
    norm_num
    rfl
  have h := all 0 1 (by decide)
  have em : Moments.energy M = -2 := by
    rw [show M = K (axis f) from rfl,Moments.lost_energy]
    norm_num [f,EightBridge.slot,axis,Matrix.trace,Fin.sum_univ_three,Matrix.single_apply]
  have mag := Stress.magnetic (magnetic Moments.pole)
  refine ⟨C, ⟨hc,adj,?_,?_,Stress.decode d.eightCurrent T mag.1 mag.2.1,
    h.2.2.2.1.trans eq,?_,fun _ hz' => total (d.direct.physics _ hz).gauge hz',
    BeforeProjection.unique d.tomography f⟩,
    fun C' u => one.unique ⟨u.1,u.2.1⟩ ⟨hc,adj⟩⟩
  · simpa [em] using matchMode
  · intro a b
    have e := h.2.1 a b
    rw [show axis (EightBridge.slot 0 1 1) = _ from eq] at e
    exact e
  · intro z
    have v := mismatch (d.direct.physics _ hz).gauge z
    exact ⟨v.1,v.2.1,v.2.2 f⟩

end
end Physics.Joint
