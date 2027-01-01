module

public import Derivations.BianchiEvolution
public import Derivations.ObserverResponse
import Batteries.Tactic.OpenPrivate
import all Derivations.Stress
import all Derivations.MatterDuality

@[expose] public section

/-! Which components of the first covariant derivative do the nine field coordinates determine?
Compute the signed coefficient in a parallel frame before imposing the Ricci equation. -/
open private Physics.Stress.hermitian from Derivations.Stress
open private Physics.MatterDuality.symm from Derivations.MatterDuality

namespace Physics.HiddenTransport
noncomputable section
open TraceResponse CurvatureTransport EightCurrent
open FieldTheory.Cartan FieldTheory.Cartan.Contractions FieldTheory.Cartan.FieldVacuum
open scoped Matrix
set_option maxHeartbeats 1800000

abbrev Jet := Idx → Curvature
def block (R : Curvature) := NullData.decode (MatterDuality.data R)
def spatial (N : Jet) (i j : Fin 3) := ∑ s : Fin 3, curl N s.succ i.succ s.succ j.succ
def total (N : Jet) := ∑ i, spatial N i i
def mixed (N : Jet) (i : Fin 3) := ∑ s : Fin 3, curl N s.succ 0 s.succ i.succ

/-- This block decodes the nine coefficients hidden from the currents. -/
theorem encoded {R : Curvature} (r : Algebraic R) :
    block R = Stress.encode (NullData.remove (curvatureRicci R)) := by
  let d := determination.{0,0}.eightCurrent
  have m := MatterDuality.inverse d r
  obtain ⟨s,t⟩ := Stress.necessary d m.2.1
  apply d.injectiveK
  exact (Stress.unique d _ s t).unique ⟨m.1,m.2.1⟩
    ⟨Physics.Stress.hermitian _ s,Stress.decode d _ s t⟩

private theorem doubleTrace {R : Curvature} (r : Algebraic R) :
    (∑ i : Fin 3, ∑ s : Fin 3, R s.succ i.succ s.succ i.succ) =
      tr (curvatureRicci R) + 2*curvatureRicci R 0 0 := by
  have f (i : Idx) : R i 0 i 0 = R 0 i 0 i := by
    rw [r.1 i 0 i 0,r.2.1 0 i i 0,neg_neg]
  have z : R 0 0 0 0 = 0 := by linarith [r.1 0 0 0 0]
  norm_num [tr,curvatureRicci,Fin.sum_univ_succ,FieldTheory.Cartan.lorentzSign,sign,
    z,f 1,f 2,f 3]
  ring

variable {N M : Jet}

/-- Only the spatial covariant derivatives enter these two quantities. -/
theorem contractions (r : Algebraic (N 0)) (h : ∀ e i j a b, defect N e i j a b = 0) :
    total N = tr (curvatureRicci (N 0)) + 2 * curvatureRicci (N 0) 0 0 ∧
    ∀ i, mixed N i = curvatureRicci (N 0) 0 i.succ := by
  have b (a b i j : Idx) : curl N a b i j = N 0 a b i j := by
    rw [CurvatureTransport.spatial N,h,add_zero]
  constructor
  · simp only [total,spatial,b,doubleTrace r]
  intro i
  have z : N 0 0 0 0 i.succ = 0 := by linarith [r.1 0 0 0 i.succ]
  simp only [mixed,b,curvatureRicci,Fin.sum_univ_succ]
  norm_num [FieldTheory.Cartan.lorentzSign,z]

theorem components (r : Algebraic (N 0)) (h : ∀ e i j a b, defect N e i j a b = 0)
    (i j : Fin 3) :
    4*(block (N 0) i j).re = curvatureRicci (N 0) i.succ j.succ -
      (if i = j then total N/2 else 0) ∧
    4*(block (N 0) i j).im = Stress.cross (mixed N) i j := by
  have a := contractions r h
  have m : mixed N = Stress.flow (NullData.remove (curvatureRicci (N 0))) := by
    funext k
    rw [a.2 k]
    simp [Stress.flow,NullData.remove,lorentzMetric,Ne.symm (Fin.succ_ne_zero k)]
  rw [encoded r,m,a.1]
  by_cases t : i = j
  · subst j
    norm_num [Stress.encode,Stress.spatial,NullData.remove,lorentzMetric,
      FieldTheory.Cartan.lorentzSign,Complex.div_re,Complex.div_im,Complex.normSq_apply]
    constructor <;> ring
  norm_num [Stress.encode,Stress.spatial,NullData.remove,lorentzMetric,t,
    Complex.div_re,Complex.div_im,Complex.normSq_apply]
  constructor <;> ring


theorem tides (r : Algebraic (N 0)) (h : ∀ e i j a b, defect N e i j a b = 0)
    (i j : Fin 3) :
    N 0 0 i.succ 0 j.succ = spatial N i j - (if i = j then total N/2 else 0)
      - 4*(block (N 0) i j).re := by
  rw [electric N]
  simp only [h,add_zero,spatial]
  linear_combination (components r h i j).1

/-- The spatial derivatives and six real components of the transported
matrix determine the rate of change of scalar curvature. -/
theorem scalar (r : Algebraic (N 0)) (h : ∀ e i j a b, defect N e i j a b = 0) :
    tr (curvatureRicci (N 0)) = 2*total N + 8*(block (N 0)).trace.re ∧
    curvatureRicci (N 0) 0 0 = -(total N/2) - 4*(block (N 0)).trace.re := by
  have s := TraceReading.scalar (N 0)
  rw [← TraceReading.block,MatterDuality.recover,Moments.lost_energy] at s
  change tr _ = 4*((-2*(block (N 0)).trace).re - _) at s
  norm_num at s
  constructor <;> linarith [(contractions r h).1]

theorem six (r : Algebraic (N 0)) (q : Algebraic (M 0))
    (h : ∀ e i j a b, defect N e i j a b = 0)
    (g : ∀ e i j a b, defect M e i j a b = 0)
    (sp : ∀ i : Idx, i ≠ 0 → N i = M i) :
    (∀ i j, (block (N 0) i j).re = (block (M 0) i j).re) ↔ N 0 = M 0 := by
  refine ⟨fun same => ?_,fun e i j => by rw [e]⟩
  have T : total N = total M := by
    simp only [total,spatial,curl,fun i => sp i.succ (Fin.succ_ne_zero i)]
  apply CurvatureTransport.unique r q sp (fun i j _ _ a b => by rw [h,g])
  intro i j hi hj
  cases i using Fin.cases
  · contradiction
  case succ i =>
    cases j using Fin.cases
    · contradiction
    case succ j =>
      have p := (components r h i j).1
      rw [T,same] at p
      linarith [(components q g i j).1]

/-- A vacuum jet may have nonzero Weyl rate even though every one
of its nine decoded coordinates vanishes. -/
theorem silent (v : BianchiEvolution.Vacuum N) (e : Idx) : block (N e) = 0 := by
  rw [encoded (v.algebraic e)]
  have c : curvatureRicci (N e) = 0 := funext fun i => funext fun j => v.ricci e i j
  rw [c]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Stress.encode,Stress.spatial,Stress.flow,Stress.cross,NullData.remove,tr]


def time (e : Idx) : ℝ := if e = 0 then 1 else 0

private theorem plus {R : Curvature} (r : Algebraic R) {A : Tensor}
    (s : ∀ i j, A i j = A j i) :
    Algebraic (R + polar time A) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro a b i j
    simp only [Pi.add_apply,polar,r.1 a b i j]
    ring
  · intro a b i j
    simp only [Pi.add_apply,polar,r.2.1 a b i j]
    ring
  · intro a b i j
    simp only [Pi.add_apply,polar]
    rw [r.2.2.1 a b i j,s j b,s i b,s i a,s j a]
    ring
  intro a i j k
  have t := r.2.2.2 a i j k
  unfold bianchiRow at *
  simp only [Pi.add_apply,polar]
  rw [s j i,s k i,s k j]
  linear_combination t

/-- Sharpness at the level of first jets. At fixed admissible spatial
derivatives every symmetric change in the six real rates occurs. This
asserts no integrability or vacuum condition for the altered jet. -/
theorem free (r : ∀ e, Algebraic (N e)) (h : ∀ e i j a b, defect N e i j a b = 0)
    (U : Fin 3 → Fin 3 → ℝ) (sym : ∀ i j, U i j = U j i) :
    ∃ M : Jet, (∀ e, Algebraic (M e)) ∧ (∀ e i j a b, defect M e i j a b = 0) ∧
      (∀ e, e ≠ 0 → M e = N e) ∧
      ∀ i j, (block (M 0) i j).re = (block (N 0) i j).re + U i j := by
  let A : Tensor := Fin.cons 0 fun i => Fin.cons 0 fun j => -4 * U i j
  have s : ∀ i j, A i j = A j i := by
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp [A,sym]
  let M : Jet := fun e => N e + time e • polar time A
  have same (i : Idx) (hi : i ≠ 0) : M i = N i := by simp [M,time,hi]
  have z : M 0 = N 0 + polar time A := by simp [M,time]
  have p (i : Idx) : Algebraic (M i) := by
    by_cases hi : i = 0
    · rw [hi,z]; exact plus (r 0) s
    rw [same i hi]; exact r i
  have c (e i j a b : Idx) : defect M e i j a b = 0 := by
    have f := h e i j a b
    unfold defect at *
    simp only [M,Pi.add_apply,Pi.smul_apply,smul_eq_mul,polar]
    linear_combination f
  refine ⟨M,p,c,same,fun i j => ?_⟩
  have eq : spatial M = spatial N := by
    funext i j
    simp only [spatial,curl,fun i => same i.succ (Fin.succ_ne_zero i)]
  have t := tides (p 0) c i j
  rw [show total M = total N by simp only [total,eq],eq,z] at t
  rw [z]
  have v : polar time A 0 i.succ 0 j.succ = -4 * U i j := by simp [A,polar,time]
  rw [Pi.add_apply,Pi.add_apply,Pi.add_apply,Pi.add_apply,v] at t
  linarith [tides (r 0) h i j]

end
end Physics.HiddenTransport
