module

public import Physics.Cascade.Gauge
public import Derivations.YangMills
import Batteries.Tactic.OpenPrivate
import all Physics.Cascade.Gauge

@[expose] public section

/-! A single scalar doublet. Assume invariance under the special unitary
rotations of the two-dimensional block, and degree at most four on the
neutral real line. No evenness or radial dependence is assumed. -/
open private Physics.Gauge.adapt from Physics.Cascade.Gauge

namespace Physics.Higgs
noncomputable section
open Gauge
open scoped Matrix

def size (z : Pair) := Complex.normSq (z 0) + Complex.normSq (z 1)
def neutral (r : ℝ) : Pair := ![0,(r:ℂ)]
def Invariant (V : Pair → ℝ) : Prop :=
  ∀ U : Two, U * Uᴴ = 1 → U.det = 1 → ∀ z, V (U *ᵥ z) = V z

def Quartic (V : Pair → ℝ) : Prop :=
  ∃ a b c d e : ℝ, ∀ r : ℝ, V (neutral r) = a+b*r+c*r^2+d*r^3+e*r^4

theorem radial {V : Pair → ℝ} (sym : Invariant V) (z : Pair) :
    V z = V (neutral (Real.sqrt (size z))) := by
  have h := Complex.normSq_nonneg (z 0)
  have k := Complex.normSq_nonneg (z 1)
  have pos : 0 ≤ size z := add_nonneg h k
  rcases pos.eq_or_lt with e | p
  · have l : z 0 = 0 := Complex.normSq_eq_zero.mp (by unfold size at e; linarith)
    have m : z 1 = 0 := Complex.normSq_eq_zero.mp (by unfold size at e; linarith)
    congr 1
    funext i
    fin_cases i <;> simp [neutral,← e,l,m]
  let r := Real.sqrt (size z)
  have nr : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 p).ne'
  let w : Pair := fun i => z i / r
  have unit : unitPoint w := by
    have rr : (r:ℂ)^2 = (size z:ℂ) := by exact_mod_cast Real.sq_sqrt pos
    simp only [unitPoint,Fin.sum_univ_two,w,Complex.star_def,map_div₀,Complex.conj_ofReal]
    field_simp
    simp only [rr,size,Complex.ofReal_add,Complex.mul_conj]
  have m : Physics.Gauge.basis w *ᵥ neutral r = z := by
    funext i
    fin_cases i <;> simp [Physics.Gauge.basis,neutral,Matrix.mulVec,dotProduct,Fin.sum_univ_two,w,nr]
  exact (congrArg V m.symm).trans (sym _ (Physics.Gauge.adapt unit).1 (Physics.Gauge.adapt unit).2.1 _)

def potential (a μ b : ℝ) (z : Pair) := a + μ/2*size z + b/4*size z^2

private theorem line (r : ℝ) : size (neutral r) = r^2 := by
  simp [neutral,size,Complex.normSq_apply,pow_two]

theorem classify {V : Pair → ℝ} (sym : Invariant V) (deg : Quartic V) :
    ∃! p : ℝ × ℝ × ℝ, V = potential p.1 p.2.1 p.2.2 := by
  obtain ⟨a,b,c,d,e,f⟩ := deg
  have even (r : ℝ) : V (neutral r) = V (neutral (-r)) := by
    rw [radial sym (neutral r), radial sym (neutral (-r)),line,line,neg_sq]
  have h := even 1
  have k := even 2
  rw [f,f] at h k
  have b0 : b = 0 := by linarith
  have d0 : d = 0 := by linarith
  have form : V = potential a (2*c) (4*e) := by
    funext z
    have pos : 0 ≤ size z := add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
    rw [radial sym z,f,b0,d0,show Real.sqrt (size z)^4 = (Real.sqrt (size z)^2)^2 by ring,
      Real.sq_sqrt pos]
    unfold potential
    ring
  refine ⟨(a,2*c,4*e),form,?_⟩
  rintro ⟨A,B,C⟩ eq
  have val (r : ℝ) := congrFun (eq.symm.trans form) (neutral r)
  simp only [potential,line] at val
  exact Prod.ext (by dsimp; linarith [val 0]) (Prod.ext
    (by dsimp; linarith [val 0,val 1,val 2]) (by dsimp; linarith [val 0,val 1,val 2]))

def pairing (z w : Pair) := ((z 0).re*(w 0).re + (z 0).im*(w 0).im) +
  ((z 1).re*(w 1).re + (z 1).im*(w 1).im)

theorem variation (a μ b : ℝ) (z w : Pair) :
    HasDerivAt (fun t : ℝ => potential a μ b (z + t • w))
      ((μ+b*size z)*pairing z w) 0 := by
  have form (t : ℝ) : size (z + t • w) = size z + 2*pairing z w*t + size w*t^2 := by
    simp [size,pairing,Complex.normSq_apply,Complex.real_smul]
    ring
  have d : HasDerivAt (fun t : ℝ => size (z + t • w)) (2*pairing z w) 0 := by
    simp_rw [form]
    simpa using! (((hasDerivAt_id' (0:ℝ)).const_mul (2*pairing z w)).const_add (size z)).add
      (((hasDerivAt_id' (0:ℝ)).pow 2).const_mul (size w))
  unfold potential
  convert ((d.const_mul (μ/2)).const_add a).add ((d.pow 2).const_mul (b/4)) using 1
  simp
  ring

/-- Local Euler–Lagrange balance on a homogeneous doublet. The acceleration
is the second time jet and the spatial term is the spin Laplacian. -/
def balance (V : Pair → ℝ) (z acc : Pair) : Prop :=
  ∀ w : Pair, HasDerivAt (fun t : ℝ => V (z + t • w))
    (-pairing (acc - (RoundGauge.lap RoundGauge.spin) *ᵥ z) w) 0

private theorem separates {v : Pair} (h : ∀ w, pairing v w = 0) : v = 0 := by
  have s : size v = 0 := by simpa [pairing,size,Complex.normSq_apply] using h v
  have a := Complex.normSq_nonneg (v 0)
  have b := Complex.normSq_nonneg (v 1)
  unfold size at s
  funext i
  fin_cases i <;> apply Complex.normSq_eq_zero.mp <;> dsimp <;> linarith

theorem equation (a μ b : ℝ) (z acc : Pair) :
    balance (potential a μ b) z acc ↔
      acc + (3/4+μ+b*size z) • z = 0 := by
  have eq (w : Pair) :
      (μ+b*size z)*pairing z w = -pairing (acc - (RoundGauge.lap RoundGauge.spin) *ᵥ z) w ↔
        pairing (acc + (3/4+μ+b*size z) • z) w = 0 := by
    rw [RoundGauge.actual,RoundGauge.lap_frame,Matrix.smul_mulVec,Matrix.one_mulVec]
    rw [← add_eq_zero_iff_eq_neg]
    apply iff_of_eq
    congr 1
    norm_num [pairing,Complex.real_smul]
    ring
  constructor
  · intro h
    exact separates fun w => (eq w).mp ((variation a μ b z w).unique (h w))
  · intro h w
    have e := (eq w).mpr (by rw [h]; simp [pairing])
    rw [← e]
    exact variation a μ b z w

theorem doublet {V : Pair → ℝ} (sym : Invariant V) (deg : Quartic V) :
    ∃! p : ℝ × ℝ × ℝ, V = potential p.1 p.2.1 p.2.2 ∧
      ∀ z acc, balance V z acc ↔ acc + (3/4+p.2.1+p.2.2*size z) • z = 0 := by
  obtain ⟨p,e,u⟩ := classify sym deg
  exact ⟨p,⟨e,by rw [e]; exact equation p.1 p.2.1 p.2.2⟩,fun q h => u q h.1⟩

end
end Physics.Higgs
