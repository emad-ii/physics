module

public import Derivations.GaugeFeedback
public import Derivations.Cylinder

@[expose] public section

/-! Rotate both affine singlets by the existing event chart. Three orthogonal Hopf measurements give
the magnetic stress of the spin lift, including the normalization from the half-Clifford connection. -/
namespace Physics.SpinOrbit
noncomputable section
open Gauge SpinProjection FieldTheory.Vacuum.Geometry FieldTheory.Vacuum.ConcreteWeyl
open FieldTheory.Cartan.Contractions
open Complex (I)
open scoped Matrix
set_option maxHeartbeats 2000000

def rotate (z v : Pair) := v 0 • z + v 1 • Affine.mate z

theorem chart (z v : Pair) : rotate z v = EightEvent.chart 1 z *ᵥ v := by
  funext i
  fin_cases i <;> simp [rotate,EightEvent.chart,Affine.mate,Matrix.mulVec,
    dotProduct,Fin.sum_univ_two] <;> ring

theorem partner (z v : Pair) : rotate z (Affine.mate v) = Affine.mate (rotate z v) := by
  funext i
  fin_cases i <;> simp [rotate,Affine.mate]
  ring

def overlap (v w : Pair) := v 0 * star (w 0) + v 1 * star (w 1)

private theorem preserve {z : Pair} (hz : unitPoint z) (v w : Pair) :
    overlap (rotate z v) (rotate z w) = overlap v w := by
  simp only [unitPoint, Fin.sum_univ_two,Complex.star_def] at hz
  simp [overlap,rotate,Affine.mate]
  linear_combination (v 0 * (starRingEnd ℂ) (w 0) + v 1 * (starRingEnd ℂ) (w 1))*hz

theorem unit {z v : Pair} (hz : unitPoint z) (hv : unitPoint v) : unitPoint (rotate z v) := by
  simp only [unitPoint,Fin.sum_univ_two] at hv ⊢
  exact (preserve hz v v).trans hv

private theorem dot (v w : Pair) :
    n v ⬝ᵥ n w = 2*overlap v w*overlap w v-overlap v v*overlap w w := by
  simp [dotProduct,n,hopf,Radiation.read,overlap,Fin.sum_univ_three]
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem rotation {z : Pair} (hz : unitPoint z) (v w : Pair) :
    n (rotate z v) ⬝ᵥ n (rotate z w) = n v ⬝ᵥ n w := by
  simp only [dot,preserve hz]

def r : ℂ := (Real.sqrt 2 : ℂ) / 2

def axis : Fin 3 → Pair := ![![1,0],![r,I*r],![r,r]]

private theorem conj_r : (starRingEnd ℂ) r = r := by
  have e : (starRingEnd ℂ) 2 = 2 := by rw [show (2:ℂ) = 1+1 by norm_num,map_add,map_one]
  simp [r,e]

private theorem sq : r^2 = 1/2 := by
  rw [r,div_pow,← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
  norm_num

theorem axis_unit (a : Fin 3) : unitPoint (axis a) := by
  fin_cases a <;> norm_num [unitPoint,axis,Fin.sum_univ_two,conj_r] <;>
    ring_nf <;> simp [Complex.I_sq,sq]
  ring

private theorem reading (a i : Fin 3) : n (axis a) i = if a=i then -1 else 0 := by
  fin_cases a <;> fin_cases i <;> norm_num [n,axis,hopf,Radiation.read,conj_r] <;>
    ring_nf <;> simp [Complex.I_sq,sq]

def B (z : Pair) (a : Fin 3) : Fin 3 → ℝ := magnetic (rotate z (axis a))

theorem orthonormal {z : Pair} (hz : unitPoint z) (a b : Fin 3) :
    B z a ⬝ᵥ B z b = if a=b then 1 else 0 := by
  have e (j i : Fin 3) : (B z j i:ℂ) = n (rotate z (axis j)) i := by
    rw [B,magnetic,Complex.re_eq_add_conj,← Complex.star_def,
      (unit_field (unit hz (axis_unit j))).2]
    ring
  apply Complex.ofReal_injective
  simp only [dotProduct,Complex.ofReal_sum,Complex.ofReal_mul,e]
  rw [← dotProduct,rotation hz]
  fin_cases a <;> fin_cases b <;> norm_num [dotProduct,Fin.sum_univ_three,reading]

theorem complete {z : Pair} (hz : unitPoint z) (i j : Fin 3) :
    ∑ a, B z a i * B z a j = if i=j then 1 else 0 := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := B z
  have h : M * Mᵀ = 1 := by
    ext a b
    rw [Matrix.one_apply]
    exact orthonormal hz a b
  have k := mul_eq_one_comm.mp h
  change (Mᵀ * M) i j = _
  rw [k,Matrix.one_apply]

/-- Mixed Maxwell stress for a purely magnetic field. -/
def stress (b : Fin 3 → ℝ) : Idx → Idx → ℝ :=
  Fin.cases (Fin.cases (-Maxwell.energy 0 b) (fun _ => 0))
    (fun i => Fin.cases 0 fun j => (if i = j then Maxwell.energy 0 b else 0) - b i*b j)

theorem isotropic {z : Pair} (hz : unitPoint z) (i j : Idx) :
    ∑ a, stress (B z a) i j = 4 * Cylinder.stress 1 i j := by
  have e (a) : Maxwell.energy 0 (B z a) = 1/2 := energy_fixed (unit hz (axis_unit a))
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [stress,e,Finset.sum_sub_distrib,complete hz,Cylinder.components,
      eq_comm (a := (0 : Fin 4))] <;> (try split_ifs) <;> norm_num

open EightMaxwell (move)

theorem equivariant (i : Fin 3) (z v : Pair) (s : ℝ) :
    rotate (move i z s) v = move i (rotate z v) s := by
  funext k
  fin_cases i <;> fin_cases k <;>
    simp [rotate,move,Affine.mate,clifford,spinA,spinB,spinC,dotProduct,Fin.sum_univ_two,
      -Complex.ofReal_cos,-Complex.ofReal_sin,Matrix.vecHead,Matrix.vecTail] <;> ring!

def field (v z : Pair) := n (rotate z v)
def jet (v z : Pair) (i j : Fin 3) :=
  _root_.deriv (fun s => field v (move i z s) j) 0

/-- Differentiate the rotated field along the original frame curves. -/
theorem derivative (f : Radiation.Facts) (v z : Pair) (i j : Fin 3) :
    HasDerivAt (fun s => field v (move i z s) j)
      (Radiation.read (rotate z v) (Radiation.dx i (hopf j))) 0 := by
  have cs := (Real.hasDerivAt_cos 0).ofReal_comp
  have sn := (Real.hasDerivAt_sin 0).ofReal_comp
  let w := rotate z v
  have e : move i w 0 = w := by simp [move]
  have p : HasDerivAt (move i w) (-(clifford i *ᵥ move i w 0)) 0 := by
    rw [e]
    unfold move
    simpa only [Real.sin_zero,Real.cos_zero,Complex.ofReal_one,Complex.ofReal_zero,
      neg_zero,zero_smul,one_smul,zero_sub] using!
      (cs.smul_const w).fun_sub (sn.smul_const (clifford i *ᵥ w))
  simp only [field,n,equivariant]
  simpa only [e] using (f.derivatives _ _ (hopf j)).1 i p

theorem curl (f : Radiation.Facts) (v z : Pair) :
    Maxwell.div (jet v z) = 0 ∧
      Maxwell.curl (field v z) (jet v z) = (2:ℂ) • field v z := by
  have d (i j) : jet v z i j = Radiation.read (rotate z v) (Radiation.dx i (hopf j)) :=
    (derivative f v z i j).deriv
  constructor
  · simp [Maxwell.div,d,hopf,Radiation.dx,Radiation.read]
  funext i
  fin_cases i <;>
    norm_num [Maxwell.curl,d,field,n,hopf,Radiation.dx,Radiation.read,
      show (1:Fin 3)+2=0 from rfl,show (2:Fin 3)+1=0 from rfl,show (2:Fin 3)+2=1 from rfl] <;>
    ring

/-- Embed a five-mode profile in the eight columns along v in the two triplets. -/
def embedding (v : Pair) : Matrix (Fin 8) (Fin 5) ℂ :=
  !![v 0,0,0,0,0;0,v 0,0,0,0;0,0,v 0,0,0;0,0,0,1,0;
    0,0,0,0,1;v 1,0,0,0,0;0,v 1,0,0,0;0,0,v 1,0,0]

def generator (v : Pair) := embedding v * Y * (embedding v)ᴴ

theorem restriction (events : EightEvent.Facts) (v z : Pair) (u : ℂ) :
    EightCurrent.T u z * embedding v = Gauge.T (u • rotate z v) := by
  have e : EightEvent.chart u z = u • EightEvent.chart 1 z := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [EightEvent.chart]
  have h := events.projection (EightEvent.chart u z) v
  rw [events.evaluation,Matrix.conjTranspose_conjTranspose,EightEvent.visible,e,
    Matrix.smul_mulVec,← chart] at h
  rw [← h]
  ext i j
  fin_cases j <;>
    simp [embedding,EightEvent.restrict,Matrix.mul_apply,Fin.sum_univ_succ]

theorem lifted (events : EightEvent.Facts) (g : Gauge.Facts) {v z : Pair}
    (hv : unitPoint v) (hz : unitPoint z) {u : ℂ} (hu : u * star u = 1) :
    EightCurrent.observe (generator v) u z = signed (rotate z v) := by
  have h : unitPoint (u • rotate z v) := by
    have hw := unit hz hv
    simp only [unitPoint,Fin.sum_univ_two,Pi.smul_apply,smul_eq_mul,star_mul'] at hw ⊢
    linear_combination u * star u * hw + hu
  have inv : signed (u • rotate z v) = signed (rotate z v) := by
    have hu' : u * (starRingEnd ℂ) u = 1 := hu
    ext i j
    fin_cases i <;> fin_cases j <;> simp [signed,line,Affine.mate] <;>
      ring_nf <;> simp [hu'] <;> left <;> rw [mul_right_comm,hu',one_mul]
  rw [← inv,← compressed g h,MaxCurrent.lifted,← restriction events,
    Matrix.conjTranspose_mul,EightCurrent.observe,generator]
  simp only [Matrix.mul_assoc]

theorem form (g : Gauge.Facts) (v : Pair) :
    generator v = EightCircle.blocks ((-2:ℂ) • line v) 3 := by
  rw [generator,(SpinProjection.source g).1]
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal]
  fin_cases i <;> fin_cases j <;>
    norm_num [EightCircle.blocks,embedding,Fin.sum_univ_succ,hypercharge,line] <;> ring

theorem central (c : EightCircle.Facts) (g : Gauge.Facts) (v : Pair) :
    ∀ D, Commute (generator v) (EightCurrent.K D) :=
  (c.commutant _).mpr ⟨_,_,form g v⟩

theorem opposite (g : Gauge.Facts) {v : Pair} (hv : unitPoint v) :
    generator v + generator (Affine.mate v) = EightCurrent.K ((-2:ℂ) • 1) := by
  have e : line v + line (Affine.mate v) = 1 := by
    simp only [unitPoint,Fin.sum_univ_two,Complex.star_def] at hv
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [line,Affine.mate] <;> first | linear_combination hv | ring
  rw [form g,form g,show line (Affine.mate v) = 1-line v from eq_sub_of_add_eq' e]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [EightCircle.blocks,EightCurrent.K,EightCurrent.low,Matrix.trace,Matrix.diag,
      Matrix.one_apply,Fin.sum_univ_succ] <;> ring

/-- Maxwell's endomorphism equation for the eight-column observation.
The field is static. Its spatial derivatives are along the marked frame. -/
def Equation (v z : Pair) (u : ℂ) :=
  let M := EightCurrent.observe (generator v) u z
  Maxwell.Equation (I • field v z) 0 (I • jet v z)
    M.trace (fun i => I * (clifford i * M).trace)

theorem maxwell (events : EightEvent.Facts) (g : Gauge.Facts) (f : Radiation.Facts)
    (m : Maxwell.Facts) {v z : Pair} (hv : unitPoint v) (hz : unitPoint z)
    {u : ℂ} (hu : u * star u = 1) : Equation v z u := by
  have eq := f.evaluation Y (rotate z v) (unit hz hv)
  rw [(SpinProjection.source g).2] at eq
  have d : MaxCurrent.density Y (rotate z v) = 0 := by
    rw [← eq.1]
    simp [Radiation.read]
  have j : MaxCurrent.flux Y (rotate z v) = (2:ℂ) • field v z := by
    funext i
    rw [← eq.2]
    simp [field,n,Radiation.read]
    ring
  obtain ⟨h,k⟩ := curl f v z
  unfold Equation
  dsimp only
  rw [lifted events g hv hz hu,← compressed g (unit hz hv),m.source]
  change Maxwell.div (I • jet v z) = MaxCurrent.density Y (rotate z v) ∧
    I • (0 : Fin 3 → ℂ) = Maxwell.curl (I • field v z) (I • jet v z) -
      I • MaxCurrent.flux Y (rotate z v)
  rw [d,j,smul_zero,← k]
  constructor
  · simp only [Maxwell.div,Pi.smul_apply,smul_eq_mul,← mul_add]
    exact mul_eq_zero_of_right _ h
  funext i
  simp only [Maxwell.curl,Pi.smul_apply,Pi.zero_apply,Pi.sub_apply,smul_eq_mul]
  ring

open Foundation.Root Single
universe u v

theorem fromRun {L : Type u} {G : Type v} {S : Consequence L G}
    {y : (ℝ → Trial) × AllScales} (r : Entailment.run S y) (x : FrameBoost.S) :
    let z := Affine.chart x.val
    (∀ v : Pair, unitPoint v →
      (∀ D, Commute (generator v) (EightCurrent.K D)) ∧
      EightCurrent.Invisible (generator v + generator (Affine.mate v)) ∧
      (∀ u : ℂ, u * star u = 1 → Equation v z u) ∧
      Maxwell.curl (field v z) (jet v z) = (2:ℂ) • field v z ∧
      Maxwell.energy 0 (magnetic (rotate z v)) = 1/2) ∧
    (∀ a b, B z a ⬝ᵥ B z b = if a = b then 1 else 0) ∧
    ∀ i j, ∑ a, stress (B z a) i j = 4 * Cylinder.stress 1 i j := by
  have c : Consequences y.2 := by
    rw [((Physics.determination.entailment S).complete y |>.mp r).2]
    exact Physics.determination.{0,0}.direct.physics _
      ((Physics.determination.{0,0}.direct.answer _).mpr rfl)
  let d := Physics.determination.{0,0}
  intro z
  have hz : unitPoint z := c.affine.unit x
  refine ⟨?_,orthonormal hz,isotropic hz⟩
  intro v hv
  refine ⟨central d.circle c.gauge v,?_,fun _ hu =>
    maxwell d.events c.gauge d.radiation d.maxwell hv hz hu,
    (curl d.radiation v z).2,energy_fixed (unit hz hv)⟩
  rw [opposite c.gauge hv,d.eightCurrent.reduction.kernel]
  exact ⟨_,rfl,fun _ e => d.eightCurrent.injectiveK e.symm⟩

end
end Physics.SpinOrbit
