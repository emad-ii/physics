module

public import Derivations.TraceResponse
public import Derivations.Moments
public import Derivations.GaugeFeedback
public import Derivations.SignedMass

@[expose] public section

/-! First-argument moments give coordinates on the space of coefficients hidden from the currents.
The real Hermitian slice parametrizes precisely the symmetric trace-free forms at the reference
event. This is a local statement about signed coefficients, without any positivity or field-source
postulate. -/
namespace Physics.Stress
noncomputable section
open EightCurrent Moments
open Complex (I)
open scoped Matrix
set_option maxHeartbeats 2200000

abbrev Form := Fin 4 → Fin 4 → ℝ

def spatial (T : Form) (i j : Fin 3) := T i.succ j.succ
def flow (T : Form) (i : Fin 3) := T 0 i.succ

def cross (p : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0,p 2,-p 1; -p 2,0,p 0; p 1,-p 0,0]

def encode (T : Form) : Three := fun i j =>
  ((spatial T i j : ℂ) - (if i=j then (T 0 0:ℂ) else 0) + I*cross (flow T) i j)/4

def Reads (M : Eight) (T : Form) : Prop :=
  silent M ∧ energy M = T 0 0 ∧
    (∀ i, momentum M i = I * flow T i ∧ momentum M i = I * T i.succ 0) ∧
    ∀ i j, stress M i j = spatial T i j

theorem hidden (d : EightCurrent.Facts) (D : Three) : silent (K D) := by
  rw [d.physical,d.reduction.kernel]
  exact ⟨D,rfl,fun E h => d.injectiveK h.symm⟩

private theorem hermitian (T : Form) (sym : ∀ i j, T i j = T j i) :
    (K (encode T))ᴴ = K (encode T) := by
  have s (i j) : spatial T i j = spatial T j i := sym _ _
  have d (i j) : star (encode T j i) = encode T i j := by
    unfold encode
    rw [s j i]
    fin_cases i <;> fin_cases j <;> norm_num [cross]
  have e (i j) : star (low (encode T) j i) = low (encode T) i j := by
    fin_cases i <;> fin_cases j <;>
      simp [low,Matrix.trace,Fin.sum_univ_three,d] <;> ring
  ext i j
  fin_cases i <;> fin_cases j <;> simp [K,d,e]

theorem decode (d : EightCurrent.Facts) (T : Form) (sym : ∀ i j, T i j = T j i)
    (tr : T 1 1 + T 2 2 + T 3 3 = T 0 0) :
    Reads (K (encode T)) T := by
  have s (i j) : spatial T i j = spatial T j i := sym _ _
  have tt : (encode T).trace = -(T 0 0:ℂ)/2 := by
    have eq : (T 1 1:ℂ) + T 2 2 + T 3 3 = T 0 0 := by exact_mod_cast tr
    norm_num [Matrix.trace,Fin.sum_univ_three,encode,cross,spatial]
    linear_combination eq/4
  refine ⟨hidden d _,by rw [lost_energy,tt]; ring,?_,?_⟩
  · intro i
    rw [lost_momentum,sym i.succ 0]
    change _ = I * (flow T i:ℂ) ∧ _ = I * (flow T i:ℂ)
    rw [and_self,encode,encode,s (i+1) (i+2)]
    fin_cases i <;> norm_num [cross, show (1:Fin 3)+2=0 from rfl,
      show (2:Fin 3)+1=0 from rfl,show (2:Fin 3)+2=1 from rfl] <;> ring
  · intro i j
    rw [lost_stress,tt,encode,encode,s j i]
    fin_cases i <;> fin_cases j <;> norm_num [cross] <;> ring

theorem unique (d : EightCurrent.Facts) (T : Form) (sym : ∀ i j, T i j = T j i)
    (tr : T 1 1 + T 2 2 + T 3 3 = T 0 0) :
    ∃! M, Mᴴ = M ∧ Reads M T := by
  have r := decode d T sym tr
  refine ⟨K (encode T),⟨hermitian T sym,r⟩,?_⟩
  rintro N ⟨_,h⟩
  apply (complete d N _).mp
  refine ⟨?_,funext fun i => (h.2.2.1 i).1.trans (r.2.2.1 i).1.symm,?_⟩
  · intro t x
    obtain ⟨a,b⟩ := h.1 t x
    obtain ⟨c,e⟩ := r.1 t x
    simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.trace_sub,a,c,sub_self,mul_sub]
    exact ⟨trivial,fun i => sub_eq_zero.mpr ((b i).trans (e i).symm)⟩
  · exact funext fun i => funext fun j => (h.2.2.2 i j).trans (r.2.2.2 i j).symm

theorem necessary (d : EightCurrent.Facts) {M : Eight} {T : Form} (h : Reads M T) :
    (∀ i j, T i j = T j i) ∧ T 1 1 + T 2 2 + T 3 3 = T 0 0 := by
  have b := balance d M h.1
  have mix (i : Fin 3) : T 0 i.succ = T i.succ 0 :=
    Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero
      ((h.2.2.1 i).1.symm.trans (h.2.2.1 i).2))
  constructor
  · intro i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · rfl
    · exact mix _
    · exact (mix _).symm
    · exact Complex.ofReal_injective
        (((h.2.2.2 _ _).symm.trans (b.2.2.1 _ _)).trans (h.2.2.2 _ _))
  · have t := b.2.1.trans h.2.1
    simp only [Matrix.trace,Fin.sum_univ_three,Matrix.diag_apply,h.2.2.2] at t
    apply Complex.ofReal_injective
    rw [Complex.ofReal_add,Complex.ofReal_add]
    exact t

def moments (M : Eight) : Form :=
  let p := fun i => (-I * momentum M i).re
  Fin.cases (Fin.cases (energy M).re p)
    (fun i => Fin.cases (p i) (fun j => (stress M i j).re))

/-- The converse shows that these real tensors retain every Hermitian direction hidden from the
currents. -/
theorem real_slice (d : EightCurrent.Facts) (M : Eight) (h : Mᴴ = M) (s : silent M) :
    ∃! T : Form, Reads M T := by
  have real (w : ℂ) (hw : star w = w) : (w.re:ℂ) = w := by
    rw [Complex.re_eq_add_conj,← Complex.star_def,hw]
    ring
  obtain ⟨D,rfl,_⟩ := (d.reduction.kernel _).mp ((d.physical _).mp s)
  have herm (i j) : star (D i j) = D j i := by
    have e := congrArg spare h
    rw [show spare (K D)ᴴ = (spare (K D))ᴴ from rfl,d.reduction.spare_K] at e
    exact congrFun (congrFun e j) i
  have rt : star D.trace = D.trace := by
    simp only [Matrix.trace,Fin.sum_univ_three,Matrix.diag_apply,star_add,herm]
  have er : energy (K D) = ((energy (K D)).re:ℂ) := by
    symm
    apply real
    rw [lost_energy,star_mul,rt]
    norm_num [mul_comm]
  have pr (i) : momentum (K D) i = I * ((-I * momentum (K D) i).re:ℂ) := by
    have a : star (-I * momentum (K D) i) = -I * momentum (K D) i := by
      rw [lost_momentum,star_mul,star_mul,star_sub,herm,herm]
      norm_num
      ring
    rw [real _ a,← mul_assoc,mul_neg,Complex.I_mul_I]
    simp
  have sr (i j) : stress (K D) i j = ((stress (K D) i j).re:ℂ) := by
    symm
    apply real
    rw [lost_stress,star_mul,star_sub,star_add,herm,herm,add_comm (D j i)]
    split <;> simp [rt,mul_comm]
  refine ⟨moments (K D),⟨s,er,fun i => ⟨pr i,pr i⟩,sr⟩,?_⟩
  intro T t
  funext i j
  apply Complex.ofReal_injective
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => exact t.2.1.symm.trans er
    | succ j => exact mul_left_cancel₀ Complex.I_ne_zero ((t.2.2.1 j).1.symm.trans (pr j))
  | succ i =>
    cases j using Fin.cases with
    | zero => exact mul_left_cancel₀ Complex.I_ne_zero ((t.2.2.1 i).2.symm.trans (pr i))
    | succ j => exact (t.2.2.2 i j).symm.trans (sr i j)

def magneticForm (B : Fin 3 → ℝ) : Form :=
  let ρ := Maxwell.energy 0 B
  Fin.cases (Fin.cases ρ (fun _ => 0))
    (fun i => Fin.cases 0 fun j => (if i = j then ρ else 0) - B i * B j)

/-- A purely magnetic stress is symmetric and trace-free. Its three-by-three matrix `encode` is −1/4
times the dyad of B and has rank one for nonzero B. -/
theorem magnetic (B : Fin 3 → ℝ) :
    (∀ i j, magneticForm B i j = magneticForm B j i) ∧
    magneticForm B 1 1 + magneticForm B 2 2 + magneticForm B 3 3 = magneticForm B 0 0 ∧
    encode (magneticForm B) = fun i j => -((B i:ℂ)*B j)/4 := by
  refine ⟨?_,?_,?_⟩
  · intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [magneticForm,mul_comm,eq_comm]
  · let E := Maxwell.energy 0 B
    change (E - B 0 * B 0) + (E - B 1 * B 1) + (E - B 2 * B 2) = E
    norm_num [E,Maxwell.energy,dotProduct,Fin.sum_univ_three]
    ring
  · ext i j
    have z : flow (magneticForm B) = 0 := by funext k; rfl
    have x : spatial (magneticForm B) i j =
        (if i=j then Maxwell.energy 0 B else 0) - B i * B j := by
      simp [spatial,magneticForm]
    rw [encode,z,x,show magneticForm B 0 0 = Maxwell.energy 0 B from rfl]
    have c : cross 0 i j = 0 := by fin_cases i <;> fin_cases j <;> simp [cross]
    rw [c]
    split <;> simp

open SpinProjection in
theorem pole_axis :
    encode (magneticForm (SpinProjection.magnetic Moments.pole)) =
      (-1/4:ℂ) • BeforeProjection.axis 0 := by
  rw [(Physics.Stress.magnetic _).2.2]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [SpinProjection.magnetic,n,Moments.pole,hopf,Radiation.read,BeforeProjection.axis]

open FieldTheory.Cartan FieldTheory.Cartan.Contractions
open FieldTheory.Cartan.FieldVacuum (Point curvature)
open TraceResponse (tr lift response Algebraic)

/-- Every symmetric trace-free tensor, and only such a tensor, occurs
as the first moments of a unique Hermitian current-null coefficient. -/
theorem characterization (d : EightCurrent.Facts) (T : Form) :
    (∃! M : Eight, Mᴴ = M ∧ Reads M T) ↔ TraceResponse.Stress T := by
  have e : tr T = 0 ↔ T 1 1 + T 2 2 + T 3 3 = T 0 0 := by
    norm_num [tr,Fin.sum_univ_four,sign]
    constructor <;> intro h <;> linarith
  rw [TraceResponse.Stress,e]
  exact ⟨fun ⟨_,⟨_,s⟩,_⟩ => necessary d s,fun t => unique d T t.1 t.2⟩

open Foundation.Root
universe u v

/-- At an event p the Hopf field solves the Maxwell and Weyl equations of `SpinProjection.Solution`
with charge 1 and frequency 1, and its magnetic stress T has energy 1/2. T is the first moments of
exactly one Hermitian coefficient. At any point of a local solution in the table, adding `lift T` to
the curvature gives the response T, and an array K gives the same response exactly when K - `lift T`
has zero Ricci tensor. -/
theorem fromRun {L : Type u} {G : Type v} {S : Consequence L G}
    {y : (ℝ → Trial) × AllScales} (r : Entailment.run S y) (p : FrameBoost.S)
    (t : ℝ) {H : ℝ} {v : Single.Patch} (hv : v ∈ (y.2.1 H).patches)
    {x : Point} (hx : x ∈ v.U) :
    let z := Affine.chart p.val
    let T := magneticForm (SpinProjection.magnetic z)
    let R := curvature v.E v.Γ x
    SpinProjection.Solution p t 1 1 (0,SpinProjection.hopf) ∧
    T 0 0 = 1/2 ∧
    (∃! M : Eight, Mᴴ = M ∧ Reads M T) ∧
    response H R = 0 ∧ Algebraic (lift T) ∧ curvatureRicci (lift T) = T ∧
    response H (R + lift T) = T ∧
    ∀ K : Curvature, response H (R + K) = T ↔ curvatureRicci (K - lift T) = 0 := by
  have c : Consequences y.2 := by
    rw [((determination.entailment S).complete y |>.mp r).2]
    exact determination.{0,0}.direct.physics _ ((determination.{0,0}.direct.answer _).mpr rfl)
  intro z T R
  have a := SpinProjection.fromRun r p t
  have mag := magnetic (SpinProjection.magnetic z)
  have q := unique determination.{0,0}.eightCurrent T mag.1 mag.2.1
  refine ⟨?_,SpinProjection.energy_fixed (c.affine.unit p),q,TraceResponse.vacuum c.geometry hv hx,
    TraceResponse.onPatch c.geometry hv hx ((characterization determination.{0,0}.eightCurrent T).mp q)⟩
  apply (a.2.2.2.2.2.2 1 1 _).mpr
  norm_num [Gauge.energy,Matrix.diagonal]

end
end Physics.Stress
