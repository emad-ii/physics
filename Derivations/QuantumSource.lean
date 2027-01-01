module

public import Derivations.FrameTrace
public import Derivations.ThermalProbe

@[expose] public section

/-! Two ways of forming a quadratic magnetic stress from the same CAR
signal. The thermal state and the two operators are supplied by the law.
The projected frame and the use of the magnetic triad are hypotheses
of the comparison. The thermal state is never selected to fit curvature. -/

namespace Physics.QuantumSource
noncomputable section
open Foundation.Root GravityFlow
open FieldTheory.Vacuum.WeylBasis (Mode)
open FieldTheory.Vacuum.WeylOccupation (FieldAlgebra)
open Equilibrium.Heat (Temp)
open FieldTheory.Cartan FieldTheory.Cartan.Contractions FieldTheory.Cartan.FieldVacuum
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 180000
universe u v
variable {L : Type u} {G : Type v} {S : Consequence L G}
    {y : (ℝ → Trial) × AllScales} {i j : Mode}

def evolved (z : AllScales) (h : ℝ) (i j : Mode) (H t : ℝ) : FieldAlgebra :=
  (z.2 h).flow (Settling.angle H t) (signal i j)

/-- The difference is the amplitude lost by inserting the intermediate probe.
This holds in the full field algebra, prior to applying the thermal state. -/
theorem orders (r : Entailment.run S y) (h : ℝ) (ne : i ≠ j) (H t : ℝ) :
    let P := probe i j
    let A := evolved y.2 h i j H t
    let q : ℂ := probability y.2 h i j H t
    P * (A*A) * P = q • P ∧
    (P*A*P) * (P*A*P) = q^2 • P ∧
    P*A*(1-P)*A*P = (q*(1-q)) • P := by
  intro P A q
  have pp : P*P = P := (isStarProjection_iff'.mp (projections ne).2.1).1
  have aa : A*A = A := by
    unfold A evolved
    rw [← map_mul,(isStarProjection_iff'.mp (projections ne).1).1]
  have pa : P*A*P = q • P := by
    unfold P A evolved q probability
    rw [GravityFlow.weight r h _ ne,sandwich r h _ ne]
  refine ⟨by rw [aa,pa],?_,?_⟩
  · rw [pa,smul_mul_assoc,mul_smul_comm,pp,smul_smul,pow_two]
  · rw [mul_sub,mul_one,sub_mul,sub_mul,mul_assoc P A A,aa,pa,
      smul_mul_assoc,smul_mul_assoc,pa,smul_smul,mul_one_sub,sub_smul]

/-- Form the same real linear combination of the two quadratic orders
at every event, conditioning on the initial probe. The denominator is
strictly supported by the Gibbs law, by ThermalProbe.nonzero. -/
def intensity (z : AllScales) (h : ℝ) (b : Temp) (i j : Mode) (H α β t : ℝ) : ℝ :=
  let P := probe i j
  let A := evolved z h i j H t
  let φ := (z.2 h).family b
  (φ (((α : ℂ) • (P*(A*A)*P)) + ((β : ℂ) • ((P*A*P)*(P*A*P)))) / φ P).re

def mix (α β x : ℝ) := α*x + β*x^2

theorem measuredIntensity (r : Entailment.run S y) (h : ℝ) (b : Temp)
    (d : Adjacent i j) (H α β t : ℝ) :
    intensity y.2 h b i j H α β t = mix α β (probability y.2 h i j H t) := by
  obtain ⟨a,c,_⟩ := orders r h d.ne H t
  unfold intensity
  dsimp only
  rw [a,c,smul_smul,smul_smul,← add_smul,map_smul,smul_eq_mul,
    mul_div_cancel_right₀ _ (ThermalProbe.nonzero r h b d)]
  unfold mix
  rw [← Complex.ofReal_pow,← Complex.ofReal_mul,← Complex.ofReal_mul,
    ← Complex.ofReal_add,Complex.ofReal_re]

theorem variance (r : Entailment.run S y) (h : ℝ) (b : Temp)
    (d : Adjacent i j) (H t : ℝ) :
    let q := probability y.2 h i j H t
    intensity y.2 h b i j H 1 0 t - intensity y.2 h b i j H 0 1 t = q*(1-q) ∧
      0 < q*(1-q) := by
  intro q
  obtain ⟨lo,hi,_⟩ := logistic r h d H t
  refine ⟨?_,mul_pos lo (sub_pos.mpr hi)⟩
  rw [measuredIntensity r h b d,measuredIntensity r h b d]
  unfold mix q
  ring

/-- The equilibrium expectation of a single fixed observable stays
constant under its own flow with any time change. The moving conditional
intensity distinguishes a fixed probe from an evolving signal. -/
theorem noOneTime (r : Entailment.run S y) (h : ℝ) (b : Temp)
    (d : Adjacent i j) {H : ℝ} (moving : H ≠ 0) (X : FieldAlgebra) (θ : ℝ → ℝ) :
    ¬ ∀ t, intensity y.2 h b i j H 0 1 t =
      ((y.2.2 h).family b ((y.2.2 h).flow (θ t) X)).re := by
  intro all
  have steady (t : ℝ) : (y.2.2 h).family b ((y.2.2 h).flow (θ t) X) =
      (y.2.2 h).family b X := by
    rw [((determination.entailment S).complete y |>.mp r).2]
    exact Equilibrium.Heat.fixed b.property (θ t) X
  let q := probability y.2 h i j H
  have e : (fun t => q t^2) = fun _ => ((y.2.2 h).family b X).re := by
    funext t
    simpa only [steady,measuredIntensity r h b d,mix,zero_mul,one_mul,zero_add] using all t
  have n : rate i j H ≠ 0 := by rcases d with a|a <;> simp [rate,a,moving]
  obtain ⟨lo,hi,dq⟩ := logistic r h d H 0
  have w := dq.pow 2
  change HasDerivAt (fun t => q t^2) _ 0 at w
  rw [e] at w
  have zero := w.unique (hasDerivAt_const (0:ℝ) ((y.2.2 h).family b X).re)
  simp [n,lo.ne',(sub_pos.mpr hi).ne'] at zero

/-- Each component of the Hopf triad multiplies the same signal.
The summed magnetic tensor is therefore its quadratic intensity
times the fixed unit-triad tensor. -/
def source (z : AllScales) (h : ℝ) (b : Temp) (i j : Mode) (H α β : ℝ)
    (p : Point) (a c : Idx) :=
  intensity z h b i j H α β (p 0) * StaticCylinder.total p a c

theorem magnetic (r : Entailment.run S y) (h : ℝ) (b : Temp) (d : Adjacent i j)
    (H : ℝ) (p : Point) (a c : Idx) :
    source y.2 h b i j H 0 1 p a c =
      ∑ k, SpinOrbit.stress (field (probability y.2 h i j H) p k) a c := by
  rw [source,measuredIntensity r h b d,GravityFlow.total,stress]
  simp only [mix,zero_mul,zero_add,one_mul]

theorem conserved (r : Entailment.run S y) (h : ℝ) (b : Temp) (d : Adjacent i j)
    (H : ℝ) (p : Point) (a : Idx) :
    ExpandingCylinder.divergence (ExpandingCylinder.patch (rate i j H))
      (source y.2 h b i j H 0 1) p a = 0 := by
  have eq : source y.2 h b i j H 0 1 = ExpandingCylinder.total (rate i j H) := by
    rw [← GravityFlow.source r h d H]
    funext x k l
    rw [magnetic r h b d,GravityFlow.total]
  rw [eq,ExpandingCylinder.conserved]

/-- A local conservation test. The left side is the energy continuity
equation divided by the constant triad density 3/2. -/
theorem continuity (r : Entailment.run S y) (h : ℝ) (b : Temp) (d : Adjacent i j)
    (H α β t : ℝ) :
    let q := probability y.2 h i j H t
    let I := intensity y.2 h b i j H α β
    deriv I t + 4 * ExpandingCylinder.h (rate i j H) t * I t =
      rate i j H * α * q * (1-q) := by
  intro q I
  have f : I = fun s => mix α β (probability y.2 h i j H s) :=
    funext (measuredIntensity r h b d H α β)
  have dq := (logistic r h d H t).2.2
  have di := (dq.const_mul α).add ((dq.pow 2).const_mul β)
  change HasDerivAt (fun s => mix α β (probability y.2 h i j H s)) _ t at di
  rw [f,di.deriv]
  simp only [mix,q,measured r h d,ExpandingCylinder.h]
  ring

/-- Agreement with the gravitational tensor is a pair of scalar tests
at any given point. The trace is independent of both weights. -/
def fits (v : Single.Patch) (Λ : ℝ) (T : Point → Idx → Idx → ℝ) (p : Point) :=
  ∀ a c, Gravity.einsteinTensor v Λ p a c = T p a c

private def test (H Λ α β x : ℝ) :=
  FrameTrace.τ H Λ x = 0 ∧ FrameTrace.W H Λ x = mix α β x

private theorem atPoint (r : Entailment.run S y) (h : ℝ) (b : Temp) (d : Adjacent i j)
    {H : ℝ} {v : Single.Patch} (lift : Projects (probability y.2 h i j H) v)
    (Λ α β : ℝ) (p : Point) :
    fits v Λ (source y.2 h b i j H α β) p ↔
      test H Λ α β (probability y.2 h i j H (p 0)) := by
  have e (a c : Idx) : StaticCylinder.total p a c = ExpandingCylinder.weight a c := by
    rw [StaticCylinder.total,SpinOrbit.isotropic (StaticCylinder.unit p),
      Cylinder.components,ExpandingCylinder.weight]
    split_ifs <;> ring
  have g := ((FrameTrace.projected r h d H Λ).2 p).1
  rw [GravityFlow.unique lift (frame r h d H)]
  simp only [fits,g,source,measuredIntensity r h b d,e,FrameTrace.tensor,test]
  constructor
  · intro eq
    have a := eq 0 0
    have c := eq 1 1
    norm_num [ExpandingCylinder.weight] at a c
    constructor <;> linarith
  rintro ⟨a,c⟩ k l
  simp [a,c]

private theorem two {H Λ α β x z : ℝ} (xp : 0 < x) (zp : 0 < z) (ne : x ≠ z) :
    test H Λ α β x ∧ test H Λ α β z ↔
      H^2 = 1/2 ∧ Λ^2 = 1/2 ∧ α = 0 ∧ β = 1 := by
  unfold test FrameTrace.W FrameTrace.τ mix
  constructor
  · rintro ⟨⟨a,b⟩,c,e⟩
    have t : (2*H^2-1)*(x-z) = 0 := by linear_combination (a-c)/6
    have u := (mul_eq_zero.mp t).resolve_right (sub_ne_zero.mpr ne)
    have hh : H^2 = 1/2 := by linarith
    rw [hh] at a b e
    have ll : Λ^2 = 1/2 := by linarith
    have v : (α + (β-1)*x)*x = 0 := by linear_combination -b
    have w : (α + (β-1)*z)*z = 0 := by linear_combination -e
    have k := (mul_eq_zero.mp v).resolve_right xp.ne'
    have l := (mul_eq_zero.mp w).resolve_right zp.ne'
    have m : (β-1)*(x-z) = 0 := by linear_combination k-l
    have n := sub_eq_zero.mp ((mul_eq_zero.mp m).resolve_right (sub_ne_zero.mpr ne))
    rw [n] at k
    exact ⟨hh,ll,by linarith,n⟩
  rintro ⟨e,f,rfl,rfl⟩
  rw [e,f]
  constructor <;> constructor <;> ring

/-- Any two measurements with different transition weights suffice.
This is a classification in the span of the two stated quadratic orders. -/
theorem twoEvents (r : Entailment.run S y) (h : ℝ) (b : Temp) (d : Adjacent i j)
    {H : ℝ} {v : Single.Patch} (lift : Projects (probability y.2 h i j H) v)
    (Λ α β : ℝ) (p s : Point)
    (ne : probability y.2 h i j H (p 0) ≠ probability y.2 h i j H (s 0)) :
    let T := source y.2 h b i j H α β
    fits v Λ T p ∧ fits v Λ T s ↔ H^2 = 1/2 ∧ Λ^2 = 1/2 ∧ α = 0 ∧ β = 1 := by
  dsimp only
  rw [atPoint r h b d lift,atPoint r h b d lift]
  exact two (logistic r h d H _).1 (logistic r h d H _).1 ne

theorem moving (r : Entailment.run S y) (h : ℝ) (b : Temp) (d : Adjacent i j)
    {H : ℝ} (n : H ≠ 0) {v : Single.Patch} (lift : Projects (probability y.2 h i j H) v)
    (Λ α β : ℝ) :
    (∀ p, fits v Λ (source y.2 h b i j H α β) p) ↔
      H^2 = 1/2 ∧ Λ^2 = 1/2 ∧ α = 0 ∧ β = 1 := by
  constructor
  · intro all
    have diff : probability y.2 h i j H 0 ≠ probability y.2 h i j H 1 := by
      rw [measured r h d,measured r h d,ExpandingCylinder.u,ExpandingCylinder.u,
        inv_pow,inv_pow,ExpandingCylinder.radius_sq,ExpandingCylinder.radius_sq,
        mul_zero,mul_one]
      intro e
      have k := Real.exp_injective (add_left_cancel (inv_injective e))
      have m : rate i j H ≠ 0 := by rcases d with a|a <;> simp [rate,a,n]
      exact m k.symm
    exact (twoEvents r h b d lift Λ α β (fun _ => 0) (fun _ => 1) diff).mp ⟨all _,all _⟩
  rintro ⟨e,f,rfl,rfl⟩ p
  rw [atPoint r h b d lift]
  unfold test FrameTrace.W FrameTrace.τ mix
  rw [e,f]
  constructor <;> ring

/-- At zero clock the fit fixes a single linear combination of the weights. -/
theorem stopped (r : Entailment.run S y) (h : ℝ) (b : Temp) (d : Adjacent i j)
    {v : Single.Patch} (lift : Projects (probability y.2 h i j 0) v)
    (Λ α β : ℝ) (p : Point) :
    fits v Λ (source y.2 h b i j 0 α β) p ↔ Λ^2 = 1/4 ∧ 2*α + β = 2 := by
  have e : probability y.2 h i j 0 (p 0) = 1/2 := by
    rw [measured r h d,ExpandingCylinder.u,inv_pow,ExpandingCylinder.radius_sq]
    norm_num [rate]
  rw [atPoint r h b d lift,e]
  unfold test FrameTrace.W FrameTrace.τ mix
  constructor <;> rintro ⟨a,c⟩ <;> constructor <;> linarith

end
end Physics.QuantumSource
