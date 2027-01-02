module

public import Limits.Chiral

@[expose] public section

/-! A self-consistent massive family in the existing projected Maxwell
field. The two charges are opposite. Density adds the chiral norms and
flux subtracts them. Both equations of the doubled generator enter the comparison. -/
namespace Physics.Chiral
noncomputable section
open Gauge FieldTheory.Vacuum FieldTheory.Vacuum.Geometry ConcreteWeyl
open SpinOrbit SpinProjection RotatedPair
open Physics.Affine (atPoint mate)
open Complex (I)
open scoped Matrix
set_option maxHeartbeats 1800000

def Solves (v : Pair) (x : FrameBoost.S) (u : ℂ) (a b ω t m : ℝ) : Prop :=
  let f := ψ (mode v) a b ω
  let g := ψ (mode (mate v)) a b ω
  let z := Affine.chart x.val
  let J := spatial x (f t) - spatial x (g t)
  let ρ := density x (f t) - density x (g t)
  J = EightCurrent.observe (generator v) u z ∧ ρ = J.trace ∧
    Maxwell.Equation (I • field v z) 0 (I • jet v z)
      ρ (fun i => I * (clifford i * J).trace) ∧
    DiracAt m 1 (op v x) x t f ∧ DiracAt m (-1) (op v x) x t g

private theorem nonzero {z : Pair} (h : unitPoint z) : z ≠ 0 := by
  rintro rfl
  simp [unitPoint] at h

private theorem mate_unit {z : Pair} (h : unitPoint z) : unitPoint (mate z) := by
  simp only [unitPoint,Fin.sum_univ_two] at h ⊢
  simp [mate] at *
  linear_combination h

open Foundation.Root
universe u v
variable {L : Type u} {G : Type v} {S : Consequence L G}
    {y : (ℝ → Trial) × AllScales}

private theorem context (r : Entailment.run S y) : Consequences y.2 := by
  rw [((determination.entailment S).complete y |>.mp r).2]
  exact determination.{0,0}.direct.physics _ ((determination.{0,0}.direct.answer _).mpr rfl)

/-- In the real stationary two-amplitude family, neither the dispersion
relation nor the current normalization is supplied. Both directions use
the evaluated polynomial spinors. -/
theorem exact_iff (r : Entailment.run S y) {v : Pair} (hv : unitPoint v) (x : FrameBoost.S)
    {u : ℂ} (hu : u * star u = 1) (a b ω t m : ℝ) :
    Solves v x u a b ω t m ↔ a^2-b^2 = 1 ∧ 2*a*b = m ∧ a^2+b^2 = ω := by
  let c := context r
  have hz : unitPoint (point v x) := unit (c.affine.unit x) hv
  obtain ⟨df,ef⟩ := evaluated c.affine v x
  obtain ⟨dg,eg⟩ := evaluated c.affine (mate v) x
  have e : atPoint x (mode (mate v)) = mate (point v x) := by
    rw [eg,point,point,SpinOrbit.partner]
  have f : unitPoint (atPoint x (mode v)) := ef.symm ▸ hz
  have g : unitPoint (atPoint x (mode (mate v))) := e.symm ▸ mate_unit hz
  obtain ⟨pf,tf,_⟩ := observables f a b ω t
  obtain ⟨pg,tg,_⟩ := observables g a b ω t
  obtain ⟨plus,minus⟩ := eigenspaces hz
  have up : (1:ℂ) • (op v x *ᵥ atPoint x (mode v)) = (1/2:ℂ) • atPoint x (mode v) := by
    rw [op,spin_matrix,ef,Matrix.smul_mulVec,plus,one_smul]
  have down : (-1:ℂ) • (op v x *ᵥ atPoint x (mode (mate v))) =
      (1/2:ℂ) • atPoint x (mode (mate v)) := by
    rw [op,spin_matrix,e,Matrix.smul_mulVec,minus]
    module
  have obs : EightCurrent.observe (generator v) u (Affine.chart x.val) = signed (point v x) :=
    SpinOrbit.lifted determination.{u,v}.events c.gauge hv (c.affine.unit x) hu
  have tr : (signed (point v x)).trace = 0 := by
    rw [signed,Matrix.trace_sub,show (line (point v x)).trace = 1 from hz,
      show (line (mate (point v x))).trace = 1 from mate_unit hz,sub_self]
  have mx := ((SpinOrbit.fromRun r x).1 v hv).2.2.1 u hu
  unfold SpinOrbit.Equation at mx
  dsimp only at mx
  rw [obs,tr] at mx
  have j : spatial x (ψ (mode v) a b ω t) - spatial x (ψ (mode (mate v)) a b ω t) =
      ((a^2-b^2:ℝ):ℂ) • signed (point v x) := by rw [pf,pg,ef,e,signed,smul_sub]
  unfold Solves
  dsimp only
  rw [j,tf,tg,sub_self,obs,equations df (nonzero f) up,equations dg (nonzero g) down,
    ← amplitudes]
  constructor
  · rintro ⟨q,_,_,modes,_⟩
    have t := congrArg (fun A : Two => A *ᵥ point v x) q
    simp only [Matrix.smul_mulVec,plus] at t
    have z := (smul_left_inj (nonzero hz)).mp (t.trans (one_smul ℂ _).symm)
    exact ⟨by exact_mod_cast z,modes⟩
  rintro ⟨n,k⟩
  rw [n,Complex.ofReal_one,one_smul,tr]
  exact ⟨rfl,rfl,mx,k,k⟩

/-- The signed bilinear recovers the mass even when the paired source
is the same for all masses. -/
theorem read_mass (r : Entailment.run S y) {v : Pair} (hv : unitPoint v) {x : FrameBoost.S}
    {u : ℂ} (hu : u * star u = 1) {a b ω t m : ℝ} (j : Solves v x u a b ω t m) :
    scalar x (ψ (mode v) a b ω t) = m ∧ density x (ψ (mode v) a b ω t) = ω ∧
    ω = Real.sqrt (1+m^2) := by
  have e := (evaluated (context r).affine v x).2
  have f : unitPoint (atPoint x (mode v)) := by rw [e]; exact unit ((context r).affine.unit x) hv
  obtain ⟨_,d,s⟩ := observables f a b ω t
  obtain ⟨h,rfl,rfl⟩ := (exact_iff r hv x hu a b ω t m).mp j
  refine ⟨s,d,?_⟩
  have sq : 1+(2*a*b)^2 = (a^2+b^2)^2 := by linear_combination -(a^2-b^2+1)*h
  rw [sq,Real.sqrt_sq (by positivity)]

def Orbit (m ω : ℝ) : Prop :=
  ∃ a b : ℝ, ∀ v, unitPoint v → ∀ x u, u * star u = (1:ℂ) → ∀ t, Solves v x u a b ω t m

theorem dispersion (r : Entailment.run S y) (m ω : ℝ) :
    Orbit m ω ↔ ω = Real.sqrt (1+m^2) := by
  constructor
  · rintro ⟨a,b,w⟩
    have h := determination.{u,v}.tomography.points.1
    obtain ⟨x,_⟩ := Moments.event determination.{u,v}.eightCurrent
    exact (read_mass r h (by simp : (1:ℂ)*star 1=1)
      (w _ h x 1 (by simp) 0)).2.2
  rintro rfl
  obtain ⟨a,b,e⟩ := available m
  exact ⟨a,b,fun _ hv x _ hu t => (exact_iff r hv x hu _ _ _ t m).mpr e⟩

theorem fromRun (r : Entailment.run S y) (H : ℝ) :
    ∃! C : Single.Cov, C ∈ (y.2.1 H).scalars ∧ BeatMass.Records y.2 H C ∧
      ∀ k m, SignedMass.Match C k m ↔ Orbit m (Real.sqrt 3) := by
  obtain ⟨C,⟨hc,obs,p⟩,one⟩ := BeatMass.fromRun r H
  have both (m : ℝ) : Orbit m (Real.sqrt 3) ↔ m^2 = 2 := by
    rw [dispersion r,Real.sqrt_inj (by norm_num) (by positivity)]
    constructor <;> intro h <;> linarith
  exact ⟨C,⟨hc,obs,fun k m => (p k m).trans (both m).symm⟩,
    fun _ h => one _ ⟨h.1,h.2.1,fun k m => (h.2.2 k m).trans (both m)⟩⟩

end
end Physics.Chiral
