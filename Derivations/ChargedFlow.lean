module

public import Derivations.Precession

@[expose] public section

/-! Recover the two charged polynomial spinors only after taking the
limit in the signed space. A single initial condition works for every
input coordinate. The full free flow itself still has period 4π. -/
namespace Physics.ChargedFlow
noncomputable section
open Foundation.Root Coherence SignedLimit Precession SignedMass
open DoubletMap (insert Square)
open FieldTheory.Vacuum.Evolution (phase)
open FieldTheory.Vacuum.WeylBasis (Mode)
open RotatedTransport (delta)
open Filter Topology
open scoped Matrix
set_option maxHeartbeats 2000000
set_option maxRecDepth 3000

def prepare (Y : DoubletMap.Map) (m a b : ℝ) (x : In → ℂ) : Space :=
  ((a:ℂ) • x, ((b:ℂ)/m) • (Y *ᵥ x))

theorem decode {Y : DoubletMap.Map} (g : Yᴴ * Y = (2:ℂ) • (1:Square))
    {m : ℝ} (s : m^2 = 2) (a b : ℝ) (x : In → ℂ) (l : In) :
    let v := prepare Y m a b x
    upper l v = a * x l ∧ lower Y m l v = b * x l := by
  have n : (m:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by intro z; rw [z] at s; norm_num at s)
  have k : (m:ℂ)^2 = 2 := by exact_mod_cast s
  refine ⟨rfl,?_⟩
  simp only [lower,LinearMap.coe_mk,AddHom.coe_mk,prepare,Matrix.mulVec_smul,
    Matrix.mulVec_mulVec,g,Matrix.smul_mulVec,Matrix.one_mulVec,Pi.smul_apply,smul_eq_mul]
  field_simp
  linear_combination -(b:ℂ)*x l*k

theorem eigen {Y : DoubletMap.Map} (g : Yᴴ * Y = (2:ℂ) • (1:Square))
    {m a b e : ℝ} (s : m^2 = 2) (n : a^2-b^2 = 1) (k : 2*a*b = m) (q : a^2+b^2 = e)
    (x : In → ℂ) :
    let v := prepare Y m a b x
    generator Y v = (e:ℂ) • v := by
  have mn : (m:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by intro z; rw [z] at s; norm_num at s)
  have r : (m:ℂ)^2 = 2 := by exact_mod_cast s
  obtain ⟨_,u,v⟩ := (Chiral.amplitudes a b e m).mpr ⟨n,k,q⟩
  have f : (a:ℂ)+b/m*2 = e*a := by
    have h : (e:ℂ)*a = a+m*b := by exact_mod_cast u
    field_simp
    linear_combination -(b:ℂ)*r - m*h
  have l : (a:ℂ)-b/m = e*(b/m) := by
    have h : (e:ℂ)*b = m*a-b := by exact_mod_cast v
    field_simp
    linear_combination -h
  apply Prod.ext <;> simp only [prepare,generator,LinearMap.coe_mk,AddHom.coe_mk,
    Matrix.mulVec_smul,Matrix.mulVec_mulVec,g,Matrix.smul_mulVec,Matrix.one_mulVec,
    Prod.smul_fst,Prod.smul_snd,smul_smul,← add_smul,← sub_smul,f,l]

def project (Y : DoubletMap.Map) (m : ℝ) (l : In)
    (z : Gauge.Pair) (v : Space) : Chiral.Doubled :=
  (upper l v • RotatedPair.mode z, lower Y m l v • RotatedPair.mode z)

universe u v
variable {L : Type u} {G : Type v} {S : Consequence L G} {y : (ℝ → Trial) × AllScales}
  {i j : Mode} {p : ℝ → ℂ} {h : ℝ} {k l : Fin 3} {w : Gauge.Pair} {m : ℝ}

/-- For the given matrix `A`, doublet `w` and mass `m`, one initial vector `v` and one pair of
amplitudes `a`, `b` serve every time `t` and every input coordinate `l`. The first clause is
convergence in the whole signed space. -/
def Coupled (p : ℝ → ℂ) (A : V) (w : Gauge.Pair) (m : ℝ) : Prop :=
  let Y := insert A w
  ∃ v : Space, ∃ a b : ℝ, ∀ t,
    Tendsto (finite A w p t v) atTop (𝓝 (evolution Y v t)) ∧
    (∀ l z, project Y m l z (evolution Y v t) =
      Chiral.ψ (RotatedPair.mode z) a b (Real.sqrt 3) t) ∧
    ∀ z, Gauge.unitPoint z → ∀ x u, u * star u = (1:ℂ) →
      Chiral.Solves z x u a b (Real.sqrt 3) t m

theorem coupled_iff (r : Entailment.run S y) (d : delta i j = 1) (read : Reads y.2 h i j p)
    (lk : l ≠ k) (unit : Gauge.unitPoint w) :
    Coupled p (paired l k 2) w m ↔ m^2 = 2 := by
  constructor
  · rintro ⟨_,a,b,all⟩
    have u : Chiral.Orbit m (Real.sqrt 3) := ⟨a,b,fun z hz x c hc t => (all t).2.2 z hz x c hc⟩
    have e := (Chiral.dispersion r _ _).mp u
    rw [Real.sqrt_inj (by norm_num) (by positivity)] at e
    linarith
  intro s
  let A := paired l k 2
  let Y := insert A w
  have g : Yᴴ * Y = (2:ℂ) • (1:Square) := SignedLimit.gram r h lk unit
  obtain ⟨a,b,n,k',q⟩ := Chiral.available m
  rw [s,show (1:ℝ)+2 = 3 by norm_num] at q
  let x : In → ℂ := fun _ => 1
  let v := prepare Y m a b x
  have eig := eigen g s n k' q x
  refine ⟨v,a,b,fun t => ⟨(SignedLimit.fromRun r d read lk unit v).2.2 t,?_,
    fun z hz X u hu => (Chiral.exact_iff r hz X hu _ _ _ _ _).mpr ⟨n,k',q⟩⟩⟩
  have lim := (SignedLimit.fromRun r d read lk unit v).2.2 t
  rw [ClockProjection.identify r d read,funext (finite_eq A w (phase 1) t v)] at lim
  have e : evolution Y v t = phase (Real.sqrt 3) t • v := tendsto_nhds_unique lim (eigen_limit eig t)
  intro j z
  have u : upper j v = a := by simpa [x] using (decode g s a b x j).1
  have b' : lower Y m j v = b := by simpa [x] using (decode g s a b x j).2
  change project Y m j z (evolution Y v t) = _
  rw [e,project,map_smul,map_smul,u,b']
  simp only [Chiral.ψ,SpinProjection.wave,smul_eq_mul,smul_smul,mul_comm]

end
end Physics.ChargedFlow
