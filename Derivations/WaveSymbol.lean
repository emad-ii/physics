module

public import Derivations.CurvatureJet
public import Derivations.VacuumWave
public import Derivations.CurvatureTransport
import Batteries.Tactic.OpenPrivate
import all Derivations.VacuumWave

@[expose] public section

/-! Exact nonlinear solutions realize the entire null symbol on the chosen axis.
The two profiles and both of their derivatives may be chosen independently. -/

open private Physics.VacuumWave.connection Physics.VacuumWave.phase_axis Physics.VacuumWave.dA
  Physics.VacuumWave.dB from Derivations.VacuumWave

namespace Physics.WaveSymbol
noncomputable section
open Foundation.Root
open FieldTheory.Cartan.Contractions FieldTheory.Cartan.FieldVacuum
open CurvatureTransport (Mode polar amplitudes)
open VacuumWave
set_option maxHeartbeats 1700000
universe u v

def cov : Idx → ℝ := CurvatureTransport.axis (-1)

private theorem components : l = cov := by
  funext i
  fin_cases i <;> norm_num [l,cov,CurvatureTransport.axis,phase,unit,Pi.single_apply]

private theorem amp (r s : ℝ) (i j : Idx) : amplitudes r s i j =
    r * (X i * X j - Y i * Y j) + s * (X i * Y j + Y i * X j) := by
  fin_cases i <;> fin_cases j <;> norm_num [amplitudes,X,Y,unit,Pi.single_apply]

private theorem expand (r s : ℝ) (a b i j : Idx) : polar cov (amplitudes r s) a b i j =
    r * (blade X a b * blade X i j - blade Y a b * blade Y i j) +
    s * (blade X a b * blade Y i j + blade Y a b * blade X i j) := by
  simp only [polar,amp,blade,components]
  ring

private theorem mode_free (r s : ℝ) : Mode cov (polar cov (amplitudes r s)) :=
  (CurvatureTransport.free (v := -1) (by norm_num) r s).1

variable (w : Pulse)

/-- The full curvature in the orthonormal frame is exactly a null mode. -/
theorem value (p : Point) :
    curvature (patch w).E (patch w).Γ p =
      polar cov (amplitudes (-w.A (phase p)) (-w.B (phase p))) := by
  funext a b i j
  rw [tidal,expand]
  ring

theorem mode (p : Point) : Mode cov (curvature (patch w).E (patch w).Γ p) := by
  rw [value]
  exact mode_free _ _

private theorem dvalue (p : Point) (e a b i j : Idx) :
    along (patch w).E e (fun q => curvature (patch w).E (patch w).Γ q a b i j) p =
    cov e * polar cov (amplitudes (-deriv w.A (phase p)) (-deriv w.B (phase p))) a b i j := by
  rw [along,funext fun q => tidal w q a b i j]
  have h := ((Physics.VacuumWave.dA w p).neg.mul_const (blade X a b * blade X i j - blade Y a b * blade Y i j)).sub
    ((Physics.VacuumWave.dB w p).mul_const (blade X a b * blade Y i j + blade Y a b * blade X i j))
  have e1 : fderiv ℝ (fun q =>
     -w.A (phase q) * (blade X a b * blade X i j - blade Y a b * blade Y i j) -
      w.B (phase q) * (blade X a b * blade Y i j + blade Y a b * blade X i j)) p = _ := h.fderiv
  have e2 : phase (axis (patch w).E e p) = cov e := (Physics.VacuumWave.phase_axis w e p).trans (congrFun components e)
  simp only [e1,sub_apply,neg_apply,smul_apply,smul_eq_mul,e2,expand]
  ring


def spin (p : Point) (e : Idx) (U : Idx → ℝ) (a b : Idx) :=
  ∑ m, sign m * ((patch w).Γ p e a m * blade U m b + (patch w).Γ p e b m * blade U a m)

private theorem fixed (p : Point) (e : Idx) (U : Idx → ℝ) (h0 : U 0 = 0) (h3 : U 3 = 0)
    (a b : Idx) : spin w p e U a b = 0 := by
  have h : (patch w).Γ = Physics.VacuumWave.Γ w := Physics.VacuumWave.connection w
  have g0 : grad w p 0 = 0 := by norm_num [grad,X,Y,unit,Pi.single_apply]
  have g3 : grad w p 3 = 0 := by norm_num [grad,X,Y,unit,Pi.single_apply]
  simp only [spin,h,Fin.sum_univ_four,Physics.VacuumWave.Γ,blade,g0,g3,h0,h3,components]
  norm_num [cov,CurvatureTransport.axis,sign]
  ring

private theorem correction (p : Point) (e a b i j : Idx) :
    ∑ m, sign m * ((patch w).Γ p e a m * curvature (patch w).E (patch w).Γ p m b i j +
      (patch w).Γ p e b m * curvature (patch w).E (patch w).Γ p a m i j +
      (patch w).Γ p e i m * curvature (patch w).E (patch w).Γ p a b m j +
      (patch w).Γ p e j m * curvature (patch w).E (patch w).Γ p a b i m) = 0 := by
  let D := spin w p e
  calc
    _ = -w.A (phase p) * (D X a b * blade X i j + blade X a b * D X i j -
          (D Y a b * blade Y i j + blade Y a b * D Y i j)) -
        w.B (phase p) * (D X a b * blade Y i j + blade X a b * D Y i j +
          (D Y a b * blade X i j + blade Y a b * D X i j)) := by
      simp only [D,spin,Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      simp only [tidal]
      ring
    _ = 0 := by
      have x : ∀ a b, D X a b = 0 := fixed w p e X (by simp [X,unit]) (by simp [X,unit])
      have y : ∀ a b, D Y a b = 0 := fixed w p e Y (by simp [Y,unit]) (by simp [Y,unit])
      simp [x,y]


def rate (p : Point) : Curvature :=
  polar cov (amplitudes (-deriv w.A (phase p)) (-deriv w.B (phase p)))

/-- All components of the curvature are differentiable. -/
theorem smooth (p : Point) (a b i j : Idx) :
    DifferentiableAt ℝ (fun q => curvature (patch w).E (patch w).Γ q a b i j) p := by
  simp only [tidal]
  exact (((Physics.VacuumWave.dA w p).differentiableAt.neg.mul_const _).sub
    ((Physics.VacuumWave.dB w p).differentiableAt.mul_const _))

/-- The exact covariant curvature derivative factors through the null
covector, even away from the central line where the connection is nonzero. -/
theorem derivative (p : Point) :
    Mode cov (rate w p) ∧ ∀ e, CurvatureJet.jet (patch w).E (patch w).Γ p e = cov e • rate w p := by
  refine ⟨mode_free _ _,fun e => ?_⟩
  funext a b i j
  rw [CurvatureJet.jet,dvalue,correction,sub_zero]
  rfl

/-- The curvature jet satisfies the differential Bianchi identity. -/
theorem bianchi (p : Point) (e i j a b : Idx) :
    CurvatureTransport.defect (CurvatureJet.jet (patch w).E (patch w).Γ p) e i j a b = 0 := by
  obtain ⟨m,d⟩ := derivative w p
  rw [CurvatureTransport.defect,d,d,d]
  exact m.2.2 e i j a b

variable {L : Type u} {G : Type v} {S : Consequence L G} {y : (ℝ → Trial) × AllScales}

def linear (K N : Curvature) : Pulse :=
  ⟨fun t => -(K 0 1 0 1 + t*N 0 1 0 1),fun t => -(K 0 1 0 2 + t*N 0 1 0 2),
    by fun_prop,by fun_prop⟩

private theorem coeff {K : Curvature} (h : Mode cov K) :
    K = polar cov (amplitudes (K 0 1 0 1) (K 0 1 0 2)) :=
  (CurvatureTransport.two (v := -1) (by norm_num) K).mp h

/-- Two independently specified modes give a single exact solution with
affine profiles. It realizes their value and derivative at every phase. -/
theorem realize (r : Entailment.run S y) {K N : Curvature} (hk : Mode cov K) (hn : Mode cov N) :
    ∃ f : Pulse, patch f ∈ (y.2.1 0).patches ∧
      ∀ p, curvature (patch f).E (patch f).Γ p = K + phase p • N ∧
        ∀ e, CurvatureJet.jet (patch f).E (patch f).Γ p e = cov e • N := by
  let f := linear K N
  refine ⟨f,retained f r,fun p => ⟨?_,?_⟩⟩
  · rw [value,show K + phase p • N =
        polar cov (amplitudes (K 0 1 0 1) (K 0 1 0 2)) +
        phase p • polar cov (amplitudes (N 0 1 0 1) (N 0 1 0 2)) from
          congrArg₂ (fun A B : Curvature => A + phase p • B) (coeff hk) (coeff hn)]
    funext a b i j
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,expand,f,linear]
    ring
  · have d (a b : ℝ) : deriv (fun t => -(a + t*b)) (phase p) = -b := by
      simp
    have e : rate f p = N := by
      simp only [rate,f,linear,d,neg_neg]
      exact (coeff hn).symm
    intro k
    rw [(derivative f p).2,e]


/-- The value and covariant time derivative on the clock line have exactly
the range of a pair of axial modes, including a flat value and nonzero rate. -/
theorem range (r : Entailment.run S y) (K N : Curvature) :
    Mode cov K ∧ Mode cov N ↔
      ∃ f : Pulse, patch f ∈ (y.2.1 0).patches ∧
        (patch f).E 0 = ContinuousLinearEquiv.refl ℝ Point ∧ (patch f).Γ 0 = 0 ∧
        curvature (patch f).E (patch f).Γ 0 = K ∧
        ∀ e, CurvatureJet.jet (patch f).E (patch f).Γ 0 e = cov e • N := by
  constructor
  · rintro ⟨hk,hn⟩
    obtain ⟨f,hf,h⟩ := realize r hk hn
    obtain ⟨e,g,_⟩ := clock f 0
    simp only [line,zero_smul] at e g
    exact ⟨f,hf,e,g,by simpa using (h 0).1,(h 0).2⟩
  · rintro ⟨f,_,_,_,rfl,h⟩
    have q := ((derivative f 0).2 0).symm.trans (h 0)
    rw [show cov 0 = 1 from rfl,one_smul,one_smul] at q
    rw [← q]
    exact ⟨mode f 0,(derivative f 0).1⟩

end
end Physics.WaveSymbol
