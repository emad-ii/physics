module

public import Solution
public import Limits.AnySpacetime
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

@[expose] public section

/-! # Local trajectories and event recovery

The Weyl symbol gives the quadratic form in frame momentum.
Its derivative and the frame bracket give the geodesic equations.
Two independent launches distinguish each event of an accepted patch.
-/

namespace Physics.LocalSymbol
open Palomar Palomar.Spin AnySpacetime
open scoped Topology ContDiff Matrix
noncomputable section
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 180000

variable {n : ℕ}
abbrev TwoSpin := Fin 2 → ℂ

/-- Spatial labels start at 1. The dimension theorem gives n = 3. -/
def spatial (n : ℕ) (i : Fin 3) : Fin (n+1) := Fin.ofNat (n+1) (i.val+1)
def slot (n : ℕ) : Tetrad → Fin (n+1) := Sum.elim (fun _ => 0) (spatial n)

def brackets (E : Frame n) (x : Point n) : Br := fun a b c =>
  (Cartan.bracket E x (slot n a) (slot n b) (slot n c) : ℂ)

section Interpolate

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Smooth functions with compact support inside the domain. -/
def CompactProbe (U : Set (Point n)) (f : Point n → V) : Prop :=
  ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ U

theorem localJet {x : Point n} {U : Set (Point n)} (hU : U ∈ 𝓝 x)
    (v : V) (l : Point n →L[ℝ] V) :
    ∃ f, CompactProbe U f ∧ f x = v ∧ HasFDerivAt f l x := by
  obtain ⟨b,sub,compact,smooth,_,one⟩ :=
    exists_contDiff_tsupport_subset (n := ⊤) hU
  let g : Point n → V := fun y => l y - l x + v
  have dg : HasFDerivAt g l x := (l.hasFDerivAt.sub_const (l x)).add_const v
  let f : Point n → V := fun z => Real.smoothTransition (2 * b z) • g z
  have eq : f =ᶠ[𝓝 x] g := by
    have nh : {z | (1:ℝ) < 2 * b z} ∈ 𝓝 x :=
      (isOpen_lt continuous_const (continuous_const.mul smooth.continuous)).mem_nhds
        (by simp [one])
    filter_upwards [nh] with z hz
    exact (congrArg (· • g z) (Real.smoothTransition.one_of_one_le (le_of_lt hz))).trans
      (one_smul ℝ _)
  have small : tsupport f ⊆ tsupport b := by
    apply closure_mono
    intro y hy
    change b y ≠ 0
    intro he
    exact hy (by simp [f,he])
  exact ⟨f, ⟨by unfold f g; fun_prop,
    IsCompact.of_isClosed_subset compact (isClosed_tsupport f) small,small.trans sub⟩,
    eq.self_of_nhds.trans (by simp [g]),dg.congr_of_eventuallyEq eq⟩

end Interpolate

def differential (E : Frame n) (ψ : Point n → TwoSpin) (x : Point n) (i : Tetrad) :=
  fderiv ℝ ψ x (Cartan.axis E (slot n i) x)

def toChart (E : Frame n) (x : Point n) (d : Tetrad → TwoSpin) :
    Point n →L[ℝ] TwoSpin :=
  ∑ i : Tetrad, ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n+1) => ℝ)
    (slot n i)).comp (E x).symm.toContinuousLinearMap).smulRight (d i)

theorem toChart_axis (three : n = 3) (E : Frame n) (x : Point n)
    (d : Tetrad → TwoSpin) (a : Tetrad) :
    toChart E x d (Cartan.axis E (slot n a) x) = d a := by
  have inj : Function.Injective (slot n) := by
    subst n
    intro i j
    revert i j
    decide
  simp only [toChart,Cartan.axis,sum_apply,
    ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.symm_apply_apply,
    ContinuousLinearMap.proj_apply, Pi.single_apply, inj.eq_iff, ite_smul, zero_smul,
    one_smul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

end
end Physics.LocalSymbol

namespace Physics.FreeMotion
open Palomar
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000

/-! # Tidal trace in a moving frame

The trace below uses the curvature endomorphism with the first index raised.
-/

variable {n : ℕ} {H : ℝ} {V : Spacetime}

def normForm (u : Point n) : ℝ := ∑ i, Cartan.sign i * (u i)^2

/-- The coefficient of the j-th separation component in R(·,u)u. -/
def tide (v : Palomar.Patch n) (x u : Point n) (a j : Fin (n+1)) : ℝ :=
  ∑ i, ∑ b, Cartan.sign a * Cartan.curvature v.E v.Γ x a b j i * u b * u i

/-- The vacuum equation transfers by local equality of connections. -/
theorem ricci (adm : Cartan.accepts H V) {x : Point V.1} (hx : x ∈ V.2.U)
    (b i : Fin (V.1+1)) :
    (∑ a, Cartan.sign a * Cartan.curvature V.2.E V.2.Γ x a b a i) =
      3 * H^2 * Cartan.metric b i := by
  obtain ⟨m,v⟩ := V
  obtain rfl : m = 3 := Cartan.onlyThree H m adm.1
  obtain ⟨reg,eq,k⟩ := (vacuumGeometry H v).mp adm
  have e : Cartan.curvature v.E v.Γ x = Cartan.curvature v.E
      (fun y a b c => (Cartan.bracket v.E y a b c - Cartan.bracket v.E y b c a +
        Cartan.bracket v.E y c a b) / 2) x :=
    FieldTheory.Cartan.FieldVacuum.curvature_congr v.E reg.1 eq hx
  simp only [e]
  exact k x hx b i

theorem trace_eq (adm : Cartan.accepts H V) {x : Point V.1} (hx : x ∈ V.2.U)
    (u : Point V.1) :
    ∑ a, tide V.2 x u a a = 3 * H^2 * normForm u := by
  unfold tide normForm
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul,ricci adm hx,Cartan.metric,mul_ite,ite_mul,
    mul_zero,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  ring

theorem trace_neg {h : Cal} (adm : Cartan.accepts h.val V)
    {x : Point V.1} (hx : x ∈ V.2.U) {u : Point V.1} (unit : normForm u = -1) :
    ∑ a, tide V.2 x u a a < 0 := by
  rw [trace_eq adm hx,unit,mul_neg_one]
  exact neg_neg_of_pos (mul_pos (by norm_num) (pow_pos h.property _))

theorem trace_ne_zero {h : Cal} (adm : Cartan.accepts h.val V)
    {x : Point V.1} (hx : x ∈ V.2.U) {u : Point V.1} (unit : normForm u = -1) :
    ∑ a, tide V.2 x u a a ≠ 0 := (trace_neg adm hx unit).ne

theorem exists_tide {h : Cal} (adm : Cartan.accepts h.val V)
    {x : Point V.1} (hx : x ∈ V.2.U) {u : Point V.1} (unit : normForm u = -1) :
    ∃ a, tide V.2 x u a a ≠ 0 := by
  obtain ⟨a,_,e⟩ := Finset.exists_ne_zero_of_sum_ne_zero (trace_ne_zero adm hx unit)
  exact ⟨a,e⟩

/-- Smoothness of the axes implies smoothness of the linear frame. -/
theorem frame_c2 {v : Palomar.Patch n} (reg : Cartan.regular v)
    {x : Point n} (hx : x ∈ v.U) :
    ContDiffAt ℝ 2 (fun z => (v.E z).toContinuousLinearMap) x := by
  let p (i : Fin (n+1)) : Point n →L[ℝ] ℝ := ContinuousLinearMap.proj i
  let L (i : Fin (n+1)) := ContinuousLinearMap.smulRightL ℝ (Point n) (Point n) (p i)
  have e : (fun z => (v.E z).toContinuousLinearMap) =
      fun z => ∑ i, L i (Cartan.axis v.E i z) := by
    funext z
    ext w : 1
    rw [sum_apply]
    have collapse : ∑ i, w i • (Pi.single i 1 : Point n) = w := by
      ext j
      simp [Finset.sum_apply,Pi.single_apply]
    change v.E z w = ∑ i, w i • v.E z (Pi.single i 1)
    simp only [← map_smul,← map_sum,collapse]
  rw [e]
  exact ContDiffAt.sum fun i _ => (L i).contDiff.comp_contDiffAt x (reg.2.2.2.1 x hx i)

theorem inverse_c2 {v : Palomar.Patch n} (reg : Cartan.regular v)
    {x : Point n} (hx : x ∈ v.U) :
    ContDiffAt ℝ 2 (fun z => (v.E z).symm.toContinuousLinearMap) x := by
  have h := (contDiffAt_map_inverse (v.E x) (n:=2)).comp x (frame_c2 reg hx)
  simpa only [Function.comp_def,ContinuousLinearMap.inverse_equiv] using h

theorem bracket_c1 {v : Palomar.Patch n} (reg : Cartan.regular v)
    {x : Point n} (hx : x ∈ v.U) (i j k : Fin (n+1)) :
    ContDiffAt ℝ 1 (fun z => Cartan.bracket v.E z i j k) x := by
  have ax := reg.2.2.2.1 x hx
  have t (a b : Fin (n+1)) : ContDiffAt ℝ 1
      (fun z => fderiv ℝ (Cartan.axis v.E a) z (Cartan.axis v.E b z)) x :=
    ((ax a).fderiv_right (by norm_num : (1:ℕ∞ω)+1 ≤ 2)).clm_apply
      ((ax b).of_le (by norm_num))
  have h := ((inverse_c2 reg hx).of_le (by norm_num : (1:ℕ∞ω) ≤ 2)).clm_apply
    ((t j i).sub (t i j))
  exact contDiffAt_const.mul ((contDiffAt_pi.mp h) k)

/-- The accepted connection is C¹ on the open patch. -/
theorem connection_c1 (adm : Cartan.accepts H V) {x : Point V.1} (hx : x ∈ V.2.U)
    (i j k : Fin (V.1+1)) :
    ContDiffAt ℝ 1 (fun z => V.2.Γ z i j k) x := by
  obtain ⟨m,v⟩ := V
  obtain rfl : m = 3 := Cartan.onlyThree H m adm.1
  obtain ⟨reg,eq,_⟩ := (vacuumGeometry H v).mp adm
  have c := bracket_c1 reg hx
  refine ContDiffAt.congr_of_eventuallyEq
    ((((c i j k).sub (c j k i)).add (c k i j)).div_const 2) ?_
  filter_upwards [reg.1.mem_nhds hx] with z hz
  exact congrFun (congrFun (congrFun (eq hz) i) j) k

/-- The frame and connection give continuous curvature components. -/
theorem curvature_continuous (adm : Cartan.accepts H V) {x : Point V.1} (hx : x ∈ V.2.U)
    (a b j i : Fin (V.1+1)) :
    ContinuousAt (fun z => Cartan.curvature V.2.E V.2.Γ z a b j i) x := by
  have c (d e f : Fin (V.1+1)) : ContinuousAt (fun z => V.2.Γ z d e f) x :=
    (connection_c1 adm hx d e f).continuousAt
  have dir (d e : Fin (V.1+1)) :
      ContinuousAt (fun z => Cartan.along V.2.E d (fun w => V.2.Γ w e b a) z) x :=
    ((connection_c1 adm hx e b a).continuousAt_fderiv one_ne_zero).clm_apply
      ((adm.2.1.2.2.2.1 x hx d).continuousAt)
  unfold Cartan.curvature
  refine ((dir j i).sub (dir i j)).add ?_
  refine tendsto_finsetSum _ fun k _ => ?_
  exact continuousAt_const.mul ((((c i b k).mul (c j k a)).sub
    ((c j b k).mul (c i k a))).sub
    ((bracket_c1 adm.2.1 hx j i k).continuousAt.mul (c k b a)))

/-- Joint continuity in event and velocity. -/
theorem tide_along {T : Type*} [TopologicalSpace T] {t : T}
    (adm : Cartan.accepts H V) {x u : T → Point V.1} (hx : x t ∈ V.2.U)
    (cx : ContinuousAt x t) (cu : ContinuousAt u t) (a j : Fin (V.1+1)) :
    ContinuousAt (fun s => tide V.2 (x s) (u s) a j) t := by
  unfold tide
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun b _ => ?_
  exact ((continuousAt_const.mul ((curvature_continuous adm hx a b j i).comp cx)).mul
    (continuousAt_pi.mp cu b)).mul (continuousAt_pi.mp cu i)

theorem tide_continuous (adm : Cartan.accepts H V) {x : Point V.1} (hx : x ∈ V.2.U)
    (u : Point V.1) (a j : Fin (V.1+1)) :
    ContinuousAt (fun z => tide V.2 z u a j) x :=
  tide_along (x:=id) (u:=fun _ => u) adm hx continuousAt_id continuousAt_const a j

theorem tide_joint (adm : Cartan.accepts H V) {x : Point V.1} (hx : x ∈ V.2.U)
    (u : Point V.1) :
    ContinuousAt (fun p : Point V.1 × Point V.1 => tide V.2 p.1 p.2) (x,u) :=
  continuousAt_pi.mpr fun a => continuousAt_pi.mpr fun j =>
    tide_along (x:=Prod.fst) (u:=Prod.snd) (t:=(x,u)) adm hx
      continuous_fst.continuousAt continuous_snd.continuousAt a j

end
end Physics.FreeMotion

namespace Physics.FreeMotion
open scoped Topology

/-- A C¹ autonomous field determines a unique local trajectory through p.
The time interval may shrink to keep the trajectory inside the given open
domain. Uniqueness concerns germs at the initial time. -/
theorem localPath {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {F : E → E} {p : E} {U : Set E}
    (h : ContDiffAt ℝ 1 F p) (op : IsOpen U) (hp : p ∈ U) :
    ∃ (r : ℝ) (γ : ℝ → E), 0 < r ∧ γ 0 = p ∧
      (∀ t ∈ Set.Ioo (-r) r, γ t ∈ U ∧ HasDerivAt γ (F (γ t)) t) ∧
      ∀ δ : ℝ → E, δ 0 = p →
        (∀ᶠ t in 𝓝 0, HasDerivAt δ (F (δ t)) t) → γ =ᶠ[𝓝 0] δ := by
  have := FiniteDimensional.complete ℝ E
  obtain ⟨γ,initial,ε,pos,solves⟩ :=
    h.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  rw [zero_sub,zero_add] at solves
  have ode : ∀ᶠ t in 𝓝 0, HasDerivAt γ (F (γ t)) t :=
    Filter.eventually_of_mem (Ioo_mem_nhds (neg_lt_zero.mpr pos) pos) solves
  have cont := ode.self_of_nhds.continuousAt
  have inside : ∀ᶠ t in 𝓝 0, γ t ∈ U :=
    cont.preimage_mem_nhds (op.mem_nhds (initial.symm ▸ hp))
  obtain ⟨r,hr,segment⟩ := Metric.eventually_nhds_iff_ball.mp (inside.and ode)
  rw [Real.ball_eq_Ioo,zero_sub,zero_add] at segment
  refine ⟨r,γ,hr,initial,segment,?_⟩
  intro δ start dδ
  obtain ⟨K,V,hV,lip⟩ := h.exists_lipschitzOnWith
  have hγ : ∀ᶠ t in 𝓝 0, γ t ∈ V := cont.preimage_mem_nhds (initial.symm ▸ hV)
  have hδ : ∀ᶠ t in 𝓝 0, δ t ∈ V :=
    dδ.self_of_nhds.continuousAt.preimage_mem_nhds (start.symm ▸ hV)
  exact ODE_solution_unique_of_eventually (v := fun _ => F) (s := fun _ => V)
    (K := K) (Filter.Eventually.of_forall fun _ => lip) (ode.and hγ) (dδ.and hδ)
    (initial.trans start.symm)

end Physics.FreeMotion

namespace Physics.FreeMotion
open scoped Topology

/-- Two solutions agreeing at one time agree on their common open interval.
    The local Lipschitz bound may depend on time. -/
theorem uniqueOn {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : E → E} {γ δ : ℝ → E} {I : Set ℝ} {a : ℝ}
    (op : IsOpen I) (conn : IsPreconnected I) (ha : a ∈ I) (ini : γ a = δ a)
    (cg : ∀ t ∈ I, ContDiffAt ℝ 1 F (γ t))
    (dg : ∀ t ∈ I, HasDerivAt γ (F (γ t)) t)
    (dd : ∀ t ∈ I, HasDerivAt δ (F (δ t)) t) : Set.EqOn γ δ I := by
  let U := {t ∈ I | γ t = δ t}
  let W := {t ∈ I | γ t ≠ δ t}
  have ou : IsOpen U := by
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro t ⟨ht,e⟩
    obtain ⟨K,V,hV,lip⟩ := (cg t ht).exists_lipschitzOnWith
    have hγ : ∀ᶠ s in 𝓝 t, HasDerivAt γ (F (γ s)) s ∧ γ s ∈ V :=
      (Filter.eventually_of_mem (op.mem_nhds ht) dg).and
        ((dg t ht).continuousAt.preimage_mem_nhds hV)
    have hδ : ∀ᶠ s in 𝓝 t, HasDerivAt δ (F (δ s)) s ∧ δ s ∈ V :=
      (Filter.eventually_of_mem (op.mem_nhds ht) dd).and
        ((dd t ht).continuousAt.preimage_mem_nhds (e ▸ hV))
    have eq := ODE_solution_unique_of_eventually (v := fun _ => F) (s := fun _ => V)
      (K := K) (Filter.Eventually.of_forall fun _ => lip) hγ hδ e
    exact Filter.inter_mem (op.mem_nhds ht) eq
  have ow : IsOpen W := by
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro t ⟨ht,ne⟩
    exact Filter.inter_mem (op.mem_nhds ht)
      (((dg t ht).continuousAt.ne_iff_eventually_ne (dd t ht).continuousAt).mp ne)
  have disj : Disjoint U W := Set.disjoint_left.mpr fun _ h k => k.2 h.2
  have cover : I ⊆ U ∪ W := fun t ht =>
    (eq_or_ne (γ t) (δ t)).imp (fun e => ⟨ht,e⟩) (fun e => ⟨ht,e⟩)
  have sub := conn.subset_left_of_subset_union ou ow disj cover ⟨a,ha,ha,ini⟩
  exact fun _ ht => (sub ht).2

end Physics.FreeMotion

namespace Physics.FreeMotion
open Palomar
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000

variable {n : ℕ} {H : ℝ} {V : Spacetime}

abbrev State (n : ℕ) := Point n × Point n

/-- Parallel transport of the tangent in the moving frame, with the last connection index lowered. -/
def accel (v : Palomar.Patch n) (x u : Point n) (a : Fin (n+1)) : ℝ :=
  - Cartan.sign a * ∑ i, ∑ j, u i * u j * v.Γ x i j a

/-- Geodesic spray in the moving frame. -/
def spray (v : Palomar.Patch n) (p : State n) : State n :=
  (v.E p.1 p.2, accel v p.1 p.2)

theorem sprayC1 (adm : Cartan.accepts H V) {p : State V.1} (hp : p.1 ∈ V.2.U) :
    ContDiffAt ℝ 1 (spray V.2) p := by
  have c : ContDiffAt ℝ 1 (fun q : State V.1 =>
      (V.2.E q.1).toContinuousLinearMap) p :=
    ((frame_c2 adm.2.1 hp).of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).comp p
      contDiffAt_fst
  refine (c.clm_apply contDiffAt_snd).prodMk (contDiffAt_pi.mpr fun a => ?_)
  have coord (i : Fin (V.1+1)) : ContDiffAt ℝ 1 (fun q : State V.1 => q.2 i) p :=
    contDiffAt_pi.mp contDiffAt_snd i
  exact contDiffAt_const.mul (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
    ((coord i).mul (coord j)).mul ((connection_c1 adm hp i j a).comp p contDiffAt_fst))

theorem skew_work {v : Palomar.Patch n} (reg : Cartan.regular v)
    {x : Point n} (hx : x ∈ v.U) (u : Point n) (i : Fin (n+1)) :
    (∑ a, ∑ j, u a * (u i * u j * v.Γ x i j a)) = 0 := by
  suffices k : (∑ a, ∑ j, u a * (u i * u j * v.Γ x i j a)) =
      -(∑ a, ∑ j, u a * (u i * u j * v.Γ x i j a)) by linarith
  conv_rhs => rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [reg.2.2.1 x hx i j a]
  ring

theorem energy_rate {v : Palomar.Patch n} (reg : Cartan.regular v)
    {x : Point n} (hx : x ∈ v.U) (u : Point n) :
    ∑ a, Cartan.sign a * (2 * u a ^ (2-1) * accel v x u a) = 0 := by
  calc
    _ = -2 * ∑ a, ∑ i, ∑ j, u a * (u i * u j * v.Γ x i j a) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [accel,← Finset.mul_sum,Cartan.sign]
      split <;> ring
    _ = 0 := by rw [Finset.sum_comm]; simp only [skew_work reg hx, Finset.sum_const_zero, mul_zero]

theorem energy_const {v : Palomar.Patch n} (reg : Cartan.regular v)
    {γ : ℝ → State n} {t : ℝ} (ht : (γ t).1 ∈ v.U)
    (d : HasDerivAt γ (spray v (γ t)) t) :
    HasDerivAt (fun s => normForm (γ s).2) 0 t := by
  have du : HasDerivAt (fun s => (γ s).2) (accel v (γ t).1 (γ t).2) t :=
    (ContinuousLinearMap.snd ℝ (Point n) (Point n)).hasFDerivAt.comp_hasDerivAt t d
  have k := HasDerivAt.fun_sum (u := Finset.univ)
    (fun a _ => ((hasDerivAt_pi.mp du a).pow 2).const_mul (Cartan.sign a))
  simpa only [Nat.cast_ofNat,energy_rate reg ht,Pi.pow_apply,normForm] using k

def Runs (v : Palomar.Patch n) (r : ℝ) (γ : ℝ → State n) : Prop :=
  ∀ t ∈ Set.Ioo (-r) r, (γ t).1 ∈ v.U ∧ HasDerivAt γ (spray v (γ t)) t

theorem fall (adm : Cartan.accepts H V) {x : Point V.1} (hx : x ∈ V.2.U)
    {u : Point V.1} {k : ℝ} (hu : normForm u = k) :
    ∃ (r : ℝ) (γ : ℝ → State V.1), 0 < r ∧ γ 0 = (x,u) ∧ Runs V.2 r γ ∧
      ∀ t ∈ Set.Ioo (-r) r, normForm (γ t).2 = k := by
  obtain ⟨r,γ,hr,g0,run,_⟩ := localPath (sprayC1 adm (p := (x,u)) hx)
    (adm.2.1.1.preimage (continuous_fst (Y := Point V.1))) hx
  refine ⟨r,γ,hr,g0,run,fun t ht => ?_⟩
  have k (s : ℝ) (hs : s ∈ Set.Ioo (-r) r) :=
    energy_const adm.2.1 (run s hs).1 (run s hs).2
  have e := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun s hs => (k s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (k s hs).deriv) ht (show 0 ∈ Set.Ioo (-r) r from ⟨neg_lt_zero.mpr hr,hr⟩)
  exact e.trans (by rw [g0]; exact hu)

end
end Physics.FreeMotion

namespace Physics.FreeMotion
open Palomar

/-- The connection of an accepted patch has zero torsion. -/
theorem bracket_connection {H : ℝ} {V : Spacetime} (adm : Cartan.accepts H V)
    {x : Point V.1} (hx : x ∈ V.2.U) (i a j : Fin (V.1+1)) :
    Cartan.bracket V.2.E x i a j = V.2.Γ x i a j - V.2.Γ x a i j := by
  obtain ⟨n,v⟩ := V
  obtain rfl : n = 3 := Cartan.onlyThree H n adm.1
  obtain ⟨_,eq,_⟩ := (vacuumGeometry H v).mp adm
  have skew (b c d : Fin 4) : Cartan.bracket v.E x b c d = -Cartan.bracket v.E x c b d := by
    simp only [Cartan.bracket,map_sub,Pi.sub_apply]
    ring
  have e := FieldTheory.Projections.solder_contorsion (Cartan.bracket v.E x) skew
  change Cartan.bracket v.E x i a j = v.Γ x i a j - v.Γ x a i j
  rw [eq hx]
  exact (congrFun (congrFun (congrFun e i) a) j).symm

/-- The bracket term in the moving frame gives the existing geodesic
acceleration. The part skew in the two velocity indices drops out. -/
theorem force {H : ℝ} {V : Spacetime} (adm : Cartan.accepts H V)
    {x : Point V.1} (hx : x ∈ V.2.U) (u : Point V.1) (a : Fin (V.1+1)) :
    Cartan.sign a * (∑ i, ∑ j, u i * u j * Cartan.bracket V.2.E x i a j) =
      accel V.2 x u a := by
  have skew := adm.2.1.2.2.1 x hx
  have cancel : (∑ i, ∑ j, u i * u j * V.2.Γ x a i j) = 0 := by
    suffices k : (∑ i, ∑ j, u i * u j * V.2.Γ x a i j) =
        -(∑ i, ∑ j, u i * u j * V.2.Γ x a i j) by linarith
    conv_rhs => rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [skew a i j]
    ring
  have term (i j : Fin (V.1+1)) : u i * u j * Cartan.bracket V.2.E x i a j =
      -(u i * u j * V.2.Γ x i j a) - u i * u j * V.2.Γ x a i j := by
    rw [bracket_connection adm hx,skew i a j]
    ring
  simp only [term,Finset.sum_sub_distrib,Finset.sum_neg_distrib,cancel,sub_zero,
    accel,mul_neg,neg_mul]

end Physics.FreeMotion

/-! # The Hamiltonian from the Weyl symbol

In the real principal symbol convention the Hamiltonian is minus half the determinant.
The zero level is characteristic. Unit timelike trajectories lie on the level −1/2.
-/

namespace Physics.FreeMotion
open Palomar AnySpacetime LocalSymbol
open scoped Matrix Topology
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 180000
variable {n : ℕ} {H : ℝ} {V : Spacetime}

def energy (p : Point n) : ℝ := normForm p / 2

def symbol (p : Point n) : Spin.W :=
  grad (fun a => (p (LocalSymbol.slot n a) : ℂ))

/-- Changing the derivative by a rank-one tensor isolates the principal
symbol and cancels the whole connection term. -/
theorem principal_symbol (B : Br) (d : Spin.Tetrad → TwoSpin)
    (ψ w : TwoSpin) (p : Point n) :
    weyl B (fun a => d a + (p (LocalSymbol.slot n a) : ℂ) • w) ψ -
      weyl B d ψ = symbol p *ᵥ w := by
  simp only [weyl_eq,symbol,grad,Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.sum_mulVec,
    Matrix.smul_mulVec,Finset.sum_add_distrib]
  abel

/-- A smooth perturbation of compact support realizes the derivative at fixed field value. -/
theorem symbol_jet (adm : Cartan.accepts H V) {x : Point V.1} (hx : x ∈ V.2.U)
    (p : Point V.1) (w : TwoSpin) :
    ∃ f, CompactProbe V.2.U f ∧ f x = 0 ∧
      (∀ a, differential V.2.E f x a = (p (LocalSymbol.slot V.1 a) : ℂ) • w) ∧
      ∀ ψ : Point V.1 → TwoSpin, DifferentiableAt ℝ ψ x →
        weyl (LocalSymbol.brackets V.2.E x) (differential V.2.E (ψ+f) x) ((ψ+f) x) -
        weyl (LocalSymbol.brackets V.2.E x) (differential V.2.E ψ x) (ψ x) =
          symbol p *ᵥ w := by
  let d := fun a => (p (LocalSymbol.slot V.1 a) : ℂ) • w
  obtain ⟨f,t,z,h⟩ := localJet (adm.2.1.1.mem_nhds hx) 0 (toChart V.2.E x d)
  have eq (a) : differential V.2.E f x a = d a := by
    rw [differential,h.fderiv,toChart_axis (Cartan.onlyThree _ _ adm.1)]
  refine ⟨f,t,z,eq,fun ψ diff => ?_⟩
  have sum : differential V.2.E (ψ+f) x =
      fun a => differential V.2.E ψ x a + d a := by
    funext a
    rw [← eq a,differential,fderiv_add diff h.differentiableAt]
    rfl
  rw [sum,Pi.add_apply,z,add_zero]
  exact principal_symbol _ _ _ _ _

theorem det_symbol (three : n = 3) (p : Point n) :
    (symbol p).det = -(normForm p : ℂ) := by
  subst n
  have s0 : LocalSymbol.spatial 3 0 = 1 := rfl
  have s1 : LocalSymbol.spatial 3 1 = 2 := rfl
  have s2 : LocalSymbol.spatial 3 2 = 3 := rfl
  simp only [symbol,grad,Fintype.sum_sum_type,Finset.univ_unique,Finset.sum_singleton,
    Fin.sum_univ_three,LocalSymbol.slot,S,Sum.elim_inl,Sum.elim_inr,s0,s1,s2,sb0,sb1,sb2]
  apply Complex.ext <;>
    simp [Matrix.det_fin_two,pow_two,normForm,Fin.sum_univ_four,Cartan.sign] <;> ring

theorem energy_eq (three : n = 3) (p : Point n) :
    energy p = -(grad (fun a => (p (LocalSymbol.slot n a) : ℂ))).det.re / 2 := by
  change energy p = -(symbol p).det.re / 2
  rw [det_symbol three]
  simp [energy]

theorem dispersion (adm : Cartan.accepts H V) (p : Point V.1) :
    energy p = -(grad (fun a => (p (LocalSymbol.slot V.1 a) : ℂ))).det.re / 2 :=
  energy_eq (Cartan.onlyThree _ _ adm.1) p

/-- A nonzero polarization is annihilated precisely on the null cone. -/
theorem characteristic (adm : Cartan.accepts H V) (p : Point V.1) :
    (∃ w : TwoSpin, w ≠ 0 ∧ symbol p *ᵥ w = 0) ↔ normForm p = 0 := by
  rw [Matrix.exists_mulVec_eq_zero_iff,det_symbol (Cartan.onlyThree _ _ adm.1)]
  simp

/-- Differential of the Hamiltonian in an arbitrary momentum direction. -/
theorem dispersion_gradient (p w : Point n) :
    HasDerivAt (fun t : ℝ => energy (p + t • w))
      (∑ a, Cartan.sign a * p a * w a) 0 := by
  have d (a : Fin (n+1)) : HasDerivAt (fun t : ℝ => (p + t • w) a) (w a) 0 := by
    simpa only [id_eq,one_mul,Pi.add_apply,Pi.smul_apply,smul_eq_mul] using
      (((hasDerivAt_id' (0:ℝ)).mul_const (w a)).const_add (p a))
  have h := (HasDerivAt.fun_sum (u:=Finset.univ)
    (fun a _ => ((d a).pow 2).const_mul (Cartan.sign a))).div_const 2
  rw [Finset.sum_div] at h
  convert! h using 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp
  ring

end
end Physics.FreeMotion

namespace Physics.FreeMotion
open Palomar
open scoped Topology Matrix
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000

variable {n : ℕ} {H : ℝ} {V : Spacetime}

/-- Lower a frame velocity to the components of its momentum. -/
def momentum (u : Point n) : Point n := fun i => Cartan.sign i * u i

theorem momentum_norm (u : Point n) : normForm (momentum u) = normForm u := by
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [momentum,Cartan.sign]
  split <;> ring

/-- Recover the velocity from a derivative of the determinant. -/
def groupVelocity (p : Point n) (i : Fin (n+1)) : ℝ :=
  deriv (fun t : ℝ => -(symbol (p + t • Pi.single i 1)).det.re / 2) 0

theorem velocity_eq (three : n = 3) (u : Point n) :
    groupVelocity (momentum u) = u := by
  funext i
  have e (p : Point n) : -(symbol p).det.re / 2 = energy p :=
    (energy_eq three p).symm
  unfold groupVelocity
  simp only [e, (dispersion_gradient _ _).deriv]
  simp only [Pi.single_apply,mul_ite,mul_zero,mul_one,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true,momentum,Cartan.sign]
  split <;> ring

/-- Hamilton's equations in the moving frame use the momentum gradient
    of the determinant and the frame bracket. The state stores raised momentum. -/
def hamilton (E : Frame n) (p : State n) : State n :=
  let v := groupVelocity (momentum p.2)
  (E p.1 v, fun a => Cartan.sign a *
    ∑ i, ∑ j, v i * p.2 j * Cartan.bracket E p.1 i a j)

theorem hamilton_eq (adm : Cartan.accepts H V) {p : State V.1} (hx : p.1 ∈ V.2.U) :
    hamilton V.2.E p = spray V.2 p := by
  simp only [hamilton,velocity_eq (Cartan.onlyThree H _ adm.1),force adm hx,spray]

/-- Local evolution from the initial state on the specified interval. -/
def Evolves (v : Palomar.Patch n) (r : ℝ) (p : State n) (γ : ℝ → State n) : Prop :=
  γ 0 = p ∧ ∀ t ∈ Set.Ioo (-r) r, (γ t).1 ∈ v.U ∧
    HasDerivAt γ (hamilton v.E (γ t)) t

theorem evolves_iff (adm : Cartan.accepts H V) {r : ℝ} {p : State V.1}
    {γ : ℝ → State V.1} :
    Evolves V.2 r p γ ↔ γ 0 = p ∧ Runs V.2 r γ := by
  refine and_congr_right fun _ => forall_congr' fun t => forall_congr' fun _ =>
    and_congr_right fun ht => ?_
  rw [hamilton_eq adm (p := γ t) ht]

end
end Physics.FreeMotion

namespace Physics.FreeMotion
open Palomar
open scoped Topology Matrix

/-- A strict sign on the tangent persists on nearby nonzero chords for a continuous homogeneous quadratic form. -/
private theorem chord {γ : ℝ → Point 3} {x v : Point 3}
    (initial : γ 0 = x) (d : HasDerivAt γ v 0)
    (q : Point 3 → ℝ) (cq : Continuous q)
    (scale : ∀ (a : ℝ) (w : Point 3), q (a • w) = a^2 * q w) (pos : 0 < q v) :
    ∀ᶠ t in 𝓝 (0 : ℝ), t ≠ 0 → 0 < q (γ t - x) := by
  have sign := (cq.continuousAt.tendsto.comp d.tendsto_slope_zero).eventually
    (lt_mem_nhds pos)
  apply (eventually_nhdsWithin_iff (s := ({0} : Set ℝ)ᶜ) (p := fun t => 0 < q (γ t - x))).mp
  filter_upwards [sign] with t ht
  change 0 < q (t⁻¹ • (γ (0+t) - γ 0)) at ht
  rw [zero_add,initial,scale] at ht
  exact pos_of_mul_pos_right ht (sq_nonneg _)

/-- The two velocities force a locally isolated intersection, with separate times for each curve. -/
theorem transverse {E : Frame 3} {x : Point 3} {γ δ : ℝ → Point 3}
    (g0 : γ 0 = x) (d0 : δ 0 = x)
    {u w : Point 3} (posU : 0 < (u 0)^2 - 4*(u 1)^2)
    (negW : (w 0)^2 - 4*(w 1)^2 < 0)
    (dg : HasDerivAt γ (E x u) 0)
    (dd : HasDerivAt δ (E x w) 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ s ∈ Set.Ioo (-r) r, ∀ t ∈ Set.Ioo (-r) r,
      γ s = δ t → s = 0 ∧ t = 0 := by
  let q : Point 3 → ℝ := fun w => ((E x).symm w 0)^2 - 4 * ((E x).symm w 1)^2
  have cq : Continuous q := by unfold q; fun_prop
  have scale (a : ℝ) (w : Point 3) : q (a • w) = a^2 * q w := by
    simp only [q,map_smul,Pi.smul_apply,smul_eq_mul]
    ring
  have origin : q 0 = 0 := by simp [q]
  have pos := chord g0 dg q cq scale (by simpa [q] using posU)
  have neg := chord d0 dd (fun w => -q w) cq.neg
    (by intro a w; rw [scale,mul_neg]) (by simpa [q] using negW)
  obtain ⟨r,hr,sign⟩ := Metric.eventually_nhds_iff_ball.mp (pos.and neg)
  rw [Real.ball_eq_Ioo,zero_sub,zero_add] at sign
  refine ⟨r,hr,?_⟩
  intro s hs t ht meet
  have first : s = 0 := by
    by_contra ns
    have h := (sign s hs).1 ns
    rw [meet] at h
    by_cases nt : t = 0
    · rw [nt,d0,sub_self,origin] at h
      exact lt_irrefl _ h
    · exact (not_lt_of_ge h.le) (neg_pos.mp ((sign t ht).2 nt))
  refine ⟨first,?_⟩
  by_contra nt
  have h := (sign t ht).2 nt
  rw [← meet,first,g0,sub_self,origin,neg_zero] at h
  exact lt_irrefl _ h

end Physics.FreeMotion

namespace Physics.FreeMotion
open Palomar
open scoped Topology Matrix
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000

variable {n : ℕ} {H : ℝ} {V : Spacetime}

/-- All solutions from a fixed launch agree on the whole interval. -/
theorem deterministic (adm : Cartan.accepts H V) {r : ℝ} (hr : 0 < r)
    {γ δ : ℝ → State V.1} (g : Runs V.2 r γ) (d : Runs V.2 r δ)
    (same : γ 0 = δ 0) : Set.EqOn γ δ (Set.Ioo (-r) r) :=
  uniqueOn isOpen_Ioo isPreconnected_Ioo ⟨neg_lt_zero.mpr hr,hr⟩ same
    (fun t ht => sprayC1 adm (g t ht).1)
    (fun t ht => (g t ht).2) (fun t ht => (d t ht).2)

/-- The sign of the time component fixes the future orientation in this
frame. The null case also has nonzero velocity everywhere. -/
def LevelRun (k : ℝ) (v : Palomar.Patch n) (r : ℝ) (γ : ℝ → State n) : Prop :=
  Runs v r γ ∧ ∀ t ∈ Set.Ioo (-r) r, normForm (γ t).2 = k ∧ 0 < (γ t).2 0

variable {k : ℝ}

/-- Two motions on the same patch, with separate time parameters. -/
theorem crossing (hk : k = -1 ∨ k = 0) (adm : Cartan.accepts H V) {x : Point V.1} (hx : x ∈ V.2.U) :
    ∃ (R : ℝ) (γ δ : ℝ → State V.1), 0 < R ∧
      LevelRun k V.2 R γ ∧ LevelRun k V.2 R δ ∧ (γ 0).1 = x ∧ (δ 0).1 = x ∧
      ∀ s ∈ Set.Ioo (-R) R, ∀ t ∈ Set.Ioo (-R) R,
        (γ s).1 = (δ t).1 → s = 0 ∧ t = 0 := by
  obtain ⟨m,v⟩ := V
  obtain rfl : m = 3 := Cartan.onlyThree H m adm.1
  have pair : ∃ u w : Point 3, normForm u = k ∧ normForm w = k ∧
      0 < u 0 ∧ 0 < w 0 ∧ 0 < (u 0)^2 - 4*(u 1)^2 ∧ (w 0)^2 - 4*(w 1)^2 < 0 := by
    rcases hk with rfl | rfl
    · exact ⟨![1,0,0,0],![5/4,3/4,0,0],by
        norm_num [normForm,Cartan.sign,Fin.sum_univ_succ]⟩
    · exact ⟨![1,0,1,0],![1,1,0,0],by
        norm_num [normForm,Cartan.sign,Fin.sum_univ_succ]⟩
  obtain ⟨u,w,hu,hw,fu,fw,pos,neg⟩ := pair
  obtain ⟨a,γ,ha,ig,g,ug⟩ := fall adm hx hu
  obtain ⟨b,δ,hb,id',d,ud⟩ := fall adm hx hw
  have dg := (g 0 ⟨neg_lt_zero.mpr ha,ha⟩).2
  have dd := (d 0 ⟨neg_lt_zero.mpr hb,hb⟩).2
  rw [ig] at dg
  rw [id'] at dd
  have g0 : (γ 0).1 = x := by rw [ig]
  have d0 : (δ 0).1 = x := by rw [id']
  let fst := ContinuousLinearMap.fst ℝ (Point 3) (Point 3)
  obtain ⟨c,hc,iso⟩ := transverse (E := v.E) (γ := fun s => (γ s).1)
    (δ := fun t => (δ t).1) g0 d0 pos neg
    (fst.hasFDerivAt.comp_hasDerivAt 0 dg) (fst.hasFDerivAt.comp_hasDerivAt 0 dd)
  have fg : ∀ᶠ s in 𝓝 (0:ℝ), 0 < (γ s).2 0 :=
    (continuousAt_pi.mp dg.continuousAt.snd 0).eventually
      (lt_mem_nhds (show 0 < (γ 0).2 0 by rw [ig]; exact fu))
  have fd : ∀ᶠ t in 𝓝 (0:ℝ), 0 < (δ t).2 0 :=
    (continuousAt_pi.mp dd.continuousAt.snd 0).eventually
      (lt_mem_nhds (show 0 < (δ 0).2 0 by rw [id']; exact fw))
  obtain ⟨e,he,both⟩ := Metric.eventually_nhds_iff_ball.mp (fg.and fd)
  rw [Real.ball_eq_Ioo,zero_sub,zero_add] at both
  let R := min a (min b (min c e))
  have sub {e : ℝ} (le : R ≤ e) : Set.Ioo (-R) R ⊆ Set.Ioo (-e) e :=
    Set.Ioo_subset_Ioo (neg_le_neg le) le
  have ga := sub (e := a) (min_le_left _ _)
  have db := sub (e := b) (le_trans (min_le_right _ _) (min_le_left _ _))
  have ce : R ≤ min c e := le_trans (min_le_right _ _) (min_le_right _ _)
  have cc := sub (ce.trans (min_le_left _ _))
  have ee := sub (ce.trans (min_le_right _ _))
  exact ⟨R,γ,δ,lt_min ha (lt_min hb (lt_min hc he)),
    ⟨fun s h => g s (ga h),fun s h => ⟨ug s (ga h),(both s (ee h)).1⟩⟩,
    ⟨fun t h => d t (db h),fun t h => ⟨ud t (db h),(both t (ee h)).2⟩⟩,g0,d0,
    fun s hs t ht => iso s (cc hs) t (cc ht)⟩

def shift {E : Type} (γ : ℝ → E) (a : ℝ) := fun s => γ (s - a)

theorem shifted {R r a : ℝ} (bound : 2*r ≤ R) (ha : a ∈ Set.Ioo 0 r)
    {v : Palomar.Patch n} {γ : ℝ → State n} (g : LevelRun k v R γ) :
    LevelRun k v r (shift γ a) := by
  have sub (s : ℝ) (hs : s ∈ Set.Ioo (-r) r) : s-a ∈ Set.Ioo (-R) R :=
    ⟨by linarith [hs.1,ha.2],by linarith [hs.2,ha.1,ha.2]⟩
  refine ⟨fun s hs => ⟨(g.1 _ (sub s hs)).1,?_⟩,fun s hs => g.2 _ (sub s hs)⟩
  have k := (g.1 _ (sub s hs)).2.scomp s ((hasDerivAt_id' s).sub_const a)
  rw [one_smul] at k
  exact k

/-- Separate initial positions give a single crossing at any two sufficiently small positive times. -/
theorem launch (hk : k = -1 ∨ k = 0) (adm : Cartan.accepts H V) {x : Point V.1} (hx : x ∈ V.2.U) :
    ∃ R : ℝ, 0 < R ∧ ∀ r ∈ Set.Ioc 0 R, ∀ a ∈ Set.Ioo 0 r, ∀ b ∈ Set.Ioo 0 r,
      ∃ γ δ : ℝ → State V.1, LevelRun k V.2 r γ ∧ LevelRun k V.2 r δ ∧
        (γ 0).1 ≠ (δ 0).1 ∧ (γ a).1 = x ∧ (δ b).1 = x ∧
        ∀ s ∈ Set.Ioo (-r) r, ∀ t ∈ Set.Ioo (-r) r,
          (γ s).1 = (δ t).1 → s = a ∧ t = b := by
  obtain ⟨R,γ,δ,pos,g,d,g0,d0,iso⟩ := crossing hk adm hx
  refine ⟨R/2,by positivity,?_⟩
  intro r hr a ha b hb
  have bound : 2*r ≤ R := by linarith [hr.2]
  have sub {c s : ℝ} (hc : c ∈ Set.Ioo 0 r) (hs : s ∈ Set.Ioo (-r) r) :
      s-c ∈ Set.Ioo (-R) R := ⟨by linarith [hs.1,hc.2],by linarith [hs.2,hc.1]⟩
  have meet (s : ℝ) (hs : s ∈ Set.Ioo (-r) r) (t : ℝ) (ht : t ∈ Set.Ioo (-r) r)
      (e : (shift γ a s).1 = (shift δ b t).1) : s = a ∧ t = b := by
    obtain ⟨k,l⟩ := iso _ (sub ha hs) _ (sub hb ht) e
    exact ⟨sub_eq_zero.mp k,sub_eq_zero.mp l⟩
  have zero : (0 : ℝ) ∈ Set.Ioo (-r) r := ⟨neg_lt_zero.mpr hr.1,hr.1⟩
  exact ⟨_,_,shifted bound ha g,shifted bound hb d,fun e => ha.1.ne (meet 0 zero 0 zero e).1,
    by simp only [shift,sub_self,g0],by simp only [shift,sub_self,d0],meet⟩

end
end Physics.FreeMotion

namespace Physics.FreeMotion
open Palomar
open scoped Topology Matrix
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000

variable {n : ℕ} {H : ℝ} {V : Spacetime}

variable {k r a b : ℝ}

/-- A nonconstant trajectory has nonzero velocity throughout its interval. -/
theorem moving (adm : Cartan.accepts H V) {γ : ℝ → State V.1}
    (g : Runs V.2 r γ) (ha : a ∈ Set.Ioo (-r) r) (hb : b ∈ Set.Ioo (-r) r)
    (diff : (γ a).1 ≠ (γ b).1) (t : ℝ) (ht : t ∈ Set.Ioo (-r) r) :
    momentum (γ t).2 ≠ 0 := by
  intro e
  have zero : (γ t).2 = 0 := by
    funext i
    have k := congrFun e i
    simp only [momentum,Pi.zero_apply,Cartan.sign] at k ⊢
    split at k <;> simpa using k
  have stop : spray V.2 (γ t) = 0 := by
    apply Prod.ext
    · simp [spray,zero]
    · funext i
      simp [spray,accel,zero]
  have eq : Set.EqOn γ (fun _ => γ t) (Set.Ioo (-r) r) :=
    uniqueOn isOpen_Ioo isPreconnected_Ioo ht rfl
      (fun s hs => sprayC1 adm (g s hs).1) (fun s hs => (g s hs).2)
      (fun s _ => by rw [stop]; exact hasDerivAt_const _ _)
  exact diff (congrArg Prod.fst ((eq ha).trans (eq hb).symm))

/-- A launch specifies a duration and two initial states. -/
structure Launch (n : ℕ) where
  radius : ℝ
  left : State n
  right : State n

def From (v : Palomar.Patch n) (D : Launch n) (γ δ : ℝ → State n) : Prop :=
  Evolves v D.radius D.left γ ∧ Evolves v D.radius D.right δ

/-- The positions agree at positive elapsed times within the launch interval. -/
def Encounter (r : ℝ) (γ δ : ℝ → State n) (s t : ℝ) (y : Point n) : Prop :=
  s ∈ Set.Ioo 0 r ∧ t ∈ Set.Ioo 0 r ∧ (γ s).1 = y ∧ (δ t).1 = y

def Marks (v : Palomar.Patch n) (D : Launch n) (y : Point n) : Prop :=
  ∃ γ δ, From v D γ δ ∧ ∃ s t, Encounter D.radius γ δ s t y

/-- Existence and the common outcome of all evolutions from the launch. -/
structure Forces (v : Palomar.Patch n) (D : Launch n) (k a b : ℝ) (x : Point n) : Prop where
  separate : D.left.1 ≠ D.right.1
  live : ∃ γ δ, From v D γ δ
  all : ∀ γ δ, From v D γ δ →
    LevelRun k v D.radius γ ∧ LevelRun k v D.radius δ ∧
    (∀ s ∈ Set.Ioo (-D.radius) D.radius, momentum (γ s).2 ≠ 0 ∧ momentum (δ s).2 ≠ 0) ∧
    ∀ s t y, Encounter D.radius γ δ s t y ↔ s = a ∧ t = b ∧ y = x

theorem Forces.exact {v : Palomar.Patch n} {D : Launch n} {x : Point n}
    (f : Forces v D k a b x) (y : Point n) : Marks v D y ↔ y = x := by
  constructor
  · rintro ⟨γ,δ,run,s,t,m⟩
    exact (((f.all _ _ run).2.2.2 s t y).mp m).2.2
  rintro rfl
  obtain ⟨γ,δ,run⟩ := f.live
  exact ⟨γ,δ,run,a,b,((f.all _ _ run).2.2.2 _ _ _).mpr ⟨rfl,rfl,rfl⟩⟩

theorem inside {s : ℝ} (hs : s ∈ Set.Ioo 0 r) : s ∈ Set.Ioo (-r) r :=
  ⟨lt_trans (neg_lt_zero.mpr (lt_trans hs.1 hs.2)) hs.1,hs.2⟩

/-- For each event, both levels allow arbitrary positive arrival times in a sufficiently small interval.
    All solutions from the constructed initial data meet precisely there and then. -/
theorem necessary (hk : k = -1 ∨ k = 0) (adm : Cartan.accepts H V)
    {x : Point V.1} (hx : x ∈ V.2.U) :
    ∃ R : ℝ, 0 < R ∧ ∀ r ∈ Set.Ioc 0 R, ∀ a ∈ Set.Ioo 0 r, ∀ b ∈ Set.Ioo 0 r,
      ∃ D : Launch V.1, D.radius = r ∧ Forces V.2 D k a b x := by
  obtain ⟨R,pos,make⟩ := launch hk adm hx
  refine ⟨R,pos,?_⟩
  intro r hr a ha b hb
  obtain ⟨g,d,gr,dr,sep,gx,dx,iso⟩ := make r hr a ha b hb
  let D : Launch V.1 := ⟨r,g 0,d 0⟩
  have init : From V.2 D g d := ⟨(evolves_iff adm).mpr ⟨rfl,gr.1⟩,
    (evolves_iff adm).mpr ⟨rfl,dr.1⟩⟩
  refine ⟨D,rfl,sep,⟨g,d,init⟩,?_⟩
  intro γ δ run
  obtain ⟨g0,rg⟩ := (evolves_iff adm).mp run.1
  obtain ⟨d0,rd⟩ := (evolves_iff adm).mp run.2
  have eg := deterministic adm hr.1 rg gr.1 g0
  have ed := deterministic adm hr.1 rd dr.1 d0
  have ga : (γ a).1 = x := by rw [eg (inside ha),gx]
  have db : (δ b).1 = x := by rw [ed (inside hb),dx]
  have zero : (0 : ℝ) ∈ Set.Ioo (-r) r := ⟨neg_lt_zero.mpr hr.1,hr.1⟩
  have ng : (γ 0).1 ≠ (γ a).1 := by
    rw [eg zero,ga]
    exact fun e => ha.1.ne (iso 0 zero b (inside hb) (e.trans dx.symm)).1
  have nd : (δ 0).1 ≠ (δ b).1 := by
    rw [ed zero,db]
    exact fun e => hb.1.ne (iso a (inside ha) 0 zero (gx.trans e.symm)).2
  refine ⟨⟨rg,fun s hs => by rw [eg hs]; exact gr.2 s hs⟩,
    ⟨rd,fun s hs => by rw [ed hs]; exact dr.2 s hs⟩,
    fun s hs => ⟨moving adm rg zero (inside ha) ng s hs,
      moving adm rd zero (inside hb) nd s hs⟩,?_⟩
  intro s t y
  constructor
  · rintro ⟨hs,ht,sy,ty⟩
    rw [eg (inside hs)] at sy
    rw [ed (inside ht)] at ty
    obtain ⟨h1,h2⟩ := iso s (inside hs) t (inside ht) (sy.trans ty.symm)
    exact ⟨h1,h2,by rw [← sy,h1,gx]⟩
  · rintro ⟨rfl,rfl,rfl⟩
    exact ⟨ha,hb,ga,db⟩

end
end Physics.FreeMotion

namespace Physics.FreeMotion
open Palomar
noncomputable section

variable {n : ℕ} {v : Palomar.Patch n} {D : Launch n} {x : Point n} {k a b : ℝ}

/-- The restrictions concern the initial states and the duration. -/
def Initial (k ε : ℝ) (D : Launch n) : Prop :=
  D.radius ∈ Set.Ioo 0 ε ∧ D.left.1 ≠ D.right.1 ∧
    normForm D.left.2 = k ∧ normForm D.right.2 = k ∧
    0 < D.left.2 0 ∧ 0 < D.right.2 0

theorem initial {ε : ℝ} (f : Forces v D k a b x) (h : D.radius ∈ Set.Ioo 0 ε) :
    Initial k ε D := by
  obtain ⟨γ,δ,l⟩ := f.live
  obtain ⟨u,w,_⟩ := f.all γ δ l
  have z : (0:ℝ) ∈ Set.Ioo (-D.radius) D.radius := ⟨neg_lt_zero.mpr h.1,h.1⟩
  refine ⟨h,f.separate,?_⟩
  rw [← l.1.1,← l.2.1]
  exact ⟨(u.2 0 z).1,(w.2 0 z).1,(u.2 0 z).2,(w.2 0 z).2⟩

theorem inside_patch (m : Marks v D x) : x ∈ v.U := by
  obtain ⟨γ,δ,l,s,t,hs,_,e,_⟩ := m
  exact e ▸ (l.1.2 s (inside hs)).1

/-- Every event is the sole intersection of a pair with any required
    upper bound on the duration. Both arrivals are at half the duration. -/
theorem localize {V : Spacetime} {H k ε : ℝ} (adm : Cartan.accepts H V)
    (level : k = -1 ∨ k = 0) (pos : 0 < ε) (x : Point V.1) :
    x ∈ V.2.U ↔ ∃ D : Launch V.1, Initial k ε D ∧
      Forces V.2 D k (D.radius/2) (D.radius/2) x := by
  constructor
  · intro hx
    obtain ⟨R,p,launch⟩ := necessary level adm hx
    let r := min R (ε/2)
    have l : 0 < r := lt_min p (half_pos pos)
    have a : r/2 ∈ Set.Ioo 0 r := ⟨half_pos l,half_lt_self l⟩
    obtain ⟨D,hD,f⟩ := launch r ⟨l,min_le_left _ _⟩ _ a _ a
    refine ⟨D,initial f ?_,by rw [hD]; exact f⟩
    rw [hD]
    exact ⟨l,lt_of_le_of_lt (min_le_right _ _) (half_lt_self pos)⟩
  · rintro ⟨D,_,f⟩
    exact inside_patch ((f.exact x).mpr rfl)

/-- Incidence records retain the intersection of any set with the patch. -/
def meets (v : Palomar.Patch n) (D : Launch n) (A : Set (Point n)) :=
  ∃ x ∈ A, Marks v D x

theorem region {V : Spacetime} {H k ε : ℝ} (adm : Cartan.accepts H V)
    (level : k = -1 ∨ k = 0) (pos : 0 < ε) (A B : Set (Point V.1)) :
    (∀ D, Initial k ε D → (meets V.2 D A ↔ meets V.2 D B)) ↔
      A ∩ V.2.U = B ∩ V.2.U := by
  constructor
  · intro same
    ext x
    by_cases h : x ∈ V.2.U
    · obtain ⟨D,p,f⟩ := (localize adm level pos x).mp h
      simpa only [meets,f.exact,exists_eq_right,Set.mem_inter_iff,h,and_true] using same D p
    · simp [h]
  · intro e D _
    have a (P : Set (Point V.1)) : meets V.2 D P ↔ meets V.2 D (P ∩ V.2.U) :=
      ⟨fun ⟨x,h,u⟩ => ⟨x,⟨h,inside_patch u⟩,u⟩,fun ⟨x,h,u⟩ => ⟨x,h.1,u⟩⟩
    exact (a A).trans (by rw [e]; exact (a B).symm)

universe u v
theorem from_solution {L : Type u} {G : Type v} {S : Foundation.Root.Consequence L G}
    {y : (ℝ → Trial) × AllScales} (r : Entailment.run S y)
    {H : ℝ} {P : Single.Patch} (p : P ∈ (y.2.1 H).patches)
    {k ε : ℝ} (level : k = -1 ∨ k = 0) (pos : 0 < ε)
    (A B : Set (Point 3)) :
    (∀ D, Initial k ε D → (meets (Spacetime.lift P).2 D A ↔
      meets (Spacetime.lift P).2 D B)) ↔ A ∩ P.U = B ∩ P.U := by
  rw [((determination.entailment S).complete y |>.mp r).2] at p
  have adm : Cartan.accepts H (Spacetime.lift P) :=
    (Cartan.accepts_stock H _).mpr ⟨P,rfl,(Physics.accepted_iff H P).mpr p⟩
  exact region adm level pos A B

end
end Physics.FreeMotion
