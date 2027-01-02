module

public import JointPreparations
public import Mathlib.Analysis.ODE.ExistUnique

@[expose] public section

/-!
# Where can a physical inference occur?

Companion to emad-ii/physics at 4e8e6a45004ee39c838cffda888e5829a8737dbf.
All theorems here are under Physics.FreeMotion. The public formulation,
the class of consistent inferences and Physics.oneLaw are unchanged.

## Main results

* necessary constructs two distinct earlier launches for any admitted
  event. Every solution from those data meets exactly once in the chosen
  interval, at that event. The two times of arrival vary independently.
  The launch contains two initial states and a duration. It contains no
  target event, detector support, clock reading or interaction schedule.
* separates proves injectivity of the event's incidence relation with
  the class of launches. null_meetings already suffices for this.
* joint_realization gives a single field mode and an inference comparing
  two complex readings. On any finite set of events in any admitted
  patch, all bit patterns occur by varying the initial states. The result
  at each encounter is necessary across all solutions of those initial
  value problems. The statistic is evaluated in the public vacuum.
  later proves invariance under every common delay.
* shared_transcript and no_untagged_decoder prove a limitation. Two
  meetings at different events can have identical coincidence times,
  integrated tidal traces and complete free field evolutions. The
  separating class retains which pair of launches is being considered.

## From the public equations to a measurement model

The public Cartan conditions determine a C¹ connection on every accepted
patch. We compute the quadratic Hamiltonian from the principal symbol of
the repository's curved Weyl operator. hamilton_eq identifies the moving
frame Hamiltonian flow with free fall for the accepted connection.
Local existence, uniqueness on the common interval, time orientation
and preservation of the Lorentz norm are proved below. The null level
gives characteristic rays. The unit timelike level describes freely
falling test clocks. No timelike Weyl characteristic is asserted.

The spatial test is equality of the events reached by two trajectories.
There is no family of spatial windows. The proof chooses initial data
by solving backwards from a desired meeting. The input to the comparison
is just the pair of clock correlations. For a timelike trajectory the
proper length and the integrated tidal trace divided by -3 H² agree.

The scope of the construction matters. A characteristic ray is not an
existence theorem for a localized wave packet. Evolves defines motion
using the Hamiltonian computed here. readings evaluates the public flow
at the proper times of two trajectories. Neither definition is a theorem
that the public field equations transport a localized register along a
chosen trajectory or implement a memory write at a coincidence. A tuple
of trajectories in one patch does not by itself supply a joint interacting
field state. The inference relation is exhibited in the full class by
InferenceFreedom.any_relation. Its existence does not require the
physical history to prepare the launches. The negative result only
concerns decoding a location from the stated transcript without tags.

## Reproduction

After building the dependencies listed in EventSeparation.lean, build
MeasurementBridge.lean, EventSeparation.lean and JointPreparations.lean
in order as described there and in JointPreparations.lean. Then run

    lake build Mathlib.Analysis.ODE.ExistUnique
    lake env lean -DwarningAsError=true -o .lake/build/lib/lean/CurvedApparatus.olean CurvedApparatus.lean
    lake env leanchecker -v CurvedApparatus
    lake env lean --run BridgeAudit.lean CurvedApparatus
-/

namespace Physics.FreeMotion
open Palomar
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000

/-!
# The tidal trace of every admitted patch

All contractions are in the moving frame. The curvature expression is
computed from the given frame and connection. Its components are not
independent inputs. The trace uses the endomorphism with the first index
raised, so that there is no additional sign in the final diagonal sum.
-/

variable {n : ℕ} {H : ℝ} {V : Spacetime}

def normForm (u : Point n) : ℝ := ∑ i, Cartan.sign i * (u i)^2

/-- The coefficient of the j-th separation component in R(·,u)u. -/
def tide (v : Palomar.Patch n) (x u : Point n) (a j : Fin (n+1)) : ℝ :=
  ∑ i, ∑ b, Cartan.sign a * Cartan.curvature v.E v.Γ x a b j i * u b * u i

/-- The public vacuum theorem gives the Ricci equation for a derived
connection. Local equality transports it to the actual connection. -/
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

/-- Even though regularity alone asks only for a skew connection, the
accepted connection is automatically C¹ on the open patch. -/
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

/-- The curvature components of an accepted frame and its connection are
continuous. There is no smoothness postulate on an independent tensor. -/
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

/-- Both the event and velocity may vary, for example along an observer. -/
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

/-- Two solutions of the autonomous equation that meet once agree on
their common open interval. C¹ is required only at states of the first
trajectory. The Lipschitz neighbourhood and constant may vary with time.
This theorem makes no claim that a solution extends past the interval. -/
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

/-- Components of parallel transport of the tangent, in the public frame.
The last connection index is lowered in the formulation. -/
def accel (v : Palomar.Patch n) (x u : Point n) (a : Fin (n+1)) : ℝ :=
  - Cartan.sign a * ∑ i, ∑ j, u i * u j * v.Γ x i j a

/-- Geodesic spray computed from the admitted frame and connection. -/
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

/-!
# The Hamiltonian from the Weyl symbol

Use the real principal symbol convention, without a factor of i. The
determinant is computed on a real frame covector p. The quadratic
Hamiltonian is minus half the determinant. A characteristic covector of
this massless equation has zero Hamiltonian. Timelike energy levels are
different level sets of that same quadratic function.
-/

namespace Physics.FreeMotion
open Palomar AnySpacetime LocalInteraction
open scoped Matrix Topology
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 180000
variable {n : ℕ} {H : ℝ} {V : Spacetime}

def energy (p : Point n) : ℝ := normForm p / 2

def symbol (p : Point n) : Spin.W :=
  grad (fun a => (p (LocalInteraction.slot n a) : ℂ))

/-- Changing the derivative by a rank-one tensor isolates the principal
symbol and cancels the whole connection term. -/
theorem principal_symbol (B : Br) (d : Spin.Tetrad → TwoSpin)
    (ψ w : TwoSpin) (p : Point n) :
    weyl B (fun a => d a + (p (LocalInteraction.slot n a) : ℂ) • w) ψ -
      weyl B d ψ = symbol p *ᵥ w := by
  simp only [weyl_eq,symbol,grad,Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.sum_mulVec,
    Matrix.smul_mulVec,Finset.sum_add_distrib]
  abel

/-- The variation above is the derivative of a genuine smooth compactly
supported test perturbation, with its value held fixed at the event. -/
theorem test_symbol (adm : Cartan.accepts H V) {x : Point V.1} (hx : x ∈ V.2.U)
    (p : Point V.1) (w : TwoSpin) :
    ∃ f, Test V.2.U f ∧ f x = 0 ∧
      (∀ a, differential V.2.E f x a = (p (LocalInteraction.slot V.1 a) : ℂ) • w) ∧
      ∀ ψ : Point V.1 → TwoSpin, DifferentiableAt ℝ ψ x →
        weyl (LocalInteraction.brackets V.2.E x) (differential V.2.E (ψ+f) x) ((ψ+f) x) -
        weyl (LocalInteraction.brackets V.2.E x) (differential V.2.E ψ x) (ψ x) =
          symbol p *ᵥ w := by
  let d := fun a => (p (LocalInteraction.slot V.1 a) : ℂ) • w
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
  have s0 : LocalInteraction.spatial 3 0 = 1 := rfl
  have s1 : LocalInteraction.spatial 3 1 = 2 := rfl
  have s2 : LocalInteraction.spatial 3 2 = 3 := rfl
  simp only [symbol,grad,Fintype.sum_sum_type,Finset.univ_unique,Finset.sum_singleton,
    Fin.sum_univ_three,LocalInteraction.slot,S,Sum.elim_inl,Sum.elim_inr,s0,s1,s2,sb0,sb1,sb2]
  apply Complex.ext <;>
    simp [Matrix.det_fin_two,pow_two,normForm,Fin.sum_univ_four,Cartan.sign] <;> ring

theorem energy_eq (three : n = 3) (p : Point n) :
    energy p = -(grad (fun a => (p (LocalInteraction.slot n a) : ℂ))).det.re / 2 := by
  change energy p = -(symbol p).det.re / 2
  rw [det_symbol three]
  simp [energy]

theorem dispersion (adm : Cartan.accepts H V) (p : Point V.1) :
    energy p = -(grad (fun a => (p (LocalInteraction.slot V.1 a) : ℂ))).det.re / 2 :=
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

/-- Hamilton's equations in a moving frame, storing raised momentum.
The position component uses the momentum gradient of the symbol determinant.
The bracket transports the frame components of momentum. In these variables
the Hamiltonian has no explicit dependence on the base point. -/
def hamilton (E : Frame n) (p : State n) : State n :=
  let v := groupVelocity (momentum p.2)
  (E p.1 v, fun a => Cartan.sign a *
    ∑ i, ∑ j, v i * p.2 j * Cartan.bracket E p.1 i a j)

theorem hamilton_eq (adm : Cartan.accepts H V) {p : State V.1} (hx : p.1 ∈ V.2.U) :
    hamilton V.2.E p = spray V.2 p := by
  simp only [hamilton,velocity_eq (Cartan.onlyThree H _ adm.1),force adm hx,spray]

/-- The evolution predicate takes only the patch, duration, and initial
state. In particular it contains no target event or localization map. -/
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

/-- A strict sign on the tangent of a curve persists on its nearby
nonzero chords for any continuous homogeneous quadratic test. -/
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

/-- The two initial velocities force a locally isolated intersection.
The two curves may have different parameter values at a putative meeting. -/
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

/-- A pair, each with its own time. Both motions are solved on the
original patch. The frame components here are used to prove existence. -/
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

/-- A single crossing can be reached from separate earlier positions,
at any two sufficiently small positive elapsed times. No spatial test
function, prescribed signal, or value of curvature occurs in this data. -/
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

/-- A nonconstant trajectory cannot have zero velocity anywhere on its
interval. This excludes the zero section of the characteristic cone. -/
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

/-- No meeting event or intended pair of arrival times occurs in a launch. -/
structure Launch (n : ℕ) where
  radius : ℝ
  left : State n
  right : State n

def From (v : Palomar.Patch n) (D : Launch n) (γ δ : ℝ → State n) : Prop :=
  Evolves v D.radius D.left γ ∧ Evolves v D.radius D.right δ

/-- The outcome relation only tests coincidence and positive elapsed
times. Event equality is the sole spatial operation. -/
def Encounter (r : ℝ) (γ δ : ℝ → State n) (s t : ℝ) (y : Point n) : Prop :=
  s ∈ Set.Ioo 0 r ∧ t ∈ Set.Ioo 0 r ∧ (γ s).1 = y ∧ (δ t).1 = y

def Marks (v : Palomar.Patch n) (D : Launch n) (y : Point n) : Prop :=
  ∃ γ δ, From v D γ δ ∧ ∃ s t, Encounter D.radius γ δ s t y

/-- Certifies existence and the result of *every* evolution from these
data. No uniqueness, measurement or reachability assumption on launches. -/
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

/-- For every admitted event, either type of motion suffices. At every
sufficiently small scale and for *arbitrary* positive arrival times in
that interval there are two distinct earlier launches. Every solution
from them meets precisely once, there and then. -/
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

/-!
# A clock in the public field algebra

The vacuum expectation of an ordered product of two freely evolved
operators depends on the elapsed time, even though shifting the time
origin leaves every such expectation unchanged. An annihilation mode at
gap 3/2 reads elapsed time modulo 4π/3. The choice of mode works
simultaneously at all calibrations and for all admitted systems.
-/

namespace Physics.FreeMotion
noncomputable section
open Palomar
open FieldTheory.Vacuum.WeylBasis FieldTheory.Vacuum.Evolution
universe u v
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000

/-- One factor evolves for duration t relative to the other. -/
def clock {A : Palomar.Algebra} (z : CandidateFor A) (h : Cal) (X : ↥A) (t : ℝ) : ℂ :=
  (z.1 h).report.2.1 ((z.2 h).flow t X * star X)

open Equilibrium.Heat FieldTheory.Vacuum.WeylOccupation FieldTheory.Vacuum.FieldEvolution in
theorem lower_clock (k : Mode) (t : ℝ) :
    completedWeylState (fieldEvolution t (lower k) * star (lower k)) = phase (gap k) t := by
  have empty : completedWeylState (Equilibrium.Heat.number k) = 0 := by
    simpa [Equilibrium.Heat.number] using vacuumCyclic.2 k (star (lower k))
  have norm : completedWeylState (lower k * star (lower k)) = 1 := by
    have q := congrArg completedWeylState (mixed k)
    rwa [map_add,empty,add_zero,vacuumCyclic.1] at q
  rw [lower_spectrum k t,smul_mul_assoc,map_smul,norm,smul_eq_mul,mul_one]

private def simultaneous (d : Σ A : Palomar.Algebra, FullSpinor → ↥A) : Prop :=
  ∃ X : ↥d.1, ∀ (L : Type u) (G : Type v) (S : Consequence L G) (z : CandidateFor d.1),
    z ∈ physicalModelsFor d.1 d.2 S → ∀ (h : Cal) (t : ℝ), clock z h X t = phase (3/2) t

theorem commonClock :
    ∃ X : ↥Palomar.fieldAlgebra, ∀ (L : Type u) (G : Type v) (S : Consequence L G)
      (z : Palomar.Candidate), z ∈ Palomar.physicalModels S →
        ∀ (h : Cal) (t : ℝ), clock z h X t = phase (3/2) t := by
  change simultaneous.{u,v} ⟨Palomar.fieldAlgebra,Palomar.field⟩
  rw [field_pair_eq]
  obtain ⟨k,freq⟩ := Frequency.attained 0
  have gap : Equilibrium.Heat.gap k = 3/2 := by
    rw [Equilibrium.Heat.gap,freq]
    norm_num
  refine ⟨Equilibrium.Heat.lower k,fun L G S z hz h t => ?_⟩
  obtain ⟨y,hy,rfl⟩ := (Palomar.models_iff S z).mp hz
  obtain ⟨_,rfl⟩ := (Physics.exact_answer S.stock y).mp hy
  rw [← gap]
  exact lower_clock k t

/-- Exact period ambiguity, including negative time differences. -/
theorem phase_iff (s t : ℝ) :
    phase (3/2) s = phase (3/2) t ↔ ∃ m : ℤ, s - t = m * (4*Real.pi/3) := by
  rw [phase,phase,Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨m,e⟩
    refine ⟨-m,Complex.ofReal_injective ?_⟩
    apply mul_right_cancel₀ Complex.I_ne_zero
    push_cast at e ⊢
    linear_combination -2/3 * e
  · rintro ⟨m,e⟩
    refine ⟨-m,?_⟩
    rw [show s = m * (4*Real.pi/3) + t from sub_eq_iff_eq_add.mp e]
    push_cast
    ring

theorem phase_local {s t : ℝ} (hs : s ∈ Set.Ioo (-(2*Real.pi/3)) (2*Real.pi/3))
    (ht : t ∈ Set.Ioo (-(2*Real.pi/3)) (2*Real.pi/3)) :
    phase (3/2) s = phase (3/2) t ↔ s = t := by
  refine ⟨fun eq => ?_,fun eq => congrArg (phase (3/2)) eq⟩
  obtain ⟨m,e⟩ := (phase_iff s t).mp eq
  have pos : 0 < 4*Real.pi/3 := by positivity
  have small : (m : ℝ) < 1 := (mul_lt_mul_iff_left₀ pos).mp (by linarith [hs.2,ht.1])
  have large : (-1:ℝ) < m := (mul_lt_mul_iff_left₀ pos).mp (by linarith [hs.1,ht.2])
  have lo : (-1:ℤ) < m := by exact_mod_cast large
  have hi : m < (1:ℤ) := by exact_mod_cast small
  obtain rfl : m = 0 := by omega
  simpa [sub_eq_zero] using e

variable {L : Type u} {G : Type v} {S : Consequence L G} {z : Palomar.Candidate}

theorem freeClock (hz : z ∈ Palomar.physicalModels S) (h : Cal) :
    ∃ (X : ↥Palomar.fieldAlgebra) (r : ℝ), 0 < r ∧
      ∀ s ∈ Set.Ioo (-r) r, ∀ t ∈ Set.Ioo (-r) r, (clock z h X s = clock z h X t ↔ s = t) := by
  obtain ⟨X,eq⟩ := commonClock.{u,v}
  refine ⟨X,2*Real.pi/3,by positivity,fun s hs t ht => ?_⟩
  rw [eq L G S z hz,eq L G S z hz]
  exact phase_local hs ht

end
end Physics.FreeMotion

/-!
# Interference in the freely evolving public field

A single positive observable compares one mode evaluated at two
different elapsed times. Its vacuum mean equals the squared distance
between the clock readings. The proof uses stationarity and the measured
phase law. No phase-dependent preparation or pulse enters this observable.
-/

namespace Physics.FreeMotion
noncomputable section
open Palomar FieldTheory.Vacuum.Evolution
universe u v
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 160000

/-- The order of the factors matters for the vacuum. -/
def interference {A : Palomar.Algebra} (z : CandidateFor A) (h : Cal)
    (X : ↥A) (s t : ℝ) : ℝ :=
  let D := (z.2 h).flow s X - (z.2 h).flow t X
  ((z.1 h).report.2.1 (D * star D)).re

variable {L : Type u} {G : Type v} {S : Consequence L G} {z : Palomar.Candidate}
  {h : Cal} {X : ↥Palomar.fieldAlgebra}

/-- The two-time correlation depends only on the time difference. -/
theorem clock_lag (hz : z ∈ Palomar.physicalModels S) (h : Cal)
    (X : ↥Palomar.fieldAlgebra) (s t : ℝ) :
    (z.1 h).report.2.1 ((z.2 h).flow s X * star ((z.2 h).flow t X)) =
      clock z h X (s-t) := by
  have a := PassiveDynamics.stationary hz
  have c := a.vacuum h t ((z.2 h).flow (s-t) X * star X)
  rw [map_mul, map_star, ← a.add, add_sub_cancel] at c
  exact c

private theorem clock_factor (hz : z ∈ Palomar.physicalModels S)
    (read : ∀ t, clock z h X t = phase (3/2) t) (s t : ℝ) :
    (z.1 h).report.2.1 ((z.2 h).flow s X * star ((z.2 h).flow t X)) =
      clock z h X s * star (clock z h X t) := by
  rw [clock_lag hz,read,read,read,sub_eq_add_neg,phase_add,Single.star_phase]
  simp only [phase,neg_mul,mul_neg]

/-- This is the full complex expectation. Its imaginary part vanishes. -/
theorem difference_exact (hz : z ∈ Palomar.physicalModels S)
    (read : ∀ t, clock z h X t = phase (3/2) t) (s t : ℝ) :
    let D := (z.2 h).flow s X - (z.2 h).flow t X
    (z.1 h).report.2.1 (D * star D) =
      ((‖clock z h X s - clock z h X t‖ ^ 2 : ℝ) : ℂ) := by
  dsimp only
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def]
  have aux (a b : ↥Palomar.fieldAlgebra) : star (a-b) = star a - star b := star_sub a b
  rw [aux,star_sub]
  simp only [sub_mul,mul_sub,map_sub,clock_factor hz read]

theorem interference_eq (hz : z ∈ Palomar.physicalModels S)
    (read : ∀ t, clock z h X t = phase (3/2) t) (s t : ℝ) :
    interference z h X s t = ‖clock z h X s - clock z h X t‖ ^ 2 :=
  congrArg Complex.re (difference_exact hz read s t)

theorem interference_positive (hz : z ∈ Palomar.physicalModels S)
    (read : ∀ t, clock z h X t = phase (3/2) t) {s t : ℝ}
    (hs : s ∈ Set.Ioo (-(2*Real.pi/3)) (2*Real.pi/3))
    (ht : t ∈ Set.Ioo (-(2*Real.pi/3)) (2*Real.pi/3)) :
    0 < interference z h X s t ↔ s ≠ t := by
  rw [interference_eq hz read,sq_pos_iff,norm_ne_zero_iff,sub_ne_zero,read,read]
  exact not_congr (phase_local hs ht)

/-- The same observable works for every model and calibration. -/
theorem commonInterference :
    ∃ X : ↥Palomar.fieldAlgebra, ∀ (L : Type u) (G : Type v) (S : Consequence L G)
      (z : Palomar.Candidate), z ∈ Palomar.physicalModels S → ∀ h : Cal,
        (∀ t, clock z h X t = phase (3/2) t) ∧
        (∀ s t, interference z h X s t = ‖clock z h X s - clock z h X t‖ ^ 2) ∧
        ∀ s ∈ Set.Ioo (-(2*Real.pi/3)) (2*Real.pi/3),
        ∀ t ∈ Set.Ioo (-(2*Real.pi/3)) (2*Real.pi/3),
          (0 < interference z h X s t ↔ s ≠ t) := by
  obtain ⟨X,a⟩ := commonClock.{u,v}
  refine ⟨X,fun L G S z hz h => ?_⟩
  have read := a L G S z hz h
  exact ⟨read, interference_eq hz read, fun _ hs _ ht => interference_positive hz read hs ht⟩

end
end Physics.FreeMotion

namespace Physics.FreeMotion
open Palomar
open scoped Topology Matrix
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000

variable {n : ℕ} {H : ℝ} {V : Spacetime}

/-- Proper time from the spacetime trajectory in the patch, without access to
the stored velocity or a requested arrival time. -/
def elapsed (E : Frame n) (γ : ℝ → State n) (s : ℝ) : ℝ :=
  ∫ t in (0:ℝ)..s, Real.sqrt (-normForm
    ((E (γ t).1).symm (deriv (fun u => (γ u).1) t)))

/-- This integral uses the actual curvature along the trajectory. -/
def tidalIntegral (v : Palomar.Patch n) (γ : ℝ → State n) (s : ℝ) : ℝ :=
  ∫ t in (0:ℝ)..s, ∑ i, tide v (γ t).1 (γ t).2 i i

theorem age {r s : ℝ} {v : Palomar.Patch n} {γ : ℝ → State n}
    (g : LevelRun (-1) v r γ) (hs : s ∈ Set.Ioo 0 r) : elapsed v.E γ s = s := by
  have e : elapsed v.E γ s = ∫ _ in (0:ℝ)..s, (1 : ℝ) := by
    refine intervalIntegral.integral_congr_Ioo_of_le hs.1.le ?_
    intro t ht
    dsimp only
    have ht' := inside (show t ∈ Set.Ioo 0 r from ⟨ht.1,ht.2.trans hs.2⟩)
    have d : HasDerivAt (fun u => (γ u).1) (v.E (γ t).1 (γ t).2) t :=
      (ContinuousLinearMap.fst ℝ (Point n) (Point n)).hasFDerivAt.comp_hasDerivAt t (g.1 t ht').2
    rw [d.deriv,ContinuousLinearEquiv.symm_apply_apply,(g.2 _ ht').1,neg_neg,Real.sqrt_one]
  rw [e,intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one]

theorem tidal_age {h : Cal} (adm : Cartan.accepts h.val V)
    {r s : ℝ} {γ : ℝ → State V.1} (g : LevelRun (-1) V.2 r γ) (hs : s ∈ Set.Ioo 0 r) :
    -(tidalIntegral V.2 γ s) / (3*h.val^2) = elapsed V.2.E γ s := by
  have e : tidalIntegral V.2 γ s = ∫ _ in (0:ℝ)..s, (-(3*h.val^2)) := by
    refine intervalIntegral.integral_congr_Ioo_of_le hs.1.le ?_
    intro t ht
    dsimp only
    have ht' := inside (show t ∈ Set.Ioo 0 r from ⟨ht.1,ht.2.trans hs.2⟩)
    rw [trace_eq adm (g.1 _ ht').1,(g.2 _ ht').1,mul_neg_one]
  have nz : 3*h.val^2 ≠ 0 := (mul_pos (by norm_num) (pow_pos h.property _)).ne'
  rw [e,intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_neg,neg_neg,
    mul_div_cancel_right₀ _ nz,age g hs]

/-- On the null level the whole trajectory has nonzero characteristic
momentum. The polarization witness may depend on the event. -/
def Ray (γ : ℝ → State n) (s : ℝ) : Prop :=
  momentum (γ s).2 ≠ 0 ∧ ∃ w : LocalInteraction.TwoSpin, w ≠ 0 ∧
    symbol (momentum (γ s).2) *ᵥ w = 0

theorem null_meetings (adm : Cartan.accepts H V) {x : Point V.1} (hx : x ∈ V.2.U) :
    ∃ D : Launch V.1, D.left.1 ≠ D.right.1 ∧ (∃ γ δ, From V.2 D γ δ) ∧
      (∀ y, Marks V.2 D y ↔ y = x) ∧
      ∀ γ δ, From V.2 D γ δ →
        ∀ s ∈ Set.Ioo (-D.radius) D.radius, Ray γ s ∧ Ray δ s := by
  obtain ⟨r,pos,make⟩ := necessary (Or.inr rfl) adm hx
  have ha : r/2 ∈ Set.Ioo 0 r := ⟨by linarith,by linarith⟩
  obtain ⟨D,_,f⟩ := make r ⟨pos,le_rfl⟩ _ ha _ ha
  refine ⟨D,f.separate,f.live,f.exact,?_⟩
  intro γ δ run s hs
  obtain ⟨g,d,nz,_⟩ := f.all _ _ run
  exact ⟨⟨(nz s hs).1,(characteristic adm _).mpr ((momentum_norm _).trans (g.2 s hs).1)⟩,
    ⟨(nz s hs).2,(characteristic adm _).mpr ((momentum_norm _).trans (d.2 s hs).1)⟩⟩

universe u v
variable {L : Type u} {G : Type v} {S : Consequence L G} {z : Palomar.Candidate}
  {h : Cal}

/-- All launches together separate events, already using only the
nonzero characteristic level for the witnesses. -/
theorem separates (hz : z ∈ Palomar.physicalModels S) (hv : V ∈ (z.1 h).patches)
    {x : Point V.1} (hx : x ∈ V.2.U) (y : Point V.1) :
    (∀ D : Launch V.1, Marks V.2 D x ↔ Marks V.2 D y) ↔ x = y := by
  obtain ⟨D,_,_,test,_⟩ := null_meetings (LocalGerms.restrictions hz (h := h) hv).1 hx
  exact ⟨fun eq => ((test y).mp ((eq D).mp ((test x).mpr rfl))).symm,
    fun e _ => by rw [e]⟩

end
end Physics.FreeMotion

namespace Physics.FreeMotion
open Palomar
open scoped Topology Matrix
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000

variable {n : ℕ} {H : ℝ} {V : Spacetime}

/-- The same time interval works simultaneously for a finite family.
Neither the requested bits nor the arrival times have been chosen yet. -/
theorem simultaneous_launches (adm : Cartan.accepts H V) (A : Finset (Point V.1))
    (insideA : ∀ x ∈ A, x ∈ V.2.U) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 2*Real.pi/3 ∧ ∀ x ∈ A, ∀ a ∈ Set.Ioo 0 r, ∀ b ∈ Set.Ioo 0 r,
      ∃ D : Launch V.1, D.radius = r ∧ Forces V.2 D (-1) a b x := by
  classical
  suffices h : ∃ R : ℝ, 0 < R ∧ ∀ r ∈ Set.Ioc 0 R, ∀ x ∈ A,
      ∀ a ∈ Set.Ioo 0 r, ∀ b ∈ Set.Ioo 0 r,
        ∃ D : Launch V.1, D.radius = r ∧ Forces V.2 D (-1) a b x by
    obtain ⟨R,pos,f⟩ := h
    have e := lt_min pos (show 0 < 2*Real.pi/3 by positivity)
    exact ⟨_,e,min_le_right _ _,f _ ⟨e,min_le_left _ _⟩⟩
  induction A using Finset.induction_on with
  | empty => exact ⟨1,by norm_num,by simp⟩
  | @insert x A _ ih =>
    obtain ⟨R,pos,f⟩ := ih (fun y hy => insideA y (Finset.mem_insert_of_mem hy))
    obtain ⟨Q,p,g⟩ := necessary (Or.inl rfl) adm (insideA x (Finset.mem_insert_self _ _))
    refine ⟨min R Q,lt_min pos p,?_⟩
    intro r hr y hy
    rcases Finset.mem_insert.mp hy with rfl | l
    · exact g r ⟨hr.1,hr.2.trans (min_le_right _ _)⟩
    · exact f r ⟨hr.1,hr.2.trans (min_le_left _ _)⟩ y l

universe u v
variable {L : Type u} {G : Type v} {S : Consequence L G} {z : Palomar.Candidate}
  {h : Cal}

def Compare (c : ℂ × ℂ) (b : Bool) : Prop := b = true ↔ 0 < ‖c.1 - c.2‖ ^ 2

def readings (v : Palomar.Patch n) (z : Palomar.Candidate) (h : Cal)
    (X : ↥Palomar.fieldAlgebra) (γ δ : ℝ → State n) (s t : ℝ) : ℂ × ℂ :=
  (clock z h X (elapsed v.E γ s), clock z h X (elapsed v.E δ t))

/-- All solutions produce a single meeting and a definite inference.
Only the two complex correlations enter the inference. The event, patch,
launch, target bit and elapsed times are absent from its inputs. -/
def Reports (v : Palomar.Patch n) (z : Palomar.Candidate) (h : Cal)
    (X : ↥Palomar.fieldAlgebra) (T : Consequence (L × Bool) (G × (ℂ × ℂ)))
    (D : Launch n) (x : Point n) (bit : Bool) : Prop :=
  D.left.1 ≠ D.right.1 ∧ (∃ γ δ, From v D γ δ) ∧ (∀ y, Marks v D y ↔ y = x) ∧
  ∀ γ δ, From v D γ δ →
    (∃ s t, Encounter D.radius γ δ s t x) ∧
    ∀ s t y, Encounter D.radius γ δ s t y →
      y = x ∧
      -(tidalIntegral v γ s) / (3*h.val^2) = elapsed v.E γ s ∧
      -(tidalIntegral v δ t) / (3*h.val^2) = elapsed v.E δ t ∧
      (0 < interference z h X (elapsed v.E γ s) (elapsed v.E δ t) ↔ bit = true) ∧
      ∀ b, (∃ g l, T.CI ((g,readings v z h X γ δ s t),(l,b))) ↔ b = bit

/-- The mode is fixed before any inference system, patch or calibration.
Each finite family is a tuple of solutions of the same equations in the
same geometry. No spatial profile or parameterized detector is an input.
This statement does not assert a tensor product of independent fields. -/
theorem joint_realization :
    ∃ X : ↥Palomar.fieldAlgebra, ∀ (L : Type u) (G : Type v) (S : Consequence L G)
      (z : Palomar.Candidate), z ∈ Palomar.physicalModels S →
      ∃ T : Consequence (L × Bool) (G × (ℂ × ℂ)),
        Palomar.physicalModels T = {z} ∧
        (∀ g l c b, T.CI ((g,c),(l,b)) ↔ S.CI (g,l) ∧ Compare c b) ∧
        ∀ (h : Cal) (V : Spacetime), V ∈ (z.1 h).patches →
        ∀ A : Finset (Point V.1), (∀ x ∈ A, x ∈ V.2.U) →
        ∃ r : ℝ, 0 < r ∧ ∀ bits : ↥A → Bool,
          ∃ D : ↥A → Launch V.1, Function.Injective D ∧
            ∀ i, (D i).radius = r ∧ Reports V.2 z h X T (D i) i.val (bits i) := by
  obtain ⟨X,common⟩ := commonInterference.{u,v}
  refine ⟨X,fun L G S z hz => ?_⟩
  obtain ⟨T,models,ci,answer⟩ := InferenceFreedom.any_relation hz Compare
    ⟨(0,0),false,by simp [Compare]⟩
  refine ⟨T,models,ci,?_⟩
  intro h V hv A insideA
  have adm := (LocalGerms.restrictions hz (h := h) hv).1
  obtain ⟨r,pos,small,f⟩ := simultaneous_launches adm A insideA
  obtain ⟨_,value,detect⟩ := common L G S z hz h
  refine ⟨r,pos,?_⟩
  intro bits
  let a := r/2
  let b (i : ↥A) := if bits i then r/3 else a
  have ha : a ∈ Set.Ioo 0 r := ⟨by unfold a; linarith,by unfold a; linarith⟩
  have hb (i) : b i ∈ Set.Ioo 0 r := by
    unfold b
    split
    · exact ⟨by linarith,by linarith⟩
    · exact ha
  have code (i) : a ≠ b i ↔ bits i = true := by
    unfold b
    split
    · simp only [a]
      exact iff_of_true (by linarith) (by assumption)
    · exact iff_of_false (not_not.mpr rfl) (by assumption)
  have sub : Set.Ioo 0 r ⊆ Set.Ioo (-(2*Real.pi/3)) (2*Real.pi/3) :=
    Set.Ioo_subset_Ioo (neg_nonpos.mpr (pos.le.trans small)) small
  choose D rad forceD using fun i : ↥A => f i.val i.property a ha (b i) (hb i)
  refine ⟨D,?_,?_⟩
  · intro i j e
    have k := ((forceD i).exact i.val).mpr rfl
    rw [e] at k
    exact Subtype.ext (((forceD j).exact i.val).mp k)
  intro i
  have c := forceD i
  refine ⟨rad i,c.separate,c.live,c.exact,?_⟩
  intro γ δ run
  obtain ⟨g,d,_,meet⟩ := c.all _ _ run
  refine ⟨⟨a,b i,(meet _ _ _).mpr ⟨rfl,rfl,rfl⟩⟩,?_⟩
  intro s t y hit
  obtain ⟨sa,tb,yx⟩ := (meet s t y).mp hit
  have test : 0 < interference z h X (elapsed V.2.E γ s) (elapsed V.2.E δ t) ↔
      bits i = true := by
    rw [age g hit.1,age d hit.2.1,sa,tb,detect _ (sub ha) _ (sub (hb i)),code]
  refine ⟨yx,tidal_age adm g hit.1,tidal_age adm d hit.2.1,test,fun v => ?_⟩
  rw [answer,Compare,readings]
  rw [value] at test
  rw [test]
  cases v <;> cases bits i <;> simp

end
end Physics.FreeMotion

namespace Physics.FreeMotion
open Palomar
open scoped Topology Matrix
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000

variable {n : ℕ} {H : ℝ} {V : Spacetime}

universe u v
variable {L : Type u} {G : Type v} {S : Consequence L G} {z : Palomar.Candidate}
  {h : Cal}

/-- Both clocks may continue to evolve for any common additional delay.
The vacuum comparison stays fixed, for any field operator. -/
theorem later (hz : z ∈ Palomar.physicalModels S) (h : Cal)
    (X : ↥Palomar.fieldAlgebra) (s t delay : ℝ) :
    interference z h X (delay+s) (delay+t) = interference z h X s t := by
  let a := PassiveDynamics.stationary hz
  let D := (z.2 h).flow s X - (z.2 h).flow t X
  have e := a.vacuum h delay (D * star D)
  unfold D at e
  rw [map_mul,map_star,map_sub] at e
  dsimp only [interference]
  rw [a.add,a.add,e]

/-!
## What if launch identities are discarded?

Hold the law, patch and scale fixed. Supply the two full free field
automorphisms for every positive elapsed time in the interval, both
integrated tidal traces, and the set of all pairs of coincidence times.
This contains the two-clock comparison for every mode. It omits the
identity of each launch and its coincidences with additional apparatus.
-/

abbrev Evolution := ↥Palomar.fieldAlgebra ≃⋆ₐ[ℂ] ↥Palomar.fieldAlgebra
abbrev Transcript (r : ℝ) :=
  (↥(Set.Ioo 0 r) → (Evolution × Evolution) × ℝ × ℝ) × Set (ℝ × ℝ)

def transcript (v : Palomar.Patch n) (z : Palomar.Candidate) (h : Cal) (r : ℝ)
    (γ δ : ℝ → State n) : Transcript r :=
  (fun s => (((z.2 h).flow (elapsed v.E γ s), (z.2 h).flow (elapsed v.E δ s)),
    tidalIntegral v γ s,tidalIntegral v δ s),
   {p | ∃ y, Encounter r γ δ p.1 p.2 y})

theorem shared_transcript (hz : z ∈ Palomar.physicalModels S) (hv : V ∈ (z.1 h).patches)
    {x y : Point V.1} (hx : x ∈ V.2.U) (hy : y ∈ V.2.U) :
    ∃ (r a b : ℝ) (D F : Launch V.1), 0 < a ∧ a < b ∧ b < r ∧
      D.radius = r ∧ F.radius = r ∧ Forces V.2 D (-1) a b x ∧ Forces V.2 F (-1) a b y ∧
      ∀ γ δ γ' δ', From V.2 D γ δ → From V.2 F γ' δ' →
        transcript V.2 z h r γ δ = transcript V.2 z h r γ' δ' := by
  classical
  have adm := (LocalGerms.restrictions hz (h := h) hv).1
  obtain ⟨r,pos,_,make⟩ := simultaneous_launches adm {x,y} (by simp [hx,hy])
  let a := r/3
  let b := r/2
  have ha : a ∈ Set.Ioo 0 r := ⟨by unfold a; linarith,by unfold a; linarith⟩
  have hb : b ∈ Set.Ioo 0 r := ⟨by unfold b; linarith,by unfold b; linarith⟩
  obtain ⟨D,dr,fx⟩ := make x (by simp) a ha b hb
  obtain ⟨F,fr,fy⟩ := make y (by simp) a ha b hb
  refine ⟨r,a,b,D,F,ha.1,by unfold a b; linarith,hb.2,dr,fr,fx,fy,?_⟩
  intro γ δ γ' δ' run run'
  obtain ⟨g,d,_,m⟩ := fx.all _ _ run
  obtain ⟨g',d',_,m'⟩ := fy.all _ _ run'
  rw [dr] at g d m
  rw [fr] at g' d' m'
  apply Prod.ext
  · funext s
    have j {c : ℝ → State V.1} (u : LevelRun (-1) V.2 r c) :
        tidalIntegral V.2 c s = -(s.val * (3*h.val^2)) := by
      have nz : 3*h.val^2 ≠ 0 := (mul_pos (by norm_num) (pow_pos h.property _)).ne'
      have q := (div_eq_iff nz).mp ((tidal_age adm u s.property).trans (age u s.property))
      linarith only [q]
    simp only [transcript,age g s.property,age d s.property,age g' s.property,age d' s.property,
      j g,j d,j g',j d']
  · ext p
    change (∃ w, Encounter r γ δ p.1 p.2 w) ↔ ∃ w, Encounter r γ' δ' p.1 p.2 w
    simp [m,m']

/-- No function of that transcript alone identifies the event of every
possible pair. This does not contradict separation by the indexed class. -/
theorem no_untagged_decoder (hz : z ∈ Palomar.physicalModels S) (hv : V ∈ (z.1 h).patches)
    {x y : Point V.1} (hx : x ∈ V.2.U) (hy : y ∈ V.2.U) (ne : x ≠ y) :
    ¬ ∃ decode : ∀ r : ℝ, Transcript r → Point V.1,
      ∀ (r a b : ℝ) (D : Launch V.1) (p : Point V.1), D.radius = r →
        Forces V.2 D (-1) a b p →
        ∀ γ δ, From V.2 D γ δ → decode r (transcript V.2 z h r γ δ) = p := by
  rintro ⟨decode,ok⟩
  obtain ⟨r,a,b,D,F,_,_,_,dr,fr,fx,fy,same⟩ := shared_transcript hz hv hx hy
  obtain ⟨γ,δ,run⟩ := fx.live
  obtain ⟨γ',δ',run'⟩ := fy.live
  have e := ok r a b D x dr fx _ _ run
  rw [same _ _ _ _ run run',ok r a b F y fr fy _ _ run'] at e
  exact ne e.symm

end
end Physics.FreeMotion
