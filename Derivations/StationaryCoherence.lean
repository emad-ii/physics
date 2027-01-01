module

public import Derivations.ThermalReconstruction

@[expose] public section

/-! A resonant transition gives a family of stationary states on the completed algebra.
Every finite occupation table and every observable commuting with even one of the switched
occupations has its thermal expectation. The transition itself distinguishes the states.
The final example uses two disjoint four-particle patterns of energy 28. -/
namespace Physics.StationaryCoherence
noncomputable section
open FieldTheory.Vacuum FieldTheory.Vacuum.WeylBasis FieldTheory.Vacuum.WeylOccupation
open FieldTheory.Vacuum.FieldEvolution Equilibrium.Heat Filter
open scoped ComplexOrder Topology
local notation "A" => FieldAlgebra
local notation "St" => State FieldAlgebra
local notation "N" => Equilibrium.Heat.number
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 140000

variable {ι : Type} (e : ι ↪ Mode) (n : ι → Bool)

def switchBit (j : ι) : A :=
  if n j then lower (e j) else star (lower (e j))

/-- Move one occupation pattern to its complement on a list of distinct modes. -/
def transfer : List ι → A
  | [] => 1
  | j :: js => switchBit e n j * transfer js

/-- Total energy removed minus total energy added. -/
def difference : List ι → ℝ
  | [] => 0
  | j :: js => (if n j then gap (e j) else -gap (e j)) + difference js

private theorem spectrum (l : List ι) :
    Eigen fieldEvolution (transfer e n l) (difference e n l) := by
  induction l with
  | nil => intro t; simp [transfer,difference,Evolution.phase]
  | cons j js ih =>
    rw [transfer,difference]
    apply spectral_mul _ ih
    unfold switchBit
    split
    · exact lower_spectrum _
    · exact spectral_star (lower_spectrum _)

private theorem bit (j : ι) :
    star (switchBit e n j) * switchBit e n j = click (e j) (n j) ∧
    click (e j) (n j) * switchBit e n j = 0 ∧
    switchBit e n j * click (e j) (n j) = switchBit e n j := by
  let i := e j
  have a : N i * lower i = 0 := by rw [Equilibrium.Heat.number,mul_assoc,square,mul_zero]
  have b : lower i * N i = lower i := by
    rw [Equilibrium.Heat.number,←mul_assoc,eq_sub_of_add_eq (mixed i),sub_mul,one_mul,a,sub_zero]
  have c := congrArg star a
  have d := congrArg star b
  rw [star_mul,(number_proj i).isSelfAdjoint.star_eq,star_zero] at c
  rw [star_mul,(number_proj i).isSelfAdjoint.star_eq] at d
  by_cases p : n j = true
  · simp only [switchBit,click,p,ite_true]
    exact ⟨rfl,a,b⟩
  simp only [switchBit,click,ite_eq_right p,star_star]
  exact ⟨eq_sub_of_add_eq (mixed i),by rw [sub_mul,one_mul,d,sub_self],
    by rw [mul_sub,mul_one,c,sub_zero]⟩

private theorem commuteBit {i j : ι} (ne : j ≠ i) :
    Commute (switchBit e n j) (click (e i) (n i)) := by
  have c := other (e.injective.ne ne) (n i)
  unfold switchBit
  split
  · exact c
  unfold Commute SemiconjBy
  simpa only [star_mul,(click_proj _ _).isSelfAdjoint.star_eq] using congrArg star c.eq.symm

private theorem commuteAway {i : ι} {l : List ι} (h : i ∉ l) :
    Commute (transfer e n l) (click (e i) (n i)) := by
  induction l with
  | nil => exact Commute.one_left _
  | cons j js ih =>
    simp only [List.mem_cons,not_or] at h
    exact (commuteBit e n (Ne.symm h.1)).mul_left (ih h.2)

variable {l : List ι}

private theorem sides (nd : l.Nodup) {i : ι} (hi : i ∈ l) :
    click (e i) (n i) * transfer e n l = 0 ∧
      transfer e n l * click (e i) (n i) = transfer e n l := by
  induction l with
  | nil => simp at hi
  | cons j js ih =>
    obtain ⟨ne,u⟩ := List.nodup_cons.mp nd
    rw [transfer]
    rcases List.mem_cons.mp hi with rfl | h
    · obtain ⟨_,a,b⟩ := bit e n i
      rw [←mul_assoc,a,zero_mul,mul_assoc,(commuteAway e n ne).eq,←mul_assoc,b]
      exact ⟨rfl,rfl⟩
    obtain ⟨a,b⟩ := ih u h
    have c := commuteBit e n (show j ≠ i from fun eq => ne (eq.symm ▸ h))
    rw [←mul_assoc,←c.eq,mul_assoc,a,mul_zero,mul_assoc,b]
    exact ⟨rfl,rfl⟩

private theorem initial (nd : l.Nodup) :
    star (transfer e n l) * transfer e n l = event e n l := by
  induction l with
  | nil => simp [transfer,event]
  | cons j js ih =>
    obtain ⟨ne,u⟩ := List.nodup_cons.mp nd
    rw [transfer,event,star_mul,mul_assoc,← mul_assoc (star (switchBit e n j)),
      (bit e n j).1,← (commuteAway e n ne).eq,← mul_assoc,ih u]

private theorem partialIso (nd : l.Nodup) :
    transfer e n l * (star (transfer e n l) * transfer e n l) = transfer e n l := by
  rw [initial e n nd]
  induction l with
  | nil => simp [transfer,event]
  | cons j js ih =>
    obtain ⟨ne,u⟩ := List.nodup_cons.mp nd
    rw [transfer,event,← mul_assoc, mul_assoc (switchBit e n j) _ (event e n js),ih u,mul_assoc,
      (commuteAway e n ne).eq,← mul_assoc,(bit e n j).2.2]

private theorem positive (β : ℝ) (nd : l.Nodup) :
    state β (star (transfer e n l) * transfer e n l) ≠ 0 := by
  rw [initial e n nd,event_value e n β nd]
  apply Complex.ofReal_ne_zero.mpr
  induction l with
  | nil => simp
  | cons j js ih =>
    rw [List.map_cons,List.prod_cons,chance_eq]
    exact mul_ne_zero (div_ne_zero (Real.exp_pos _).ne' (by linarith [odds_pos β (e j)]))
      (ih (List.nodup_cons.mp nd).2)

private theorem fixed (h : difference e n l = 0) (t : ℝ) :
    fieldEvolution t (transfer e n l) = transfer e n l := by
  simpa [h,Evolution.phase] using spectrum e n l t

private theorem squareZero (nd : l.Nodup) {i : ι} (hi : i ∈ l) :
    transfer e n l * transfer e n l = 0 := by
  obtain ⟨a,b⟩ := sides e n nd hi
  calc
    _ = transfer e n l * click (e i) (n i) * transfer e n l := by rw [b]
    _ = 0 := by rw [mul_assoc,a,mul_zero]

/-- A single compression creates maximal coherence in the two resonant sectors.
The identity outside the two sectors retains the original weight there. -/
def prepare (V : A) : A := 1 + V - V * star V

private theorem prepare_mul {V : A} (z : V * V = 0) (p : V * (star V * V) = V) :
    prepare V * star (prepare V) = 1 + V + star V := by
  have z' := congrArg star z
  rw [star_zero,star_mul] at z'
  have a : V * star V * (V * star V) = V * star V := by
    rw [←mul_assoc, mul_assoc V (star V) V,p]
  have b : V * star V * star V = 0 := by rw [mul_assoc,z',mul_zero]
  have c : V * (V * star V) = 0 := by rw [←mul_assoc,z,zero_mul]
  rw [prepare,star_sub,star_add,star_one,star_mul,star_star,
    sub_mul,mul_sub,mul_sub,add_mul,one_mul,mul_add,mul_one,
    mul_add,mul_one,add_mul,one_mul,a,b,c]
  abel

private theorem central (β : ℝ) (i : Mode) (b : Bool) (X : A) :
    state β (click i b * X) = state β (X * click i b) := by
  have q := ((spec β).2 i).central X
  cases b
  · simp only [click,Bool.false_eq_true,ite_false,sub_mul,mul_sub,one_mul,mul_one,map_sub,q]
  · exact q

private theorem vanish {P V : A} (a : P*V = 0) (b : V*P = V) {φ : St}
    (u : ∀ X, φ (P * X) = φ (X * P)) {X : A} (c : Commute X P) : φ (V*X) = 0 := by
  have d := u (V*X)
  rw [←mul_assoc,a,zero_mul,map_zero,mul_assoc,c.eq,←mul_assoc,b] at d
  exact d.symm

private theorem zero_cross (β : ℝ) (nd : l.Nodup)
    {i : ι} (hi : i ∈ l) {X : A} (c : Commute X (N (e i))) :
    state β (transfer e n l * X) = 0 ∧ state β (star (transfer e n l) * X) = 0 := by
  obtain ⟨a,b⟩ := sides e n nd hi
  have u := central β (e i) (n i)
  have q : Commute X (click (e i) (n i)) := by
    unfold click
    split
    · exact c
    · exact (Commute.one_right _).sub_right c
  refine ⟨vanish a b u q,?_⟩
  have v := congrArg star a
  have w := congrArg star b
  rw [star_mul,(click_proj _ _).isSelfAdjoint.star_eq,star_zero] at v
  rw [star_mul,(click_proj _ _).isSelfAdjoint.star_eq] at w
  exact vanish (P := 1 - click (e i) (n i)) (by rw [sub_mul,one_mul,w,sub_self])
    (by rw [mul_sub,mul_one,v,sub_zero])
    (by intro Y; rw [sub_mul,mul_sub,one_mul,mul_one,map_sub,map_sub,u])
    ((Commute.one_right _).sub_right q)

private theorem prepared {β : ℝ} (hb : 0 < β) (nd : l.Nodup) {i : ι} (hi : i ∈ l)
    (h : difference e n l = 0) (X : A) :
    OccupationRecords.corner (state β) (prepare (transfer e n l)) X =
    state β X + state β (transfer e n l * X) + state β (star (transfer e n l) * X) := by
  let Z := prepare (transfer e n l)
  have z (t : ℝ) : fieldEvolution t Z = Z := by
    unfold Z prepare
    rw [map_sub,map_add,map_one,map_mul,map_star,fixed e n h]
  have k := FlowSymmetry.central_of_symmetry _ (FlowSymmetry.canonicalSymmetric hb) Z z (star Z * X)
  change state β (star Z * X * Z) = _
  rw [k,← mul_assoc,show Z * star Z = _ from
    prepare_mul (squareZero e n nd hi) (partialIso e n nd),add_mul,add_mul,one_mul,map_add,map_add]

/-- A continuous mixing weight, strictly positive for β > 0, vanishing at both ends. -/
def weight (β : ℝ) := (1 - (1+β^2)⁻¹) * (1+β^2)⁻¹

private theorem weight_bounds (β : ℝ) : 0 ≤ weight β ∧ weight β ≤ 1 := by
  have a : (0:ℝ) ≤ (1+β^2)⁻¹ := by positivity
  have b : (1+β^2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
  exact ⟨mul_nonneg (sub_nonneg.mpr b) a,
    (mul_le_of_le_one_left a (sub_le_self _ a)).trans b⟩

private theorem weight_pos {β : ℝ} (hb : 0 < β) : 0 < weight β :=
  mul_pos (sub_pos.mpr (inv_lt_one_of_one_lt₀ (by nlinarith))) (by positivity)

/-- Mix the normalized compression with the original thermal state. -/
def alternative (V : A) (β : ℝ) : St where
  toLinearMap :=
    { toFun := fun X => ((1-weight β : ℝ) : ℂ) * state β X +
        (weight β : ℂ) * state β (star (prepare V) * X * prepare V)
      map_add' := by intros; simp only [map_add,mul_add,add_mul]; ring
      map_smul' := by
        intros
        simp only [mul_smul_comm,smul_mul_assoc,map_smul,smul_eq_mul,RingHom.id_apply]
        ring }
  monotone' := by
    intro X Y h
    exact add_le_add
      (mul_le_mul_of_nonneg_left ((state β).monotone h)
        (Complex.zero_le_real.mpr (sub_nonneg.mpr (weight_bounds β).2)))
      (mul_le_mul_of_nonneg_left ((state β).monotone (star_left_conjugate_le_conjugate h _))
        (Complex.zero_le_real.mpr (weight_bounds β).1))

private theorem value (V : A) (β : ℝ) (X : A) :
    alternative V β X = ((1-weight β : ℝ) : ℂ) * state β X +
      (weight β : ℂ) * state β (star (prepare V) * X * prepare V) := rfl

/-- Pointwise continuity, the hot trace and the cold vacuum hold on all observables. -/
theorem endpoints (V X : A) :
    Continuous (fun β => alternative V β X) ∧
    Tendsto (fun β => alternative V β X) (𝓝[>] 0) (𝓝 (state 0 X)) ∧
    Tendsto (fun β => alternative V β X) atTop (𝓝 (completedWeylState X)) := by
  have w : Continuous weight := by
    unfold weight
    have u : Continuous (fun β : ℝ => (1+β^2)⁻¹) :=
      (continuous_const.add (continuous_id.pow 2)).inv₀ (fun _ => by dsimp; positivity)
    exact (continuous_const.sub u).mul u
  have ht : Continuous (fun β => alternative V β X) :=
    ((Complex.continuous_ofReal.comp (continuous_const.sub w)).mul (continuous_state X)).add
      ((Complex.continuous_ofReal.comp w).mul (continuous_state _))
  refine ⟨ht,?_,?_⟩
  · have a : alternative V 0 X = state 0 X := by simp [value,weight]
    exact a ▸ ht.continuousWithinAt (s := Set.Ioi 0) (x := 0)
  have p : Tendsto (fun β : ℝ => (1+β^2)⁻¹) atTop (𝓝 0) :=
    (tendsto_atTop_mono (f := fun β : ℝ => β^2) (fun _ => le_add_of_nonneg_left zero_le_one)
      (tendsto_pow_atTop (by decide : 2 ≠ (0:ℕ)))).inv_tendsto_atTop
  have q : Tendsto weight atTop (𝓝 0) := by
    simpa only [mul_zero] using! ((tendsto_const_nhds (x := (1:ℝ))).sub p).mul p
  have a := (Complex.continuous_ofReal.continuousAt.tendsto.comp
    ((tendsto_const_nhds (x := (1:ℝ))).sub q)).mul (cold X)
  have b := (Complex.continuous_ofReal.continuousAt.tendsto.comp q).mul
    (cold (star (prepare V) * X * prepare V))
  simpa only [sub_zero,Complex.ofReal_one,one_mul,Complex.ofReal_zero,zero_mul,add_zero]
    using! a.add b

private theorem changed {β : ℝ} (hb : 0 < β) (nd : l.Nodup) {i : ι} (hi : i ∈ l)
    (h : difference e n l = 0) (X : A) :
    alternative (transfer e n l) β X = state β X + (weight β : ℂ) *
      (state β (transfer e n l * X) + state β (star (transfer e n l) * X)) := by
  rw [value,Complex.ofReal_sub,Complex.ofReal_one]
  have a := prepared e n hb nd hi h X
  change state β (star (prepare (transfer e n l)) * X * prepare (transfer e n l)) = _ at a
  rw [a]
  ring

private theorem same {β : ℝ} (hb : 0 < β) (nd : l.Nodup) {i : ι} (hi : i ∈ l)
    (h : difference e n l = 0) {X : A} (c : Commute X (N (e i))) :
    alternative (transfer e n l) β X = state β X := by
  obtain ⟨p,q⟩ := zero_cross e n β nd hi c
  rw [changed e n hb nd hi h,p,q,add_zero,mul_zero,add_zero]

private theorem different {β : ℝ} (hb : 0 < β) (nd : l.Nodup) {i : ι} (hi : i ∈ l)
    (h : difference e n l = 0) :
    alternative (transfer e n l) β (transfer e n l) ≠ state β (transfer e n l) := by
  rw [changed e n hb nd hi h,squareZero e n nd hi,map_zero,zero_add]
  exact fun eq => (mul_ne_zero (Complex.ofReal_ne_zero.mpr (weight_pos hb).ne')
    (positive e n β nd)) (add_eq_left.mp eq)

private theorem commutes (i : Mode) {J : Type} (g : J ↪ Mode) (m : J → Bool) (s : List J) :
    Commute (event g m s) (N i) := by
  induction s with
  | nil => exact Commute.one_left _
  | cons j js ih =>
    rw [event]
    apply ih.mul_left
    by_cases h : g j = i
    · rw [h]
      unfold click
      split
      · exact Commute.refl _
      · exact (Commute.one_left _).sub_left (Commute.refl _)
    exact (event_comm (number_proj i) _ (show Commute (lower (g j)) (N i) from other h true)).symm

/-- The thermal measurements retained by a stationary competitor and a specific observable
that distinguishes it. -/
structure Contrast (l : List ι) (β : ℝ) (φ : St) : Prop where
  normalized : φ 1 = 1
  stationary : ∀ t X, φ (fieldEvolution t X) = φ X
  unchanged : ∀ i ∈ l, ∀ X, Commute X (N (e i)) → φ X = state β X
  tables : ∀ {J : Type} [Fintype J] (g : J ↪ Mode), table φ g = table (state β) g
  pairs : FlowSymmetry.PairTable β φ
  separates : φ (transfer e n l) ≠ state β (transfer e n l)
  asymmetric : ¬ FlowSymmetry.Symmetric φ
  failsKMS : ¬ KMS fieldEvolution β φ

/-- Every nonempty resonant switch has a stationary competitor at each positive temperature.
Its full occupation tables agree, including measurements on arbitrary spectator modes. -/
theorem contrast (nd : l.Nodup) (ne : l ≠ []) (h : difference e n l = 0)
    {β : ℝ} (hb : 0 < β) :
    Contrast e n l β (alternative (transfer e n l) β) := by
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil l ne
  have fix := fixed e n h
  have sep := different e n hb nd hi h
  have out : alternative (transfer e n l) β ≠ state β := fun eq => sep (congrArg (· (transfer e n l)) eq)
  have pairs : FlowSymmetry.PairTable β (alternative (transfer e n l) β) := by
    intro s hs
    have q := ((FlowSymmetry.state_iff hb (state β)).mpr rfl).2 s hs
    unfold FlowSymmetry.moment
    rw [same e n hb nd hi h (show Commute (FlowSymmetry.ones s) (N (e i)) from
      commutes (e i) (Function.Embedding.refl Mode) (fun _ => true) s.toList)]
    exact q
  refine ⟨?_,?_,fun _ k _ c => same e n hb nd k h c,?_,pairs,sep,
    fun z => out ((FlowSymmetry.state_iff hb _).mp ⟨z,pairs⟩),
    fun z => out ((kms_iff hb _).mp z)⟩
  · rw [same e n hb nd hi h (Commute.one_left _),(spec β).1]
  · intro t X
    rw [changed e n hb nd hi h,changed e n hb nd hi h]
    have a := Equilibrium.Heat.fixed hb t (transfer e n l * X)
    have b := Equilibrium.Heat.fixed hb t (star (transfer e n l) * X)
    rw [map_mul,fix] at a
    rw [map_mul,map_star,fix] at b
    rw [a,b,Equilibrium.Heat.fixed hb]
  · intro J inst g
    funext m
    unfold table block
    rw [same e n hb nd hi h (commutes (e i) g m _)]

/-- Four occupied layers 2, 5, 7, 8 and their complement 3, 4, 6, 9 each have energy 28.
Every observable on a proper subset commutes with the occupation of an omitted mode. -/
theorem eight :
    ∃ g : ℕ ↪ Mode, (∀ i, gap (g i) = (i:ℝ) + 3/2) ∧
      let p := fun i : ℕ => decide (i ∈ [2,5,7,8])
      let s : List ℕ := [2,3,4,5,6,7,8,9]
      ∀ β, 0 < β → Contrast g p s β (alternative (transfer g p s) β) := by
  choose f h using Physics.Frequency.attained
  have inj : Function.Injective f := by
    intro i j he
    have c := congrArg omega he
    rw [h,h,neg_inj,add_left_inj] at c
    exact_mod_cast c
  let g : ℕ ↪ Mode := ⟨f,inj⟩
  have u (i : ℕ) : gap (g i) = (i:ℝ)+3/2 := by
    change |omega (f i)| = _
    rw [h,abs_neg,abs_of_pos (by positivity)]
  refine ⟨g,u,?_⟩
  intro p s β hb
  refine contrast g p (l := s) (by decide) (by decide) ?_ hb
  norm_num [s,p,difference,u]

open Equilibrium.ThermalTable

/-- Stationarity can hold together with both endpoints, every finite Gibbs table and the heat
identity on every finite subsystem, while equilibrium fails at every positive temperature. -/
theorem stationaryFamily :
    ∃ f : ℝ → St, (∀ X, Continuous (fun β => f β X) ∧
      Tendsto (fun β => f β X) (𝓝[>] 0) (𝓝 (state 0 X)) ∧
      Tendsto (fun β => f β X) atTop (𝓝 (completedWeylState X))) ∧
      (∀ β, 0 < β → f β 1 = 1 ∧ (∀ t X, f β (fieldEvolution t X) = f β X) ∧
        (∀ {J : Type} [Fintype J] [DecidableEq J] (g : J ↪ Mode), table (f β) g = gibbs β (levels g)) ∧
        ¬ FlowSymmetry.Symmetric (f β) ∧ ¬ KMS fieldEvolution β (f β)) ∧
      ∀ {J : Type} [Fintype J] [DecidableEq J] (g : J ↪ Mode) (t : ℝ), 0 < t →
        HasDerivAt (fun s => energy (levels g) (table (f s⁻¹) g))
          (variance (levels g) (table (f t⁻¹) g) / t^2) t := by
  obtain ⟨g,_,a⟩ := eight
  let p := fun i : ℕ => decide (i ∈ [2,5,7,8])
  let s : List ℕ := [2,3,4,5,6,7,8,9]
  let V := transfer g p s
  have read {J : Type} [Fintype J] [DecidableEq J] (u : J ↪ Mode) (β : ℝ) (hb : 0 < β) :
      table (alternative V β) u = gibbs β (levels u) :=
    ((a β hb).tables u).trans (table_eq u β)
  refine ⟨alternative V,endpoints V,fun β hb => ?_,?_⟩
  · have b := a β hb
    exact ⟨b.normalized,b.stationary,fun u => read u β hb,b.asymmetric,b.failsKMS⟩
  intro J inst dec u t ht
  rw [read u t⁻¹ (inv_pos.mpr ht)]
  apply (heat_capacity ht (levels u)).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ht] with w hw
  rw [read u w⁻¹ (inv_pos.mpr hw)]

end
end Physics.StationaryCoherence
