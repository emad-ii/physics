module

public import Derivations.Universality

@[expose] public section

/-! # Common signals of local vacuum responses

Two responses that can each fail on a regular patch can fail together.
Translate their local data to disjoint open half spaces. This joint failure
fixes the orientation of a common binary partition.
-/

namespace Physics.Uniform
noncomputable section
open Filter Topology Physics.Comparison Physics.SoundDistinction

abbrev unrestricted (n : ℕ) := compare n fun _ => True

variable {n : ℕ}

private def copied (w v : Patch n) (x d : Pt n) :=
  (w.E =ᶠ[𝓝 x] fun p => v.E (p+d)) ∧ (w.Γ =ᶠ[𝓝 x] fun p => v.Γ (p+d))

private theorem local_data {w v : Patch n} {x d : Pt n} (h : copied w v x d) :
    torsion w x = torsion v (x+d) ∧ curvature w x = curvature v (x+d) := by
  have e (i) : ax w.E i =ᶠ[𝓝 x] fun p => ax v.E i (p+d) := by
    filter_upwards [h.1] with p a
    exact congrArg (fun z => z (Pi.single i 1)) a
  have br (i j a) : bracket w.E x i j a = bracket v.E (x+d) i j a := by
    unfold bracket
    rw [(e i).fderiv_eq,(e j).fderiv_eq,fderiv_comp_add_right,fderiv_comp_add_right,
      (e i).eq_of_nhds,(e j).eq_of_nhds,h.1.eq_of_nhds]
  have al (i j b a) : along w.E i (fun p => w.Γ p j b a) x =
      along v.E i (fun p => v.Γ p j b a) (x+d) := by
    have g : (fun p => w.Γ p j b a) =ᶠ[𝓝 x] fun p => v.Γ (p+d) j b a := by
      filter_upwards [h.2] with p l
      rw [l]
    have dd := fderiv_comp_add_right (𝕜 := ℝ) (f := fun p => v.Γ p j b a) (x := x) d
    unfold along
    rw [g.fderiv_eq,dd,(e i).eq_of_nhds]
  constructor
  · funext a i j
    rw [torsion,torsion,h.2.eq_of_nhds,br]
  · funext a b i j
    simp only [curvature,al,br,h.2.eq_of_nhds]

private def validAt (w : Patch n) (x : Pt n) :=
  (∀ i j k, w.Γ x i j k = -w.Γ x i k j) ∧
  (∀ i, ContDiffAt ℝ 2 (ax w.E i) x) ∧
  DifferentiableAt ℝ (fun y => (w.E y).symm.toContinuousLinearMap) x

private theorem local_regular {w v : Patch n} {x d : Pt n}
    (h : copied w v x d) (a : regular v) (p : x+d ∈ v.U) : validAt w x := by
  refine ⟨fun i j k => ?_,fun i => ?_,?_⟩
  · rw [h.2.eq_of_nhds]
    exact a.2.2.1 _ p i j k
  · apply ((a.2.2.2.1 _ p i).comp x (show ContDiffAt ℝ 2 (fun y => y+d) x from
        contDiffAt_id.add contDiffAt_const)).congr_of_eventuallyEq
    filter_upwards [h.1] with y b
    exact congrArg (fun z => z (Pi.single i 1)) b
  · apply ((a.2.2.2.2 _ p).comp x (differentiableAt_id.add_const d)).congr_of_eventuallyEq
    filter_upwards [h.1] with y b
    exact congrArg (fun z => z.symm.toContinuousLinearMap) b

/-- Any two regular patches have a regular patch whose vacuum entails both
    local readings at two prescribed events. -/
theorem two_events (u v : (unrestricted n).Field)
    {x y : Pt n} (a : x ∈ u.val.U) (b : y ∈ v.val.U) :
    ∃ w : (unrestricted n).Field, ∃ p ∈ w.val.U, ∃ q ∈ w.val.U,
      torsion w.val p = torsion u.val x ∧ curvature w.val p = curvature u.val x ∧
      torsion w.val q = torsion v.val y ∧ curvature w.val q = curvature v.val y := by
  let p : Pt n := fun _ => -1
  let q : Pt n := fun _ => 1
  let l := x-p
  let r := y-q
  have el : p+l = x := add_sub_cancel _ _
  have er : q+r = y := add_sub_cancel _ _
  let A := {z : Pt n | z 0 < 0 ∧ z+l ∈ u.val.U}
  let B := {z : Pt n | 0 < z 0 ∧ z+r ∈ v.val.U}
  have oa : IsOpen A := (isOpen_lt (continuous_apply 0) continuous_const).inter
    (u.property.1.preimage (continuous_id.add continuous_const))
  have ob : IsOpen B := (isOpen_lt continuous_const (continuous_apply 0)).inter
    (v.property.1.preimage (continuous_id.add continuous_const))
  have pa : p ∈ A := ⟨neg_one_lt_zero,el.symm ▸ a⟩
  have qb : q ∈ B := ⟨one_pos,er.symm ▸ b⟩
  let w : Patch n :=
    ⟨fun z => if z 0 < 0 then u.val.E (z+l) else v.val.E (z+r),
     fun z => if z 0 < 0 then u.val.Γ (z+l) else v.val.Γ (z+r), A ∪ B⟩
  have left (z) (hz : z ∈ A) : copied w u.val z l := by
    constructor <;> filter_upwards [oa.mem_nhds hz] with i hi <;> exact ite_eq_left hi.1
  have right (z) (hz : z ∈ B) : copied w v.val z r := by
    constructor <;> filter_upwards [ob.mem_nhds hz] with i hi <;> exact ite_eq_right hi.1.not_gt
  have ok (z) (hz : z ∈ w.U) : validAt w z := by
    rcases hz with e|e
    · exact local_regular (left z e) u.property e.2
    · exact local_regular (right z e) v.property e.2
  have reg : regular w := ⟨oa.union ob,⟨p,.inl pa⟩,fun z h => (ok z h).1,
    fun z h => (ok z h).2.1,fun z h => (ok z h).2.2⟩
  obtain ⟨t,c⟩ := local_data (left p pa)
  obtain ⟨t',c'⟩ := local_data (right q qb)
  rw [el] at t c
  rw [er] at t' c'
  exact ⟨⟨w,reg⟩,p,.inl pa,q,.inr qb,t,c,t',c'⟩

/-- Any two responses which each fail somewhere also fail together. -/
theorem joint_failure {r s : (unrestricted n).Response}
    {u v : (unrestricted n).Field} (a : ¬(unrestricted n).vacuum r u)
    (b : ¬(unrestricted n).vacuum s v) :
    ∃ w, ¬(unrestricted n).vacuum r w ∧ ¬(unrestricted n).vacuum s w := by
  obtain ⟨x,hx⟩ := not_forall.mp a
  obtain ⟨hx,e⟩ := not_forall.mp hx
  obtain ⟨y,hy⟩ := not_forall.mp b
  obtain ⟨hy,f⟩ := not_forall.mp hy
  obtain ⟨w,p,hp,q,hq,t,c,t',c'⟩ := two_events u v hx hy
  refine ⟨w,fun h => e ?_,fun h => f ?_⟩
  · rw [← t,← c]
    exact h p hp
  · rw [← t',← c']
    exact h q hq

variable {W : Type*} (C : W → Prop)

private theorem binary (a b : Prop) (h : a ≠ b) (c : Prop) : c = a ∨ c = b := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;>
    simp_all only [eq_iff_iff] <;> tauto

/-- A common sound signal fixes the entire vacuum predicate, with its orientation,
    for an arbitrary family of raw responses in any dimension. -/
theorem signal_iff_common (P : (unrestricted n).Response → Prop) :
    signal C P (unrestricted n).vacuum ↔ Distinction C ∧
      ∃ r, P r ∧ Informative ((unrestricted n).vacuum r) ∧
        ∀ s, P s → (unrestricted n).vacuum s = (unrestricted n).vacuum r := by
  let f := (unrestricted n).vacuum
  constructor
  · intro h
    obtain ⟨r,hr⟩ := h.1
    obtain ⟨T,x,y,w,t,a,b⟩ := h.2
    have ne (s) (hs : P s) : f s x ≠ f s y := fun e =>
      b (propagate C P f x y (.step hs e) T t w a)
    have fails (s) (hs : P s) : ∃ u, ¬f s u := by
      by_contra! k
      exact ne s hs (propext (iff_of_true (k x) (k y)))
    refine ⟨(distinction_iff C).mpr ⟨w,t.1 _ w a⟩,r,hr,⟨x,y,ne r hr⟩,?_⟩
    intro s hs
    obtain ⟨u,hu⟩ := fails s hs
    obtain ⟨v,hv⟩ := fails r hr
    obtain ⟨z,p,q⟩ := joint_failure (n := n) hu hv
    funext i
    apply propext
    constructor
    · intro k
      by_contra d
      exact split C P f binary h hs (fun e => p (e.mp k)) r hr (propext (iff_of_false d q))
    · intro k
      by_contra d
      exact split C P f binary h hr (fun e => q (e.mp k)) s hs (propext (iff_of_false d p))
  · rintro ⟨m,r,hr,⟨x,y,e⟩,same⟩
    obtain ⟨w,c⟩ := (distinction_iff C).mp m
    have step (i j) (a : f r i) (b : ¬f r j) : signal C P f := by
      refine ⟨⟨r,hr⟩,fun x v => C v ∧ f r x,i,j,w,
        ⟨fun _ _ y => y.1,?_⟩,⟨c,a⟩,fun t => b t.2⟩
      intro s hs
      exact ⟨fun p v => C v ∧ p,fun _ _ t => t.1,fun x _ =>
        and_congr_right' (congrFun (same s hs) x).to_iff⟩
    by_cases a : f r x
    · exact step x y a (fun b => e (propext (iff_of_true a b)))
    · exact step y x (by by_contra b; exact e (propext (iff_of_false a b))) a

/-- Adding a response preserves a signal exactly when some old response gives
    the identical answer on every regular patch. -/
theorem extend_iff {P : (unrestricted n).Response → Prop}
    (h : signal C P (unrestricted n).vacuum) (s : (unrestricted n).Response) :
    signal C (fun r => P r ∨ r = s) (unrestricted n).vacuum ↔
      ∃ r, P r ∧ (unrestricted n).vacuum s = (unrestricted n).vacuum r := by
  obtain ⟨m,r,p,a,b⟩ := (signal_iff_common (n:=n) C P).mp h
  rw [signal_iff_common (n:=n) C]
  constructor
  · rintro ⟨_,t,_,_,k⟩
    exact ⟨r,p,(k s (.inr rfl)).trans (k r (.inl p)).symm⟩
  · rintro ⟨t,q,e⟩
    refine ⟨m,r,.inl p,a,fun x hx => ?_⟩
    rcases hx with u | rfl
    · exact b x u
    · exact e.trans (b t q)

/-- The observations shared with some admissible raw response. -/
def Observational (H : ℝ) (n : ℕ) (s : (uniform n H).Response) :=
  ∃ r, (uniform n H).admissible r ∧ (uniform n H).vacuum s = (uniform n H).vacuum r

/-- Closing the family under observational equivalence preserves the exact
    dimension condition. -/
theorem observational_four (H : ℝ) (n : ℕ) :
    signal C (Observational H n) (uniform n H).vacuum ↔ Distinction C ∧ n+1 = 4 := by
  rw [← four C H n]
  refine (signal_iff_common (n:=n) C (Observational H n)).trans
    (Iff.trans ?_ (signal_iff_common (n:=n) C (uniform n H).admissible).symm)
  have inc (s) (hs : (uniform n H).admissible s) : Observational H n s := ⟨s,hs,rfl⟩
  constructor
  · rintro ⟨m,r,⟨s,hs,e⟩,i,k⟩
    exact ⟨m,s,hs,e ▸ i,fun t ht => (k _ (inc t ht)).trans e⟩
  · rintro ⟨m,r,p,i,k⟩
    exact ⟨m,r,inc r p,i,fun _ ⟨s,hs,e⟩ => e.trans (k s hs)⟩

/-- With one sound distinction, the largest extension of the four-dimensional
    family preserving a common signal consists of all responses with the same
    vacuum predicate. The added response is entirely arbitrary. -/
theorem observational_iff (m : Distinction C) (H : ℝ) (s : (uniform 3 H).Response) :
    signal C (fun r => (uniform 3 H).admissible r ∨ r = s) (uniform 3 H).vacuum ↔
      Observational H 3 s :=
  extend_iff (n:=3) C ((four C H 3).mpr ⟨m,rfl⟩) s

/-- The resulting class on regular patches. -/
theorem observational_gravity (H : ℝ) (s : (uniform 3 H).Response) :
    Observational H 3 s ↔ ∀ v, (uniform 3 H).vacuum s v ↔
      Single.einstein Single.ground (-(H^2)) (patchEquiv v.val) := by
  constructor
  · rintro ⟨r,h,e⟩ v
    rw [e]
    exact universalGravity H r h v
  · intro e
    obtain ⟨r,h,_⟩ := linear_signal H 3 (by decide)
    exact ⟨r,h,funext fun v => propext ((e v).trans (universalGravity H r h v).symm)⟩

end
end Physics.Uniform
