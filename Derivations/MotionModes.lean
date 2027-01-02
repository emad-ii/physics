module

public import Derivations.ModeSources
public import Physics.Cascade.Clocks

@[expose] public section

/-! # Recovery of the eight modes and the two triplets

Start with the reported velocity and arbitrary polynomial spinors.
The return condition in `ModeResponse` gives eight dimensions. Motion
commutes with every fibre operation on a two-dimensional subspace.
Its orthogonal complement inside the eight has dimension six.

At each point fixed by permutations of the four coordinates, require
the two components of every first difference to agree. This gives five
dimensions inside the eight and three inside the six. The orthogonal
complement of the five gives the second triplet.

`fromInference` proves the dimensions and unique decomposition for
every positive scale. `identified` and `matrix_iff` compare the resulting
spaces and projection with the public columns and clock.
-/

namespace Physics.MotionModes
noncomputable section
open Matrix FrameBoost FieldTheory.Vacuum FieldTheory.Vacuum.ConcreteWeyl
open FieldTheory.Vacuum.Geometry ModeResponse ModeSources
open scoped Matrix
attribute [local instance] FrameBoost.core_additive
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 160000
universe u v

abbrev B := ℂ × ℂ

def Fixed (v : V) : Set Spin :=
  {w | w ∈ Returns v ∧ ∀ D t, EqualComponents (difference v D t w)}

def Complement (v : V) : Set Spin :=
  {w | w ∈ Returns v ∧ ∀ x ∈ Fixed v, inner ℂ x w = 0}

/-- Motion commutes with every constant fibre operation on this spinor. -/
def Silent (v : V) : Set Spin :=
  {w | ∀ t D, difference v D t w = 0}

def High (v : V) : Set Spin :=
  {w | w ∈ Returns v ∧ ∀ c ∈ Silent v, inner ℂ c w = 0}

def Triplet (v : V) := High v ∩ Fixed v

theorem constant_back (D : M) (p : B) : back D (constant p) = 0 := by
  have r (i : F3) : deriv i (pauli D (constant p)) = 0 := by
    rw [← pauli_commutes_deriv,constant_deriv,map_zero]
  rw [back_apply,fixed r,constant_low,map_smul,sub_self,smul_zero]

theorem kernel (w : Spin) :
    (∀ i, back (clifford i) w = 0) ↔ ∃! p, constant p = w := by
  constructor
  · intro b
    have q := contract w
    rw [b,b,b,map_zero,map_zero,map_zero] at q
    have e : dirac w = (-3/2:ℂ) • w := by linear_combination (norm := module) q
    obtain ⟨p,rfl⟩ := exhaust e
    exact ⟨p,rfl,fun _ a => constant_injective a⟩
  rintro ⟨p,rfl,_⟩ i
  exact constant_back _ _

abbrev Parameters := B × (F3 → B)

def combine (a : Parameters) : Spin :=
  constant a.1 + ∑ i, gam i (basis (a.2 i))

theorem extract (D : M) (a : Parameters) :
    back D (combine a) = ∑ i, part D i • basis (a.2 i) := by
  rw [combine,map_add,constant_back,zero_add,map_sum]
  exact Finset.sum_congr rfl fun i _ => on_change D i (on_source _)

theorem recover (i : F3) (a : Parameters) : back (clifford i) (combine a) = basis (a.2 i) := by
  rw [extract]
  rw [Finset.sum_eq_single i]
  · rw [diagonal,ite_eq_left rfl,one_smul]
  · intro j _ e
    rw [diagonal,ite_eq_right (Ne.symm e)]
    module
  · simp

theorem inject : Function.Injective combine := by
  rintro ⟨x,f⟩ ⟨y,g⟩ h
  have e : f = g := by
    funext i
    have p := congrArg (back (clifford i)) h
    rw [recover,recover] at p
    exact ModeSources.injective p
  subst g
  simp only [combine,add_left_inj] at h
  exact Prod.ext (constant_injective h) rfl

theorem representation (w : Spin) :
    (∀ D i, J i (back D w) = 0) ↔ ∃! a, combine a = w := by
  constructor
  · intro t
    choose q f using fun i => ((source_iff _).mp (t (clifford i))).exists
    have k (i : F3) : back (clifford i) (w - combine (0,q)) = 0 := by
      rw [map_sub,recover]
      exact sub_eq_zero.mpr (f i).symm
    obtain ⟨p,b,_⟩ := (kernel _).mp k
    have u : combine (p,q) = w := by
      simp only [combine,map_zero,zero_add] at b ⊢
      exact eq_sub_iff_add_eq.mp b
    exact ⟨(p,q),u,fun _ e => inject (e.trans u.symm)⟩
  · rintro ⟨a,rfl,_⟩ D j
    rw [extract]
    rw [map_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [map_smul,on_source]; module

theorem fixed_scale (x : Spin) {c : ℂ} (hc : c ≠ 0) :
    EqualComponents (c • x) ↔ EqualComponents x := by
  constructor
  · intro f s d σ
    have u := f s d σ
    rw [map_smul] at u
    exact smul_right_injective _ hc u
  · intro f s d σ
    rw [map_smul]
    exact congrArg (c • ·) (f s d σ)

variable {F : Type u} {G : Type v} {S : Palomar.Consequence F G} {z : Palomar.Candidate}
    (hz : z ∈ Palomar.physicalModels S) (h : Palomar.Cal)
include hz

theorem eight_iff (w : Spin) :
    w ∈ Returns (z.1 h).report.1 ↔ ∃! a, combine a = w :=
  (returns_iff hz h w).trans (representation w)

theorem fixed_iff (a : Parameters) :
    combine a ∈ Fixed (z.1 h).report.1 ↔ ∀ i, (a.2 i).2 = 0 := by
  have n : 4*Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  constructor
  · intro f i
    have u := f.2 (clifford i) zeroTime
    rw [reported hz h,fixed_scale _ n,recover,value_fixed] at u
    exact u
  intro b
  refine ⟨(eight_iff hz h _).mpr ⟨a,rfl,fun _ e => inject e⟩,?_⟩
  intro D t
  rw [reported hz h,fixed_scale _ n,extract]
  have e : (∑ i, part D i • basis (a.2 i)) = basis (∑ i, part D i • a.2 i) := by
    rw [map_sum]
    simp only [map_smul]
  rw [e,value_fixed]
  simp [Fin.sum_univ_three,b]

abbrev Five := B × (F3 → ℂ)

def first (a : Five) : Parameters := (a.1,fun i => (a.2 i,0))
def last (b : F3 → ℂ) : Parameters := (0,fun i => (0,b i))

omit hz in
theorem first_injective : Function.Injective first := by
  intro a b k
  exact Prod.ext (congrArg (fun r : Parameters => r.1) k)
    (funext fun i => congrArg (fun r : Parameters => (r.2 i).1) k)

omit hz in
theorem last_injective : Function.Injective last := by
  intro a b k
  exact funext fun i => congrArg (fun r : Parameters => (r.2 i).2) k

theorem five_iff (w : Spin) :
    w ∈ Fixed (z.1 h).report.1 ↔ ∃! a, combine (first a) = w := by
  constructor
  · intro f
    obtain ⟨a,rfl,_⟩ := (eight_iff hz h _).mp f.1
    have t : first (a.1,fun i => (a.2 i).1) = a :=
      Prod.ext rfl (funext fun i => Prod.ext rfl ((fixed_iff hz h a).mp f i).symm)
    exact ⟨_,congrArg combine t,fun _ e => first_injective ((inject e).trans t.symm)⟩
  rintro ⟨a,rfl,_⟩
  exact (fixed_iff hz h _).mpr fun _ => rfl

theorem silent_iff (w : Spin) :
    w ∈ Silent (z.1 h).report.1 ↔ ∃! p, constant p = w := by
  rw [← kernel]
  constructor
  · intro e i
    have u := e zeroTime (clifford i)
    rw [reported hz h] at u
    exact (smul_eq_zero.mp u).resolve_left (mul_ne_zero (by norm_num) Complex.I_ne_zero)
  · intro e
    obtain ⟨p,rfl,_⟩ := (kernel w).mp e
    intro t D
    rw [reported hz h,constant_back]
    module

omit hz in
theorem constant_inner (p q : B) (i : F3) :
    inner ℂ (constant p) (gam i (basis q)) = 0 := by
  have t : (clifford i).trace = 0 := by
    fin_cases i <;> simp [clifford,spinA,spinB,spinC,Matrix.trace_fin_two]
  have e := constant_orthogonal (constant_deriv p) (clifford i) (basis q)
  rw [on_parallel (on_source _),t] at e
  simpa [gam] using e

theorem high_iff (w : Spin) :
    w ∈ High (z.1 h).report.1 ↔ ∃! p : F3 → B, combine (0,p) = w := by
  constructor
  · intro e
    obtain ⟨⟨c,p⟩,rfl,_⟩ := (eight_iff hz h w).mp e.1
    have q := e.2 (constant c) ((silent_iff hz h _).mpr ⟨_,rfl,fun _ d => constant_injective d⟩)
    simp only [combine,inner_add_right (𝕜:=ℂ) (E:=Spin),inner_sum (𝕜:=ℂ) (E:=Spin),
      constant_inner,Finset.sum_const_zero,add_zero,inner_self_eq_zero] at q
    have t : c = 0 := constant_injective (q.trans constant.map_zero.symm)
    subst c
    exact ⟨p,rfl,fun _ r => congrArg Prod.snd (inject r)⟩
  · rintro ⟨p,rfl,_⟩
    refine ⟨(eight_iff hz h _).mpr ⟨_,rfl,fun _ r => inject r⟩,fun x a => ?_⟩
    obtain ⟨c,rfl,_⟩ := (silent_iff hz h _).mp a
    simp only [combine,map_zero,zero_add,inner_sum (𝕜:=ℂ) (E:=Spin),
      constant_inner,Finset.sum_const_zero]

theorem triplet_iff (w : Spin) :
    w ∈ Triplet (z.1 h).report.1 ↔ ∃! a : F3 → ℂ, combine (first (0,a)) = w := by
  constructor
  · intro e
    obtain ⟨p,rfl,_⟩ := (high_iff hz h w).mp e.1
    have b := (fixed_iff hz h (0,p)).mp e.2
    have f : first (0,fun i => (p i).1) = (0,p) :=
      Prod.ext rfl (funext fun i => Prod.ext rfl (b i).symm)
    exact ⟨_,congrArg combine f, fun _ r => congrArg Prod.snd
      (first_injective ((inject r).trans f.symm))⟩
  · rintro ⟨a,rfl,_⟩
    exact ⟨(high_iff hz h _).mpr ⟨fun i => (a i,0),rfl,fun _ e => congrArg Prod.snd (inject e)⟩,
      (fixed_iff hz h _).mpr (fun _ => rfl)⟩

omit hz in
theorem source_inner (p q : B) :
    inner ℂ (basis p) (basis q) =
      inner ℂ (constant p) (constant q) := by
  have r (x y : Spin) : inner ℂ (ModeSources.lift 0 x) y =
      inner ℂ x (backward y) := by
    rw [ModeSources.lift,dirac_comm,backward,
      LinearMap.add_apply,LinearMap.sub_apply,inner_add_left (𝕜:=ℂ) (E:=Spin),
      inner_sub_right (𝕜:=ℂ) (E:=Spin),pos_symmetric,cliff_skew,sub_eq_add_neg]
  change inner ℂ (ModeSources.lift 0 (constant p))
    (ModeSources.lift 0 (constant q)) = _
  rw [r,← Module.End.mul_apply,inverse.1,Module.End.one_apply]

omit hz in
theorem compression (D : M) (p q : B) :
    inner ℂ (basis p) (pauli D (basis q)) = (D.trace/2) * inner ℂ (basis p) (basis q) := by
  have a : inner ℂ (basis p) (back D (basis q)) = 0 := by
    rw [back_apply,inner_smul_right (𝕜:=ℂ) (E:=Spin),inner_sub_right,← dirac_symmetric,
      energy (on_source p),energy (on_source q),map_smul,
      inner_smul_left (𝕜:=ℂ) (E:=Spin),inner_smul_right (𝕜:=ℂ) (E:=Spin),
      map_div₀,map_ofNat,map_ofNat,sub_self,mul_zero]
  rw [on_parallel (on_source q),inner_sub_right (𝕜:=ℂ) (E:=Spin),
    inner_smul_right (𝕜:=ℂ) (E:=Spin)] at a
  exact sub_eq_zero.mp a

omit hz in
theorem orthogonal (a : Five) (b : F3 → ℂ) :
    inner ℂ (combine (first a)) (combine (last b)) = 0 := by
  simp only [combine,first,last,map_zero,zero_add,inner_add_left (𝕜:=ℂ) (E:=Spin),
    inner_sum (𝕜:=ℂ) (E:=Spin),sum_inner (𝕜:=ℂ) (E:=Spin)]
  simp only [constant_inner,Finset.sum_const_zero,zero_add]
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  rw [gam,gam,adjoint,← Module.End.mul_apply,← pauli_mul,compression,source_inner,
    spinor_inner]
  simp [constant]

omit hz in
theorem split (a : Parameters) :
    combine a = combine (first (a.1,fun i => (a.2 i).1)) +
      combine (last fun i => (a.2 i).2) := by
  simp only [combine,first,last,map_zero,zero_add,add_assoc]
  rw [← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by
    rw [← map_add,← map_add]
    simp

theorem three_iff (w : Spin) :
    w ∈ Complement (z.1 h).report.1 ↔ ∃! b, combine (last b) = w := by
  constructor
  · intro y
    obtain ⟨a,rfl,_⟩ := (eight_iff hz h w).mp y.1
    let q : Five := (a.1,fun i => (a.2 i).1)
    let b := fun i => (a.2 i).2
    have g : combine a = combine (first q) + combine (last b) := split a
    have o := y.2 _ ((fixed_iff hz h (first q)).mpr fun _ => rfl)
    rw [g,inner_add_right (𝕜:=ℂ) (E:=Spin),orthogonal,add_zero,inner_self_eq_zero] at o
    rw [o,zero_add] at g
    exact ⟨b,g.symm,fun _ e => last_injective (inject (e.trans g))⟩
  rintro ⟨b,rfl,_⟩
  refine ⟨(eight_iff hz h _).mpr ⟨_,rfl,fun _ e => inject e⟩,?_⟩
  intro y t
  obtain ⟨a,rfl,_⟩ := (five_iff hz h y).mp t
  exact orthogonal a b

/- The ranks are determined before comparing with the named columns. -/

def coordinateMap : Parameters →ₗ[ℂ] Spin where
  toFun := combine
  map_add' a b := by
    simp only [combine,Prod.fst_add,Prod.snd_add,Pi.add_apply,map_add,Finset.sum_add_distrib]
    abel
  map_smul' c a := by
    simp only [combine,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,map_smul,Finset.smul_sum,
      smul_add,RingHom.id_apply]

def firstMap : Five →ₗ[ℂ] Parameters where
  toFun := first
  map_add' a b := by ext <;> simp [first]
  map_smul' c a := by ext <;> simp [first]

def lastMap : (F3 → ℂ) →ₗ[ℂ] Parameters where
  toFun := last
  map_add' a b := by ext <;> simp [last]
  map_smul' c a := by ext <;> simp [last]

def Dimension (Y : Set Spin) (n : ℕ) :=
  ∃ W : Submodule ℂ Spin, (W : Set Spin) = Y ∧ Module.finrank ℂ W = n

omit hz in
theorem count {X : Type} [AddCommGroup X] [Module ℂ X] (u : X →ₗ[ℂ] Spin)
    (e : Function.Injective u) {Y : Set Spin} (b : ∀ w, w ∈ Y ↔ ∃! a, u a = w)
    {n : ℕ} (t : Module.finrank ℂ X = n) : Dimension Y n := by
  refine ⟨u.range,Set.ext fun w => ?_, (LinearMap.finrank_range_of_inj e).trans t⟩
  rw [b]
  exact ⟨fun ⟨a,d⟩ => ⟨a,d,fun _ k => e (k.trans d.symm)⟩,fun f => f.exists⟩

theorem ranks :
    Dimension (Returns (z.1 h).report.1) 8 ∧
    Dimension (Fixed (z.1 h).report.1) 5 ∧
    Dimension (Complement (z.1 h).report.1) 3 ∧
    Dimension (Silent (z.1 h).report.1) 2 ∧
    Dimension (High (z.1 h).report.1) 6 ∧
    Dimension (Triplet (z.1 h).report.1) 3 := by
  refine ⟨count coordinateMap inject (eight_iff hz h) ?_,
    count (coordinateMap.comp firstMap) (inject.comp first_injective) (five_iff hz h) ?_,
    count (coordinateMap.comp lastMap) (inject.comp last_injective) (three_iff hz h) ?_,
    count constant constant_injective (silent_iff hz h) ?_,
    count (coordinateMap.comp (LinearMap.inr ℂ B (F3 → B)))
      (fun _ _ e => congrArg Prod.snd (inject e)) (high_iff hz h) ?_,
    count ((coordinateMap.comp firstMap).comp (LinearMap.inr ℂ B (F3 → ℂ)))
      (fun _ _ e => congrArg Prod.snd (first_injective (inject e))) (triplet_iff hz h) ?_⟩
  all_goals norm_num [Parameters,Five,B,F3,Module.finrank_prod,Module.finrank_pi,Module.finrank_pi_fintype]

/-- Split off the permutation-fixed part of any returning spinor. -/
def Resolves (v : V) (w x : Spin) : Prop :=
  x ∈ Fixed v ∧ w - x ∈ Complement v

theorem resolves_iff (w x : Spin) :
    Resolves (z.1 h).report.1 w x ↔
      ∃ a, combine a = w ∧ x = combine (first (a.1,fun i => (a.2 i).1)) := by
  constructor
  · rintro ⟨p,q⟩
    obtain ⟨u,rfl,_⟩ := (five_iff hz h _).mp p
    obtain ⟨b,e,_⟩ := (three_iff hz h _).mp q
    refine ⟨(u.1,fun i => (u.2 i,b i)),?_,rfl⟩
    rw [split,add_comm]
    exact eq_sub_iff_add_eq.mp e
  · rintro ⟨a,rfl,rfl⟩
    refine ⟨(fixed_iff hz h _).mpr (fun _ => rfl),(three_iff hz h _).mpr ?_⟩
    have q : combine (last fun i => (a.2 i).2) =
        combine a - combine (first (a.1,fun i => (a.2 i).1)) :=
      eq_sub_iff_add_eq.mpr ((add_comm _ _).trans (split a).symm)
    exact ⟨_,q,fun _ d => last_injective (inject (d.trans q.symm))⟩

/-- A spinor admits the split precisely when it returns. In that case the
    split is unique. The statement ranges over the full polynomial field. -/
theorem resolution (w : Spin) :
    w ∈ Returns (z.1 h).report.1 ↔ ∃! x, Resolves (z.1 h).report.1 w x := by
  constructor
  · intro e
    obtain ⟨a,rfl,_⟩ := (eight_iff hz h _).mp e
    refine ⟨_,(resolves_iff hz h _ _).mpr ⟨a,rfl,rfl⟩,fun x r => ?_⟩
    obtain ⟨b,k,rfl⟩ := (resolves_iff hz h _ _).mp r
    rw [inject k]
  · rintro ⟨x,r,_⟩
    obtain ⟨a,e,_⟩ := (resolves_iff hz h _ _).mp r
    exact (eight_iff hz h _).mpr ⟨a,e,fun _ d => inject (d.trans e.symm)⟩

omit hz in
/-- The same determination at every positive scale, stated without naming
    any spinor column or clock. -/
theorem fromInference (S : Palomar.Consequence F G) :
    S.MU ↔ ∃! z, z ∈ Palomar.physicalModels S ∧ ∀ h,
      let v := (z.1 h).report.1
      Dimension (Returns v) 8 ∧ Dimension (Fixed v) 5 ∧ Dimension (Complement v) 3 ∧
        Dimension (Silent v) 2 ∧ Dimension (High v) 6 ∧ Dimension (Triplet v) 3 ∧
        ∀ w, w ∈ Returns v ↔ ∃! x, Resolves v w x := by
  obtain ⟨law,models,_⟩ := Physics.oneLaw.{u,v}
  constructor
  · rintro ⟨⟨g,s⟩,hg,hs⟩
    have e := (models F G S law).mpr ⟨⟨g,s,hg,hs⟩,rfl⟩
    refine ⟨law,⟨e,fun h => ?_⟩,fun q b => ((models F G S q).mp b.1).2⟩
    obtain ⟨a,b,c,d,f,g⟩ := ranks e h
    exact ⟨a,b,c,d,f,g,resolution e h⟩
  · rintro ⟨q,⟨e,_⟩,_⟩
    obtain ⟨g,s,hg,hs⟩ := ((models F G S q).mp e).1
    exact ⟨(g,s),hg,hs⟩

/- Only the following comparison uses the public mode definitions. -/

omit hz in
private theorem value_ext {x y : Spin} (e : ∀ s, Affine.atPoint s x = Affine.atPoint s y) :
    x = y := by
  have a {p q : Scalar} (d : ∀ s, Affine.point s p = Affine.point s q) : p = q := by
    obtain ⟨f,rfl⟩ := scalar_covered p
    obtain ⟨g,rfl⟩ := scalar_covered q
    exact lift_eq (ContinuousMap.ext fun s =>
      (Affine.read_ev s f).symm.trans ((d s).trans (Affine.read_ev s g)))
  exact unpack.injective (Prod.ext (a fun s => congrFun (e s) 0) (a fun s => congrFun (e s) 1))

omit hz in
theorem constants_named (p : B) :
    constant p = p.1 • Affine.mode 3 + p.2 • Affine.mode 4 := by
  change _ = p.1 • Affine.spin ((1:M) 0) 0 + p.2 • Affine.spin ((1:M) 1) 0
  apply unpack.injective
  simp [constant,Affine.spin,FrameBoost.pair,Affine.row]

omit hz in
theorem high_first (i : F3) (u : ℂ) :
    gam i (basis (u,0)) = u • Affine.mode (i.castAdd 2) := by
  have b : Affine.mode (i.castAdd 2) = Affine.spin 0 (clifford i) := by fin_cases i <;> rfl
  rw [b,show ((u,0) : B) = u • ((1,0) : B) by ext <;> simp,map_smul,map_smul]
  congr 1
  apply value_ext
  intro s
  rw [gam,symbol,transported,Affine.facts.evaluate]
  simp [Affine.chart]

omit hz in
theorem high_last (i : F3) (u : ℂ) :
    gam i (basis (0,u)) = u • Affine.eight (i.natAdd 5) := by
  have b : Affine.eight (i.natAdd 5) = Affine.partner (clifford i) := by fin_cases i <;> rfl
  rw [b,show ((0,u) : B) = u • ((0,1) : B) by ext <;> simp,map_smul,map_smul]
  congr 1
  apply value_ext
  intro s
  rw [gam,symbol,transported,Affine.facts.companion]
  simp [Affine.mate,Affine.chart]

def fiveIndex : (Fin 5 → ℂ) ≃ Five where
  toFun c := ((c 3,c 4),fun i => c (i.castAdd 2))
  invFun a := ![a.2 0,a.2 1,a.2 2,a.1.1,a.1.2]
  left_inv c := by funext i; fin_cases i <;> rfl
  right_inv a := by
    refine Prod.ext rfl ?_
    funext i; fin_cases i <;> rfl

def eightIndex : (Fin 8 → ℂ) ≃ Parameters where
  toFun c := ((c 3,c 4),fun i => (c (i.castAdd 5), c (i.natAdd 5)))
  invFun a := ![(a.2 0).1,(a.2 1).1,(a.2 2).1,a.1.1,a.1.2,(a.2 0).2,(a.2 1).2,(a.2 2).2]
  left_inv c := by funext i; fin_cases i <;> rfl
  right_inv a := by
    refine Prod.ext rfl ?_
    funext i; fin_cases i <;> rfl

omit hz in
theorem five_columns (c : Fin 5 → ℂ) :
    combine (first (fiveIndex c)) = ∑ i, c i • Affine.mode i := by
  change constant (c 3,c 4) +
    (∑ i : F3, gam i (basis (c (i.castAdd 2),0))) = _
  rw [constants_named]
  simp only [high_first]
  change c 3 • Affine.mode 3 + c 4 • Affine.mode 4 + _ =
    ∑ i : Fin (3+2), c i • Affine.mode i
  rw [Fin.sum_univ_add,add_comm,Fin.sum_univ_two]
  rfl

omit hz in
theorem last_columns (b : F3 → ℂ) :
    combine (last b) = ∑ i, b i • Affine.eight (i.natAdd 5) := by
  simp only [combine,last,map_zero,zero_add,high_last]

omit hz in
theorem eight_columns (c : Fin 8 → ℂ) :
    combine (eightIndex c) = ∑ i, c i • Affine.eight i := by
  rw [split]
  let d : Fin 5 → ℂ := fun i => c (i.castAdd 3)
  have x : ((eightIndex c).1,fun i => ((eightIndex c).2 i).1) = fiveIndex d := by
    refine Prod.ext rfl ?_
    funext i
    fin_cases i <;> rfl
  rw [x,five_columns,last_columns]
  change (∑ i : Fin 5, c (i.castAdd 3) • Affine.mode i) +
    (∑ i : Fin 3, c (i.natAdd 5) • Affine.eight (i.natAdd 5)) =
      ∑ i : Fin (5+3), c i • Affine.eight i
  rw [Fin.sum_univ_add]
  simp only [Affine.eight,Fin.addCases_left]

omit hz in
theorem index {X Y : Type} (e : X ≃ Y) (f : Y → Spin) (g : X → Spin)
    (k : ∀ x, f (e x) = g x) (w : Spin) :
    (∃! y, f y = w) ↔ ∃! x, w = g x := by
  refine (e.bijective.existsUnique_iff (p:=fun y => f y = w)).trans ?_
  exact existsUnique_congr fun x => by rw [k,eq_comm]

theorem identified (w : Spin) :
    (w ∈ Returns (z.1 h).report.1 ↔ ∃! c : Fin 8 → ℂ, w = ∑ i, c i • Affine.eight i) ∧
    (w ∈ Fixed (z.1 h).report.1 ↔ ∃! c : Fin 5 → ℂ, w = ∑ i, c i • Affine.mode i) ∧
    (w ∈ Complement (z.1 h).report.1 ↔
      ∃! c : Fin 3 → ℂ, w = ∑ i, c i • Affine.eight (i.natAdd 5)) := by
  rw [eight_iff hz h,five_iff hz h,three_iff hz h]
  exact ⟨index eightIndex combine _ eight_columns w,
    index fiveIndex (fun a => combine (first a)) _ five_columns w,
    existsUnique_congr fun b => by rw [last_columns,eq_comm]⟩

/-- Realize the two groups of high modes in the order of the clock matrix. -/
def six (b : F3 ⊕ F3 → ℂ) : Spin :=
  ∑ i : F3, (b (.inl i) • Affine.mode (i.castAdd 2) +
              b (.inr i) • Affine.eight (i.natAdd 5))

def high (b : F3 ⊕ F3 → ℂ) : Parameters := (0,fun i => (b (.inl i),b (.inr i)))

omit hz in
theorem six_eq (b : F3 ⊕ F3 → ℂ) : six b = combine (high b) := by
  rw [six,high,combine,map_zero,zero_add]
  apply Finset.sum_congr rfl
  intro i _
  rw [← high_first,← high_last,← map_add,← map_add]
  simp

omit hz in
theorem six_injective : Function.Injective six := by
  intro b c e
  rw [six_eq,six_eq] at e
  have q := inject e
  funext i
  cases i with
  | inl j => exact congrArg (fun p : Parameters => (p.2 j).1) q
  | inr j => exact congrArg (fun p : Parameters => (p.2 j).2) q

theorem high_columns (w : Spin) :
    w ∈ High (z.1 h).report.1 ↔ ∃! b, six b = w := by
  rw [high_iff hz h]
  constructor
  · rintro ⟨p,rfl,_⟩
    refine ⟨Sum.elim (fun i => (p i).1) (fun i => (p i).2),?_,?_⟩
    · exact six_eq _
    intro b e
    apply six_injective
    rw [e,six_eq]; rfl
  · rintro ⟨b,rfl,_⟩
    rw [six_eq]
    exact ⟨(high b).2,rfl,fun _ e => congrArg Prod.snd (inject e)⟩

theorem triplet_columns (w : Spin) :
    w ∈ Triplet (z.1 h).report.1 ↔
      ∃! c : Fin 3 → ℂ, w = ∑ i, c i • Affine.mode (i.castAdd 2) := by
  rw [triplet_iff hz h]
  apply existsUnique_congr
  intro c
  simp only [combine,first,map_zero,zero_add,high_first]
  exact eq_comm

/-- Every complex matrix is allowed. The resolving matrix is unique. -/
def ResolvingMatrix (v : V) (A : Clock.Six) : Prop :=
  ∀ b, Resolves v (six b) (six (A *ᵥ b))

theorem matrix_iff (A : Clock.Six) :
    ResolvingMatrix (z.1 h).report.1 A ↔ A = Clock.triplet := by
  have r (b : F3 ⊕ F3 → ℂ) :
      Resolves (z.1 h).report.1 (six b) (six (Clock.triplet *ᵥ b)) := by
    rw [six_eq,six_eq,resolves_iff hz h]
    refine ⟨high b,rfl,congrArg combine ?_⟩
    refine Prod.ext rfl (funext fun i => ?_)
    simp [high,first,Clock.triplet,Matrix.mulVec_diagonal]
  constructor
  · intro q
    apply Matrix.mulVec_injective
    funext b
    apply six_injective
    have t := (high_columns hz h (six b)).mpr ⟨b,rfl,fun _ e => six_injective e⟩
    exact ((resolution hz h _).mp t.1).unique (q b) (r b)
  rintro rfl
  exact r

theorem clock :
    (∃! A, ResolvingMatrix (z.1 h).report.1 A) ∧
    ResolvingMatrix (z.1 h).report.1 (Clock.average Clock.highReturn) ∧
    ResolvingMatrix (z.1 h).report.1 (Clock.average (Clock.highReturn ^ 2)) := by
  have t := Clock.recover Clock.facts Grade.facts
  exact ⟨⟨_,(matrix_iff hz h _).mpr rfl,fun _ => (matrix_iff hz h _).mp⟩,
    (matrix_iff hz h _).mpr t.1,(matrix_iff hz h _).mpr t.2⟩

end
end Physics.MotionModes
