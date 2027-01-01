module

public import Derivations.OccupationSymmetry
public import Derivations.ResonantMoments
public import Physics.Thermal.Response

@[expose] public section

/-! A second reconstruction allows every complex-linear star automorphism commuting
with time evolution. These automorphisms may move the individual occupation projections.
Differentiating their inner actions puts each fixed operator in the centralizer of the state.
In particular the transition from three occupied modes to one of equal total energy relates
higher occupation moments to one another. On the Weyl spectrum the first two orders suffice. -/
namespace Physics.FlowSymmetry
noncomputable section
open FieldTheory.Vacuum FieldTheory.Vacuum.WeylBasis FieldTheory.Vacuum.WeylOccupation
open Equilibrium.Heat
open scoped ComplexOrder
local notation "A" => FieldAlgebra
local notation "St" => State FieldAlgebra
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000
open FieldTheory.Vacuum.FieldEvolution
local notation "N" => Equilibrium.Heat.number

/-- The operator that removes three occupied modes and fills one. The resonance condition
is the equality of the sum of the three gaps with the fourth gap. -/
def resonant (a b c d : Mode) := star (lower d) * lower a * lower b * lower c

/-- Every operator fixed by the field evolution belongs to the centralizer. -/
def CentralOnFixed (φ : St) := ∀ V, (∀ t, fieldEvolution t V = V) →
  ∀ X, φ (X*V) = φ (V*X)

/-- The transition is fixed at every time when the gaps resonate. -/
theorem fixed (a b c d : Mode) (h : gap d = gap a + gap b + gap c) (t : ℝ) :
    fieldEvolution t (resonant a b c d) = resonant a b c d := by
  have q := spectral_mul (spectral_mul (spectral_mul (spectral_star (lower_spectrum d))
    (lower_spectrum a)) (lower_spectrum b)) (lower_spectrum c) t
  rw [show -gap d + gap a + gap b + gap c = 0 by linarith] at q
  simpa [Evolution.phase,resonant] using q

private theorem inner (x y p : A) (h : star x*x=p) (c : Commute y p) :
    star (x*y)*(x*y)=star y*y*p := by
  rw [star_mul,mul_assoc,← mul_assoc (star x),h,← c.eq,mul_assoc]

private theorem outer (x y p : A) (h : y*star y=p) (c : Commute x p) :
    x*y*star (x*y)=p*(x*star x) := by
  rw [star_mul,mul_assoc,← mul_assoc y,h,←mul_assoc,c.eq,mul_assoc]
variable {a b c d : Mode}

private theorem entry (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ad : a ≠ d) (bd : b ≠ d) (cd : c ≠ d) :
    star (resonant a b c d) * resonant a b c d = N c * (N b * (N a * (1-N d))) := by
  have s : star (star (lower d)) * star (lower d) = 1-N d := by
    rw [star_star,eq_sub_of_add_eq (mixed d)]
  have p := inner _ (lower a) _ s (other ad false)
  have q := inner _ (lower b) _ p ((other ab.symm true).mul_right (other bd false))
  exact inner _ (lower c) _ q
    ((other bc.symm true).mul_right ((other ac.symm true).mul_right (other cd false)))

private theorem exitBlock (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ad : a ≠ d) (bd : b ≠ d) (cd : c ≠ d) :
    resonant a b c d * star (resonant a b c d) = ((1-N c)*(1-N b)*(1-N a))*N d := by
  have o (k : Mode) := eq_sub_of_add_eq (mixed k)
  have p := outer (lower b) _ _ (o c) (other bc false)
  rw [o b] at p
  have q := outer (lower a) _ _ p ((other ac false).mul_right (other ab false))
  rw [o a] at q
  have h (i : Mode) (ne : i ≠ d) : Commute (star (lower d)) (1-N i) := by
    have u : Commute (lower d) (1-N i) := other ne.symm false
    unfold Commute SemiconjBy
    simpa only [star_mul,(number_proj i).one_sub.isSelfAdjoint.star_eq] using congrArg star u.eq.symm
  have f := outer (star (lower d)) _ _ q (((h c cd).mul_right (h b bd)).mul_right (h a ad))
  rw [star_star] at f
  simp only [resonant,mul_assoc]
  simpa only [number,mul_assoc] using f

/-- Projection onto simultaneous occupation of the given finite set. -/
def ones (s : Finset Mode) : A :=
  event (Function.Embedding.refl Mode) (fun _ => true) s.toList

private theorem commNN (i j : Mode) : Commute (N i) (N j) := by
  by_cases h : j=i
  · subst j; exact Commute.refl _
  · exact event_comm (number_proj i) true (show Commute (lower j) (N i) from other h true)

private theorem perm {l k : List Mode} (p : l.Perm k) :
    event (Function.Embedding.refl Mode) (fun _ => true) l =
      event (Function.Embedding.refl Mode) (fun _ => true) k := by
  induction p with
  | nil => rfl
  | cons i _ ih => rw [event,event,ih]
  | swap i j l =>
    simp only [event,Function.Embedding.refl_apply,click,ite_true,mul_assoc]
    rw [(commNN i j).eq]
  | trans _ _ x y => exact x.trans y

theorem ones_insert {i : Mode} {s : Finset Mode} (h : i ∉ s) :
    ones (insert i s) = ones s * N i := by
  exact perm (Finset.toList_insert h)

private theorem ones_free {i : Mode} {s : Finset Mode} (h : i ∉ s) :
    Commute (lower i) (ones s) :=
  commute_event (Function.Embedding.refl Mode) (fun _ => true) (i:=i) (by simpa using h)

private theorem ones_proj (s : Finset Mode) : IsStarProjection (ones s) :=
  event_proj _ _ (Finset.nodup_toList _)

private theorem commuteD {i : Mode} {s : Finset Mode} (h : i ∉ s) :
    Commute (star (lower i)) (ones s) := by
  unfold Commute SemiconjBy
  simpa only [star_mul,(ones_proj s).isSelfAdjoint.star_eq] using congrArg star (ones_free h).eq.symm

/-- With any finite set of disjoint occupied spectators, the input and output
projections of a resonant transition have equal weight. -/
theorem resonance_swap (φ : St) (h : CentralOnFixed φ) {s : Finset Mode}
    (as' : a ∉ s) (bs : b ∉ s) (cs : c ∉ s) (ds : d ∉ s)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (ad : a ≠ d) (bd : b ≠ d) (cd : c ≠ d)
    (det : gap d = gap a + gap b + gap c) :
    φ (ones s * (N c * (N b * (N a * (1-N d))))) =
    φ (ones s * (((1-N c)*(1-N b)*(1-N a))*N d)) := by
  have u : Commute (resonant a b c d) (ones s) :=
    (((commuteD ds).mul_left (ones_free as')).mul_left (ones_free bs)).mul_left (ones_free cs)
  rw [← entry ab ac bc ad bd cd,← exitBlock ab ac bc ad bd cd,
    ← mul_assoc,h _ (fixed _ _ _ _ det),←mul_assoc,u.eq,mul_assoc]

open ResonantMoments

/-- The probability that all modes in s are occupied for a normalized state. -/
def moment (φ : St) (s : Finset Mode) := (φ (ones s)).re

private theorem monotone_moment (φ : St) (s : Finset Mode) (i : Mode) (hi : i ∈ s) :
    0 ≤ moment φ s ∧ moment φ s ≤ moment φ {i} := by
  have m : 0 ≤ φ (ones s) := φ.map_nonneg (ones_proj _).nonneg
  have k : ones s * N i = ones s :=
    spectral_event (Function.Embedding.refl Mode) (fun _ => true) (i:=i)
      (Finset.nodup_toList s) (by simpa)
  have z : ones ({i} : Finset Mode) = N i := by simp [ones,event,click]
  have k' : N i * ones s = ones s := by
    simpa only [star_mul,(ones_proj s).isSelfAdjoint.star_eq,(number_proj i).isSelfAdjoint.star_eq]
      using congrArg star k
  have r : ones s ≤ (1:A) := sub_nonneg.mp (ones_proj s).one_sub.nonneg
  have bd := star_left_conjugate_le_conjugate r (N i)
  rw [(number_proj i).isSelfAdjoint.star_eq,k',k,mul_one,(number_proj i).isIdempotentElem.eq] at bd
  have h := φ.monotone bd
  unfold moment
  rw [z]
  exact ⟨(Complex.le_def.mp m).1,(Complex.le_def.mp h).1⟩

private theorem rule (φ : St) (h : CentralOnFixed φ) (β : ℝ) (hb : 0 < β) :
    swapRule (scaled β) (moment φ) := by
  intro s a b c d fr n e
  unfold scaled at e
  rw [←mul_add, ←mul_add] at e
  have t := mul_left_cancel₀ hb.ne' e
  obtain ⟨as',bs,cs,ab,ac,bc⟩ := fr
  simp only [add3,Finset.mem_insert,not_or] at n
  obtain ⟨da,db,dc,ds⟩ := n
  have q := congrArg Complex.re (resonance_swap φ h as' bs cs ds ab ac bc
    (Ne.symm da) (Ne.symm db) (Ne.symm dc) t)
  simp only [sub_mul, mul_sub,one_mul,mul_one,←mul_assoc,map_sub,Complex.sub_re] at q
  unfold moment add3
  rw [Finset.insert_comm a d s,Finset.insert_comm b d s,Finset.insert_comm c d s,
      Finset.insert_comm a d (insert c s),Finset.insert_comm a d (insert b s)]
  simp [ones_insert,as',bs,cs,ds,ab,ac,bc,da,db,dc]
  linear_combination q

/-- Centrality on the fixed algebra and product readings through order two imply the
product formula in every order, before comparison with the equilibrium state. -/
theorem allMoments (φ : St) (h : CentralOnFixed φ) (β : ℝ) (hb : 0 < β)
    (p : ∀ s : Finset Mode, s.card ≤ 2 → moment φ s = joint β s) :
    moment φ = joint β :=
  pair_to_all hb _ (monotone_moment φ) (rule φ h β hb) p

open NormedSpace

/-- Invariance under every symmetry of the flow. This includes conjugation by any
unitary fixed by the flow, even if it exchanges different numbers of occupied modes. -/
def Symmetric (φ : St) : Prop := ∀ g : A ≃⋆ₐ[ℂ] A,
  (∀ t X, fieldEvolution t (g X) = g (fieldEvolution t X)) →
  ∀ X, φ (g X) = φ X

private theorem centralSA (φ : St) (h : Symmetric φ) (B : A) (sa : star B = B)
    (freeB : ∀ t, fieldEvolution t B = B) (X : A) :
    φ (B * X) = φ (X * B) := by
  let : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  have k : (fun s : ℝ => φ (pulse B X s)) = (fun _ => φ X) := by
    funext s
    let v := s • (Complex.I • B)
    have a : star v = -v := by simp [v,star_smul,sa]
    let u : unitary A := ⟨exp v,exp_mem_unitary_of_mem_skewAdjoint (skewAdjoint.mem_iff.mpr a)⟩
    let g := Unitary.conjStarAlgAut ℂ A u
    have b (Y : A) : g Y = exp v * Y * star (exp v) := rfl
    have t (r : ℝ) : fieldEvolution r (exp v) = exp v := by
      rw [map_exp _ (StarAlgEquiv.isometry (fieldEvolution r)).continuous]
      unfold v
      rw [←Complex.coe_smul,map_smul,map_smul,freeB]
    have gf (r : ℝ) (Y : A) : fieldEvolution r (g Y) = g (fieldEvolution r Y) := by
      rw [b,b,map_mul (fieldEvolution r),map_mul (fieldEvolution r),map_star,t]
    have e := h g gf X
    rw [b,star_exp,a] at e
    simpa only [pulse,smul_neg,v] using e
  have d := observed φ B X
  rw [k] at d
  have e := (mul_eq_zero.mp (d.unique (hasDerivAt_const (0:ℝ) (φ X)))).resolve_left Complex.I_ne_zero
  change φ (B * X - X * B) = 0 at e
  exact sub_eq_zero.mp (by rwa [map_sub] at e)

/-- Differentiate fixed-unitary conjugations generated by both self-adjoint
parts of a fixed operator. -/
theorem central_of_symmetry (φ : St) (h : Symmetric φ) : CentralOnFixed φ := by
  intro V v X
  have p := centralSA φ h (V+star V) (by rw [star_add,star_star,add_comm])
    (by intro t; rw [map_add,map_star,v]) X
  have q := centralSA φ h (Complex.I • (V-star V)) (by
    rw [star_smul,star_sub,star_star]
    simp [←smul_neg])
    (by intro t; rw [map_smul,map_sub,map_star,v]) X
  rw [smul_mul_assoc,mul_smul_comm,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at q
  have k := mul_left_cancel₀ Complex.I_ne_zero q
  rw [sub_mul,mul_sub,map_sub,map_sub] at k
  rw [add_mul,mul_add,map_add,map_add] at p
  linear_combination (-1/2:ℂ)*p + (-1/2:ℂ)*k

/-- Inclusion and exclusion recover all joint tables from occupied moments. -/
theorem tables_of_moments (φ ψ : St) (h : moment φ = moment ψ)
    {ι : Type} [Fintype ι] (e : ι ↪ Mode) : table φ e = table ψ e := by
  funext n
  have eq (l : List ι) (hl : l.Nodup) (S : Finset Mode) (sep : ∀ i ∈ l, e i ∉ S) :
      (φ (ones S * event e n l)).re = (ψ (ones S * event e n l)).re := by
    induction l generalizing S with
    | nil => rw [event,mul_one]; exact congrFun h S
    | cons j l ih =>
      obtain ⟨ne,nd⟩ := List.nodup_cons.mp hl
      have hj := sep j (List.mem_cons_self ..)
      have rest : ∀ i ∈ l, e i ∉ S := fun i h => sep i (List.mem_cons_of_mem _ h)
      have more : ∀ i ∈ l, e i ∉ insert (e j) S := by
        intro i hi
        rw [Finset.mem_insert,not_or]
        exact ⟨e.injective.ne (fun e' => ne (e' ▸ hi)),rest i hi⟩
      have t := ih nd (insert (e j) S) more
      rw [ones_insert hj] at t
      have c := event_comm (event_proj e n nd) (n j) (commute_event e n ne)
      rw [event,c.eq,← mul_assoc]
      cases p : n j
      · change (φ (ones S * (1-N (e j)) * event e n l)).re = (ψ (ones S * (1-N (e j)) * event e n l)).re
        simp only [mul_sub,sub_mul,mul_one,map_sub,Complex.sub_re,t,ih nd S rest]
      · exact t
  have q := eq Finset.univ.toList (Finset.nodup_toList _) ∅ (by simp)
  have one : ones ∅ = 1 := by simp [ones,event]
  rw [one,one_mul] at q
  exact q

private theorem productMoment (β : ℝ) : moment (state β) = joint β := by
  funext s
  rw [moment,ones,event_value _ _ β (Finset.nodup_toList _),Complex.ofReal_re,
    Finset.prod_map_toList]
  rfl

open Filter

/-- Pullback by a symmetry preserves spectral balance. This identifies a
symmetric witness separately from the proof of uniqueness. -/
theorem canonicalSymmetric {β : ℝ} (hb : 0 < β) : Symmetric (state β) := by
  intro g k X
  let v := Universal.pullback g.toStarAlgHom (state β)
  have bal : SpectralBalance fieldEvolution β v := by
    constructor
    · change state β (g 1) = 1
      rw [map_one]; exact (spec β).1
    intro Y d hy Z
    have e : Eigen fieldEvolution (g Y) d := by
      intro t
      rw [k, hy t, map_smul]
    change state β (g (Z*Y)) = rate β d * state β (g (Y*Z))
    rw [map_mul g, map_mul g]
    exact (tested hb).2 _ _ e _
  exact DFunLike.congr_fun ((equilibrium_iff hb v).mp bal) X

/-- Each symmetry of the flow preserves the vacuum, by the cold limit. -/
theorem preservesGround : Symmetric completedWeylState := by
  intro g k X
  apply tendsto_nhds_unique_of_eventuallyEq (cold (g X)) (cold X)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with b hb
  exact canonicalSymmetric hb g k X

/-- The empty moment gives normalization. Singles give the Fermi–Dirac means.
The simultaneous occupation of each distinct pair has the product of its two means. -/
def PairTable (β : ℝ) (φ : St) : Prop :=
  ∀ s : Finset Mode, s.card ≤ 2 → moment φ s = joint β s

private theorem centralAtN {φ : St} (h : CentralOnFixed φ) : OccupationSymmetry.Centers φ := by
  intro i X
  have v (t : ℝ) : fieldEvolution t (N i) = N i := by
    have m := spectral_mul (spectral_star (lower_spectrum i)) (lower_spectrum i) t
    simpa [number,Evolution.phase] using m
  exact (h _ v X).symm

/-- Compare arbitrary candidates directly, before invoking the constructed state. -/
theorem atMostOne {φ ψ : St} {β : ℝ} (hb : 0 < β)
    (p : Symmetric φ) (q : Symmetric ψ)
    (u : PairTable β φ) (v : PairTable β ψ) : φ = ψ := by
  have a := central_of_symmetry φ p
  have b := central_of_symmetry ψ q
  have z : moment φ = moment ψ := (allMoments φ a β hb u).trans (allMoments ψ b β hb v).symm
  exact OccupationSymmetry.completeUnique (centralAtN a) (centralAtN b)
    (fun s => tables_of_moments φ ψ z (OccupationSymmetry.incl s))

/-- The constructed state is precisely the symmetric state with these pair readings. -/
theorem state_iff {β : ℝ} (hb : 0 < β) (φ : St) :
    Symmetric φ ∧ PairTable β φ ↔ φ = state β := by
  have c : PairTable β (state β) := fun s _ => congrFun (productMoment β) s
  constructor
  · rintro ⟨h,p⟩
    exact atMostOne hb h (canonicalSymmetric hb) p c
  · rintro rfl
    exact ⟨canonicalSymmetric hb,c⟩

/-- For positive inverse temperature, flow symmetry and the moments through
order two together characterize the full KMS condition. -/
theorem clock_and_pairs {β : ℝ} (hb : 0 < β) (φ : St) :
    Symmetric φ ∧ PairTable β φ ↔ KMS fieldEvolution β φ :=
  (state_iff hb φ).trans (kms_iff hb φ).symm

/-- The rule admits pullbacks by all symmetries preserving the flow and its vacuum. -/
def TimeRule (R : St → Prop) : Prop :=
  ∀ g : A ≃⋆ₐ[ℂ] A, (∀ t X, fieldEvolution t (g X) = g (fieldEvolution t X)) →
    (∀ X, completedWeylState (g X) = completedWeylState X) →
    ∀ φ, R φ → R (Universal.pullback g.toStarAlgHom φ)

/-- Any rule with a unique answer, the indicated symmetries and the same pair
readings selects exactly the thermal state. -/
theorem universalClock {β : ℝ} (hb : 0 < β) (R : St → Prop)
    (sym : TimeRule R) (one : ∃! φ, R φ) (tables : ∀ φ, R φ → PairTable β φ) :
    ∀ φ, R φ ↔ φ = state β := by
  obtain ⟨φ,h,u⟩ := one
  have v : Symmetric φ := fun g k X =>
    DFunLike.congr_fun (u _ (sym g k (preservesGround g k) φ h)) X
  intro ψ
  rw [←(state_iff hb φ).mp ⟨v,tables φ h⟩]
  exact ⟨u ψ,fun eq => eq.symm ▸ h⟩

end
end Physics.FlowSymmetry
