module

public import Bridge.Equations

@[expose] public section


noncomputable section
namespace Palomar
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000

def ProfileFor.stock (p : ProfileFor stockAlgebra) : Equilibrium.Heat.Profile :=
  ⟨p.flow, p.family⟩
def profileEquiv : ProfileFor stockAlgebra ≃ Equilibrium.Heat.Profile where
  toFun := ProfileFor.stock
  invFun p := ⟨p.flow, p.family⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem kms_iff (α : FlowFor stockAlgebra) (b : ℝ) (φ : StateFor stockAlgebra) :
    KMS α b φ ↔ Equilibrium.Heat.KMS α b φ := by
  constructor
  · rintro ⟨one,h⟩
    refine ⟨one,fun x y => ?_⟩
    obtain ⟨f,⟨c,d,m⟩,bot,top⟩ := h x y
    exact ⟨f,⟨c,d,m⟩,bot,top⟩
  · rintro ⟨one,h⟩
    refine ⟨one,fun x y => ?_⟩
    obtain ⟨f,⟨c,d,m⟩,bot,top⟩ := h x y
    exact ⟨f,⟨c,d,m⟩,bot,top⟩

theorem extends_iff (v : Velocity) (φ : StateFor stockAlgebra)
    (p : ProfileFor stockAlgebra) :
    ExtendsFor stockAlgebra stockField v φ p ↔ Equilibrium.Heat.Extends v φ (profileEquiv p) := by
  exact and_congr Iff.rfl (and_congr (forall_congr' fun b => kms_iff p.flow b.val (p.family b)) Iff.rfl)

theorem normal_eq (H : ℝ) : normal H = Physics.SignedSpin.normal H := by
  funext u
  unfold normal Physics.SignedSpin.normal
  simp only [Spin.cauchy_eq]
  rfl

theorem fits_iff (H : ℝ) (v : Velocity) :
    fits (normal H) v ↔ Dynamics.SolutionLaw.fits (Physics.SignedSpin.normal H) v := by
  rw [normal_eq]
  rfl
end Palomar
end

noncomputable section
namespace Palomar

universe u v
variable {L : Type u} {G : Type v}
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 180000

def lift (z : Equilibrium.Heat.Candidate) : CandidateFor stockAlgebra :=
  (fun h => let s := z.1 h
    ⟨s.labels, s.pair, s.scalars, s.coefficient, s.planes, Spacetime.lift '' s.patches, s.report⟩,
   fun h => profileEquiv.symm (z.2 h))

theorem lift_injective : Function.Injective lift := by
  intro y z e
  refine Prod.ext (funext fun h => ?_) (funext fun h =>
    profileEquiv.symm.injective (congrFun (congrArg Prod.snd e) h))
  have k := congrFun (congrArg Prod.fst e) h
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := LawFor.mk.inj k
  exact Equilibrium.Law.ext h1 h2 h3 h4 h5 (Spacetime.lift_injective.image_injective h6) h7

theorem covers_iff (z : Equilibrium.Heat.Candidate) (h : Cal) (n : ℕ) (p : Mat × Mat)
    (C : Cov) (g : Geometry) (r : ReportFor stockAlgebra) :
    ((lift z).1 h).covers n p C g r ↔ ∃ w, g = .lift w ∧ (z.1 h).covers n p C w r := by
  constructor
  · rintro ⟨hn,hp,hC,hc,hq,⟨v,hv,e⟩,hr⟩
    exact ⟨⟨g.coefficient,g.planes,v⟩,congrArg (Geometry.mk _ _) e.symm,hn,hp,hC,hc,hq,hv,hr⟩
  · rintro ⟨w,rfl,hn,hp,hC,hc,hq,hv,hr⟩
    exact ⟨hn,hp,hC,hc,hq,⟨_,hv,rfl⟩,hr⟩

theorem geometric_iff (S : Consequence L G) (H : ℝ) (n : ℕ) (p : Mat × Mat)
    (C : Cov) (g : Geometry) (r : ReportFor stockAlgebra) (a : ProfileFor stockAlgebra) :
    geometricFor stockAlgebra stockField S H n p C g r a ↔
      ∃ w, g = .lift w ∧ Physics.geometric S.stock H n p C w r (profileEquiv a) := by
  refine (and_congr (relations_stock S H n p C g)
    (and_congr (fits_iff H r.1) (and_congr (extends_iff r.1 r.2.1 a) Iff.rfl))).trans ?_
  exact ⟨fun ⟨⟨w,e,q⟩,t⟩ => ⟨w,e,q,t⟩,fun ⟨w,e,q,t⟩ => ⟨⟨w,e,q⟩,t⟩⟩

theorem lift_models (S : Consequence L G) (z : Equilibrium.Heat.Candidate) :
    lift z ∈ physicalModelsFor stockAlgebra stockField S ↔ z ∈ Physics.physicalModels S.stock := by
  change (_ ∧ _) ↔ (_ ∧ _)
  simp only [geometric_iff,covers_iff]
  constructor
  · rintro ⟨live,agree⟩
    refine ⟨fun h => ?_,fun h n p C w r a => ?_⟩
    · obtain ⟨n,p,C,_,r,a,w,_,q⟩ := live h
      exact ⟨n,p,C,w,r,_,q⟩
    · have k := agree h n p C (.lift w) r (profileEquiv.symm a)
      simpa [Geometry.lift_injective.eq_iff,lift] using k
  · rintro ⟨live,agree⟩
    refine ⟨fun h => ?_,fun h n p C g r a => ?_⟩
    · obtain ⟨n,p,C,w,r,a,q⟩ := live h
      exact ⟨n,p,C,_,r,profileEquiv.symm a,w,rfl,q⟩
    · constructor
      · rintro ⟨w,e,q⟩
        obtain ⟨c,ha⟩ := (agree h n p C w r _).mp q
        exact ⟨⟨w,e,c⟩,profileEquiv.injective ha⟩
      · rintro ⟨⟨w,e,c⟩,rfl⟩
        exact ⟨w,e,(agree h n p C w r _).mpr ⟨c,rfl⟩⟩

theorem models_iff (S : Consequence L G) (z : CandidateFor stockAlgebra) :
    z ∈ physicalModelsFor stockAlgebra stockField S ↔
      ∃ w ∈ Physics.physicalModels S.stock, z = lift w := by
  refine ⟨fun hz => ?_,fun ⟨w,hw,e⟩ => e ▸ (lift_models S w).mpr hw⟩
  let w : Equilibrium.Heat.Candidate :=
    (fun h => let s := z.1 h
      ⟨s.labels, s.pair, s.scalars, s.coefficient, s.planes, Spacetime.lift ⁻¹' s.patches, s.report⟩,
     fun h => profileEquiv (z.2 h))
  have four (h : Cal) : Spacetime.lift '' (Spacetime.lift ⁻¹' (z.1 h).patches) = (z.1 h).patches := by
    refine Set.image_preimage_eq_of_subset fun v hv => ?_
    obtain ⟨n,p,C,g,r,a,q⟩ := hz.1 h
    obtain ⟨⟨hn,hp,hC,hc,hq,_,hr⟩,ha⟩ := (hz.2 h n p C g r a).mp q
    have k := (hz.2 h n p C ⟨g.coefficient,g.planes,v⟩ r a).mpr ⟨⟨hn,hp,hC,hc,hq,hv,hr⟩,ha⟩
    obtain ⟨u,e,_⟩ := (geometric_iff S h.val n p C _ r a).mp k
    exact ⟨u.patch,(congrArg Geometry.patch e).symm⟩
  have e : z = lift w := by
    refine Prod.ext (funext fun h => ?_) rfl
    change z.1 h = ⟨_,_,_,_,_,Spacetime.lift '' (Spacetime.lift ⁻¹' (z.1 h).patches),_⟩
    rw [four h]
  exact ⟨w,(lift_models S w).mp (e ▸ hz),e⟩

def common (d : Σ A : Algebra, FullSpinor → ↥A) : Prop :=
  ∃! law : CandidateFor d.1, ∀ (L : Type u) (G : Type v) (S : Consequence L G)
    (z : CandidateFor d.1), z ∈ physicalModelsFor d.1 d.2 S ↔
      (∃ context sentence, S.consistent context ∧ S.valid context sentence) ∧ z = law

theorem oneLaw_iff :
    (∃! law : Candidate, ∀ (L : Type u) (G : Type v) (S : Consequence L G) (z : Candidate),
      z ∈ physicalModels S ↔
        (∃ context sentence, S.consistent context ∧ S.valid context sentence) ∧ z = law) ↔
    (∃! law : Equilibrium.Heat.Candidate, ∀ (L : Type u) (G : Type v)
      (S : Foundation.Root.Consequence L G) (z : Equilibrium.Heat.Candidate),
      z ∈ Physics.physicalModels S ↔ S.MU ∧ z = law) := by
  change common.{u,v} ⟨fieldAlgebra,field⟩ ↔ _
  rw [field_pair_eq]
  have witness (L : Type u) (G : Type v) (S : Consequence L G) :
      (∃ context sentence, S.consistent context ∧ S.valid context sentence) ↔ S.stock.MU :=
    ⟨fun ⟨c,s,h⟩ => ⟨(c,s),h⟩,fun ⟨⟨c,s⟩,h⟩ => ⟨c,s,h⟩⟩
  simp only [common,witness]
  let yes : Consequence PUnit.{u+1} PUnit.{v+1} := ⟨fun _ => True,fun _ _ => True⟩
  have m : yes.stock.MU := ⟨(PUnit.unit,PUnit.unit),trivial,trivial⟩
  constructor
  · rintro ⟨law,h,_⟩
    obtain ⟨w,_,rfl⟩ := (models_iff yes law).mp ((h _ _ yes law).mpr ⟨m,rfl⟩)
    have same (L : Type u) (G : Type v) (S : Foundation.Root.Consequence L G) (z) :
        z ∈ Physics.physicalModels S ↔ S.MU ∧ z = w :=
      (lift_models ((systemsEquiv L G).symm S) z).symm.trans
        ((h L G _ _).trans (and_congr_right' lift_injective.eq_iff))
    exact ⟨w,same,fun z hz => ((same _ _ yes.stock z).mp ((hz _ _ yes.stock z).mpr ⟨m,rfl⟩)).2⟩
  · rintro ⟨w,h,_⟩
    have same (L : Type u) (G : Type v) (S : Consequence L G) (z) :
        z ∈ physicalModelsFor stockAlgebra stockField S ↔ S.stock.MU ∧ z = lift w := by
      rw [models_iff]
      simp only [h]
      exact ⟨fun ⟨_,⟨q,rfl⟩,e⟩ => ⟨q,e⟩,fun ⟨q,e⟩ => ⟨w,⟨q,rfl⟩,e⟩⟩
    exact ⟨lift w,same,fun z hz => ((same _ _ yes z).mp ((hz _ _ yes z).mpr ⟨m,rfl⟩)).2⟩

end Palomar
end
