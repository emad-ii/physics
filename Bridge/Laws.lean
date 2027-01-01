module

public import Bridge.Equations

@[expose] public section

/-! The spinor equation, every thermal profile and the complete quantified law statement. -/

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

/-- The two types of law correspond one to one. The correspondence between local geometries
transports the entire power set, regardless of the field equations or whether the set is empty. -/
def lawEquiv : LawFor stockAlgebra ≃ Equilibrium.Law where
  toFun s := ⟨s.labels, s.pair, s.scalars, s.coefficient, s.planes,
    patchEquiv.symm ⁻¹' s.patches, s.report⟩
  invFun s := ⟨s.labels, s.pair, s.scalars, s.coefficient, s.planes,
    patchEquiv ⁻¹' s.patches, s.report⟩
  left_inv _ := rfl
  right_inv _ := rfl

def candidateEquiv : CandidateFor stockAlgebra ≃ Equilibrium.Heat.Candidate where
  toFun z := (fun h => lawEquiv (z.1 h), fun h => profileEquiv (z.2 h))
  invFun z := (fun h => lawEquiv.symm (z.1 h), fun h => profileEquiv.symm (z.2 h))
  left_inv _ := rfl
  right_inv _ := rfl

theorem covers_iff (s : LawFor stockAlgebra) (n : ℕ) (p : Mat × Mat)
    (C : Cov) (g : Geometry) (r : ReportFor stockAlgebra) :
    s.covers n p C g r ↔ (lawEquiv s).covers n p C (geometryEquiv g) r := Iff.rfl

/-- The two joint relations agree at every real scale and for all data. The proof uses neither
the determined law nor the existence of a configuration. -/
theorem geometric_iff (S : Consequence L G) (H : ℝ) (n : ℕ) (p : Mat × Mat)
    (C : Cov) (g : Geometry) (r : ReportFor stockAlgebra) (a : ProfileFor stockAlgebra) :
    geometricFor stockAlgebra stockField S H n p C g r a ↔
      Physics.geometric S.stock H n p C (geometryEquiv g) r (profileEquiv a) := by
  exact and_congr (relations_stock S H n p C g)
    (and_congr (fits_iff H r.1) (and_congr (extends_iff r.1 r.2.1 a) Iff.rfl))

/-- Both attainment and the exact configurations of a law are preserved. -/
theorem models_iff (S : Consequence L G) (z : CandidateFor stockAlgebra) :
    z ∈ physicalModelsFor stockAlgebra stockField S ↔
      candidateEquiv z ∈ Physics.physicalModels S.stock := by
  change (_ ∧ _) ↔ (_ ∧ _)
  apply and_congr
  · refine forall_congr' fun h => ?_
    refine exists_congr fun n => exists_congr fun p => exists_congr fun C => ?_
    refine geometryEquiv.exists_congr fun g => exists_congr fun r => ?_
    exact profileEquiv.exists_congr (geometric_iff S h.val n p C g r)
  · refine forall_congr' fun h => forall_congr' fun n => forall_congr' fun p =>
      forall_congr' fun C => ?_
    refine geometryEquiv.forall_congr fun g => forall_congr' fun r =>
      profileEquiv.forall_congr fun a => ?_
    exact iff_congr (geometric_iff S h.val n p C g r a)
      (and_congr (covers_iff (z.1 h) n p C g r) (profileEquiv.injective.eq_iff).symm)

/-- Pairing the algebra with its field map lets
`field_pair_eq` rewrite both in one step. In
`Physics.oneLaw` the algebra and the map are fixed. -/
def common (d : Σ A : Algebra, FullSpinor → ↥A) : Prop :=
  ∃! law : CandidateFor d.1, ∀ (L : Type u) (G : Type v) (S : Consequence L G)
    (z : CandidateFor d.1), z ∈ physicalModelsFor d.1 d.2 S ↔
      (∃ context sentence, S.consistent context ∧ S.valid context sentence) ∧ z = law

/-- The standalone statement of `Physics.oneLaw` is equivalent to the statement of
the field `Physics.Result.oneLaw`. The proof uses the pointwise comparison
`models_iff` and neither of these two results. -/
theorem oneLaw_iff :
    (∃! law : Candidate, ∀ (L : Type u) (G : Type v) (S : Consequence L G) (z : Candidate),
      z ∈ physicalModels S ↔
        (∃ context sentence, S.consistent context ∧ S.valid context sentence) ∧ z = law) ↔
    (∃! law : Equilibrium.Heat.Candidate, ∀ (L : Type u) (G : Type v)
      (S : Foundation.Root.Consequence L G) (z : Equilibrium.Heat.Candidate),
      z ∈ Physics.physicalModels S ↔ S.MU ∧ z = law) := by
  change common.{u,v} ⟨fieldAlgebra,field⟩ ↔ _
  rw [field_pair_eq]
  unfold common
  refine candidateEquiv.existsUnique_congr fun law => ?_
  refine forall_congr' fun L => forall_congr' fun G =>
    (systemsEquiv L G).forall_congr fun S => candidateEquiv.forall_congr fun z => ?_
  have witness : (∃ context sentence, S.consistent context ∧ S.valid context sentence) ↔ S.MU := by
    constructor
    · rintro ⟨context, sentence, hc, hv⟩
      exact ⟨(context, sentence), hc, hv⟩
    · rintro ⟨⟨context, sentence⟩, hc, hv⟩
      exact ⟨context, sentence, hc, hv⟩
  exact iff_congr (models_iff S z)
    (and_congr (witness.trans (mu_stock S)) (candidateEquiv.injective.eq_iff).symm)

end Palomar
end
