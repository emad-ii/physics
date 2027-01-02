module

public import Physics.Inference.Records
public import Physics.Dimension.Uniqueness
public import Physics.Scalar.HeatFlow

@[expose] public section

section
namespace Equilibrium.Context
noncomputable section
open Foundation.Root Single Single.Dimension Dynamics.OneStructure Dynamics.SolutionLaw Equilibrium.Heat
open FieldTheory.Vacuum.ModeReadings
universe u v
variable {L : Type u} {G : Type v} (S : Consequence L G)
set_option maxHeartbeats 1500000

def beginsAt (h : Cal) (k : ℕ) (x : Start h k) : Prop :=
  InferenceOpening.matchesScores (patterns S (k+3)) x.1 ∧
    x.2.1 ∈ Observables.acceptedCovariances (0 : Index k) ∧
    ∃ b : (reference h k).Response,
      (reference h k).admissible b ∧ (reference h k).vacuum b x.2.2

def starts (h : Cal) (n : ℕ) (p : Mat × Mat) (C : Cov) (v : Patch) : Prop :=
  ∃ (k : ℕ) (x : Start h k) (hd : Pass (reference h k)),
    n = k+3 ∧ beginsAt S h k x ∧
      p = (transport h k hd x).1 ∧ C = (transport h k hd x).2.1 ∧
      v = (transport h k hd x).2.2.val

def comparison (h : Cal) (n : ℕ) (p : Mat × Mat) (C : Cov) (g : Geometry)
    (r : Dynamics.SolutionLaw.Report) (a : Profile) : Prop :=
  (starts S h n p C g.patch ∧ readCoefficient h C g.coefficient ∧ readPlanes p C g.planes) ∧
  (fits (solution h) r.1 ∧ Extends r.1 r.2.1 a ∧
    ∀ u, r.2.2 u = r.2.1 (field u * star (field u)))

theorem case_iff (h n p C g r a) :
    comparison S h n p C g r a ↔
      S.MU ∧ (Equilibrium.selectedLaw h).covers n p C g r ∧ a = resolved := by
  constructor
  · rintro ⟨⟨⟨k,⟨q,D,v⟩,hd,hn,⟨sc,mass,b,hb,e⟩,hp,hC,hv⟩,co,pl⟩,fit,ext,obs⟩
    obtain rfl := selected h k hd
    change p = q at hp
    change C = D at hC
    change g.patch = v.val at hv
    obtain ⟨m,hq⟩ := (Equilibrium.Context.scored S 2 q).mp sc
    obtain rfl : p = ground := hp.trans hq
    subst D
    change C ∈ Observables.acceptedCovariances (0 : Ix) at mass
    rw [Observables.scalarCovarianceFibre (0 : Ix) (by decide)] at mass
    obtain ⟨vac,prof⟩ := (extends_iff fit _ _).mp ext
    refine ⟨m,⟨hn,rfl,mass,(readCoefficient_iff h C mass _).mp co,(readPlanes_iff C mass _).mp pl,?_,
      (Equilibrium.complete h r).mp ⟨fit,vac,obs⟩⟩,prof⟩
    change einstein ground (-(h.val^2)) g.patch
    rw [hv]
    exact (fourVacuum h b hb v).mp e
  · rintro ⟨m,⟨hn,hp,mass,co,pl,hv,hr⟩,rfl⟩
    change p = ground at hp
    subst p
    change einstein ground (-(h.val^2)) g.patch at hv
    obtain ⟨b,hb⟩ := (fourPass h).1
    obtain ⟨fit,vac,obs⟩ := (Equilibrium.complete h r).mpr hr
    have mass' : C ∈ Observables.acceptedCovariances (0 : Ix) := by
      rw [Observables.scalarCovarianceFibre (0 : Ix) (by decide)]
      exact mass
    exact ⟨⟨⟨2,(ground,C,⟨g.patch,hv.1⟩),fourPass h,hn,
      ⟨(Equilibrium.Context.scored S 2 _).mpr ⟨m,rfl⟩,mass',b,hb,(fourVacuum h b hb _).mpr hv⟩,rfl,rfl,rfl⟩,
      (readCoefficient_iff h C mass _).mpr co,(readPlanes_iff C mass _).mpr pl⟩,
      fit,(extends_iff fit _ _).mpr ⟨vac,rfl⟩,obs⟩

end
end Equilibrium.Context
end

section
namespace Equilibrium.Wide
noncomputable section
open Foundation.Root Single Single.Dimension Dynamics.OneStructure Dynamics.SolutionLaw Equilibrium.Heat
open FieldTheory.Vacuum.ModeReadings
set_option maxHeartbeats 2000000
variable {L G : Type*} (S : Consequence L G)
variable (D : Cal → ℕ → Comparison) (cov : ∀ h, Coverage h (D h))

abbrev Input (h : Cal) (k : ℕ) :=
  (M k × M k) × Operator k × (D h k).Field

def carry (h : Cal) (k : ℕ) (hd : Pass (D h k)) (x : Input D h k) : Start h 2 :=
  let eq : k = 2 := Nat.add_right_cancel (show k+3 = 2+3 from (dimension (cov h) k).mp hd)
  let y : Input D h 2 := Equiv.cast (congrArg (Input D h) eq) x
  (y.1,y.2.1,(cov h).atFour.patch y.2.2)

def starts (h : Cal) (n : ℕ) (p : Mat × Mat) (C : Cov) (v : Patch) : Prop :=
  ∃ (k : ℕ) (x : Input D h k) (hd : Pass (D h k)),
    n = k+3 ∧ InferenceOpening.matchesScores (Context.patterns S (k+3)) x.1 ∧
    x.2.1 ∈ Observables.acceptedCovariances (0 : Index k) ∧
    (∃ r, (D h k).admissible r ∧ (D h k).vacuum r x.2.2) ∧
    p = (carry D cov h k hd x).1 ∧ C = (carry D cov h k hd x).2.1 ∧
    v = (carry D cov h k hd x).2.2.val

theorem accepts (h : Cal) (f : (D h 2).Field) :
    (∃ r, (D h 2).admissible r ∧ (D h 2).vacuum r f) ↔
    ∃ r, (four h).admissible r ∧ (four h).vacuum r ((cov h).atFour.patch f) := by
  constructor
  · rintro ⟨r,hr,e⟩
    obtain ⟨b,hb⟩ := (fourPass h).1
    exact ⟨b,hb,(fourVacuum h b hb _).mpr (((cov h).atFour.represented r hr f).mp e)⟩
  · rintro ⟨b,hb,e⟩
    obtain ⟨r,hr⟩ := (cov h).atFour.live
    exact ⟨r,hr,((cov h).atFour.represented r hr f).mpr ((fourVacuum h b hb _).mp e)⟩

theorem starts_iff (h n p C v) :
    starts S D cov h n p C v ↔ Context.starts S h n p C v := by
  constructor
  · rintro ⟨k,x,hd,hn,sc,mass,a,eq⟩
    have e : k = 2 := Nat.add_right_cancel (show k+3 = 2+3 from (dimension (cov h) k).mp hd)
    subst k
    exact ⟨2,(x.1,x.2.1,(cov h).atFour.patch x.2.2),fourPass h,hn,
      ⟨sc,mass,(accepts D cov h _).mp a⟩,eq⟩
  · rintro ⟨k,x,hd,hn,⟨sc,mass,a⟩,eq⟩
    have e := selected h k hd
    subst k
    obtain ⟨m,c,w⟩ := x
    obtain ⟨f,hf⟩ := (cov h).atFour.patch.surjective w
    subst w
    exact ⟨2,(m,c,f),four_pass (cov h).atFour,hn,sc,mass,(accepts D cov h f).mpr a,eq⟩

def comparison (h : Cal) (n : ℕ) (p : Mat × Mat) (C : Cov) (g : Geometry)
    (r : Dynamics.SolutionLaw.Report) (a : Profile) : Prop :=
  (starts S D cov h n p C g.patch ∧ readCoefficient h C g.coefficient ∧ readPlanes p C g.planes) ∧
  (fits (solution h) r.1 ∧ Extends r.1 r.2.1 a ∧
    ∀ u, r.2.2 u = r.2.1 (field u * star (field u)))

theorem cases_iff (h n p C g r a) :
    comparison S D cov h n p C g r a ↔ Context.comparison S h n p C g r a := by
  rw [comparison,Context.comparison,starts_iff]

end
end Equilibrium.Wide
end
