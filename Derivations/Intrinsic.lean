module

public import Derivations.EightLaw
public import Derivations.PublicContrast

@[expose] public section

/- The inverse is characterized only by the actual scalar reading. Its
domain, uniqueness, and agreement at every site follow from the law. -/
namespace Physics.Intrinsic
noncomputable section
open Foundation.Root FieldTheory.Vacuum FieldTheory.Vacuum.WeylOccupation
open FieldTheory.Vacuum.WeylBasis FieldTheory.Vacuum.ModeReadings
open FieldTheory.Vacuum.ConcreteWeyl FieldTheory.Vacuum.FieldEvolution
open FieldTheory.Vacuum.GlobalOccupation Equilibrium.Heat EightCurrent ThermalEight
universe u v

abbrev Datum := Temp × State FieldAlgebra × Eight
abbrev Decoder := ℝ → Option Datum

def observed (z : AllScales) (r : ℝ) (Y : Datum) : Prop :=
  ∃ h t x, scalar (z.2 h) Y.1 t x = r ∧ (z.2 h).family Y.1 = Y.2.1 ∧
    correlation (z.2 h) Y.1 = Y.2.2

def decodes (z : AllScales) (D : Decoder) : Prop :=
  ∀ r Y, D r = some Y ↔ observed z r Y

theorem every_site (r : ℝ) (Y : Datum) :
    observed determinedLaw r Y ↔
      ∀ h t x, scalar (determinedLaw.2 h) Y.1 t x = r ∧
        (determinedLaw.2 h).family Y.1 = Y.2.1 ∧ correlation (determinedLaw.2 h) Y.1 = Y.2.2 := by
  constructor
  · rintro ⟨h,t,x,a,b,c⟩ k s y
    change scalar resolved Y.1 t x = r at a
    change scalar resolved Y.1 s y = r ∧ _
    rw [scalar_value] at a ⊢
    exact ⟨a,b,c⟩
  · intro p
    let x : FrameBoost.S := ⟨EuclideanSpace.single (0 : Fin 4) (1 : ℝ), by simp⟩
    exact ⟨0,0,x,p 0 0 x⟩

theorem graph (r : ℝ) (Y : Datum) :
    observed determinedLaw r Y ↔ value Y.1.val = r ∧
      (resolved.family Y.1,correlation resolved Y.1) = Y.2 := by
  constructor
  · rintro ⟨h,t,x,a,b,c⟩
    change scalar resolved Y.1 t x = r at a
    exact ⟨(scalar_value Y.1 t x).symm.trans a,Prod.ext b c⟩
  · rintro ⟨a,b⟩
    apply (every_site r Y).mpr
    exact fun _ t x => ⟨(scalar_value Y.1 t x).trans a,congrArg Prod.fst b,congrArg Prod.snd b⟩

theorem unique {r : ℝ} {Y Z : Datum} (a : observed determinedLaw r Y)
    (b : observed determinedLaw r Z) : Y = Z := by
  obtain ⟨y,c⟩ := (graph r Y).mp a
  obtain ⟨z,d⟩ := (graph r Z).mp b
  have e : Y.1 = Z.1 := Subtype.ext (falling.injective (y.trans z.symm))
  refine Prod.ext e ?_
  rw [←c,←d,e]

theorem domain (r : ℝ) : (∃ Y, observed determinedLaw r Y) ↔ r ∈ Set.Ioo (0:ℝ) 2 := by
  constructor
  · rintro ⟨Y,a⟩
    rw [←((graph r Y).mp a).1]
    exact image _
  · intro h
    obtain ⟨b,p,_⟩ := (exact_range r).mpr h
    exact ⟨(b,resolved.family b,correlation resolved b),(graph r _).mpr ⟨p,rfl⟩⟩

theorem decoder : ∃! D, decodes determinedLaw D := by
  have point (r : ℝ) : ∃ d : Option Datum, ∀ Y, d = some Y ↔ observed determinedLaw r Y := by
    by_cases p : ∃ Y, observed determinedLaw r Y
    · obtain ⟨Y,a⟩ := p
      refine ⟨some Y, fun Z => ?_⟩
      rw [Option.some.injEq]
      exact ⟨fun e => e ▸ a,unique a⟩
    · exact ⟨none,fun Y => iff_of_false (by simp) (fun h => p ⟨Y,h⟩)⟩
  obtain ⟨D,h⟩ := Classical.axiomOfChoice point
  refine ⟨D,h,fun E e => ?_⟩
  funext r
  cases a : E r with
  | some y => exact ((h r y).mpr ((e r y).mp a)).symm
  | none =>
    cases b : D r with
    | none => rfl
    | some y =>
      have bad := (e r y).mpr ((h r y).mp b)
      rw [a] at bad
      contradiction

theorem consequence (L : Type u) (G : Type v) (S : Consequence L G) (z : AllScales) :
    Direct.fitsLaw S.CI z ↔
      (∃ x, InferenceLink.satisfies S x z) ∧ ThermalEight.Result z ∧ ∃! D, decodes z D := by
  refine ⟨fun f => ?_, fun h => (InferenceLink.models S z).mpr h.1⟩
  obtain ⟨x,r,_⟩ := (Physics.Recovery.returned S z).mp f
  refine ⟨(InferenceLink.models S z).mp f, ThermalEight.result r,?_⟩
  rw [((Direct.complete S.CI z).mp f).2]
  exact decoder

theorem together :
    ∃! p : AllScales × Decoder,
      (∀ (L : Type u) (G : Type v) (S : Consequence L G) (z : AllScales),
        Direct.fitsLaw S.CI z ↔ S.MU ∧ z = p.1) ∧ decodes p.1 p.2 := by
  obtain ⟨D,h,u⟩ := decoder
  refine ⟨(determinedLaw,D),⟨fun L G S z => ?_,h⟩,?_⟩
  · rw [Direct.complete,SoundDistinction.distinction_iff]
    rfl
  · rintro ⟨z,E⟩ ⟨c,e⟩
    let S : Consequence (PUnit.{u+1}) (PUnit.{v+1}) := ⟨fun _ => True,fun _ _ => True⟩
    have live : S.MU := ⟨(PUnit.unit,PUnit.unit),trivial,trivial⟩
    have a : z = determinedLaw := ((Direct.complete S.CI z).mp
      ((c _ _ S z).mpr ⟨live,rfl⟩)).2
    subst z
    exact Prod.ext rfl (u E e)

theorem output {D : Decoder} (d : decodes determinedLaw D) (r : ℝ) :
    (D r).isSome = true ↔ r ∈ Set.Ioo (0:ℝ) 2 := by
  rw [←domain]
  simp_rw [←d r]
  cases D r <;> simp

theorem round_trip {D : Decoder} (d : decodes determinedLaw D)
    (h : ℝ) (b : Temp) (t : ℝ) (x : FrameBoost.S) :
    D (scalar (determinedLaw.2 h) b t x) =
      some (b,(determinedLaw.2 h).family b,correlation (determinedLaw.2 h) b) :=
  (d _ _).mpr ⟨h,t,x,rfl,rfl,rfl⟩

theorem public_graph :
    ∃ e : Equilibrium.Heat.Candidate ↪ Palomar.Candidate,
      ∀ (L : Type u) (G : Type v) (S : Palomar.Consequence L G) (z : Palomar.Candidate),
        z ∈ Palomar.ByContrast.models Palomar.fieldAlgebra Palomar.field S ↔
          ∃! p : AllScales × Decoder, (∃ rows, InferenceLink.satisfies S.stock rows p.1) ∧
            z = e (Direct.atPositive p.1) ∧ decodes p.1 p.2 := by
  obtain ⟨e,h⟩ := Direct.models.{u,v}
  refine ⟨e,fun L G S z => ?_⟩
  rw [Palomar.ByContrast.exact_models]
  change z ∈ Palomar.physicalModels S ↔ _
  rw [h L G S z]
  constructor
  · rintro ⟨y,⟨f,a⟩,one⟩
    obtain ⟨r,_,D,d,u⟩ := (consequence L G S.stock y).mp f
    refine ⟨(y,D),⟨r,a,d⟩,?_⟩
    rintro ⟨v,E⟩ ⟨rows,b,c⟩
    have q : v = y := one v ⟨(InferenceLink.models S.stock v).mpr rows,b⟩
    subst v
    exact Prod.ext rfl (u E c)
  · rintro ⟨⟨y,D⟩,⟨r,a,_⟩,_⟩
    have f := (InferenceLink.models S.stock y).mpr r
    refine ⟨y,⟨f,a⟩,fun w g => ?_⟩
    exact ((Direct.complete S.CI w).mp g.1).2.trans ((Direct.complete S.CI y).mp f).2.symm

end
end Physics.Intrinsic
