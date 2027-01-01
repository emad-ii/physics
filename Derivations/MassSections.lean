module

public import Derivations.Universality
public import Derivations.BeatMass

@[expose] public section

/-! A section chooses a retained covariance at each external scalar value.
It does not change the operator entry. Pointwise Dirac problems are separate. -/
namespace Physics.MassSections
noncomputable section
open Foundation.Root Single Equilibrium.Round FieldTheory.Cartan
open FieldTheory.Vacuum.ConcreteWeyl
open FieldTheory.Scalar.RoundBasis FieldTheory.Scalar.RoundClosed
set_option maxHeartbeats 1500000

abbrev Table := (ℝ → Trial) × AllScales
universe u v
variable {L : Type u} {G : Type v} {S : Consequence L G} {y : Table}
  {H K m b : ℝ} {C D : Cov}

def Label (y : Table) (H : ℝ) (C : Cov) (m : ℝ) : Prop :=
  C ∈ (y.2.1 H).scalars ∧ ∃ hm : 0 < m,
    readsPair C (⟨1,one_pos⟩,⟨m^2,pow_pos hm _⟩)

private theorem model (r : Entailment.run S y) : y.2 ∈ models raw := by
  rw [((determination.entailment S).complete y |>.mp r).2]
  exact (determination.{0,0}.direct.answer _).mpr rfl

private theorem retained (r : Entailment.run S y) (l : Label y H C m) :
    C ∈ Observables.massiveCovariances 5 := by
  have h := l.1
  rw [(determination.{u,v}.direct.answer _).mp (model r)] at h
  exact h

theorem unique (r : Entailment.run S y) (H : ℝ) (hm : 0 < m) :
    ∃! C, Label y H C m := by
  obtain ⟨E,⟨h,e⟩,one⟩ := (determination.{u,v}.vacuum.spectrum _ (model r) H).2.1
    (⟨1,one_pos⟩,⟨m^2,pow_pos hm _⟩)
  exact ⟨E,⟨h,hm,e⟩,fun D d => one D ⟨d.1,d.2.choose_spec⟩⟩

theorem allScales (r : Entailment.run S y) (l : Label y H C m) (K : ℝ) :
    Label y K C m := by
  refine ⟨?_,l.2⟩
  rw [(determination.{u,v}.direct.answer _).mp (model r)]
  exact retained r l

theorem mode (r : Entailment.run S y) (l : Label y H C m) (k : Mode 5) :
    coeff (C (fullMode k)) k = ((eigenvalue k + m^2)⁻¹ : ℝ) := by
  have h := parameters (retained r l)
  obtain ⟨hm,p⟩ := l.2
  simpa [line] using readout ((h.2.1 _).mp p) k

/-- At fixed amplitude a single spectral probe tracks a sector across scales. -/
theorem sameProbe (r : Entailment.run S y) (l : Label y H C m) (q : Label y K D b)
    (k : Mode 5) :
    (coeff (C (fullMode k)) k = coeff (D (fullMode k)) k ↔ m = b) ∧
    (C = D ↔ m = b) := by
  have e : coeff (C (fullMode k)) k = coeff (D (fullMode k)) k ↔ m = b := by
    rw [mode r l,mode r q,Complex.ofReal_inj,inv_inj,add_right_inj]
    obtain ⟨hm,_⟩ := l.2
    obtain ⟨hb,_⟩ := q.2
    exact sq_eq_sq₀ hm.le hb.le
  refine ⟨e,fun h => e.mp (by rw [h]),?_⟩
  rintro rfl
  exact (unique r K l.2.choose).unique (allScales r l K) q

theorem recorded (r : Entailment.run S y) (l : Label y H C m) :
    BeatMass.Records y.2 H C ↔ m^2 = 2 := by
  rw [BeatMass.adjacent r,(determination.{u,v}.vacuum.spectrum _ (model r) H).2.2.2.1 C l.1]
  have h := (parameters (retained r l)).1
  obtain ⟨hm,p⟩ := l.2
  constructor
  · intro a
    exact congrArg (fun q : Cal × Cal => q.2.val) ((a _).mp p)
  · intro a q
    have e : ((⟨1,one_pos⟩,⟨m^2,pow_pos hm 2⟩) : Cal × Cal) =
        (⟨1,one_pos⟩,⟨2,by norm_num⟩) := Prod.ext rfl (Subtype.ext a)
    rw [← e]
    exact ⟨fun t => h.unique t p, fun w => w.symm ▸ p⟩

structure Tests (y : Table) (H : ℝ) (C : Cov) (m : ℝ) : Prop where
  label : Label y H C m
  heat : generator C = closure coreGraph
  planes : ∀ v ∈ (y.2.1 H).patches, ∀ x ∈ v.U, ∀ k q,
    Meeting.sample v x C k q ↔ k^2 = H^2 ∧ q = (-(H^2),standard)
  mass : ∀ k b, SignedMass.Match C k b ↔ b^2 = m^2
  beat : BeatMass.Records y.2 H C ↔ m^2 = 2
  solve : ∀ x : Spinor × Spinor, ∃! f, f 0 = x ∧ Dirac.Solves m f

theorem tests (r : Entailment.run S y) (l : Label y H C m) : Tests y H C m := by
  have hz := model r
  have c := determination.{u,v}.direct.physics _ hz
  obtain ⟨hm,p⟩ := l.2
  refine ⟨l,(parameters (retained r l)).2.2,?_,SignedMass.match_iff hz H l.1 _ p rfl,
    recorded r l,Dirac.wellPosed (Dirac.free c.mass m)⟩
  intro v hv x hx k q
  have hc := l.1
  rw [(determination.{u,v}.direct.answer _).mp hz] at hv hc
  exact Meeting.universalSample hv hx hc k q

/-- At unit inverse amplitude every strictly positive function of any
external index is realized by a unique choice from the same table. The
choice even works at every scale simultaneously. -/
theorem sections {ι : Type*} (r : Entailment.run S y) (M : ι → ℝ) (pos : ∀ x, 0 < M x) :
    ∃! σ : ι → Cov, ∀ x H, Tests y H (σ x) (M x) := by
  choose σ h using fun x => (unique r 0 (pos x)).exists
  refine ⟨σ,fun x H => tests r (allScales r (h x) H),?_⟩
  intro τ q
  funext x
  exact (unique r 0 (pos x)).unique (q x 0).label (h x)

/-- Keeping a normalized covariance fixed is equivalent to a constant
conformal mass, even if the background scale moves. -/
theorem fixed_iff {ι : Type*} (r : Entailment.run S y) {M H' : ι → ℝ} {σ : ι → Cov}
    (l : ∀ x, Label y (H' x) (σ x) (M x)) (k : Mode 5) (x₀ : ι) :
    (∀ x, σ x = σ x₀) ↔ ∀ x, M x = M x₀ :=
  forall_congr' fun x => (sameProbe r (l x) (l x₀) k).2

/-- An even choice using just the scale squared. Both labels give the
same heat generator and plane answers at each scale, including H = 0. -/
theorem scale_choice (r : Entailment.run S y) :
    ∃ A : Cov, ∃ B : ℝ → Cov, (∀ H, Tests y H A 1 ∧ Tests y H (B H) (1+H^2) ∧
        B (-H) = B H) ∧ B 0 = A ∧ B 1 ≠ A := by
  obtain ⟨A,hA,_⟩ := unique r 0 one_pos
  obtain ⟨B,hB,_⟩ := sections r (fun H : ℝ => 1+H^2) (fun _ => by positivity)
  obtain ⟨k,_⟩ := ((determination.{u,v}.vacuum.spectrum _ (model r) 0).1 0).1
  refine ⟨A,B,fun H => ⟨tests r (allScales r hA H),hB H H,?_⟩,?_,?_⟩
  · exact (sameProbe r (hB (-H) H).label (hB H H).label k).2.mpr (by simp)
  · exact (sameProbe r (hB 0 0).label hA k).2.mpr (by norm_num)
  · exact fun e => (by norm_num : (1:ℝ)+1^2 ≠ 1) ((sameProbe r (hB 1 1).label hA k).2.mp e)

/-- Asking for a particular section is additional data. The run remains
unique and quantifies over all positive choices inside it. -/
theorem underMU (mu : S.MU) :
    ∃! y, Entailment.run S y ∧ ∀ M : ℝ → ℝ, (∀ x, 0 < M x) →
      ∃! σ : ℝ → Cov, ∀ x H, Tests y H (σ x) (M x) := by
  obtain ⟨z,r,one⟩ := (determination.entailment S).determined.mp mu
  exact ⟨z,⟨r,sections r⟩,fun w h => one w h.1⟩

end
end Physics.MassSections
