module

public import Physics.Cascade.Equations

@[expose] public section

/-! The dimension comparison with one definition for every dimension. `Single.Dimension` specifies
fields and responses separately in two, three, four and higher dimensions. Here the definition used
in four dimensions is written for every D = n + 1. It singles out four at every real scale.
From five dimensions on, the responses quadratic in curvature exclude the rest. -/
open FieldTheory.Cartan FieldTheory.Cartan.Naturality Single.Dimension
open scoped ContDiff
noncomputable section
namespace Physics.Uniform

/-! ## One class of responses for every dimension D = n + 1
`n` is the number of slots of the (D-1)-form. Every definition below is the four-dimensional one
with `Fin 4` replaced by `Fin (n+1)` and `Fin 3` by `Fin n`. -/
variable {n : ℕ}
abbrev Pt (n : ℕ) := Fin (n+1) → ℝ
abbrev Joint (n : ℕ) := Fin (n+1) ⊕ (Fin (n+1) × Fin (n+1)) → ℝ
/-- frame one-forms, torsion two-forms and curvature two-forms on n slots -/
abbrev Datum (n : ℕ) := Input (Fin n) (Pt n) (Joint n)
abbrev Biv (n : ℕ) := Fin (n+1) → Fin (n+1) → Datum n → ℝ
abbrev Vec (n : ℕ) := Fin (n+1) → Datum n → ℝ
abbrev Tor (n : ℕ) := Fin (n+1) → Fin (n+1) → Fin (n+1) → ℝ
abbrev Cur (n : ℕ) := Fin (n+1) → Fin (n+1) → Fin (n+1) → Fin (n+1) → ℝ

def sg (a : Fin (n+1)) : ℝ := if a = 0 then -1 else 1
def gm (a b : Fin (n+1)) : ℝ := if a = b then sg a else 0
def const (c : ℝ) : Cur n := fun a b i j => c * (gm a i * gm b j - gm a j * gm b i)

/-- The value is an alternating n-form in the slots: it commutes with pullback. -/
def Natural (F : Datum n → ℝ) : Prop :=
  ∀ d : Input (Option (Fin n)) (Pt n) (Joint n), (∀ i, d.two i i = 0) →
    (∀ i j, d.two i j = -d.two j i) →
    ∃ A : (Carrier (Fin n)) [⋀^(Fin n)]→ₗ[ℝ] ℝ, ∀ x, F (pullback d x) = A x

def Proper (M : Fin (n+1) → Fin (n+1) → ℝ) : Prop :=
  Matrix.det (Matrix.of M) = 1 ∧ 0 < M 0 0 ∧ ∀ i j, (∑ p, sg p * M p i * M p j) = gm i j

def move (M : Fin (n+1) → Fin (n+1) → ℝ) (d : Datum n) : Datum n :=
  ⟨fun k a => ∑ i, M a i * d.one k i,
   fun k l => Sum.elim (fun a => ∑ i, M a i * d.two k l (.inl i))
     (fun a => ∑ i, ∑ j, (M a.1 i * M a.2 j) * d.two k l (.inr (i,j)))⟩

/-- The frame, a torsion and a curvature read on the frame axes e. -/
def datum (T : Tor n) (R : Cur n) (e : Fin n → Fin (n+1)) : Datum n :=
  ⟨fun k => Pi.single (e k) 1, fun p q => Sum.elim (fun c => T c (e p) (e q))
    (fun b => sg b.1 * sg b.2 * R b.1 b.2 (e p) (e q))⟩

/-- The admissible responses at scale H, written once for every n: a two-index form B that detects
torsion, and a vector form V that reads some curvature and vanishes at constant curvature H². -/
structure Admissible (H : ℝ) (B : Biv n) (V : Vec n) : Prop where
  bivector_natural : ∀ a b, Natural (B a b)
  vector_natural : ∀ a, Natural (V a)
  bivector_proper : ∀ M, Proper M → ∀ d : Datum n, (∀ i, d.two i i = 0) →
    (∀ i j, d.two i j = -d.two j i) → ∀ a : Fin 2 → Fin (n+1),
    (∑ b : Fin 2 → Fin (n+1), (∏ i, M (b i) (a i)) * B (b 0) (b 1) (move M d)) = B (a 0) (a 1) d
  vector_proper : ∀ M, Proper M → ∀ d : Datum n, ∀ a, (∑ b, M b a * V b (move M d)) = V a d
  detects : ∀ T : Tor n, (∀ a i j, T a i j = -T a j i) →
    (∀ e a b, B a b (datum T 0 e) = B a b (datum 0 0 e)) → T = 0
  nonzero : ∃ K : Cur n, (∀ a b i j, K a b i j = -K b a i j) ∧ (∀ a b i j, K a b i j = -K a b j i) ∧
    (∀ a i j k, K a i j k + K a j k i + K a k i j = 0) ∧
    ∃ e a, V a (datum 0 K e) ≠ V a (datum 0 0 e)
  calibrated : ∀ e a, V a (datum 0 (const (H^2)) e) = 0

/-! Fields: a moving frame and a connection on an open set of ℝ^(n+1). -/
structure Patch (n : ℕ) where
  E : Pt n → (Pt n ≃L[ℝ] Pt n)
  Γ : Pt n → Tor n
  U : Set (Pt n)
def ax (E : Pt n → (Pt n ≃L[ℝ] Pt n)) (i : Fin (n+1)) (x : Pt n) : Pt n := E x (Pi.single i 1)
def along (E : Pt n → (Pt n ≃L[ℝ] Pt n)) (i : Fin (n+1)) (f : Pt n → ℝ) (x : Pt n) : ℝ :=
  fderiv ℝ f x (ax E i x)
def bracket (E : Pt n → (Pt n ≃L[ℝ] Pt n)) (x : Pt n) (i j a : Fin (n+1)) : ℝ :=
  sg a * ((E x).symm (fderiv ℝ (ax E j) x (ax E i x) - fderiv ℝ (ax E i) x (ax E j x))) a
def torsion (v : Patch n) (x : Pt n) : Tor n := fun a i j =>
  sg a * ((v.Γ x i j a - v.Γ x j i a) - bracket v.E x i j a)
def curvature (v : Patch n) (x : Pt n) : Cur n := fun a b i j =>
  along v.E i (fun y => v.Γ y j b a) x - along v.E j (fun y => v.Γ y i b a) x +
  ∑ k, sg k * (v.Γ x j b k * v.Γ x i k a - v.Γ x i b k * v.Γ x j k a - bracket v.E x i j k * v.Γ x k b a)
def regular (v : Patch n) : Prop :=
  IsOpen v.U ∧ v.U.Nonempty ∧ (∀ x ∈ v.U, ∀ i j k, v.Γ x i j k = -v.Γ x i k j) ∧
  (∀ x ∈ v.U, ∀ i, ContDiffAt ℝ 2 (ax v.E i) x) ∧
  (∀ x ∈ v.U, DifferentiableAt ℝ (fun y => (v.E y).symm.toContinuousLinearMap) x)

/-- The comparison in dimension n + 1 for an arbitrary class C of responses. In vacuum both
forms vanish on every list of frame axes. A field counts as curved when its curvature
at some point is not a multiple of the constant-curvature form. -/
def compare (n : ℕ) (C : Biv n × Vec n → Prop) : Comparison where
  Response := Biv n × Vec n
  Field := {v : Patch n // regular v}
  admissible := C
  vacuum := fun r v => ∀ x ∈ v.val.U, ∀ e,
    (∀ a b, r.1 a b (datum (torsion v.val x) (curvature v.val x) e) = 0) ∧
    ∀ a, r.2 a (datum (torsion v.val x) (curvature v.val x) e) = 0
  curved := fun v => ∃ x ∈ v.val.U, ∀ c, curvature v.val x ≠ const c

def uniform (n : ℕ) (H : ℝ) : Comparison := compare n fun r => Admissible H r.1 r.2

/-! ## Dimension four -/
open Physics.RealContinuation FieldTheory.Cartan.RawRestrictions FieldTheory.Cartan.FourDimensions
def patchEquiv : Patch 3 ≃ Single.Patch := ⟨fun v => ⟨v.E,v.Γ,v.U⟩, fun v => ⟨v.E,v.Γ,v.U⟩, fun _ => rfl, fun _ => rfl⟩
open FieldTheory.Cartan.Contractions

/-- Reading an alternating form on all frame axes. -/
theorem read {F : Datum n → ℝ} (nF : Natural F) (T : Tor n) (R : Cur n)
    (ts : ∀ a i j, T a i j = -T a j i) (rs : ∀ a b i j, R a b i j = -R a b j i) :
    ∃ A : (Carrier (Fin n)) [⋀^(Fin n)]→ₗ[ℝ] ℝ, ∀ e,
      F (datum T R e) = A fun k => Naturality.axis (finSuccEquiv n (e k)) := by
  let ι := finSuccEquiv n
  let d : Input (Option (Fin n)) (Pt n) (Joint n) :=
    ⟨fun k => Pi.single (ι.symm k) 1, fun p q => Sum.elim (fun c => T c (ι.symm p) (ι.symm q))
      (fun b => sg b.1 * sg b.2 * R b.1 b.2 (ι.symm p) (ι.symm q))⟩
  have sk (i j) : d.two i j = -d.two j i := by
    funext z
    rcases z with c | b
    · exact ts c _ _
    · change sg b.1 * sg b.2 * R b.1 b.2 _ _ = -(sg b.1 * sg b.2 * R b.1 b.2 _ _)
      rw [rs b.1 b.2]; ring
  obtain ⟨A,hA⟩ := nF d (fun i => self_eq_neg.mp (sk i i)) sk
  refine ⟨A,fun e => ?_⟩
  rw [← hA, pullback_axes]
  simp [d, ι, datum]

theorem volumes (f : (Fin 3 → Fin 4) → ℝ) (A : (Carrier (Fin 3)) [⋀^(Fin 3)]→ₗ[ℝ] ℝ)
    (hf : ∀ e, f e = A fun k => Naturality.axis (finSuccEquiv 3 (e k))) :
    (∀ s, (1/6) * ∑ i, ∑ j, ∑ k, epsilon i j k s * f ![i,j,k] = 0) ↔ ∀ e, f e = 0 := by
  constructor
  · intro z e
    have s1 (i j k : Fin 4) : f ![j,i,k] = -f ![i,j,k] := by
      rw [hf, hf, ← A.map_swap _ (show (0 : Fin 3) ≠ 1 by decide)]
      congr 1; funext m; fin_cases m <;> rfl
    have s2 (i j k : Fin 4) : f ![i,k,j] = -f ![i,j,k] := by
      rw [hf, hf, ← A.map_swap _ (show (1 : Fin 3) ≠ 2 by decide)]
      congr 1; funext m; fin_cases m <;> rfl
    have d1 (i k : Fin 4) : f ![i,i,k] = 0 := self_eq_neg.mp (s1 i i k)
    have d2 (i k : Fin 4) : f ![i,k,k] = 0 := self_eq_neg.mp (s2 i k k)
    have d3 (i k : Fin 4) : f ![i,k,i] = 0 := by rw [s2, d1, neg_zero]
    have z0 := z 0
    have z1 := z 1
    have z2 := z 2
    have z3 := z 3
    simp [Fin.sum_univ_four, epsilon, inversion] at z0 z1 z2 z3
    have a1 := s1 1 2 3; have a2 := s2 1 2 3; have a3 := s1 1 3 2; have a4 := s2 2 1 3; have a5 := s1 2 3 1
    have b1 := s1 0 2 3; have b2 := s2 0 2 3; have b3 := s1 0 3 2; have b4 := s2 2 0 3; have b5 := s1 2 3 0
    have c1 := s1 0 1 3; have c2 := s2 0 1 3; have c3 := s1 0 3 1; have c4 := s2 1 0 3; have c5 := s1 1 3 0
    have e1 := s1 0 1 2; have e2 := s2 0 1 2; have e3 := s1 0 2 1; have e4 := s2 1 0 2; have e5 := s1 1 2 0
    have w : e = ![e 0, e 1, e 2] := by funext m; fin_cases m <;> rfl
    rw [w]
    generalize e 0 = i; generalize e 1 = j; generalize e 2 = k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      first | exact d1 _ _ | exact d2 _ _ | exact d3 _ _ | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; linarith)
  · intro z s
    simp [z]
theorem atFour (H : ℝ) (B : Biv 3) (V : Vec 3) :
    Admissible H B V ↔ FourDimensions.Admissible H B V := by
  have d0 (T : Tor 3) (e) : (⟨VectorContraction.axis ∘ e, fun p q => Sum.elim (fun c => T c (e p) (e q)) 0⟩ : Datum 3) =
      datum T 0 e := by
    simp only [datum, Pi.zero_apply, mul_zero]; rfl
  have r0 (R : Cur 3) (e) : (⟨VectorContraction.axis ∘ e, fun p q => Sum.elim 0 (VectorContraction.raised R (e p) (e q))⟩ : Datum 3) =
      datum 0 R e := rfl
  have z0 (e : Fin 3 → Fin 4) : (⟨VectorContraction.axis ∘ e, fun _ _ => Sum.elim 0 0⟩ : Datum 3) = datum 0 0 e := by
    simp only [datum, Pi.zero_apply, mul_zero]; rfl
  have tor (nB : ∀ a b, Natural (B a b)) (T : Tor 3) (ts : ∀ a i j, T a i j = -T a j i) :
      (∀ s a b, RawVacuum.bivectorVolume (restrictBiv B) T s a b = 0) ↔
        ∀ e a b, B a b (datum T 0 e) = B a b (datum 0 0 e) := by
    have q (a b) : (∀ s, RawVacuum.bivectorVolume (restrictBiv B) T s a b = 0) ↔
        ∀ e, B a b (datum T 0 e) - B a b (datum 0 0 e) = 0 := by
      obtain ⟨A,hA⟩ := read (nB a b) T 0 ts (by intros; simp)
      obtain ⟨A',hA'⟩ := read (nB a b) 0 0 (by intros; simp) (by intros; simp)
      refine Iff.trans ?_ (volumes _ (A - A') fun e => by rw [hA, hA']; rfl)
      refine forall_congr' fun s => ?_
      simp only [← d0]; rfl
    exact ⟨fun h e a b => sub_eq_zero.mp ((q a b).mp (fun s => h s a b) e),
      fun h s a b => (q a b).mpr (fun e => sub_eq_zero.mpr (h e a b)) s⟩
  have cur (nV : ∀ a, Natural (V a)) (K : Cur 3) (rs : ∀ a b i j, K a b i j = -K a b j i) :
      (∃ s a, VectorContraction.rawVolume (restrictVec V) K s a ≠ 0) ↔
        ∃ e a, V a (datum 0 K e) ≠ V a (datum 0 0 e) := by
    have q (a) : (∀ s, VectorContraction.rawVolume (restrictVec V) K s a = 0) ↔
        ∀ e, V a (datum 0 K e) - V a (datum 0 0 e) = 0 := by
      obtain ⟨A,hA⟩ := read (nV a) 0 K (by intros; simp) rs
      obtain ⟨A',hA'⟩ := read (nV a) 0 0 (by intros; simp) (by intros; simp)
      refine Iff.trans ?_ (volumes _ (A - A') fun e => by rw [hA, hA']; rfl)
      refine forall_congr' fun s => ?_
      simp only [← z0]; rfl
    rw [exists_comm, exists_comm (α := Fin 3 → Fin 4)]
    refine exists_congr fun a => ?_
    rw [← not_iff_not]
    push Not
    simpa only [sub_eq_zero] using q a
  constructor
  · intro h
    refine ⟨h.bivector_natural,h.vector_natural,h.bivector_proper,h.vector_proper,
      fun T ts z => h.detects T ts ((tor h.bivector_natural T ts).mp z),?_,fun a e => h.calibrated e a⟩
    obtain ⟨K,l,r,b,w⟩ := h.nonzero
    exact ⟨K,l,r,b,(cur h.vector_natural K r).mpr w⟩
  · intro h
    refine ⟨h.bivector_natural,h.vector_natural,h.bivector_proper,h.vector_proper,
      fun T ts z => h.detects T ts ((tor h.bivector_natural T ts).mpr z),?_,fun e a => h.calibrated a e⟩
    obtain ⟨K,l,r,b,w⟩ := h.nonzero
    exact ⟨K,l,r,b,(cur h.vector_natural K r).mp w⟩

theorem bracket_skew (E : Pt n → (Pt n ≃L[ℝ] Pt n)) (x i j a) : bracket E x i j a = -bracket E x j i a := by
  simp only [bracket, map_sub, Pi.sub_apply]; ring
theorem torsion_skew (v : Patch n) (x) : ∀ a i j, torsion v x a i j = -torsion v x a j i := by
  intro a i j; simp only [torsion]; rw [bracket_skew v.E x i j a]; ring
theorem curvature_right (v : Patch n) (x) : ∀ a b i j, curvature v x a b i j = -curvature v x a b j i := by
  intro a b i j
  unfold curvature
  simp_rw [bracket_skew v.E x j i]
  rw [neg_add, ← Finset.sum_neg_distrib]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun k _ => by ring

theorem vacuumFour (H : ℝ) (C) (r : Biv 3 × Vec 3) (hr : Admissible H r.1 r.2) (v : (compare 3 C).Field) :
    (compare 3 C).vacuum r v ↔ Single.einstein Single.ground (-(H^2)) (patchEquiv v.val) := by
  rw [← fourEquation H r ((Physics.Axes.matched H _ _).mpr ((atFour H _ _).mp hr)) ⟨patchEquiv v.val,v.property⟩]
  refine forall_congr' fun x => forall_congr' fun _ => ?_
  have ts := torsion_skew v.val x
  have rs := curvature_right v.val x
  change _ ↔ originalVolumes r.1 r.2 (torsion v.val x) (curvature v.val x) = 0
  rw [Prod.ext_iff]
  constructor
  · intro h
    refine ⟨?_,?_⟩ <;> funext s a
    · funext b
      obtain ⟨A,hA⟩ := read (hr.bivector_natural a b) _ _ ts rs
      exact (volumes _ A hA).mpr (fun e => (h e).1 a b) s
    · obtain ⟨A,hA⟩ := read (hr.vector_natural a) _ _ ts rs
      exact (volumes _ A hA).mpr (fun e => (h e).2 a) s
  · rintro ⟨h,k⟩ e
    refine ⟨fun a b => ?_, fun a => ?_⟩
    · obtain ⟨A,hA⟩ := read (hr.bivector_natural a b) _ _ ts rs
      exact (volumes _ A hA).mp (fun s => congrFun (congrFun (congrFun h s) a) b) e
    · obtain ⟨A,hA⟩ := read (hr.vector_natural a) _ _ ts rs
      exact (volumes _ A hA).mp (fun s => congrFun (congrFun k s) a) e

/-- `Pass` holds in dimension four for every nonempty class of admissible responses, at every H. -/
theorem four_pass (H : ℝ) (C : Biv 3 × Vec 3 → Prop) (live : ∃ r, C r)
    (sub : ∀ r, C r → Admissible H r.1 r.2) : Pass (compare 3 C) := by
  obtain ⟨⟨r,hr⟩,_,v,⟨x,hx,no⟩,ok⟩ := (dimensionCriterion H 2).mpr rfl
  have e := (fourEquation H r hr v).mp (ok r hr)
  refine ⟨live,fun a b ha hb f => (vacuumFour H C a (sub a ha) f).trans (vacuumFour H C b (sub b hb) f).symm,
    ⟨patchEquiv.symm v.val,v.property⟩,⟨x,hx,fun c q => no c ?_⟩,
    fun W h => (vacuumFour H C W (sub W h) _).mpr e⟩
  rw [← FieldVacuum.curvature_congr v.val.E e.1.1 e.2.1 hx]; exact q

/-- The uniform class at n = 3 is the one already used at D = 4: same responses, same regular
fields, same vacuum relation and same curved vacuum fields. -/
theorem uniform_four (H : ℝ) (r : Biv 3 × Vec 3) (v : (uniform 3 H).Field) :
    ((uniform 3 H).admissible r ↔ (fourDimensional H).admissible r) ∧
    ((uniform 3 H).admissible r → ((uniform 3 H).vacuum r v ↔
      (fourDimensional H).vacuum r ⟨patchEquiv v.val,v.property⟩)) ∧
    ((uniform 3 H).admissible r → (uniform 3 H).vacuum r v → ((uniform 3 H).curved v ↔
      (fourDimensional H).curved ⟨patchEquiv v.val,v.property⟩)) := by
  have e : (uniform 3 H).admissible r ↔ (fourDimensional H).admissible r :=
    (atFour H r.1 r.2).trans (Physics.Axes.matched H _ _).symm
  refine ⟨e,fun h => (vacuumFour H _ r h v).trans (fourEquation H r (e.mp h) ⟨patchEquiv v.val,v.property⟩).symm,fun h ok => ?_⟩
  have g := (vacuumFour H (fun r => Admissible H r.1 r.2) r h v).mp ok
  refine exists_congr fun x => and_congr_right fun hx => forall_congr' fun c => ?_
  have q := FieldVacuum.curvature_congr v.val.E g.1.1 g.2.1 hx
  exact not_congr ⟨fun e => q.symm.trans e,fun e => q.trans e⟩

/-! ## Explicit responses for every number of slots -/
section Explicit
open HigherDimensionWitness HigherNaturality HigherTorsionDetection
variable (n) in
/-- frame labels as rows of the determinant -/
def lab : Fin (n+1) ≃ Option (Fin n) := finSuccEquiv n
def int (u : Pt n) : IntVec (Fin n) := fun p => u ((lab n).symm p)

/-- the test axis a and the n frame forms -/
def rows (a : Fin (n+1)) (d : Datum n) : IntBiv (Fin n) :=
  Matrix.of fun p => p.elim (unitRow (lab n a)) fun i => int (d.one i)
/-- the skew part of the curvature two-forms minus H² times the frame wedge -/
def shifted (H : ℝ) (a : Fin (n+1)) (d : Datum n) : Fin n → Fin n → IntBiv (Fin n) := fun i j =>
  Matrix.of (fun p q => (d.two i j (.inr ((lab n).symm p,(lab n).symm q)) -
    d.two i j (.inr ((lab n).symm q,(lab n).symm p)))/2) - H^2 • coframeWedge (rows a d) (rows a d) i j

/-- one torsion factor -/
def tors (i j : Fin n) : Biv n := fun a b d =>
  torsionChannel (rows a d) (unitRow (lab n b)) (fun p q => int fun c => d.two p q (.inl c)) i j
/-- one curvature factor -/
def lin (H : ℝ) (i j : Fin n) : Vec n := fun a d => firstChannel (rows a d) (shifted H a d) i j
/-- two curvature factors, on four slots -/
def quad (H : ℝ) (i j k l : Fin n) : Vec n := fun a d => secondChannel (rows a d) (shifted H a d) i j k l

/-- The explicit responses: curvature linearly, and with a quadratic term whenever four distinct
slots exist. The same formula applies for all n. -/
def Explicit (H : ℝ) (r : Biv n × Vec n) : Prop :=
  (∃ i j, i ≠ j ∧ r = (tors i j, lin H i j)) ∨
  ∃ i j k l, i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l ∧
    r = (tors i j, lin H i j - quad H i j k l)

/-! Values on constant curvature. -/
theorem raise (b i : Fin (n+1)) : sg b * gm b i = (Pi.single i 1 : Pt n) b := by
  unfold gm sg
  by_cases h : b = i
  · subst h; by_cases h0 : b = 0 <;> simp [h0]
  · simp [h]

theorem shifted_const (H c : ℝ) (T : Tor n) (a e) :
    shifted H a (datum T (const c) e) = shiftedForm (rows a (datum T (const c) e)) (c - H^2) := by
  funext i j
  ext p q
  simp only [shifted, shiftedForm, coframeWedge, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sub_apply,
    Matrix.smul_apply, wedge, Matrix.of_apply, smul_eq_mul, rows, Option.elim, int, datum, Sum.elim_inr, const]
  generalize (lab n).symm p = x
  generalize (lab n).symm q = y
  simp only [← raise]
  ring

theorem lin_const (H c : ℝ) (T : Tor n) (a e) {i j : Fin n} (h : i ≠ j) :
    lin H i j a (datum T (const c) e) = (c - H^2) * (rows a (datum T (const c) e)).det := by
  unfold lin; rw [shifted_const]; exact firstChannel_space_form _ _ _ _ h

theorem quad_const (H c : ℝ) (T : Tor n) (a e) {i j k l : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    quad H i j k l a (datum T (const c) e) = (c - H^2)^2 * (rows a (datum T (const c) e)).det := by
  unfold quad; rw [shifted_const]; exact secondChannel_space_form _ _ _ _ _ _ hij hik hil hjk hjl hkl

theorem rows_one (T : Tor n) (R : Cur n) : rows 0 (datum T R Fin.succ) = 1 := by
  ext p q
  rw [Matrix.one_apply]
  have z : (lab n) 0 = none := finSuccEquiv_zero
  rcases p with _ | i
  · change unitRow (lab n 0) q = _
    simp [z, unitRow, Pi.single_apply, eq_comm]
  · change (Pi.single i.succ 1 : Pt n) ((lab n).symm q) = _
    have s : (lab n).symm (some i) = i.succ := finSuccEquiv_symm_some i
    rw [← s, Pi.single_apply]
    simp [eq_comm]

theorem tors_zero (i j : Fin n) (a b R e) : tors i j a b (datum 0 R e) = 0 := by
  have z : (fun p q => int fun c => (datum (n:=n) 0 R e).two p q (.inl c)) = fun _ _ => 0 := rfl
  unfold tors; rw [z]
  simp [torsionChannel, firstChannel, contractPair, wedge]
end Explicit
/-! ## A frame of constant curvature k² with zero torsion, in every dimension and for every k -/
def speed (k : ℝ) (x : Pt n) : ℝ := 1 + k * x 0
def cE (k : ℝ) (x : Pt n) : Pt n ≃L[ℝ] Pt n :=
  if h : speed k x ≠ 0 then ContinuousLinearEquiv.smulLeft (Units.mk0 _ h) else ContinuousLinearEquiv.refl ℝ _
def cΓ (n : ℕ) (k : ℝ) (_ : Pt n) : Tor n := fun i j a =>
  k * (gm i j * (Pi.single 0 1 : Pt n) a - gm i a * (Pi.single 0 1 : Pt n) j)
def curved (n : ℕ) (k : ℝ) : Patch n := ⟨cE k, cΓ n k, {x | 0 < speed k x}⟩

theorem curved_open (n : ℕ) (k : ℝ) : IsOpen (curved n k).U :=
  isOpen_lt continuous_const (by unfold speed; fun_prop)

theorem curved_axis {k : ℝ} {x : Pt n} (hx : x ∈ (curved n k).U) (i : Fin (n+1)) :
    ax (cE k) i =ᶠ[nhds x] fun y => speed k y • (Pi.single i 1 : Pt n) := by
  filter_upwards [(curved_open n k).mem_nhds hx] with y hy
  unfold ax cE
  rw [dite_eq_left (ne_of_gt hy)]; rfl

theorem curved_fd (k : ℝ) (x w : Pt n) (i : Fin (n+1)) :
    fderiv ℝ (fun y : Pt n => speed k y • (Pi.single i 1 : Pt n)) x w = (k * w 0) • (Pi.single i 1 : Pt n) := by
  let L : Pt n →L[ℝ] Pt n := (k • (ContinuousLinearMap.proj 0 : Pt n →L[ℝ] ℝ)).smulRight (Pi.single i 1)
  have e : (fun y : Pt n => speed k y • (Pi.single i 1 : Pt n)) = fun y => (Pi.single i 1 : Pt n) + L y := by
    funext y; simp only [speed, add_smul, one_smul]; rfl
  rw [e, fderiv_const_add, L.fderiv]; rfl

theorem curved_symm {k : ℝ} {x : Pt n} (h : x ∈ (curved n k).U) (w : Pt n) :
    (cE k x).symm w = (speed k x)⁻¹ • w := by
  have h : speed k x ≠ 0 := ne_of_gt h
  rw [ContinuousLinearEquiv.symm_apply_eq]
  unfold cE; rw [dite_eq_left h]
  change w = speed k x • ((speed k x)⁻¹ • w)
  rw [smul_smul, mul_inv_cancel₀ h, one_smul]

theorem curved_bracket {k : ℝ} {x : Pt n} (hx : x ∈ (curved n k).U) (i j a : Fin (n+1)) :
    bracket (cE k) x i j a = k * ((Pi.single i 1 : Pt n) 0 * gm j a - (Pi.single j 1 : Pt n) 0 * gm i a) := by
  have h : speed k x ≠ 0 := ne_of_gt hx
  have s (i a : Fin (n+1)) : gm i a = sg a * (Pi.single i 1 : Pt n) a := by
    unfold gm; by_cases e : i = a
    · subst e; simp
    · simp [e, Ne.symm e]
  unfold bracket
  rw [(curved_axis hx j).fderiv_eq, (curved_axis hx i).fderiv_eq, curved_fd, curved_fd,
    (curved_axis hx i).self_of_nhds, (curved_axis hx j).self_of_nhds, curved_symm hx]
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, s]
  field_simp

theorem curved_regular (n : ℕ) (k : ℝ) : regular (curved n k) := by
  refine ⟨curved_open n k, ⟨0, by simp [curved, speed]⟩, ?_, ?_, ?_⟩
  · intro x _ i j a; simp only [curved, cΓ]; ring
  · intro x hx i
    refine ContDiffAt.congr_of_eventuallyEq ?_ (curved_axis hx i)
    unfold speed; fun_prop
  · intro x hx
    have e : (fun y => (cE k y).symm.toContinuousLinearMap) =ᶠ[nhds x]
        fun y => (speed k y)⁻¹ • ContinuousLinearMap.id ℝ (Pt n) := by
      filter_upwards [(curved_open n k).mem_nhds hx] with y hy
      ext w : 1
      exact curved_symm hy w
    refine DifferentiableAt.congr_of_eventuallyEq ?_ e
    exact ((by unfold speed; fun_prop : DifferentiableAt ℝ (fun y : Pt n => speed k y) x).inv (ne_of_gt hx)).smul_const _

theorem gm_symm (a b : Fin (n+1)) : gm a b = gm b a := by
  unfold gm; by_cases h : a = b
  · subst h; rfl
  · simp [h, Ne.symm h]

theorem origin (i : Fin (n+1)) : (Pi.single i 1 : Pt n) 0 = (Pi.single 0 1 : Pt n) i := by
  simp [Pi.single_apply, eq_comm]

theorem curved_torsion {k : ℝ} {x : Pt n} (hx : x ∈ (curved n k).U) : torsion (curved n k) x = 0 := by
  funext a i j
  change sg a * ((cΓ n k x i j a - cΓ n k x j i a) - bracket (cE k) x i j a) = 0
  rw [curved_bracket hx]
  simp only [cΓ]
  rw [gm_symm j i, origin, origin]
  ring

theorem lower (j : Fin (n+1)) (F : Fin (n+1) → ℝ) : ∑ k, sg k * (gm j k * F k) = F j := by
  have e (k) : sg k * (gm j k * F k) = if j = k then F k else 0 := by
    unfold gm sg; by_cases h : j = k
    · subst h; by_cases h0 : j = 0 <;> simp [h0]
    · simp [h]
  simp [e]

theorem curved_curvature {k : ℝ} {x : Pt n} (hx : x ∈ (curved n k).U) : curvature (curved n k) x = const (k^2) := by
  funext a b i j
  let o : Pt n := Pi.single 0 1
  have z (i) (c : ℝ) : along (cE k) i (fun _ => c) x = 0 := by simp [along]
  change along (cE k) i (fun _ => cΓ n k 0 j b a) x - along (cE k) j (fun _ => cΓ n k 0 i b a) x +
    ∑ m, sg m * (cΓ n k 0 j b m * cΓ n k 0 i m a - cΓ n k 0 i b m * cΓ n k 0 j m a -
      bracket (cE k) x i j m * cΓ n k 0 m b a) = _
  rw [z, z]
  have o0 (i : Fin (n+1)) : gm i 0 = - o i := by
    simp only [gm, o, Pi.single_apply]; by_cases h : i = 0 <;> simp [h, sg]
  have g0 (F : Fin (n+1) → ℝ) : ∑ m, sg m * (o m * F m) = -F 0 := by
    rw [← lower 0 F, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [gm_symm, o0]; ring
  have c1 (i j b : Fin (n+1)) (F : Fin (n+1) → ℝ) : ∑ m, sg m * (cΓ n k 0 j b m * F m) =
      k * (-gm j b * F 0 - o b * F j) := by
    have e (m) : sg m * (cΓ n k 0 j b m * F m) =
        k * gm j b * (sg m * (o m * F m)) - k * o b * (sg m * (gm j m * F m)) := by
      simp only [cΓ, o]; ring
    simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, g0, lower]; ring
  have c2 (F : Fin (n+1) → ℝ) : ∑ m, sg m * (bracket (cE k) x i j m * F m) = k * (o i * F j - o j * F i) := by
    have e (m) : sg m * (bracket (cE k) x i j m * F m) =
        k * o i * (sg m * (gm j m * F m)) - k * o j * (sg m * (gm i m * F m)) := by
      rw [curved_bracket hx, origin, origin]; ring
    simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, lower]; ring
  simp only [mul_sub, Finset.sum_sub_distrib, c1 i, c2 fun m => cΓ n k 0 m b a]
  simp only [cΓ, const]
  change _ = k^2 * _
  rw [show (Pi.single 0 1 : Pt n) = o from rfl, o0, o0, gm_symm a i, gm_symm a j, gm_symm b i, gm_symm b j, gm_symm j i]
  rw [show o 0 = 1 by simp [o]]
  ring

theorem curvature_left (v : Patch n) (h : regular v) {x} (hx : x ∈ v.U) :
    ∀ a b i j, curvature v x a b i j = -curvature v x b a i j := by
  have g (i j a b) : along v.E i (fun y => v.Γ y j b a) x = -along v.E i (fun y => v.Γ y j a b) x := by
    have e : (fun y => v.Γ y j b a) =ᶠ[nhds x] -(fun y => v.Γ y j a b) :=
      Filter.mem_of_superset (h.1.mem_nhds hx) (fun y hy => h.2.2.1 y hy j b a)
    unfold along; rw [e.fderiv_eq, fderiv_neg]; rfl
  intro a b i j
  have r := h.2.2.1 x hx
  unfold curvature
  rw [g i j a b, g j i a b, neg_add, ← Finset.sum_neg_distrib]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [r j b k, r i b k, r i k a, r j k a, r k b a]; ring
/-! ## Dimensions one, two and three: curvature is constant -/
theorem small_const (hn : n ≤ 1) (R : Cur n) (l : ∀ a b i j, R a b i j = -R b a i j)
    (r : ∀ a b i j, R a b i j = -R a b j i) : ∃ c, R = const c := by
  have dl (a i j) : R a a i j = 0 := by linarith [l a a i j]
  have dr (a b i) : R a b i i = 0 := by linarith [r a b i i]
  obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
  · refine ⟨0,?_⟩
    funext a b i j
    rw [show b = a by omega, dl]; simp [const]
  · refine ⟨-R 0 1 0 1,?_⟩
    have l1 := l 1 0 0 1; have l2 := l 1 0 1 0; have r1 := r 0 1 1 0
    funext a b i j
    fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;> simp [dl, dr, const, gm, sg] <;> linarith

section Three
open HigherDimensionWitness HigherNaturality
theorem first_two (X : IntBiv (Fin 2)) (K : Fin 2 → Fin 2 → IntBiv (Fin 2)) (hs : K 1 0 = -K 0 1)
    (hi : ∀ p q, K 0 1 p q = -K 0 1 q p) {i j : Fin 2} (h : i ≠ j) :
    firstChannel X K i j = X none none * K 0 1 (some 0) (some 1) + X none (some 0) * K 0 1 (some 1) none +
      X none (some 1) * K 0 1 none (some 0) := by
  have dop (M : Matrix (Option (Fin 2)) (Option (Fin 2)) ℝ) : M.det =
      M none none * M (some 0) (some 0) * M (some 1) (some 1) - M none none * M (some 0) (some 1) * M (some 1) (some 0) -
      M none (some 0) * M (some 0) none * M (some 1) (some 1) + M none (some 0) * M (some 0) (some 1) * M (some 1) none +
      M none (some 1) * M (some 0) none * M (some 1) (some 0) - M none (some 1) * M (some 0) (some 0) * M (some 1) none := by
    rw [← Matrix.det_submatrix_equiv_self (finSuccEquiv 2) M]
    exact Matrix.det_fin_three (M.submatrix (finSuccEquiv 2) (finSuccEquiv 2))
  have pu : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  have d (p) : K 0 1 p p = 0 := self_eq_neg.mp (hi p p)
  have a1 := hi (some 1) (some 0); have a2 := hi none (some 1); have a3 := hi (some 0) none
  have sn : Equiv.swap (some (0 : Fin 2)) (some 1) none = none := by decide
  have c : (Fintype.card (Equiv.Perm (Fin 2)) : ℝ) = 2 := by simp [Fintype.card_perm]
  unfold firstChannel contractPair
  rw [pu, Finset.sum_insert (by decide), Finset.sum_singleton, c]
  simp only [dop, Fintype.sum_option, Fin.sum_univ_two, Matrix.updateRow_apply, relabel,
    Matrix.of_apply, unitRow, Pi.single_apply]
  obtain ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by omega
  · simp [hs, d, a1, a2, a3, sn]; ring
  · simp [hs, d, a1, a2, a3, sn]; ring

theorem lin_two (H : ℝ) (T : Tor 2) (R : Cur 2) (rs : ∀ a b i j, R a b i j = -R a b j i)
    (ls : ∀ a b i j, R a b i j = -R b a i j)
    {i j : Fin 2} (h : i ≠ j) (z : ∀ e a, lin H i j a (datum T R e) = 0) : R = const (H^2) := by
  have form (a : Fin 3) (x y : Fin 3) (p q : Fin 3) :
      shifted H a (datum T R ![x,y]) 0 1 (lab 2 p) (lab 2 q) = sg p * sg q * (R p q x y - const (H^2) p q x y) := by
    simp only [shifted, coframeWedge, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sub_apply,
      Matrix.smul_apply, wedge, Matrix.of_apply, smul_eq_mul, rows, Option.elim, int, datum, Sum.elim_inr, const,
      Equiv.symm_apply_apply, Matrix.cons_val_zero, Matrix.cons_val_one, ← raise, ls q p]
    ring
  have key (a x y : Fin 3) := z ![x,y] a
  have sl (x y : Fin 3) (a : Fin 3) := first_two (rows a (datum T R ![x,y])) (shifted H a (datum T R ![x,y]))
    (by
      ext p q
      simp only [shifted, coframeWedge, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sub_apply, Matrix.neg_apply,
        Matrix.smul_apply, wedge, Matrix.of_apply, smul_eq_mul, rows, Option.elim, datum, Sum.elim_inr,
        Matrix.cons_val_zero, Matrix.cons_val_one, rs _ _ y x]
      ring)
    (by
      intro p q
      simp only [shifted, coframeWedge, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sub_apply,
        Matrix.smul_apply, wedge, Matrix.of_apply, smul_eq_mul]
      ring) h
  have l0 : lab 2 0 = none := rfl
  have l1 : lab 2 1 = some 0 := rfl
  have l2 : lab 2 2 = some 1 := rfl
  have e12 (x y) : R 1 2 x y = const (H^2) 1 2 x y := by
    have q := (sl x y 0).symm.trans (z ![x,y] 0)
    rw [← l0, ← l1, ← l2, form, form, form] at q
    simp [rows, l0, l1, l2, unitRow, sg] at q
    linarith
  have e20 (x y) : R 2 0 x y = const (H^2) 2 0 x y := by
    have q := (sl x y 1).symm.trans (z ![x,y] 1)
    rw [← l0, ← l1, ← l2, form, form, form] at q
    simp [rows, l0, l1, l2, unitRow, sg] at q
    linarith
  have e01 (x y) : R 0 1 x y = const (H^2) 0 1 x y := by
    have q := (sl x y 2).symm.trans (z ![x,y] 2)
    rw [← l0, ← l1, ← l2, form, form, form] at q
    simp [rows, l0, l1, l2, unitRow, sg] at q
    linarith
  have cl (a b i j : Fin 3) : const (H^2) a b i j = -const (H^2) b a i j := by simp only [const]; ring
  have dl (a i j) : R a a i j = const (H^2) a a i j := by linarith [ls a a i j, cl a a i j]
  funext a b x y
  fin_cases a <;> fin_cases b <;> first
    | exact dl _ _ _ | exact e12 _ _ | exact e20 _ _ | exact e01 _ _
    | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; rw [ls, cl]; first | rw [e12] | rw [e20] | rw [e01])
end Three

/-! ## Four is the only dimension -/
/-- Up to dimension three: whatever responses are compared, as long as one linear response is among
them in dimension three, no common solution is curved. -/
theorem below (H : ℝ) (hn : n < 3) (C : Biv n × Vec n → Prop) (has : ∀ r, Explicit H r → C r) :
    ¬ Pass (compare n C) := by
  rintro ⟨_,_,v,⟨x,hx,no⟩,ok⟩
  have l := curvature_left v.val v.property hx
  have r := curvature_right v.val x
  obtain h | rfl : n ≤ 1 ∨ n = 2 := by omega
  · obtain ⟨c,e⟩ := small_const h _ l r
    exact no c e
  · exact no _ (lin_two H _ _ r l (show (0:Fin 2) ≠ 1 by decide) fun e a =>
      (ok _ (has _ (.inl ⟨0,1,by decide,rfl⟩)) x hx e).2 a)

/-- From dimension five on, a response linear in curvature and one with a quadratic term have
different vacuum sets, for every H. -/
theorem disagree (H : ℝ) {i j k l : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k)
    (hjl : j ≠ l) (hkl : k ≠ l) (C : Biv n × Vec n → Prop) :
    ∃ v, (compare n C).vacuum (tors i j, lin H i j - quad H i j k l) v ∧
      ¬ (compare n C).vacuum (tors i j, lin H i j) v := by
  let k' := Real.sqrt (H^2+1)
  have hk : k'^2 = H^2 + 1 := Real.sq_sqrt (by positivity)
  refine ⟨⟨curved n k',curved_regular n k'⟩,?_,?_⟩
  · intro x hx e
    change (∀ a b, tors i j a b (datum (torsion (curved n k') x) (curvature (curved n k') x) e) = 0) ∧
      ∀ a, (lin H i j - quad H i j k l) a (datum (torsion (curved n k') x) (curvature (curved n k') x) e) = 0
    rw [curved_torsion hx, curved_curvature hx, hk]
    refine ⟨fun a b => tors_zero _ _ _ _ _ _, fun a => ?_⟩
    simp only [Pi.sub_apply, lin_const H _ _ _ _ hij, quad_const H _ _ _ _ hij hik hil hjk hjl hkl]
    ring
  · intro h
    have x0 : (0 : Pt n) ∈ (curved n k').U := by simp [curved, speed]
    have q := (h 0 x0 Fin.succ).2 0
    change lin H i j 0 (datum (torsion (curved n k') 0) (curvature (curved n k') 0) Fin.succ) = 0 at q
    rw [curved_curvature x0, hk, lin_const H _ _ _ _ hij, rows_one, Matrix.det_one] at q
    norm_num at q

theorem slots (hn : 3 < n) : ∃ i j k l : Fin n, i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l :=
  ⟨⟨0,by omega⟩,⟨1,by omega⟩,⟨2,by omega⟩,⟨3,by omega⟩,by simp,by simp,by simp,by simp,by simp,by simp⟩

theorem above (H : ℝ) (hn : 3 < n) (C : Biv n × Vec n → Prop) (has : ∀ r, Explicit H r → C r) :
    ¬ Common (compare n C) := by
  obtain ⟨i,j,k,l,hij,hik,hil,hjk,hjl,hkl⟩ := slots hn
  obtain ⟨v,yes,no⟩ := disagree H hij hik hil hjk hjl hkl C
  exact fun c => no ((c _ _ (has _ (.inr ⟨i,j,k,l,hij,hik,hil,hjk,hjl,hkl,rfl⟩))
    (has _ (.inl ⟨i,j,hij,rfl⟩)) v).mp yes)

/-- The uniform comparison singles out four. C may be any class of
responses that contains the explicit ones and, in dimension four, consists of admissible ones. -/
theorem only_four (H : ℝ) (n : ℕ) (C : Biv n × Vec n → Prop) (has : ∀ r, Explicit H r → C r)
    (sub : n + 1 = 4 → ∀ r, C r → Admissible H r.1 r.2) : Pass (compare n C) ↔ n + 1 = 4 := by
  rcases lt_trichotomy n 3 with h | rfl | h
  · exact ⟨fun p => (below H h C has p).elim,fun e => by omega⟩
  · exact ⟨fun _ => rfl,fun _ => four_pass H C ⟨_,has _ (.inl ⟨0,1,by decide,rfl⟩)⟩ (sub rfl)⟩
  · exact ⟨fun p => (above H h C has p.2.1).elim,fun e => by omega⟩

/-! ## The explicit responses are admissible for every number of slots -/
section Members
open HigherDimensionWitness HigherNaturality HigherTorsionDetection
variable (n) in
def intL : Pt n →ₗ[ℝ] IntVec (Fin n) := LinearMap.funLeft ℝ ℝ (lab n).symm
variable (n) in
def skewL : Joint n →ₗ[ℝ] IntBiv (Fin n) where
  toFun w := Matrix.of fun p q => (w (.inr ((lab n).symm p,(lab n).symm q)) - w (.inr ((lab n).symm q,(lab n).symm p)))/2
  map_add' u v := by ext p q; simp; ring
  map_smul' c u := by ext p q; simp; ring
def bil {W : Type} [AddCommGroup W] [Module ℝ W] (w : Option (Fin n) → Option (Fin n) → W) :
    Carrier (Fin n) →ₗ[ℝ] Carrier (Fin n) →ₗ[ℝ] W :=
  ∑ a, ∑ b, ((LinearMap.proj a : Carrier (Fin n) →ₗ[ℝ] ℝ).smulRight
    ((LinearMap.proj b : Carrier (Fin n) →ₗ[ℝ] ℝ).smulRight (w a b)))
theorem bil_apply {W : Type} [AddCommGroup W] [Module ℝ W] (w : Option (Fin n) → Option (Fin n) → W) (x y) :
    bil w x y = ∑ a, ∑ b, (x a * y b) • w a b := by
  simp [bil, LinearMap.sum_apply, smul_smul]

variable (d : Input (Option (Fin n)) (Pt n) (Joint n))
def frameL : Carrier (Fin n) →ₗ[ℝ] IntVec (Fin n) := intL n ∘ₗ Fintype.linearCombination ℝ d.one
def curL (H : ℝ) : Carrier (Fin n) →ₗ[ℝ] Carrier (Fin n) →ₗ[ℝ] IntBiv (Fin n) :=
  (bil d.two).compr₂ (skewL n) - H^2 • coframeCurvature (frameL d)

theorem rows_pull (a) (x : Fin n → Carrier (Fin n)) :
    rows a (pullback d x) = rowData (frameL d) (unitRow (lab n a)) x := by
  ext p q
  rcases p with _ | i
  · rfl
  · simp only [rows, rowData, Matrix.of_apply, Option.elim, frameL, LinearMap.comp_apply, Fintype.linearCombination_apply]
    rfl
theorem shifted_pull (H : ℝ) (a) (x : Fin n → Carrier (Fin n)) :
    shifted H a (pullback d x) = fun p q => curL d H (x p) (x q) := by
  funext p q
  unfold shifted
  rw [rows_pull]
  simp only [curL, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.compr₂_apply, bil_apply]
  rfl

theorem natural_lin (H : ℝ) {i j : Fin n} (h : i ≠ j) (a) : Natural (lin H i j a) := by
  intro d _ _
  obtain ⟨A,hA⟩ := first_carrier_natural (frameL d) (unitRow (lab n a)) (curL d H) i j h
  exact ⟨A,fun x => by unfold lin; rw [shifted_pull, rows_pull]; exact hA x⟩
theorem natural_quad (H : ℝ) {i j k l : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) (a) : Natural (quad H i j k l a) := by
  intro d _ _
  obtain ⟨A,hA⟩ := second_carrier_natural (frameL d) (unitRow (lab n a)) (curL d H) i j k l hij hik hil hjk hjl hkl
  exact ⟨A,fun x => by unfold quad; rw [shifted_pull, rows_pull]; exact hA x⟩
theorem natural_tors {i j : Fin n} (h : i ≠ j) (a b) : Natural (tors i j a b) := by
  intro d _ _
  obtain ⟨A,hA⟩ := torsion_carrier_natural (frameL d) (unitRow (lab n a)) (unitRow (lab n b))
    ((bil d.two).compr₂ (intL n ∘ₗ LinearMap.funLeft ℝ ℝ Sum.inl)) i j h
  refine ⟨A,fun x => ?_⟩
  rw [← hA]; unfold tors; rw [rows_pull]
  congr 1
  funext p q
  simp only [LinearMap.compr₂_apply, bil_apply]
  rfl

/-! The proper Lorentz action. -/
open scoped Matrix
def act (M : Fin (n+1) → Fin (n+1) → ℝ) : IntBiv (Fin n) :=
  (Matrix.of M)ᵀ.submatrix (lab n).symm (lab n).symm
theorem act_det (M : Fin (n+1) → Fin (n+1) → ℝ) : (act M).det = Matrix.det (Matrix.of M) := by
  rw [act, Matrix.det_submatrix_equiv_self, Matrix.det_transpose]
theorem act_int (M : Fin (n+1) → Fin (n+1) → ℝ) (u : Pt n) :
    int (fun a => ∑ i, M a i * u i) = int u ᵥ* act M := by
  funext p
  simp only [int, act, Matrix.vecMul, dotProduct, Matrix.submatrix_apply, Matrix.transpose_apply, Matrix.of_apply]
  rw [← (lab n).symm.sum_comp]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _
theorem act_two (M : Fin (n+1) → Fin (n+1) → ℝ) (d : Datum n) (i j) :
    skewL n ((move M d).two i j) = pushBiv (act M) (skewL n (d.two i j)) := by
  ext p q
  change ((∑ r, ∑ s, (M ((lab n).symm p) r * M ((lab n).symm q) s) * d.two i j (.inr (r,s))) -
    ∑ r, ∑ s, (M ((lab n).symm q) r * M ((lab n).symm p) s) * d.two i j (.inr (r,s)))/2 =
    ((act M)ᵀ * skewL n (d.two i j) * act M) p q
  simp only [Matrix.mul_apply, Matrix.transpose_apply, act, Matrix.submatrix_apply, Matrix.of_apply, skewL,
    LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul]
  rw [Finset.sum_comm (f := fun r s => (M ((lab n).symm q) r * M ((lab n).symm p) s) * d.two i j (.inr (r,s))),
    ← Finset.sum_sub_distrib, Finset.sum_div, Finset.sum_comm (s := (Finset.univ : Finset (Option (Fin n))))]
  rw [← (lab n).symm.sum_comp]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.sum_div, ← (lab n).symm.sum_comp]
  refine Finset.sum_congr rfl fun s _ => ?_
  ring

theorem act_row (M : Fin (n+1) → Fin (n+1) → ℝ) (a : Fin (n+1)) :
    unitRow (lab n a) ᵥ* act M = fun q => M ((lab n).symm q) a := by
  funext q
  simp [unitRow, act, Matrix.vecMul]
/-- moving the data and the probe together multiplies the rows by one matrix -/
theorem act_rows (M : Fin (n+1) → Fin (n+1) → ℝ) (a : Fin (n+1)) (d : Datum n) :
    (rows a (move M d)).updateRow none (fun q => M ((lab n).symm q) a) = rows a d * act M := by
  ext p q
  rcases p with _ | i
  · rw [Matrix.updateRow_self]; exact (congrFun (act_row M a) q).symm
  · rw [Matrix.updateRow_ne (by simp)]
    exact congrFun (act_int M (d.one i)) q
theorem act_shifted (H : ℝ) (M : Fin (n+1) → Fin (n+1) → ℝ) (a : Fin (n+1)) (d : Datum n) :
    shifted H a (move M d) = fun p q => pushBiv (act M) (shifted H a d p q) := by
  funext p q
  have w := shift_internal_transport (act M) (rows a d) 0 p q
  simp only [Pi.zero_apply, zero_sub, map_neg, map_zero, neg_inj] at w
  change skewL n ((move M d).two p q) - H^2 • coframeWedge (rows a (move M d)) (rows a (move M d)) p q =
    pushBiv (act M) (skewL n (d.two p q) - H^2 • coframeWedge (rows a d) (rows a d) p q)
  rw [act_two, map_sub, map_smul, w]
  congr 2
  rw [← act_rows]
  change wedge _ _ = wedge _ _
  rw [Matrix.updateRow_ne (by simp), Matrix.updateRow_ne (by simp)]
theorem shifted_skew (H : ℝ) (a : Fin (n+1)) (d : Datum n) (i j p q) : shifted H a d i j p q = -shifted H a d i j q p := by
  simp only [shifted, coframeWedge, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sub_apply,
    Matrix.smul_apply, wedge, Matrix.of_apply, smul_eq_mul]
  ring

/-! The channels are linear in the probe row. -/
def detL (Y : IntBiv (Fin n)) : IntVec (Fin n) →ₗ[ℝ] ℝ :=
  (Matrix.detRowAlternating (n := Option (Fin n)) (R := ℝ)).toMultilinearMap.toLinearMap Y none
theorem detL_apply (Y : IntBiv (Fin n)) (u) : detL Y u = (Y.updateRow none u).det := rfl
theorem probe_up (X : IntBiv (Fin n)) (σ : Equiv.Perm (Fin n)) (u : IntVec (Fin n)) :
    HigherDimensionWitness.relabel (X.updateRow none u) σ = (HigherDimensionWitness.relabel X σ).updateRow none u := by
  ext k a
  cases k <;> simp [HigherDimensionWitness.relabel, Matrix.updateRow_apply]
theorem first_probe (X : IntBiv (Fin n)) (K) (i j : Fin n) : ∃ L : IntVec (Fin n) →ₗ[ℝ] ℝ,
    ∀ u, firstChannel (X.updateRow none u) K i j = L u := by
  refine ⟨((Fintype.card (Equiv.Perm (Fin n)) : ℝ))⁻¹ • ∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ •
    ((1/2 : ℝ) • ∑ a, ∑ b, K (σ i) (σ j) a b • detL (((HigherDimensionWitness.relabel X σ).updateRow (some i) (unitRow a)).updateRow (some j) (unitRow b))),
    fun u => ?_⟩
  simp only [firstChannel, contractPair, probe_up, LinearMap.smul_apply, LinearMap.sum_apply, detL_apply,
    Matrix.updateRow_comm _ (show some i ≠ none by simp), Matrix.updateRow_comm _ (show some j ≠ none by simp),
    smul_eq_mul, div_eq_inv_mul]
theorem second_probe (X : IntBiv (Fin n)) (K) (i j k l : Fin n) : ∃ L : IntVec (Fin n) →ₗ[ℝ] ℝ,
    ∀ u, secondChannel (X.updateRow none u) K i j k l = L u := by
  refine ⟨((Fintype.card (Equiv.Perm (Fin n)) : ℝ))⁻¹ • ∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ •
    ((1/2 : ℝ) • ∑ c, ∑ e, K (σ k) (σ l) c e • ((1/2 : ℝ) • ∑ a, ∑ b, K (σ i) (σ j) a b •
      detL (((((HigherDimensionWitness.relabel X σ).updateRow (some k) (unitRow c)).updateRow (some l) (unitRow e)).updateRow (some i) (unitRow a)).updateRow (some j) (unitRow b)))),
    fun u => ?_⟩
  simp only [secondChannel, contractTwo, contractPair, probe_up, LinearMap.smul_apply, LinearMap.sum_apply, detL_apply,
    Matrix.updateRow_comm _ (show some i ≠ none by simp), Matrix.updateRow_comm _ (show some j ≠ none by simp),
    Matrix.updateRow_comm _ (show some k ≠ none by simp), Matrix.updateRow_comm _ (show some l ≠ none by simp),
    smul_eq_mul, div_eq_inv_mul]
theorem probe_sum (L : IntVec (Fin n) →ₗ[ℝ] ℝ) (c : Fin (n+1) → ℝ) :
    ∑ b, c b * L (unitRow (lab n b)) = L (fun q => c ((lab n).symm q)) := by
  simp only [← smul_eq_mul, ← map_smul, ← map_sum]
  congr 1
  funext q
  simp only [Finset.sum_apply, Pi.smul_apply, unitRow, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  have e (b) : (q = lab n b) ↔ ((lab n).symm q = b) := by rw [Equiv.symm_apply_eq]
  simp [e]
theorem rows_probe (a b : Fin (n+1)) (d : Datum n) : rows b d = (rows a d).updateRow none (unitRow (lab n b)) := by
  ext p q
  rcases p with _ | i
  · rw [Matrix.updateRow_self]; rfl
  · rw [Matrix.updateRow_ne (by simp)]; rfl
theorem shifted_probe (H : ℝ) (a b : Fin (n+1)) (d : Datum n) : shifted H b d = shifted H a d := rfl

theorem proper_lin (H : ℝ) {i j : Fin n} (h : i ≠ j) (M) (hM : Proper M) (d : Datum n) (a : Fin (n+1)) :
    ∑ b, M b a * lin H i j b (move M d) = lin H i j a d := by
  obtain ⟨L,hL⟩ := first_probe (rows a (move M d)) (shifted H a (move M d)) i j
  have e (b) : lin H i j b (move M d) = L (unitRow (lab n b)) := by
    unfold lin; rw [rows_probe a b, shifted_probe H a b]; exact hL _
  simp only [e]
  rw [probe_sum L (fun b => M b a), ← hL, act_rows, act_shifted]
  exact first_internal_proper (act M) (rows a d) ((act_det M).trans hM.1) (shifted H a d)
    (fun p q r s => shifted_skew H a d p q r s) i j h
theorem proper_quad (H : ℝ) {i j k l : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) (M) (hM : Proper M) (d : Datum n) (a : Fin (n+1)) :
    ∑ b, M b a * quad H i j k l b (move M d) = quad H i j k l a d := by
  obtain ⟨L,hL⟩ := second_probe (rows a (move M d)) (shifted H a (move M d)) i j k l
  have e (b) : quad H i j k l b (move M d) = L (unitRow (lab n b)) := by
    unfold quad; rw [rows_probe a b, shifted_probe H a b]; exact hL _
  simp only [e]
  rw [probe_sum L (fun b => M b a), ← hL, act_rows, act_shifted]
  exact second_internal_proper (act M) (rows a d) ((act_det M).trans hM.1) (shifted H a d)
    (fun p q r s => shifted_skew H a d p q r s) i j k l hij hik hil hjk hjl hkl

theorem proper_tors {i j : Fin n} (h : i ≠ j) (M) (hM : Proper M) (d : Datum n) (a b : Fin (n+1)) :
    ∑ x, ∑ y, (M x a * M y b) * tors i j x y (move M d) = tors i j a b d := by
  let X := rows a (move M d)
  let T := fun p q => int fun c => (move M d).two p q (.inl c)
  let ch (u v : IntVec (Fin n)) := torsionChannel (X.updateRow none u) v T i j
  have li (v) : ∃ L : IntVec (Fin n) →ₗ[ℝ] ℝ, ∀ u, ch u v = L u := first_probe X _ i j
  have sk (u v) : ch u v = -ch v u := torsion_probe_skew X u v T i j h
  let c (a : Fin (n+1)) : IntVec (Fin n) := fun q => M ((lab n).symm q) a
  have one (v a) : ∑ x, M x a * ch (unitRow (lab n x)) v = ch (c a) v := by
    obtain ⟨L,hL⟩ := li v
    simp only [hL]; exact probe_sum L (fun b => M b a)
  have e (x y) : tors i j x y (move M d) = ch (unitRow (lab n x)) (unitRow (lab n y)) := by
    unfold tors; rw [rows_probe a x]
  have s : ∑ x, ∑ y, (M x a * M y b) * tors i j x y (move M d) = ch (c a) (c b) := by
    rw [Finset.sum_comm, sk (c a) (c b), ← one, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← mul_neg, ← sk, ← one, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [e]; ring
  rw [s]
  have t : T = fun p q => (int fun c => d.two p q (.inl c)) ᵥ* act M := by
    funext p q; exact act_int M _
  have r : (c b) = unitRow (lab n b) ᵥ* act M := (act_row M b).symm
  change torsionChannel ((rows a (move M d)).updateRow none (c a)) (c b) T i j = _
  rw [t, r, act_rows]
  exact torsion_internal_proper (act M) (rows a d) ((act_det M).trans hM.1) _ _ i j h

theorem detects_tors (hn : 2 ≤ n) {i j : Fin n} (h : i ≠ j) (T : Tor n) (ts : ∀ a i j, T a i j = -T a j i)
    (z : ∀ e a b, tors i j a b (datum T 0 e) = tors i j a b (datum 0 0 e)) : T = 0 := by
  let ι := (lab n).symm
  let S : Option (Fin n) → Option (Fin n) → IntVec (Fin n) := fun p q => int fun c => T c (ι p) (ι q)
  have key := determinant_detector_zero (by omega : 3 ≤ n+1) S (fun p q => funext fun c => ts _ _ _) i j h
    (fun x a b => by
      have q := z (ι ∘ x) (ι a) (ι b)
      rw [tors_zero] at q
      rw [← q]
      unfold tors
      have r : rows (ι a) (datum T 0 (ι ∘ x)) = basisTests a x := by
        ext p q
        rcases p with _ | k
        · change unitRow (lab n (ι a)) q = unitRow a q
          rw [Equiv.apply_symm_apply]
        · change (Pi.single (ι (x k)) 1 : Pt n) (ι q) = (Pi.single (x k) 1 : IntVec (Fin n)) q
          simp [Pi.single_apply]
      rw [r, Equiv.apply_symm_apply]
      rfl)
  funext c a b
  have q := congrFun (congrFun (congrFun key (lab n a)) (lab n b)) (lab n c)
  change T (ι (lab n c)) (ι (lab n a)) (ι (lab n b)) = 0 at q
  simpa [ι] using q

theorem const_facts (c : ℝ) : (∀ a b i j, const (n:=n) c a b i j = -const c b a i j) ∧
    (∀ a b i j, const (n:=n) c a b i j = -const c a b j i) ∧
    ∀ a i j k, const (n:=n) c a i j k + const c a j k i + const c a k i j = 0 := by
  have s (a b : Fin (n+1)) : gm a b = gm b a := by
    unfold gm; by_cases h : a = b
    · subst h; rfl
    · simp [h, Ne.symm h]
  refine ⟨fun a b i j => by simp only [const]; ring, fun a b i j => by simp only [const]; ring, fun a i j k => ?_⟩
  simp only [const]; rw [s j i, s k i, s k j]; ring

theorem const_nil : const (n:=n) 0 = 0 := by funext a b i j; simp [const]

/-- Every explicit response is admissible, in every dimension. -/
theorem explicit_admissible (H : ℝ) (r : Biv n × Vec n) (hr : Explicit H r) : Admissible H r.1 r.2 := by
  have base {i j : Fin n} (h : i ≠ j) : 2 ≤ n := by
    have := i.isLt; have := j.isLt
    have : i.val ≠ j.val := fun e => h (Fin.ext e)
    omega
  have two (F : Fin (n+1) → Fin (n+1) → ℝ) (G : Fin (n+1) → Fin (n+1) → ℝ) (a : Fin 2 → Fin (n+1)) :
      (∑ b : Fin 2 → Fin (n+1), (∏ i, F (b i) (a i)) * G (b 0) (b 1)) =
      ∑ x, ∑ y, (F x (a 0) * F y (a 1)) * G x y := by
    rw [← (finTwoArrowEquiv (Fin (n+1))).symm.sum_comp, Fintype.sum_prod_type]
    simp [Fin.prod_univ_two]
  rcases hr with ⟨i,j,h,rfl⟩ | ⟨i,j,k,l,hij,hik,hil,hjk,hjl,hkl,rfl⟩
  · refine ⟨natural_tors h,natural_lin H h,?_,proper_lin H h,detects_tors (base h) h,?_,?_⟩
    · intro M hM d _ _ a
      rw [two M fun x y => tors i j x y (move M d)]; exact proper_tors h M hM d _ _
    · obtain ⟨l,r,b⟩ := const_facts (n:=n) 1
      refine ⟨const 1,l,r,b,Fin.succ,0,?_⟩
      rw [← const_nil]
      change lin H i j 0 _ ≠ lin H i j 0 _
      rw [lin_const H _ _ _ _ h, lin_const H _ _ _ _ h, rows_one, rows_one, Matrix.det_one]
      intro e; norm_num at e
    · intro e a; change lin H i j a _ = 0; rw [lin_const H _ _ _ _ h]; ring
  · refine ⟨natural_tors hij,?_,?_,?_,detects_tors (base hij) hij,?_,?_⟩
    · intro a d dd ds
      obtain ⟨A,hA⟩ := natural_lin H hij a d dd ds
      obtain ⟨B,hB⟩ := natural_quad H hij hik hil hjk hjl hkl a d dd ds
      exact ⟨A - B,fun x => by simp only [Pi.sub_apply, hA, hB]; rfl⟩
    · intro M hM d _ _ a
      rw [two M fun x y => tors i j x y (move M d)]; exact proper_tors hij M hM d _ _
    · intro M hM d a
      simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      rw [proper_lin H hij M hM, proper_quad H hij hik hil hjk hjl hkl M hM]
    · obtain ⟨l',r,b⟩ := const_facts (n:=n) (-1)
      refine ⟨const (-1),l',r,b,Fin.succ,0,?_⟩
      simp only [Pi.sub_apply]
      rw [← const_nil, lin_const H _ _ _ _ hij, lin_const H _ _ _ _ hij,
        quad_const H _ _ _ _ hij hik hil hjk hjl hkl, quad_const H _ _ _ _ hij hik hil hjk hjl hkl,
        rows_one, rows_one, Matrix.det_one]
      intro e; nlinarith [sq_nonneg H]
    · intro e a
      simp only [Pi.sub_apply]
      rw [lin_const H _ _ _ _ hij, quad_const H _ _ _ _ hij hik hil hjk hjl hkl]; ring
end Members

/-! ## Consequences -/
/-- The same conditions on responses in every dimension single out four. -/
theorem uniform_only_four (H : ℝ) (n : ℕ) : Pass (uniform n H) ↔ n + 1 = 4 :=
  only_four H n _ (explicit_admissible H) fun _ _ h => h

/-- For the class of the explicit responses alone, four is again the only dimension. -/
theorem explicit_only_four (H : ℝ) (n : ℕ) : Pass (compare n (Explicit H)) ↔ n + 1 = 4 :=
  only_four H n _ (fun _ h => h) fun _ => explicit_admissible H
end Physics.Uniform
end
