module

public import Derivations.CommonVacuum
public import Derivations.PlaneDuality

@[expose] public section

/-! # Recovery from three-axis samples

For a set of patches keep exactly the samples occurring in those patches.
Each of the four omissions determines a row of the trace-reversed curvature.
The samples of a patch can come from different patches at different events.
-/

namespace Physics.CommonSignal
open Physics.Uniform FieldTheory.Cartan FieldTheory.Cartan.Contractions
noncomputable section

abbrev Response := Biv 3 × Vec 3
abbrev Field := {v : Patch 3 // regular v}

def vacuum : Response → Field → Prop := (unrestricted 3).vacuum

def sample (v : Field) (x : Pt 3) (e : Fin 3 → Fin 4) :=
  datum (torsion v.val x) (curvature v.val x) e

def occurs (P : Field → Prop) (d : Datum 3) :=
  ∃ v, P v ∧ ∃ x ∈ v.val.U, ∃ e, sample v x e = d

def reader (P : Field → Prop) : Response := by
  classical
  exact (0, fun _ d => if occurs P d then 0 else 1)

def vanishes (r : Response) (d : Datum 3) :=
  (∀ a b, r.1 a b d = 0) ∧ ∀ a, r.2 a d = 0

theorem local_iff (P : Field → Prop) (d : Datum 3) :
    vanishes (reader P) d ↔ occurs P d := by
  classical
  constructor
  · intro h
    have t := h.2 0
    by_contra p
    change (if occurs P d then (0:ℝ) else 1) = 0 at t
    exact one_ne_zero ((ite_eq_right p).symm.trans t)
  · exact fun h => ⟨fun _ _ => rfl, fun _ => ite_eq_left h⟩

theorem reads (P : Field → Prop) (v : Field) :
    vacuum (reader P) v ↔ ∀ x ∈ v.val.U, ∀ e, occurs P (sample v x e) :=
  forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => local_iff P _

/-- This is the least vacuum predicate containing the proposed patches. -/
theorem least (P : Field → Prop) (r : Response) :
    (∀ v, vacuum (reader P) v → vacuum r v) ↔ ∀ v, P v → vacuum r v := by
  constructor
  · exact fun h v hv => h v ((reads P v).mpr fun x hx e => ⟨v,hv,x,hx,e,rfl⟩)
  · intro h v a x hx e
    obtain ⟨w,k,y,hy,f,u⟩ := (reads P v).mp a x hx e
    have l := h w k y hy f
    unfold sample at u
    rw [u] at l
    exact l

private theorem axes {T S : Tor 3} {R Q : Cur 3} {e f : Fin 3 → Fin 4}
    (h : datum T R e = datum S Q f) : e = f := by
  funext i
  have u := congrArg (fun d : Datum 3 => d.one i (e i)) h
  by_contra q
  simp [datum,q] at u

private theorem recover {T S : Tor 3} {R Q : Cur 3} {s : Idx}
    (h : datum T R s.succAbove = datum S Q s.succAbove)
    {i j : Idx} (p : i ≠ s) (q : j ≠ s) :
    (∀ a, T a i j = S a i j) ∧ ∀ a b, R a b i j = Q a b i j := by
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq p
  obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq q
  refine ⟨fun a => congrArg (fun d : Datum 3 => d.two k l (.inl a)) h,fun a b => ?_⟩
  have u := congrArg (fun d : Datum 3 => d.two k l (.inr (a,b))) h
  exact mul_left_cancel₀ (mul_ne_zero (show sg a ≠ 0 by unfold sg; split <;> norm_num)
    (show sg b ≠ 0 by unfold sg; split <;> norm_num)) u

def volume (c : ℝ) (R : Cur 3) :=
  qVolume (fun a b i j => R a b i j - constantCurvature c a b i j)

/-- The sample omitting s determines the whole row s. -/
theorem row {T S : Tor 3} {R Q : Cur 3} {s : Idx}
    (h : datum T R s.succAbove = datum S Q s.succAbove) (c : ℝ) :
    volume c R s = volume c Q s := by
  funext a
  unfold volume qVolume
  refine congrArg ((1 / 2 : ℝ) * ·) ?_
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => ?_
  by_cases p : i = s
  · simp [p,epsilon]
  by_cases q : j = s
  · simp [q,epsilon]
  simp only [(recover h p q).2]

def geometric (c : ℝ) (v : Field) := patchEquiv v.val ∈ PlaneDuality.patches (-c)

private theorem pointwise (c : ℝ) (v : Field) :
    geometric c v ↔ ∀ x ∈ v.val.U, torsion v.val x = 0 ∧ volume c (curvature v.val x) = 0 := by
  have t (x) (h : x ∈ v.val.U) : torsion v.val x = 0 ↔
      v.val.Γ x = FieldVacuum.levi v.val.E x :=
    FieldVacuum.torsion_zero_iff _ _ _ (v.property.2.2.1 x h)
  have u (x) (h : x ∈ v.val.U) : volume c (curvature v.val x) = 0 ↔
      PlaneDuality.tracePart (curvature v.val x) ∧
        -(scalarCurvature (patchEquiv v.val) x / 12) = -c := by
    refine (q_of_shift_zero_iff _ (curvature_left v.val v.property h)
      (curvature_right v.val x) c).trans (Iff.trans ?_
        (PlaneDuality.contraction_iff (-c) (curvature v.val x)).symm)
    rw [neg_mul_neg]
  constructor
  · rintro ⟨g,e,k⟩ x hx
    exact ⟨(t x hx).mpr (e hx),(u x hx).mpr
      ⟨(PlaneDuality.patch_trace g e hx).mp (k x hx).1,(k x hx).2⟩⟩
  · intro h
    have e : Set.EqOn v.val.Γ (FieldVacuum.levi v.val.E) v.val.U :=
      fun x hx => (t x hx).mp (h x hx).1
    refine ⟨v.property,e,fun x hx => ?_⟩
    obtain ⟨k,l⟩ := (u x hx).mp (h x hx).2
    exact ⟨(PlaneDuality.patch_trace (v:=patchEquiv v.val) v.property e hx).mpr k,l⟩

/-- At each event the four complementary samples suffice. Each can have its
    own event, frame and connection realizing it in the geometric family. -/
theorem four_samples (c : ℝ) (v : Field) :
    geometric c v ↔
      ∀ x ∈ v.val.U, ∀ s : Idx, occurs (geometric c) (sample v x s.succAbove) := by
  refine ⟨fun h x hx s => ⟨v,h,x,hx,_,rfl⟩,fun h => (pointwise c v).mpr ?_⟩
  intro x hx
  have part (s : Idx) := h x hx s
  constructor
  · funext a i j
    obtain ⟨s,p,q⟩ := (show ∀ i j : Idx, ∃ s : Idx, i ≠ s ∧ j ≠ s by decide) i j
    obtain ⟨w,g,y,hy,f,e⟩ := part s
    unfold sample at e
    obtain rfl := axes e
    rw [← (recover e p q).1 a, ((pointwise c w).mp g y hy).1]
  · funext s
    obtain ⟨w,g,y,hy,f,e⟩ := part s
    unfold sample at e
    obtain rfl := axes e
    rw [← row e, ((pointwise c w).mp g y hy).2]

theorem realize (c : ℝ) : vacuum (reader (geometric c)) = geometric c := by
  funext v
  apply propext
  refine (reads _ _).trans ⟨fun h => (four_samples c v).mpr fun x hx s =>
    h x hx s.succAbove,?_⟩
  exact fun h x hx e => ⟨v,h,x,hx,e,rfl⟩

theorem probe_iff (c k : ℝ) : geometric c (probe 3 k) ↔ k^2 = c := by
  rw [pointwise]
  have u : volume c (const (n:=3) (k^2)) = 0 ↔ k^2 = c := by
    have q (a b i j : Idx) :
        const (n:=3) (k^2) a b i j = -const (k^2) b a i j := by unfold const; ring
    have r (a b i j : Idx) :
        const (n:=3) (k^2) a b i j = -const (k^2) a b j i := by unfold const; ring
    refine (q_of_shift_zero_iff _ q r c).trans ?_
    change (∀ a b, curvatureRicci (constantCurvature (k^2)) a b =
      3 * c * lorentzMetric a b) ↔ _
    simp_rw [constantRicci]
    constructor
    · intro h
      have t := h 0 0
      norm_num [lorentzMetric,lorentzSign] at t
      linarith
    · intro h
      rw [h]
      exact fun _ _ => rfl
  constructor
  · intro h
    obtain ⟨x,hx⟩ := (curved_regular 3 k).2.1
    exact u.mp ((curved_curvature hx) ▸ (show volume c (curvature (curved 3 k) x) = 0 from
      (h x hx).2))
  · intro h x hx
    change x ∈ (curved 3 k).U at hx
    exact ⟨curved_torsion hx,(curved_curvature hx).symm ▸ (u.mpr h)⟩

end
end Physics.CommonSignal
