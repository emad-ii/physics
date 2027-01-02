module

public import Derivations.Universality

@[expose] public section

/-! # Common distinctions of traces and radial readings

A reading descends when every pair tied by the sound questions has the same value.
The comparison applies to arbitrary coefficient sequences and arbitrary systems.
-/

namespace Physics.SoundDistinction
open Comparison
noncomputable section
variable {W : Type*} (C : W → Prop)

section
variable {R X Y Z : Type*} {P : R → Prop} {f : R → X → Y}

/-- Common descent is simultaneous unique recovery from the range of each reader. -/
theorem descent_iff_recovery (m : Distinction C) (g : X → Z) :
    (∀ x y, tied C P f x y → g x = g y) ↔ ∀ r, P r → Factors (f r) g := by
  constructor
  · intro h r hr
    exact factors_iff.mpr fun x y e => h x y (propagate C P f x y (.step hr e))
  · intro h x y e
    have p := (recover C P f m x y).mp e
    clear e
    induction p with
    | refl => rfl
    | step hr d => exact factors_iff.mp (h _ hr) _ _ d
    | trans _ _ a b => exact a.trans b

/-- An exact reader realizes precisely the ties common to its whole family. -/
theorem exact_ties (m : Distinction C) {r : R} (h : Exact P f r) (x y : X) :
    tied C P f x y ↔ f r x = f r y :=
  ⟨(descent_iff_recovery (P := P) (f := f) C m (f r)).mpr (exact_iff_recover.mp h).2 x y,
    fun e => propagate C P f x y (.step h.1 e)⟩

end

open RadialComparison ScalarRecovery Single

/-- The two families present the same partition, including when the sound domain is empty. -/
theorem sameTies (k l : ℕ) :
    tied C good read k l ↔ tied C (varying C) traceAt k l := by
  by_cases m : Distinction C
  · have h : Exact good read (affine 1 1) :=
      (exact_short _).mpr ⟨good_affine _ _ one_pos one_pos,fun _ => rfl⟩
    rw [exact_ties C m h,threeClasses h,time C m]
  · have none := mt (distinction_iff C).mpr m
    constructor <;> intro _ T e w a <;> exact False.elim (none ⟨w,e.1 _ w a⟩)

def Descends (s : Seq) :=
  ∀ k l, tied C (varying C) traceAt k l → read s k = read s l

/-- Ties persist under simultaneous translation of both positions. -/
theorem translate {k l : ℕ} (e : tied C (varying C) traceAt k l) (j : ℕ) :
    tied C (varying C) traceAt (k+j) (l+j) := by
  by_cases m : Distinction C
  · rw [time C m] at e ⊢
    omega
  · exact fun _ t w h => False.elim (m ((distinction_iff C).mpr ⟨w,t.1 _ w h⟩))

/-- Respecting the ties is both necessary and sufficient for addressable support. -/
theorem descends_iff (s : Seq) : Descends C s ↔ supports C s := by
  constructor
  · intro h k n l e
    by_contra ne
    exact n (by simpa using shiftZero (h k l e) ne 0)
  · intro h k l e
    by_cases ne : k = l
    · rw [ne]
    funext t j
    have eq := translate C e j
    have z : s (k+j) = 0 := by
      by_contra d
      exact ne (Nat.add_right_cancel (h _ d _ eq))
    have y : s (l+j) = 0 := by
      by_contra d
      have rev : tied C (varying C) traceAt (l+j) (k+j) := by
        by_cases m : Distinction C
        · rw [time C m] at eq ⊢
          omega
        · exact fun _ b w t => False.elim (m ((distinction_iff C).mpr ⟨w,b.1 _ w t⟩))
      exact ne (Nat.add_right_cancel (h _ d _ rev).symm)
    simp [RadialComparison.read,z,y]

theorem exact_iff_support (m : Distinction C) (s : Seq) :
    Exact good read s ↔ good s ∧ supports C s := by
  rw [exact_short, support_iff C m s]

/-- Positivity at the origin forces a live sound domain. -/
theorem exact_iff_descent (s : Seq) :
    good s ∧ Descends C s ↔ Distinction C ∧ Exact good read s := by
  constructor
  · rintro ⟨g,h⟩
    have m : Distinction C := by
      by_contra a
      have u : tied C (varying C) traceAt 0 1 :=
        fun _ b w t => False.elim (a ((distinction_iff C).mpr ⟨w,b.1 _ w t⟩))
      have z : 0 < s 0 := by simpa [RadialComparison.spectrum,z0] using g.1 0
      exact z.ne' (shiftZero (h 0 1 u) Nat.zero_ne_one 0)
    refine ⟨m,exact_iff_recover.mpr ⟨g,?_⟩⟩
    exact (descent_iff_recovery C m (read s)).mp fun k l e => h k l ((sameTies C k l).mp e)
  · rintro ⟨m,e⟩
    exact ⟨e.1,fun k l u => (exact_ties C m e k l).mp ((sameTies C k l).mpr u)⟩

/-- At exactness every addressable coefficient occurs. -/
theorem support_eq (m : Distinction C) {s : Seq} (h : Exact good read s) (k : ℕ) :
    s k ≠ 0 ↔ addressable C k := by
  refine ⟨(exact_iff_support C m s |>.mp h).2 k,fun a => ?_⟩
  have g := (marks C m k).mp a
  obtain ⟨p,b,rfl⟩ := (short_iff _).mp ((exact_short _).mp h).2
  obtain ⟨hp,hb⟩ := parameters p b h.1
  interval_cases k <;> simp [affine,hp.ne',hb.ne']

/-- A scalar operator can equivalently be specified by descent on traces. -/
theorem operator_descent (D : Cov) :
    operator C D ↔ ∃ s, good s ∧ Descends C s ∧ inverseOnModes D s := by
  simp only [operator,descends_iff]

/-- The same characterization with the spectrum and its two initial values exposed. -/
theorem spectrum_descent (s : Seq) :
    good s ∧ Descends C s ↔ (∃ w, C w) ∧
      0 < RadialComparison.spectrum s 0 ∧ RadialComparison.spectrum s 0 < RadialComparison.spectrum s 1 ∧
      ∀ n, RadialComparison.spectrum s n = RadialComparison.spectrum s 0 +
        (RadialComparison.spectrum s 1 - RadialComparison.spectrum s 0) / 4 * RadialComparison.L n := by
  rw [exact_iff_descent C,distinction_iff,exactSpectrum_iff]

/-- In the original law this is simultaneous recovery from every positive
    nonconstant radial spectrum, with the inference criterion retained. -/
theorem operator_recovery (D : Cov) :
    operator C D ↔ (∃ w, C w) ∧ ∃ s, good s ∧
      (∀ r, good r → Factors (read r) (read s)) ∧ inverseOnModes D s := by
  rw [operator_descent,← distinction_iff C]
  constructor
  · rintro ⟨s,g,d,h⟩
    obtain ⟨m,e⟩ := (exact_iff_descent C s).mp ⟨g,d⟩
    exact ⟨m,s,g,(exact_iff_recover.mp e).2,h⟩
  · rintro ⟨m,s,g,f,h⟩
    exact ⟨s,g,((exact_iff_descent C s).mpr ⟨m,exact_iff_recover.mpr ⟨g,f⟩⟩).2,h⟩

end
end Physics.SoundDistinction
