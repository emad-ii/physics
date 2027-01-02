module

public import Derivations.DeterminantOne
public import Physics.Cascade.Kernel

@[expose] public section

/-! # The determinant from the matter kernel

The signed contraction identifies two coordinates in each of five pairs.
Their transported weights differ by one in all five slots. A diagonal
turn respects the kernel exactly when the relative phase is one.
-/

namespace Physics.KernelSymmetry
open Pairing DeterminantOne ThermalGauge Equilibrium.Heat
open scoped Matrix
noncomputable section

def weights (i j : Fin 3) (u : Addr) : Slots :=
  fun k => transported i j (vertex i j u) (k.castAdd 3)

private def left (l : Fin 5) : Addr := .inr (.inl ((0,2),l))
private def right (l : Fin 5) : Addr := .inr (.inl ((2,0),l))

private theorem difference : ∀ i j : Fin 3, i ≠ j → ∀ l : Fin 5,
    weights i j (left l) = weights i j (right l) + 1 := by decide +kernel

private theorem links {u v : Addr} (h : anchor u = some v) :
    u = v ∨ ∃ l, u = left l ∧ v = right l := by
  have cert : ∀ a ∈ indices, (anchor a).all fun b =>
    a == b || (List.finRange 5).any fun l => a == left l && b == right l := by decide +kernel
  simpa [h] using cert u (all_indices u)

private theorem fixed {u v : Addr} (h : anchor u = some v) : anchor v = some v := by
  rcases links h with rfl|⟨l,rfl,rfl⟩
  · exact h
  · rfl

private theorem kernel : OrderedKernel := by
  have table := TwoClocks.proved Clock.facts Grade.facts
  have g := graphFacts table
  have m := Rotation.matchings table restriction Rotation.lift (Rotation.facts table restriction Grade.facts)
  exact orderedKernel g (actual Rotation.alternates m g)

/-- A diagonal multiplier takes every vector of the actual kernel back into it. -/
def Preserves (i j : Fin 3) (z : Addr → ℂ) : Prop :=
  ∀ f, orderedForm i j *ᵥ f = 0 → orderedForm i j *ᵥ (z * f) = 0

theorem preserves_iff {i j : Fin 3} (h : i ≠ j) (z : Addr → ℂ) :
    Preserves i j z ↔ ∀ u v, anchor u = some v → z u = z v := by
  obtain ⟨d,sd,_,ker,_,_,_⟩ := kernel i j h
  have swap (f : Addr → ℂ) : d * (z * f) = z * (d * f) := mul_left_comm _ _ _
  constructor
  · intro a u v huv
    have hv := fixed huv
    let f := d * keep 1
    have undo : d * f = keep 1 := by
      funext t
      simp only [f,Pi.mul_apply,← mul_assoc,← sq,sd,one_mul]
    have fk : orderedForm i j *ᵥ f = 0 := by
      rw [ker,undo]
      funext t
      unfold keep
      cases htk : anchor t with
      | none => rfl
      | some b => simp [fixed htk]
    have e := (ker _).mp (a f fk)
    rw [swap,undo] at e
    simpa [keep,huv,hv] using congrFun e u
  · intro a f hf
    rw [ker,swap]
    have eq := (ker f).mp hf
    funext u
    calc
      _ = z u * keep (d*f) u := congrArg (z u * ·) (congrFun eq u)
      _ = _ := by
        unfold keep
        cases e : anchor u with
        | none => simp
        | some v => simp [a u v e]

def phases (i j : Fin 3) (m : Fin 5 → ℝ) (u : Addr) : ℂ :=
  Complex.exp (charge m (weights i j u) * Complex.I)

private theorem phase_ratio {i j : Fin 3} (h : i ≠ j) (m : Fin 5 → ℝ) (l : Fin 5) :
    phases i j m (left l) = phases i j m (right l) * (turn m).val.det := by
  rw [phases,phases,difference i j h,turn_det,← Complex.exp_add]
  simp [charge,mul_add,Finset.sum_add_distrib,add_mul]

theorem diagonal {i j : Fin 3} (h : i ≠ j) (m : Fin 5 → ℝ) :
    Preserves i j (phases i j m) ↔ (turn m).val.det = 1 := by
  rw [preserves_iff h]
  constructor
  · intro a
    have e := a (left 0) (right 0) rfl
    rw [phase_ratio h] at e
    exact mul_left_cancel₀ (Complex.exp_ne_zero _) (e.trans (mul_one _).symm)
  · intro t u v huv
    rcases links huv with rfl|⟨l,rfl,rfl⟩
    · rfl
    · rw [phase_ratio h,t,mul_one]

theorem in_basis {i j : Fin 3} (h : i ≠ j) (v : U 5) (m : Fin 5 → ℝ) :
    Preserves i j (phases i j m) ↔ (along v m 1).val.det = 1 := by
  rw [diagonal h,along_det,one_mul,turn_det]

/-- The same kernel criterion along the entire turn recovers both anomaly equations. -/
theorem direction {i j : Fin 3} (h : i ≠ j) (m : Fin 5 → ℝ) :
    (∀ t : ℝ, Preserves i j (phases i j (t • m))) ↔ Cancels i j m := by
  rw [cancels_iff h]
  simp only [diagonal h,turn_det,Pi.smul_apply,smul_eq_mul,← Finset.mul_sum]
  constructor
  · intro e
    by_contra n
    have c := e (Real.pi / ∑ k, m k)
    rw [div_mul_cancel₀ _ n,Complex.exp_pi_mul_I] at c
    norm_num at c
  · intro a t
    simp [a]

/-- Every block eigenbasis and every ordered pair give the same answer. -/
def Compatible (C : Gauge.Five) (u : U 5) : Prop :=
  u ∈ stabilizer C ∧ ∀ v ∈ stabilizer C, ∀ m, u = along v m 1 →
    ∀ i j : Fin 3, i ≠ j → Preserves i j (phases i j m)

universe u v

theorem fromSolution {L : Type u} {G : Type v} {S : Foundation.Root.Consequence L G}
    {y : (ℝ → Trial) × AllScales} (r : Comparison.run S y) (H : ℝ) (b : Temp) (u : U 5) :
    let C := correlation (y.2.2 H) b
    Compatible C u ↔ u ∈ special C := by
  obtain ⟨_,rfl⟩ := (Comparison.complete S y).mp r
  change Compatible (correlation resolved b) u ↔ u ∈ special (correlation resolved b)
  rw [special,Subgroup.mem_inf,MonoidHom.mem_ker,det_val]
  constructor
  · rintro ⟨hu,a⟩
    obtain ⟨v,hv,m,e⟩ := spectral b u hu
    refine ⟨hu,?_⟩
    rw [e]
    exact (in_basis (i := 0) (j := 1) (by decide) v m).mp (a v hv m e 0 1 (by decide))
  · rintro ⟨hu,d⟩
    refine ⟨hu,fun v _ m e i j h => (in_basis h v m).mpr ?_⟩
    rw [← e,d]

end
end Physics.KernelSymmetry
