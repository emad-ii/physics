module

public import Physics.Cascade.Roots

@[expose] public section

/-! ## Vacuum and clock measurements in the finite representations -/

namespace Physics.Closure
noncomputable section
open FieldTheory.Vacuum FieldTheory.Vacuum.Finite FieldTheory.Vacuum.WeylOccupation
open scoped Matrix MatrixOrder ComplexOrder
variable {n : ℕ}

/-- The occupation algebra maps onto the algebra of the field operators in exactly one way. Under
this map the fermion vacuum gives the empty state. -/
def RealizesVacuum (f : Fin n → FieldAlgebra) : Prop :=
  Realizes f ∧ ∀ φ : Mat n →ₐ[ℂ] FieldAlgebra, (∀ i b, φ (mode n i b) = letter f (b,i)) →
    (∀ M, φ (star M) = star (φ M)) →
    ∀ M, completedWeylState (φ M) = expectation n (fun _ => true) M

private theorem unoccupied (a : Affine.Facts) (i : Fin 8) :
    completedWeylState (star (Affine.lower i) * Affine.lower i) = 0 := by
  have r : Affine.reading (Affine.eight i) = 0 := by
    cases i using Fin.addCases (m:=5) (n:=3) with
    | left k => simpa [Affine.eight] using (a.eigen k).2
    | right k =>
      rw [show Affine.eight (Fin.natAdd 5 k) =
        Affine.partner (ConcreteWeyl.clifford k) by simp [Affine.eight]]
      refine (a.other _ ?_).2
      fin_cases k <;> simp [ConcreteWeyl.clifford,Geometry.spinA,Geometry.spinB,Geometry.spinC,
        Matrix.trace_fin_two]
  rw [Affine.reading] at r
  rw [Affine.lower,star_star,Affine.allModes,map_smul,ModeReadings.field_smul,star_smul,
    smul_mul_assoc,mul_smul_comm,map_smul,map_smul,r,smul_zero,smul_zero]

/-- By uniqueness of occupation states, a state with every slot unoccupied is the empty state. -/
private theorem realizesVacuum (f : Fin n → FieldAlgebra) (ex : FermionExchange f)
    (z : ∀ i, completedWeylState (star (f i) * f i) = 0) : RealizesVacuum f := by
  have one : completedWeylState (1 : FieldAlgebra) = 1 := GlobalOccupation.vacuumState_one
  have : Nontrivial FieldAlgebra := ⟨0,1,fun e => zero_ne_one
    ((map_zero completedWeylState).symm.trans ((congrArg completedWeylState e).trans one))⟩
  refine ⟨Physics.Closure.realizes f ex,fun φ gen adj M => ?_⟩
  have pos (x : Mat n) (hx : 0 ≤ x) : 0 ≤ φ x := by
    have hx' := StarOrderedRing.nonneg_iff.mp hx
    clear hx
    induction hx' using AddSubmonoid.closure_induction with
    | mem x hx =>
      obtain ⟨y,rfl⟩ := hx
      change 0 ≤ φ (star y * y)
      rw [map_mul,adj]
      exact star_mul_self_nonneg _
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_nonneg hx hy
  let ω : Mat n →ₚ[ℂ] ℂ := {
    toLinearMap := completedWeylState.toLinearMap.comp φ.toLinearMap
    monotone' := by
      intro A B le
      refine completedWeylState.monotone' (sub_nonneg.mp ?_)
      change 0 ≤ φ B - φ A
      rw [← map_sub]
      exact pos _ (sub_nonneg.mpr le) }
  refine congrArg (fun g => g M) (occupationState_unique n (fun _ => true) ω ?_ fun i => ?_)
  · change completedWeylState (φ 1) = 1
    rw [map_one,one]
  · change completedWeylState (φ (mode n i false * star (mode n i false))) = _
    rw [map_mul,adj,gen]
    change completedWeylState (f i * star (f i)) = _
    have e := ex (false,i) (true,i)
    simp only [letter,Bool.false_eq_true,ite_false,ite_true] at e
    have k := congrArg completedWeylState e
    rw [map_add,z,add_zero] at k
    simpa [one] using k

theorem eightVacuum (a : Affine.Facts) : RealizesVacuum Affine.lower :=
  realizesVacuum _ a.fermions (unoccupied a)

end
end Physics.Closure

namespace Physics.Pairing

/-- Every input and every paired output has the frequency of its first index. -/
def PairedClock : Prop := ∀ i j : Fin 3, i ≠ j →
  (∀ k l, TwoClocks.K (vertex i j (.inl (k,l))) = ![-5,1,4] k) ∧
  ∀ r f l, (index (.inl ((r,f),l))).isSome →
    TwoClocks.K (vertex i j (.inr (.inl ((r,f),l)))) = ![-5,1,4] r

set_option maxHeartbeats 8000000 in
theorem pairedClock : PairedClock := by
  unfold PairedClock
  decide +kernel

end Physics.Pairing
