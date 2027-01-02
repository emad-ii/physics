module

public import Limits.HiddenColumn

@[expose] public section

namespace Physics.EventPairs
noncomputable section
open EightCurrent Matrix
open FieldTheory.Vacuum FieldTheory.Vacuum.ConcreteWeyl FieldTheory.Vacuum.Geometry
open Complex (I)
open scoped ComplexOrder
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 140000


/-- The first endpoint stays fixed. Both endpoints are on the same time slice. -/
def cross (t : ℝ) (x : Fin 4 → Site) (M : Eight) :=
  fun i : Fin 3 => links (atTime t x) M 0 i.succ

theorem restores {x : Fin 4 → Site} (h : LinearIndependent ℝ (delta x)) (t : ℝ)
    {M : Eight} (silentM : silent M) (z : cross t x M = 0) : M = 0 := by
  obtain ⟨D,rfl,_⟩ := (silent_iff _).mp silentM
  have s := complete.mp ((four t x).mpr h)
  have a : (waves t (x 0) * K D)ᴴ = 0 := by
    apply columns s
    intro j
    have e : waves t (x 0) * K D * (waves t (x j))ᴴ = 0 := by
      cases j using Fin.cases with
      | zero => exact diagonal_zero silentM _ _
      | succ k => exact congrFun z k
    rw [Matrix.mul_zero]
    simpa only [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_zero,atTime]
      using congrArg Matrix.conjTranspose e
  have b : waves t (x 0) * K D = 0 := Matrix.conjTranspose_injective (by rw [a,conjTranspose_zero])
  rw [link_zero b]
  exact map_zero invisibleMap

theorem identify {x : Fin 4 → Site} (h : LinearIndependent ℝ (delta x)) (t : ℝ)
    {M N : Eight} (obs : silent (M-N)) (blocks : cross t x M = cross t x N) : M = N := by
  apply sub_eq_zero.mp
  apply restores h t obs
  funext i
  simp only [cross,links,Matrix.mul_sub,Matrix.sub_mul,Pi.zero_apply]
  exact sub_eq_zero.mpr (congrFun blocks i)

/-- Fourteen diagonal readings and three off-diagonal blocks determine
every matrix. The points for the three blocks may be chosen independently
of the fourteen earlier events. -/
theorem finite {x : Fin 4 → Site} (h : LinearIndependent ℝ (delta x)) (t : ℝ)
    (M N : Eight)
    (obs : ∀ j, observe M (FourteenEvents.phase j) (FourteenEvents.point (FourteenEvents.quad j)) =
      observe N (FourteenEvents.phase j) (FourteenEvents.point (FourteenEvents.quad j)))
    (blocks : cross t x M = cross t x N) : M = N := by
  apply identify h t _ blocks
  rw [FourteenEvents.fourteen]
  intro j
  specialize obs j
  unfold observe at obs ⊢
  rw [Matrix.mul_sub,Matrix.sub_mul,obs,sub_self]

/-- Even allowing arbitrary two-row linear samplers on the two sides,
the nine-dimensional kernel requires three complete blocks. -/
theorem needed {n : ℕ} (L R : Fin n → Columns)
    (det : ∀ M : Eight, silent M → (∀ k, L k * M * (R k)ᴴ = 0) → M = 0) :
    3 ≤ n := by
  let f : Three →ₗ[ℂ] (Fin n → Gauge.Two) := {
    toFun := fun D k => L k * invisibleMap D * (R k)ᴴ
    map_add' := by
      intro x y
      funext k
      simp [Matrix.mul_add, Matrix.add_mul]
    map_smul' := by
      intro a x
      funext k
      simp [Matrix.smul_mul, Matrix.mul_smul]
  }
  have inj : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro D z
    have zero : K D = 0 := det _ ((silent_iff _).mpr
      ⟨D,rfl,fun _ e => determination.{0,0}.eightCurrent.injectiveK e.symm⟩) (fun k => congrFun z k)
    apply determination.{0,0}.eightCurrent.injectiveK
    exact zero.trans (map_zero invisibleMap).symm
  have b := LinearMap.finrank_le_finrank_of_injective (f := f) inj
  simp [Module.finrank_matrix,Module.finrank_pi_fintype] at b
  omega

theorem minimum (t : ℝ) :
    IsLeast {n : ℕ | ∃ base : Site, ∃ x : Fin n → Site, ∀ M : Eight, silent M →
      (∀ k, waves t base * M * (waves t (x k))ᴴ = 0) → M = 0} 3 := by
  refine ⟨⟨axes 0,fun i => axes i.succ,fun _ obs e => restores independent t obs (funext e)⟩,?_⟩
  rintro n ⟨base,x,h⟩
  exact needed (fun _ => waves t base) (fun k => waves t (x k)) h

end
end Physics.EventPairs
