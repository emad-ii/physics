module

public import Physics.Cascade.EightModes

@[expose] public section

namespace Physics.EightCurrent
noncomputable section
open Gauge
open scoped Matrix
set_option maxHeartbeats 2400000

abbrev Blocks := Five × Matrix (Fin 5) (Fin 3) ℂ × Matrix (Fin 3) (Fin 5) ℂ

def blocks (M : Eight) : Blocks :=
  (M.submatrix (Fin.castAdd 3) (Fin.castAdd 3), M.submatrix (Fin.castAdd 3) (Fin.natAdd 5),
    M.submatrix (Fin.natAdd 5) (Fin.castAdd 3))

def slot : Fin 8 → Fin 5 ⊕ Fin 3 := (finSumFinEquiv : Fin 5 ⊕ Fin 3 ≃ Fin 8).symm

@[simp] theorem slot_left (i : Fin 5) : slot (i.castAdd 3) = .inl i :=
  finSumFinEquiv_symm_apply_castAdd (n := 3) i

@[simp] theorem slot_right (i : Fin 3) : slot (i.natAdd 5) = .inr i :=
  finSumFinEquiv_symm_apply_natAdd (m := 5) i

def assemble : Blocks →ₗ[ℂ] Eight where
  toFun x := (Matrix.fromBlocks x.1 x.2.1 x.2.2 (0 : Three)).submatrix
    slot slot
  map_add' x y := by
    ext i j
    cases i using Fin.addCases (m:=5) (n:=3) <;>
      cases j using Fin.addCases (m:=5) (n:=3) <;> simp
  map_smul' a x := by
    ext i j
    cases i using Fin.addCases (m:=5) (n:=3) <;>
      cases j using Fin.addCases (m:=5) (n:=3) <;> simp

def invisibleMap : Three →ₗ[ℂ] Eight where
  toFun := K
  map_add' D E := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [K,low,Matrix.trace_add] <;> ring
  map_smul' a D := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [K,low,Matrix.trace_smul] <;> ring

/-- Subtract the unique matrix hidden from the currents that sets the three-by-three block to zero. -/
def normalize : Eight →ₗ[ℂ] Blocks where
  toFun M := blocks (M - K (spare M))
  map_add' M N := by
    change blocks (M + N - invisibleMap (spare M + spare N)) = _
    rw [map_add,add_sub_add_comm]
    rfl
  map_smul' a M := by
    change blocks (a • M - invisibleMap (a • spare M)) = _
    rw [map_smul,← smul_sub]
    rfl

structure Kernel : Prop where
  kernel : ∀ M, Invisible M ↔ ∃! D, M = K D
  spare_K : ∀ D, spare (K D) = D
  trace_K : ∀ D, (K D).trace = 0
  spare_assemble : ∀ x, spare (assemble x) = 0
  trace_assemble : ∀ x, (assemble x).trace = x.1.trace
  blocks_assemble : ∀ x, blocks (assemble x) = x
  injective : Function.Injective assemble
  assemble_blocks : ∀ M, assemble (normalize M) = M - K (spare M)

end
end Physics.EightCurrent
