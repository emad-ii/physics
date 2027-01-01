module

public import Derivations.Comparison
public import Physics.Cartan.Coefficients
public import Mathlib.Topology.Instances.RealVectorSpace

@[expose] public section

namespace Physics.SlotComparison
noncomputable section
open Physics.Comparison Function FieldTheory.Cartan.Naturality
variable {R A : Type*} {n : ℕ}
local notation "I" => Fin n
local notation "E" => Carrier (Fin n)
local notation "X" => (Fin n → Carrier (Fin n))
local notation "Rows" => (A → X → ℝ)

def row (F : Rows) (a : A) (x : X) (i : I) (u : E) := F a (update x i u)

structure Regular (F : Rows) : Prop where
  active : ∃ a x i u, row F a x i u ≠ 0
  cont : ∀ a x i, Continuous (row F a x i)
  zero : ∀ a x i, row F a x i 0 = 0
  repeatZero : ∀ a x i j, x i = x j → i ≠ j → F a x = 0

def form (F : Rows) := ∀ a, ∃ B : E [⋀^(Fin n)]→ₗ[ℝ] ℝ, ∀ x, F a x = B x

def second (F : Rows) (a : A) (x : X) (i : I) (u v : E) :=
  row F a x i (u+v) - row F a x i u - row F a x i v + row F a x i 0

theorem alternating {F : Rows} (r : Regular F) : second F = 0 ↔ form F := by
  constructor
  · intro h a
    have add (x : X) (i : I) (u v : E) :
        row F a x i (u+v) = row F a x i u + row F a x i v := by
      have q : second F a x i u v = 0 := by rw [h];rfl
      rw [second,r.zero] at q
      linarith
    let B : MultilinearMap ℝ (fun _ : I => E) ℝ := {
      toFun := F a
      map_update_add' := @fun inst x i u v => by
        have eq : inst = instDecidableEqFin n := Subsingleton.elim _ _
        subst inst
        exact add x i u v
      map_update_smul' := @fun inst x i c u => by
        have eq : inst = instDecidableEqFin n := Subsingleton.elim _ _
        subst inst
        let L : E →+ ℝ := ⟨⟨row F a x i,r.zero _ _ _⟩,add x i⟩
        exact map_real_smul L (r.cont a x i) c u }
    exact ⟨⟨B,fun x i j e ne => r.repeatZero _ _ _ _ e ne⟩,fun _ => rfl⟩
  · intro h
    funext a x i u v
    obtain ⟨B,e⟩ := h a
    rw [second,r.zero]
    simp only [row,e,B.map_update_add]
    change B (update x i u) + B (update x i v) - B (update x i u) - B (update x i v) + 0 = 0
    ring

inductive Probe | silent | change | twice
open Probe

def read (F : Rows) : Probe → A → X → I → E → E → ℝ
  | silent => 0
  | change => fun a x i u _ => row F a x i u - row F a x i 0
  | twice => second F

theorem visible {F : Rows} (r : Regular F) :
    read F change ≠ read F silent ∧ read F change ≠ read F Probe.twice := by
  obtain ⟨a,x,i,u,ne⟩ := r.active
  constructor <;> intro e <;> apply ne <;>
    have q := congrFun (congrFun (congrFun (congrFun (congrFun e a) x) i) u) 0 <;>
    simpa [read,second,r.zero] using q

theorem criterion {P : R → Prop} {F : R → Rows}
    (well : ∀ r, P r → Regular (F r)) (exampleForm : ∃ r, P r ∧ form (F r)) (r : R) :
    Exact P (fun s => read (F s)) r ↔ P r ∧ form (F r) := by
  constructor
  · rintro ⟨h,e⟩
    refine ⟨h,(alternating (well _ h)).mp ?_⟩
    obtain ⟨u,p,f⟩ := exampleForm
    by_contra ne
    exact (e Probe.twice silent).mp ne u p ((alternating (well _ p)).mpr f)
  · rintro ⟨h,f⟩
    have z : read (F r) Probe.twice = read (F r) silent :=
      (alternating (well _ h)).mpr f
    refine ⟨h,fun i j => ⟨fun ne s p => ?_,fun e => e r h⟩⟩
    obtain ⟨l,k⟩ := visible (well s p)
    cases i <;> cases j <;> first
      | exact l
      | exact k
      | exact Ne.symm l
      | exact Ne.symm k
      | exact (ne rfl).elim
      | exact (ne z).elim
      | exact (ne z.symm).elim

section Upstream
open FieldTheory.Cartan.CoefficientExtraction
variable {U V : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]

abbrev Source (n : ℕ) (U V : Type*) [AddCommGroup V] :=
  {d : Input (Option (Fin n)) U V // (∀ i, d.two i i = 0) ∧ ∀ i j, d.two i j = -d.two j i}

def pulled (F : Input I U V → ℝ) (d : Source n U V) (x : X) :=
  F (pullback d.val x)

theorem natural (F : Input I U V → ℝ) :
    form (pulled F) ↔
    ∀ d : Input (Option (Fin n)) U V, (∀ i, d.two i i = 0) →
      (∀ i j, d.two i j = -d.two j i) →
      ∃ B : E [⋀^(Fin n)]→ₗ[ℝ] ℝ, ∀ x, F (pullback d x) = B x :=
  ⟨fun e d h g => e ⟨d,h,g⟩,fun e d => e d.val d.property.1 d.property.2⟩

theorem four {P : R → Prop} {F : R → Input (Fin 3) U V → ℝ}
    (well : ∀ r, P r → Regular (pulled (F r)))
    (witness : ∃ r, P r ∧ NaturalAlt (F r)) (r : R) :
    Exact P (fun s => read (pulled (F s))) r ↔ P r ∧ NaturalAlt (F r) := by
  obtain ⟨s,p,e⟩ := witness
  rw [criterion (F := fun t => pulled (F t)) well ⟨s,p,(natural _).mpr e⟩]
  exact and_congr_right fun _ => natural _
end Upstream
end
end Physics.SlotComparison
