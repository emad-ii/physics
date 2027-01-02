module

public import Derivations.MatterRepresentation

@[expose] public section

/-! # Three copies on the signed kernel

In each copy the pairs of occupied slots give the second exterior power.
The complements of single slots give the fourth exterior power, identified
with the dual at determinant one. The empty occupation and one other
coordinate are fixed. -/

namespace Physics.MatterAction
open Matrix ThermalGauge Pairing
open scoped Matrix
set_option synthInstance.maxSize 1024

abbrev Part := Index ⊕ Edge ⊕ Bool
abbrev Kept := Fin 3 × Part
abbrev FamilySpace := Kept → ℂ

def filled : Part → Index → Bool
  | .inl a => fun b => decide (a ≠ b)
  | .inr (.inl p) => fun b => decide (b = p.val.1 ∨ b = p.val.2)
  | .inr (.inr _) => fun _ => false

theorem even : ∀ p : Part, (Finset.univ.filter fun a => filled p a).card % 2 = 0 := by
  decide +kernel

def slotsOf (p : Part) : Family.EvenFive := ⟨filled p,even p⟩

/-- The all-minus sign vector is the empty occupation.
The zero five-tuple indexes the additional fixed coordinate. -/
def address (s : Kept) : Family.Words 3 5 ⊕ Fin 3 :=
  if s.2 = .inr (.inr false) then .inr s.1
  else .inl (Family.packet (s.1, slotsOf s.2))

theorem packets : Function.Bijective address := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_,?_⟩
  · have key : ∀ a b : Kept, address a = address b → a = b := by decide +kernel
    exact fun _ _ => key _ _
  · decide +kernel

/-- The contraction links the fourth exterior power at level −5 to the dual at
level 4. Use its dual end as the middle copy in the kernel. -/
def retained : Kept → Site
  | (2,.inl a) => fourth 2 a
  | (1,.inl a) => dual 2 a
  | (_,.inl a) => dual 0 a
  | (k,.inr (.inl p)) => second k p
  | (k,.inr (.inr b)) => (k,.inr (.inr (.inr (.inr b))))

private theorem readings : ∀ s : Kept, let w := raw (retained s)
    ((∑ k, Gauge.hypercharge k * w k) / 2 = Gauge.total Gauge.hypercharge (slotsOf s.2)) ∧
    ((∑ k, Gauge.charge k * w k) / 2 = Gauge.total Gauge.charge (slotsOf s.2)) ∧
    (w = 0 ↔ address s = .inr s.1) := by decide +kernel

noncomputable section
variable {i j : Fin 3}

/-- Compare the original transported readings on a free coordinate with
the two occupation sums, including both neutral coordinates. -/
theorem Chart.charges (d : Chart i j) (s : Kept) :
    let a := d.place.symm (retained s)
    let x := transported i j (vertex i j a)
    y6 x = Gauge.total Gauge.hypercharge (slotsOf s.2) ∧
    TwoClocks.electric x = Gauge.total Gauge.charge (slotsOf s.2) ∧
    (KernelSymmetry.weights i j a = 0 ↔ address s = .inr s.1) := by
  have e := d.labels (d.place.symm (retained s))
  rw [d.place.apply_symm_apply] at e
  have r := congrArg Prod.snd e
  change raw (retained s) = KernelSymmetry.weights i j (d.place.symm (retained s)) at r
  have z := readings s
  dsimp only at z
  rw [r] at z
  exact z

def fill (x : FamilySpace) : Vector
  | (_, .inl _) => 0
  | (0,.inr (.inl a)) => x (0,.inl a)
  | (1,.inr (.inl _)) => 0
  | (_,.inr (.inl a)) => x (1,.inl a)
  | (0,.inr (.inr (.inl a))) => x (1,.inl a)
  | (1,.inr (.inr (.inl _))) => 0
  | (_,.inr (.inr (.inl a))) => x (2,.inl a)
  | (k,.inr (.inr (.inr a))) => x (k,.inr a)

theorem filled_graph (x : FamilySpace) : Graph (fill x) :=
  ⟨fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem restrict_fill (x : FamilySpace) : fill x ∘ retained = x := by
  funext ⟨k,a⟩
  rcases a with r|p|b <;> fin_cases k <;> rfl

theorem fill_restrict {x : Vector} (hx : Graph x) : fill (x ∘ retained) = x := by
  obtain ⟨v,d,f,e⟩ := hx
  funext ⟨k,s⟩
  rcases s with a|a|a|p|b
  · exact (v k a).symm
  · fin_cases k
    · rfl
    · exact (d a).symm
    · rfl
  · fin_cases k
    · exact (e a).symm
    · exact (f a).symm
    · rfl
  · fin_cases k <;> rfl
  · fin_cases k <;> rfl

def Chart.decompose (d : Chart i j) (h : i ≠ j) :
    nullSpace i j ≃ₗ[ℂ] FamilySpace where
  toFun f := d.encode f.val ∘ retained
  invFun x := ⟨d.encode.symm (fill x),
    (d.graph h _).mpr (by rw [d.encode.apply_symm_apply]; exact filled_graph _)⟩
  left_inv f := Subtype.ext (by
    change d.encode.symm (fill (d.encode f.val ∘ retained)) = f.val
    rw [fill_restrict ((d.graph h _).mp f.property),d.encode.symm_apply_apply])
  right_inv x := by
    change d.encode (d.encode.symm (fill x)) ∘ retained = x
    rw [d.encode.apply_symm_apply,restrict_fill]
  map_add' x y := by rw [Submodule.coe_add,map_add]; rfl
  map_smul' c x := by rw [Submodule.coe_smul_of_tower,map_smul]; rfl

theorem dimension (h : i ≠ j) : Module.finrank ℂ (nullSpace i j) = 51 := by
  obtain ⟨d⟩ := charts h
  rw [(d.decompose h).finrank_eq,Module.finrank_pi]
  decide +kernel

/-- The same three actions in each family, for any block unitary of determinant one. -/
def familyAction (u : U 5) (x : FamilySpace) : FamilySpace
  | (k,.inl a) => (contragredient u *ᵥ fun r => x (k,.inl r)) a
  | (k,.inr (.inl p)) => wedge u.val (fun r => x (k,.inr (.inl r))) p
  | (k,.inr (.inr b)) => x (k,.inr (.inr b))

theorem Chart.families (d : Chart i j) (h : i ≠ j) (p : S32) (x : nullSpace i j) :
    d.decompose h (d.onKernel h p x) = familyAction (embed p.val) (d.decompose h x) := by
  change d.encode (d.action (embed p.val) x.val) ∘ retained =
    familyAction (embed p.val) (d.encode x.val ∘ retained)
  rw [d.intertwines]
  have one := (determinant p.val).trans ((mem_S32 p.val).mp p.property)
  funext ⟨k,s⟩
  rcases s with a|q|b <;> fin_cases k <;>
    first | rfl | simp [retained,familyAction,act,complementary,one,fourth,Function.comp_def]

/-- Changing the ordered pair gives an equivalent representation. -/
theorem equivalent {k l : Fin 3} (h : i ≠ j) (g : k ≠ l) :
    ∃ e : nullSpace i j ≃ₗ[ℂ] nullSpace k l, ∀ p : S32, ∀ x,
      e ((chart h).onKernel h p x) = (chart g).onKernel g p (e x) := by
  refine ⟨((chart h).decompose h).trans ((chart g).decompose g).symm, fun p x => ?_⟩
  apply ((chart g).decompose g).injective
  simp only [LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply,Chart.families]

end
end Physics.MatterAction
