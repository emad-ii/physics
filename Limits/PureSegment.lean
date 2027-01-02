module

public import Limits.PureSquare

@[expose] public section

namespace Physics.CurrentPurity
noncomputable section
open EightCurrent Matrix
open scoped ComplexOrder
open EventPairs (Signal)
open Complex (I)
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 140000

variable {a c : V} {b : B} {D : Three}


theorem split (w : Signal) : ∃ (x : V) (y : B) (z : V), w = assemble8 x y z :=
  ⟨![w 0,w 1,w 2],![w 3,w 4],![w 5,w 6,w 7],by funext i; fin_cases i <;> rfl⟩

theorem form_add {n} (M N : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) :
    form (M+N) x = form M x + form N x := by
  simp [form,amp,Matrix.add_mulVec,dotProduct_add]

theorem scaled {n} (M : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) (u : ℂ) :
    form (u • M) x = u * form M x := by
  rw [form,Matrix.smul_mulVec,amp_smul];rfl

theorem sufficient (hb : 0 < size b) (ha : parallelTo a (direction b))
    (hc : parallelTo c (direction b)) {t : ℝ} (ht : 0 < t)
    (cap : 2*(high a c + t * (2*size b^2)) ≤ size b) :
    (outer (assemble8 a b c) + K ((t:ℂ) • outer (direction b))).PosSemidef := by
  obtain ⟨u,rfl⟩ := ha
  obtain ⟨v,rfl⟩ := hc
  have e : K ((t:ℂ) • outer (direction b)) = (t:ℂ) • K (outer (direction b)) :=
    map_smul invisibleMap _ _
  rw [e]
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · apply IsHermitian.add (posSemidef_vecMulVec_self_star _).1
    rw [IsHermitian,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,herm b]
  intro w
  obtain ⟨x,y,z,rfl⟩ := split w
  change 0 ≤ form _ _
  rw [form_add,outer_form,amp_blocks,amp_left,amp_left,scaled,K_form,
    projection,scaled,outer_form,outer_form,outer_form]
  have r := completed u v (amp (direction b) x) (amp b y) (amp (direction b) z) ht
    (possible u v hb cap)
  simp only [←Complex.ofReal_add,←Complex.ofReal_mul]
  exact Complex.nonneg_iff.mpr ⟨r,rfl⟩

end
end Physics.CurrentPurity
