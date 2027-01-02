module

public import Limits.PureSegment

@[expose] public section

/- Complete positive fibre over the currents of a pure state. The scalar t
parametrises the entire nontrivial part of the segment. -/
namespace Physics.CurrentPurity
noncomputable section
open EightCurrent Matrix
open scoped ComplexOrder
open EventPairs (Signal)
open Complex (I)
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 140000

variable {a c : V} {b : B} {D : Three}


def Alternative (a : V) (b : B) (c : V) (M : Eight) : Prop :=
  M.PosSemidef ∧ silent (M - outer (assemble8 a b c)) ∧ M ≠ outer (assemble8 a b c)

theorem nonzero (hb : 0 < size b) {t : ℝ} (ht : 0 < t) :
    (t:ℂ) • outer (direction b) ≠ 0 := by
  have q : direction b ≠ 0 := by
    have l := length b
    intro e
    rw [e, size, amp_zero, Complex.zero_re] at l
    linarith only [l,sq_pos_of_pos hb]
  have h : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  intro r
  exact (vecMulVec_eq_zero.mp ((smul_eq_zero.mp r).resolve_left h)).elim q
    (fun s => q (star_eq_zero.mp s))

theorem alternative_iff (M : Eight) :
    Alternative a b c M ↔
    0 < size b ∧ parallelTo a (direction b) ∧ parallelTo c (direction b) ∧
      ∃ t : ℝ, 0 < t ∧ 2*(high a c + t*(2*size b^2)) ≤ size b ∧
        M = outer (assemble8 a b c) + K ((t:ℂ) • outer (direction b)) := by
  constructor
  · rintro ⟨p,eq,nz⟩
    obtain ⟨D,e,_⟩ := (silent_iff _).mp eq
    have h : D ≠ 0 := by
      rintro rfl
      rw [show K 0 = 0 from map_zero invisibleMap] at e
      exact nz (sub_eq_zero.mp e)
    have w := sub_eq_iff_eq_add'.mp e
    rw [w] at p
    have hb := middle_nonzero p h
    obtain ⟨l,r⟩ := alignment p h
    obtain ⟨t,u⟩ := displacement p h
    have k : 0 < 2*size b^2 := by positivity
    refine ⟨hb,l,r,D.trace.re/(2*size b^2),div_pos t k,?_,?_⟩
    · rw [div_mul_cancel₀ _ k.ne']; exact u
    · exact w.trans (congrArg (fun N => outer (assemble8 a b c) + K N) (ray p h))
  · rintro ⟨hb,ha,hc,t,ht,cap,rfl⟩
    have e := add_sub_cancel_left (outer (assemble8 a b c)) (K ((t:ℂ) • outer (direction b)))
    refine ⟨sufficient hb ha hc ht cap, (silent_iff _).mpr
      ⟨_,e,fun _ h => determination.{0,0}.eightCurrent.injectiveK (h.symm.trans e)⟩,?_⟩
    intro z
    apply nonzero hb ht
    apply determination.{0,0}.eightCurrent.injectiveK
    rw [←e,z,sub_self,show K 0 = 0 from map_zero invisibleMap]

theorem exists_iff (norm : high a c + size b = 1) :
    (∃ M, Alternative a b c M) ↔
    high a c < 1/3 ∧ parallelTo a (direction b) ∧ parallelTo c (direction b) := by
  constructor
  · rintro ⟨M,h⟩
    obtain ⟨_,l,r,_⟩ := (alternative_iff M).mp h
    exact ⟨lt_of_not_ge fun k => h.2.2 (unique norm k h.1 h.2.1),l,r⟩
  · rintro ⟨h,l,r⟩
    have hb : 0 < size b := by linarith
    have k : 0 < 2*size b^2 := by positivity
    let t := ((size b)/2 - high a c)/(2*size b^2)
    refine ⟨_,(alternative_iff _).mpr ⟨hb,l,r,t,div_pos (by linarith) k,?_,rfl⟩⟩
    dsimp [t]
    rw [div_mul_cancel₀ _ k.ne']
    linarith

end
end Physics.CurrentPurity
