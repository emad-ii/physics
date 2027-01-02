module

public import Limits.Reflection.Forms

@[expose] public section

namespace SignedWords
open Physics.TwoClocks Physics.Rotation
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000

/-- Reflection in a neutral root preserves the list of weights. -/
theorem stable {r x : Weight} (hr : r ∈ neutral) (hx : x ∈ wordList) :
    mirror r x ∈ wordList := by
  obtain ⟨ar,pr⟩ := rdata hr
  obtain ⟨ax,px⟩ := xdata hx
  obtain ⟨⟨ur,vr⟩,nr⟩ := magnitude _ ar
  obtain ⟨⟨ux,vx⟩,nx⟩ := magnitude _ ax
  have norm : ∑ i, (mirror r x i)^2 = 8 := by
    have e (i : Fin 8) : mirror r x i ^ 2 = x i ^ 2 - (2*inner r x)*(r i * x i) +
        (inner r x)^2 * r i^2 := by unfold mirror; ring
    simp only [e, Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,nr,nx,dot ar ax]
    ring
  have member : Physics.TwoClocks.Lattice (mirror r x) := by
    constructor
    · intro i
      have a := ur i
      have b := ux i
      unfold mirror
      rcases short hr hx with e|e|e <;> rw [e] <;> omega
    · unfold mirror
      rw [Finset.sum_sub_distrib,← Finset.mul_sum]
      rcases short hr hx with e|e|e <;> rw [e] <;> omega
  refine List.mem_filter.mpr ⟨Physics.TwoClocks.covers member norm,decide_eq_true ?_⟩
  unfold joint at pr px ⊢
  unfold mirror
  have x5 := ux 5
  have x6 := ux 6
  have x7 := ux 7
  have r5 := ur 5
  have r6 := ur 6
  have r7 := ur 7
  rcases short hr hx with e|e|e <;> rw [e] <;> omega

theorem reverses {r x : Weight} (hr : r ∈ neutral) (hx : x ∈ wordList) :
    inner r (mirror r x) = -inner r x := by
  have a := (rdata hr).1
  have h := dot a (xdata (stable hr hx)).1
  have e (i : Fin 8) : r i * mirror r x i = r i * x i - inner r x * r i^2 := by
    unfold mirror
    ring
  simp only [e,Finset.sum_sub_distrib,← Finset.mul_sum,dot a (xdata hx).1,
    (magnitude _ a).2] at h
  omega

theorem reflection {r x : Weight} (hr : r ∈ neutral) (hx : x ∈ wordList) :
    mirror r (mirror r x) = x := by
  funext i
  change mirror r x i - inner r (mirror r x) * r i = x i
  rw [reverses hr hx]
  unfold mirror
  ring

theorem inner_zero {r x y z : Weight} (hr : r ∈ neutral) (hx : x ∈ wordList)
    (hy : y ∈ wordList) (hz : z ∈ wordList) (q : x + y + z = 0) :
    inner r x + inner r y + inner r z = 0 := by
  have a := (rdata hr).1
  have e : 4*(inner r x + inner r y + inner r z) = 0 := by
    rw [mul_add,mul_add,← dot a (xdata hx).1,← dot a (xdata hy).1,← dot a (xdata hz).1,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro i _
    have qi : x i + y i + z i = 0 := congrFun q i
    rw [← mul_add,← mul_add,qi,mul_zero]
  omega

theorem zero_transport {r x y z : Weight} (hr : r ∈ neutral) (hx : x ∈ wordList)
    (hy : y ∈ wordList) (hz : z ∈ wordList) (q : x + y + z = 0) :
    mirror r x + mirror r y + mirror r z = 0 := by
  funext i
  have qi : x i + y i + z i = 0 := congrFun q i
  change mirror r x i + mirror r y i + mirror r z i = 0
  unfold mirror
  linear_combination qi - r i * inner_zero hr hx hy hz q

theorem zero_iff {r x y z : Weight} (hr : r ∈ neutral) (hx : x ∈ wordList)
    (hy : y ∈ wordList) (hz : z ∈ wordList) :
    mirror r x + mirror r y + mirror r z = 0 ↔ x + y + z = 0 := by
  refine ⟨?_,zero_transport hr hx hy hz⟩
  intro e
  have h := zero_transport hr (stable hr hx) (stable hr hy) (stable hr hz) e
  rwa [reflection hr hx,reflection hr hy,reflection hr hz] at h

theorem transformed {r x y : Weight} (hr : r ∈ neutral) (hx : x ∈ wordList) :
    sign (mirror r x) (mirror r y) =
      sign x y - inner r x * sign r y + inner r y * sign r x := by
  have a := (rdata hr).1
  have e : sign (mirror r x) (mirror r y) =
      sign x y - inner r x * sign r y - inner r y * sign x r +
      (inner r x * inner r y) * sign r r := by
    unfold sign
    rw [shifted a,shifted a]
    simp [cocycle]
    ring
  rw [e,unit a,bilinear a (xdata hx).1]
  ring

theorem linear_sign {r x y z : Weight} (hx : x ∈ wordList) (hy : y ∈ wordList)
    (h : x+y+z=0) : sign r x + sign r y + sign r z = 0 := by
  have e := sum_coord (xdata hx).1 (xdata hy).1 h
  have q (u a b c : Weight) :
      cocycle u a + cocycle u b + cocycle u c = cocycle u (a+b+c) := by
    simp [cocycle]
    ring
  unfold sign
  rw [q,e]
  simp [cocycle]
end SignedWords
