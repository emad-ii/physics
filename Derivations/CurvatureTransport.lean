module

public import Derivations.PatchConnection

@[expose] public section

/-!
First derivatives of curvature in a Lorentz frame. All identities in the
first part keep the differential Bianchi residual explicit. The second part
computes the principal symbol of the homogeneous identities. No assertion
of existence of derivatives, integrability of a jet or finite wave ansatz
is needed for a symbol calculation.
-/

namespace Physics.CurvatureTransport
noncomputable section
open FieldTheory.Cartan FieldTheory.Cartan.Contractions
open TraceResponse (Algebraic Tensor)

/-- Differential Bianchi residual, in the order used by PatchConnection.no_source. -/
def defect (N : Idx → Curvature) (e i j a b : Idx) :=
  N e a b i j + N i a b j e + N j a b e i

/-- The two spatial derivative terms when i and j are both spatial. -/
def curl (N : Idx → Curvature) (a b i j : Idx) :=
  -N i a b j 0 - N j a b 0 i

theorem spatial (N : Idx → Curvature) (a b i j : Idx) :
    N 0 a b i j = curl N a b i j + defect N 0 i j a b := by
  unfold curl defect
  ring

/-- After pair exchange the only missing rates have a time index on each
pair. The six spatial Ricci rates recover them. -/
theorem electric (N : Idx → Curvature) (i j : Idx) :
    N 0 0 i 0 j = (∑ s : Fin 3, (curl N s.succ i s.succ j +
      defect N 0 s.succ j s.succ i)) - curvatureRicci (N 0) i j := by
  simp only [← spatial,curvatureRicci,Fin.sum_univ_succ]
  norm_num [FieldTheory.Cartan.lorentzSign]

/-- A vacuum jet with vanishing Bianchi residual needs only the spatial
derivatives. Both right sides are explicit for i,j ≠ 0. -/
theorem vacuum (N : Idx → Curvature) (cyclic : ∀ e i j a b, defect N e i j a b = 0)
    (rates : ∀ i j : Idx, i ≠ 0 → j ≠ 0 → curvatureRicci (N 0) i j = 0)
    (i j : Idx) (hi : i ≠ 0) (hj : j ≠ 0) :
    (∀ a b, N 0 a b i j = curl N a b i j) ∧
      N 0 0 i 0 j = ∑ s : Fin 3, curl N s.succ i s.succ j := by
  exact ⟨fun a b => by rw [spatial N,cyclic,add_zero], by
    rw [electric N,rates i j hi hj]
    simp only [cyclic,add_zero,sub_zero]⟩

/-- Given the three spatial derivatives, only the temporal cyclic residual
and the spatial components of the Ricci rate enter. Pair exchange plus the
two skews suffice for uniqueness. -/
theorem unique {N M : Idx → Curvature} (hn : Algebraic (N 0)) (hm : Algebraic (M 0))
    (space : ∀ i : Idx, i ≠ 0 → N i = M i)
    (cyc : ∀ i j : Idx, i ≠ 0 → j ≠ 0 → ∀ a b, defect N 0 i j a b = defect M 0 i j a b)
    (ric : ∀ i j : Idx, i ≠ 0 → j ≠ 0 → curvatureRicci (N 0) i j = curvatureRicci (M 0) i j) :
    N 0 = M 0 := by
  have sp (i j : Idx) (hi : i ≠ 0) (hj : j ≠ 0) (a b : Idx) : N 0 a b i j = M 0 a b i j := by
    rw [spatial N,spatial M,cyc i j hi hj]
    unfold curl
    rw [space i hi,space j hj]
  have el (i j : Idx) (hi : i ≠ 0) (hj : j ≠ 0) : N 0 0 i 0 j = M 0 0 i 0 j := by
    rw [electric N,electric M,ric i j hi hj]
    congr 1
    apply Finset.sum_congr rfl
    intro s _
    rw [← spatial,← spatial]
    exact sp s.succ j (Fin.succ_ne_zero s) hj _ _
  have eq (a b j : Idx) (hj : j ≠ 0) : N 0 a b 0 j = M 0 a b 0 j := by
    by_cases ha : a = 0
    · subst a
      by_cases hb : b = 0
      · subst b; linarith [hn.1 0 0 0 j,hm.1 0 0 0 j]
      exact el b j hb hj
    by_cases hb : b = 0
    · subst b; rw [hn.1,hm.1,el a j ha hj]
    rw [hn.2.2.1,hm.2.2.1,sp a b ha hb]
  funext a b i j
  by_cases hi : i = 0
  · subst i
    by_cases hj : j = 0
    · subst j; linarith [hn.2.1 a b 0 0,hm.2.1 a b 0 0]
    exact eq a b j hj
  by_cases hj : j = 0
  · subst j; rw [hn.2.1,hm.2.1,eq a b i hi]
  exact sp i j hi hj a b

/-- Principal symbol of constant Ricci and differential Bianchi.
Replace ∇_e R by w_e K, retaining all algebraic symmetries. -/
def Mode (w : Idx → ℝ) (K : Curvature) : Prop :=
  Algebraic K ∧ (∀ i j, curvatureRicci K i j = 0) ∧
  ∀ e i j a b, w e * K a b i j + w i * K a b j e + w j * K a b e i = 0

def normSq (w : Idx → ℝ) : ℝ := ∑ e, sign e * w e * w e

theorem transverse {w : Idx → ℝ} {K : Curvature} (h : Mode w K) (a b j : Idx) :
    ∑ e, sign e * (w e * K a b e j) = 0 := by
  apply PatchConnection.no_source (fun e a b i j => w e * K a b i j) _ _ h.2.2 _ a b j
  · intro e a b i j
    simp only [h.1.2.1 a b i j,mul_neg]
  · intro e a b i j
    rw [h.1.2.2.1 a b i j]
  · intro e a b
    have s := h.2.1 a b
    unfold curvatureRicci at *
    simp only [mul_left_comm (FieldTheory.Cartan.lorentzSign _) (w e),← Finset.mul_sum,s,mul_zero]

/-- The characteristic covector is null, derived from the two contractions.
This concerns the principal symbol, with no postulated wave equation. -/
theorem cone {w : Idx → ℝ} {K : Curvature} (h : Mode w K) (hk : K ≠ 0) :
    normSq w = 0 := by
  by_contra hn
  apply hk
  funext a b i j
  change K a b i j = 0
  apply (mul_eq_zero.mp (show normSq w * K a b i j = 0 from ?_)).resolve_left hn
  calc
    _ = w i * (∑ e, sign e * (w e * K a b e j)) -
          w j * (∑ e, sign e * (w e * K a b e i)) := by
      rw [normSq,Finset.sum_mul,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro e _
      have d := h.2.2 e i j a b
      rw [h.1.2.1 a b j e] at d
      linear_combination (sign e * w e) * d
    _ = 0 := by rw [transverse h,transverse h]; ring

/-- Construct the curvature symbol from a symmetric amplitude. -/
def polar (w : Idx → ℝ) (A : Tensor) : Curvature := fun a b i j =>
  w i * (w a * A b j - w b * A a j) - w j * (w a * A b i - w b * A a i)

/-- Every characteristic curvature is reconstructed by its electric part.
The identity is homogeneous, so no choice of normalization is necessary. -/
theorem recover {w : Idx → ℝ} {K : Curvature} (h : Mode w K) (a b i j : Idx) :
    (w 0)^2 * K a b i j = polar w (fun i j => K 0 i 0 j) a b i j := by
  have g (a b i j : Idx) : w 0 * K a b i j = w i * K a b 0 j - w j * K a b 0 i := by
    have d := h.2.2 0 i j a b
    rw [h.1.2.1 a b j 0] at d
    linear_combination d
  have t (k : Idx) : w 0 * K a b 0 k = w a * K 0 b 0 k - w b * K 0 a 0 k := by
    rw [h.1.2.2.1 a b 0 k,g,h.1.2.2.1 0 k 0 b,h.1.2.2.1 0 k 0 a]
  unfold polar
  linear_combination w 0 * g a b i j + w i * t j - w j * t i

/-- The four-dimensional notation includes the zero temporal row. -/
def Screen (w : Idx → ℝ) (A : Tensor) : Prop :=
  (∀ i j, A i j = A j i) ∧ (∀ j, A 0 j = 0) ∧
  TraceResponse.tr A = 0 ∧ ∀ j, (∑ e, sign e * (w e * A e j)) = 0

theorem screen {w : Idx → ℝ} {K : Curvature} (h : Mode w K) :
    Screen w (fun i j => K 0 i 0 j) := by
  refine ⟨fun i j => h.1.2.2.1 0 i 0 j,?_,?_,?_⟩
  · intro j
    exact by linarith [h.1.1 0 0 0 j]
  · have flip (e : Idx) : K 0 e 0 e = K e 0 e 0 := by
      rw [h.1.1 0 e,h.1.2.1 e 0 0 e,neg_neg]
    unfold TraceResponse.tr
    simp only [flip]
    exact h.2.1 0 0
  · intro j
    have flip (e : Idx) : K 0 e 0 j = - K 0 j e 0 := by
      rw [h.1.2.2.1 0 e 0 j,h.1.2.1 0 j 0 e]
    simp only [flip,mul_neg,Finset.sum_neg_distrib,transverse h,neg_zero]

theorem polarRicci {w : Idx → ℝ} {A : Tensor} (ha : Screen w A) (a b : Idx) :
    curvatureRicci (polar w A) a b = normSq w * A a b := by
  calc
    _ = normSq w * A a b - w a * (∑ e, sign e * (w e * A e b)) -
        w b * (∑ e, sign e * (w e * A e a)) + w a * w b * TraceResponse.tr A := by
      unfold curvatureRicci normSq TraceResponse.tr
      simp only [Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro e _
      unfold polar
      change sign e * _ = _
      rw [ha.1 a e]
      ring
    _ = _ := by rw [ha.2.2.2 b,ha.2.2.2 a,ha.2.2.1]; ring

theorem realize {w : Idx → ℝ} {A : Tensor} (hw : normSq w = 0) (ha : Screen w A) :
    Mode w (polar w A) := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_⟩
  · intro a b i j
    unfold polar
    ring
  · intro a b i j
    unfold polar
    ring
  · intro a b i j
    unfold polar
    rw [ha.1 j b,ha.1 i b,ha.1 i a,ha.1 j a]
    ring
  · intro a i j k
    unfold bianchiRow polar
    rw [ha.1 j i,ha.1 k i,ha.1 k j]
    ring
  · intro i j
    rw [polarRicci ha,hw,zero_mul]
  · intro e i j a b
    unfold polar
    ring

/-- On the null cone with w₀=1 the two constructions are inverses. -/
theorem inverse {w : Idx → ℝ} {A : Tensor} (hw : w 0 = 1) (ha : Screen w A) (i j : Idx) :
    polar w A 0 i 0 j = A i j := by
  simp only [polar,hw,ha.2.1,ha.1 i 0]
  ring

theorem classify {w : Idx → ℝ} (hw : normSq w = 0) (h0 : w 0 = 1) (K : Curvature) :
    Mode w K ↔ ∃ A, Screen w A ∧ K = polar w A := by
  constructor
  · intro h
    refine ⟨_,screen h,?_⟩
    funext a b i j
    simpa only [h0,one_pow,one_mul] using recover h a b i j
  · rintro ⟨A,hA,rfl⟩
    exact realize hw hA

open scoped Matrix
def axis (v : ℝ) : Idx → ℝ := ![1,0,0,v]
def amplitudes (p q : ℝ) : Tensor :=
  ![![0,0,0,0],![0,p,q,0],![0,q,-p,0],![0,0,0,0]]

private theorem axisScreen (v p q : ℝ) : Screen (axis v) (amplitudes p q) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> rfl
  · intro j; fin_cases j <;> rfl
  · norm_num [TraceResponse.tr,Fin.sum_univ_four,sign,amplitudes]
  · intro j
    fin_cases j <;> norm_num [Fin.sum_univ_four,sign,amplitudes,axis]

/-- For the two null signs along a spatial axis, every mode and only such
a mode is accounted for by two freely specified real numbers. -/
theorem two {v : ℝ} (hv : v^2 = 1) (K : Curvature) :
    Mode (axis v) K ↔ K = polar (axis v) (amplitudes (K 0 1 0 1) (K 0 1 0 2)) := by
  have h : normSq (axis v) = 0 := by
    norm_num [normSq,Fin.sum_univ_four,axis,sign]
    linear_combination hv
  constructor
  · intro m
    obtain ⟨A,s,rfl⟩ := (classify h rfl K).mp m
    have zv : v ≠ 0 := by intro z; rw [z] at hv; norm_num at hv
    have last (j : Idx) : A 3 j = 0 := by
      have t := s.2.2.2 j
      norm_num [Fin.sum_univ_four,sign,axis,s.2.1] at t
      exact t.resolve_left zv
    have first (i : Idx) : A i 0 = 0 := by rw [s.1,s.2.1]
    have right (i : Idx) : A i 3 = 0 := by rw [s.1,last]
    have diag : A 2 2 = -A 1 1 := by
      have t := s.2.2.1
      norm_num [TraceResponse.tr,Fin.sum_univ_four,sign,s.2.1,last] at t
      linarith
    rw [inverse rfl s,inverse rfl s]
    congr 1
    funext i j
    fin_cases i <;> fin_cases j <;> simp [amplitudes,first,right,last,s.2.1,diag,s.1 2 1]
  · intro e
    exact (classify h rfl K).mpr ⟨_,axisScreen v _ _,e⟩

theorem free {v : ℝ} (hv : v^2 = 1) (p q : ℝ) :
    let K := polar (axis v) (amplitudes p q)
    Mode (axis v) K ∧ K 0 1 0 1 = p ∧ K 0 1 0 2 = q := by
  have h : normSq (axis v) = 0 := by
    norm_num [normSq,Fin.sum_univ_four,axis,sign]
    linear_combination hv
  exact ⟨realize h (axisScreen v p q),inverse rfl (axisScreen v p q) 1 1,
    inverse rfl (axisScreen v p q) 1 2⟩

end
end Physics.CurvatureTransport
