module

public import Derivations.Gravity
import Batteries.Tactic.OpenPrivate
import all Physics.Cartan.Restrictions

@[expose] public section

/-! A pointwise section of the Einstein contraction. The construction adds algebraic
curvature tensors before taking the final trace. It concerns curvature at one
point, independently of the problem of integrating it to a connection or metric. -/

namespace Physics.TraceResponse
noncomputable section
open FieldTheory.Cartan FieldTheory.Cartan.Contractions
open FieldTheory.Cartan.FieldVacuum (curvature Point)
open Single (Patch)
set_option maxHeartbeats 800000

abbrev Tensor := Idx → Idx → ℝ
def tr (S : Tensor) := ∑ i, sign i * S i i
def Stress (S : Tensor) : Prop := (∀ i j, S i j = S j i) ∧ tr S = 0

def Algebraic (K : Curvature) : Prop :=
  SkewLeft K ∧ SkewRight K ∧ (∀ a b i j, K a b i j = K i j a b) ∧
  ∀ a i j k, bianchiRow K a i j k = 0

/-- Half the Kulkarni–Nomizu product of the determined metric with S. -/
def lift (S : Tensor) : Curvature := fun a b i j =>
  (lorentzMetric a i * S b j - lorentzMetric a j * S b i +
   lorentzMetric b j * S a i - lorentzMetric b i * S a j) / 2

def reverseTrace (S : Tensor) : Tensor :=
  fun i j => S i j - tr S / 2 * lorentzMetric i j

/-- Both indices down, with the same cosmological term as the local geometry. -/
def response (H : ℝ) (R : Curvature) : Tensor := fun i j =>
  reverseTrace (curvatureRicci R) i j + 3 * H^2 * lorentzMetric i j

private theorem sym (i j : Idx) : lorentzMetric i j = lorentzMetric j i := by
  by_cases e : i = j
  · rw [e]
  simp [lorentzMetric,e,Ne.symm e]

theorem algebraic {S : Tensor} (h : ∀ i j, S i j = S j i) : Algebraic (lift S) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro a b i j
    unfold lift
    ring
  · intro a b i j
    unfold lift
    ring
  · intro a b i j
    unfold lift
    rw [sym i a,sym i b,sym j b,sym j a,h j b,h j a,h i a,h i b]
    ring
  intro a i j k
  unfold bianchiRow lift
  rw [h i k,h j i,h k j,sym i k,sym j i,sym k j]
  ring

theorem ricci (S : Tensor) (a b : Idx) :
    curvatureRicci (lift S) a b = S a b + tr S / 2 * lorentzMetric a b := by
  fin_cases a <;> fin_cases b <;>
    norm_num [curvatureRicci,lift,tr,Fin.sum_univ_four,sign,lorentzMetric,
      FieldTheory.Cartan.lorentzSign] <;> ring

theorem rightInverse {S : Tensor} (h : Stress S) : curvatureRicci (lift S) = S := by
  funext i j
  simp [ricci,h.2]

private theorem shift (S : Tensor) (k : ℝ) :
    tr (fun i j => S i j - k * lorentzMetric i j) = tr S - 4*k := by
  norm_num [tr,Fin.sum_univ_four,sign,lorentzMetric,FieldTheory.Cartan.lorentzSign]
  ring

theorem involution : Function.Involutive reverseTrace := by
  intro S
  funext i j
  unfold reverseTrace
  rw [shift]
  ring

theorem same (H : ℝ) (K L : Curvature) :
    response H K = response H L ↔ curvatureRicci (K-L) = 0 := by
  have sub : curvatureRicci (K-L) = curvatureRicci K - curvatureRicci L := by
    funext i j
    simp only [curvatureRicci,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
  rw [sub,sub_eq_zero]
  conv_rhs => rw [← involution.injective.eq_iff]
  simp only [response,funext_iff,add_left_inj]

private theorem plus (K L : Curvature) :
    curvatureRicci (K+L) = curvatureRicci K + curvatureRicci L := by
  funext i j
  simp only [curvatureRicci,Pi.add_apply,mul_add,Finset.sum_add_distrib]

/-- The correction has the given linear response about any background. -/
theorem increment (H : ℝ) (R K : Curvature) :
    response H (R+K) = response H R + reverseTrace (curvatureRicci K) := by
  have add (S T : Tensor) : tr (S+T) = tr S + tr T := by
    simp only [tr,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  funext i j
  simp only [response,plus,reverseTrace,add,Pi.add_apply]
  ring

theorem vacuum {z : AllScales} (geo : GeometryFacts z) {H : ℝ}
    {v : Patch} (hv : v ∈ (z.1 H).patches) {x : Point} (hx : x ∈ v.U) :
    response H (curvature v.E v.Γ x) = 0 := by
  have t : tr (curvatureRicci (curvature v.E v.Γ x)) = 12*H^2 := geo.scalar H v hv x hx
  funext i j
  rw [response,reverseTrace,t,geo.ricci H v hv x hx]
  simp only [Pi.zero_apply]
  ring

theorem onPatch {z : AllScales} (geo : GeometryFacts z) {H : ℝ}
    {v : Patch} (hv : v ∈ (z.1 H).patches) {x : Point} (hx : x ∈ v.U)
    {S : Tensor} (h : Stress S) :
    Algebraic (lift S) ∧ curvatureRicci (lift S) = S ∧
    response H (curvature v.E v.Γ x + lift S) = S ∧
    ∀ K : Curvature, response H (curvature v.E v.Γ x + K) = S ↔
      curvatureRicci (K - lift S) = 0 := by
  have e : response H (curvature v.E v.Γ x + lift S) = S := by
    rw [increment,vacuum geo hv hx,zero_add,rightInverse h]
    funext i j
    simp [reverseTrace,h.2]
  refine ⟨algebraic h.1,rightInverse h,e,fun K => ?_⟩
  exact (iff_of_eq (congrArg (response H (curvature v.E v.Γ x + K) = ·) e.symm)).trans
    (by rw [same,add_sub_add_left_eq_sub])

/-- For a symmetric trace-free S, the coframe volume `qVolume` of the lift of S is twice S with its
first index raised. -/
theorem coframe {S : Tensor} (h : Stress S) (i j : Idx) :
    qVolume (lift S) i j = 2 * sign i * S i j := by
  obtain ⟨l,r,_⟩ := algebraic h.1
  rw [q_is_trace_reversal _ l r,traceReverse]
  simp only [mixedRicci,rightInverse h]
  rw [show ∑ b, sign b * S b b = 0 from h.2,ite_self]
  ring

/-- A nonzero trace changes the tensor to be lifted. In four dimensions
the correction is one third of the trace times the metric. -/
def adjust (T : Tensor) : Tensor :=
  fun i j => T i j - tr T / 3 * lorentzMetric i j

theorem general (H : ℝ) (R : Curvature) {T : Tensor} (h : ∀ i j, T i j = T j i) :
    Algebraic (lift (adjust T)) ∧
    response H (R + lift (adjust T)) = response H R + T := by
  refine ⟨algebraic (fun i j => by rw [adjust,adjust,h i j,sym i j]),?_⟩
  have e : curvatureRicci (lift (adjust T)) = reverseTrace T := by
    funext i j
    rw [ricci]
    unfold adjust reverseTrace
    rw [shift]
    ring
  rw [increment,e,involution T]

private theorem exchange {K : Curvature} (l : SkewLeft K) (r : SkewRight K)
    (c : ∀ a i j k, bianchiRow K a i j k = 0) : Algebraic K := by
  refine ⟨l,r,?_,c⟩
  intro a b i j
  have p := c a b i j
  have q := c b a i j
  have u := c i j a b
  have v := c j i a b
  unfold bianchiRow at p q u v
  rw [l b a i j,r b i j a,l b j a i] at q
  rw [l i a b j,r a i b j,l i b j a,r b i j a] at u
  rw [l j i a b,l j a b i,r j b i a] at v
  linear_combination (p-q-u+v)/2

open private FieldTheory.Cartan.RawVacuum.shifted_skew_left FieldTheory.Cartan.RawVacuum.shifted_skew_right from Physics.Cartan.Restrictions

/-- The lost component occurs at a point of a local solution in the table at every scale, even after
imposing the connection and Bianchi conditions. -/
theorem nonzero_kernel {z : AllScales} (geo : GeometryFacts z) (H : ℝ) :
    ∃ v ∈ (z.1 H).patches, ∃ x ∈ v.U,
      let W := FieldVacuum.shifted v.E v.Γ x H
      Algebraic W ∧ W ≠ 0 ∧ curvatureRicci W = 0 := by
  obtain ⟨v,hv,ne⟩ := geo.curved H
  obtain ⟨⟨op,⟨x,hx⟩,lg,frame,dual⟩,_⟩ := (geo.fields H v).mp hv
  refine ⟨v,hv,x,hx,?_,?_,?_⟩
  · exact exchange (FieldTheory.Cartan.RawVacuum.shifted_skew_left v.E v.Γ op lg hx H)
      (FieldTheory.Cartan.RawVacuum.shifted_skew_right v.E v.Γ x H)
      (FieldVacuum.shifted_bianchi v.E v.Γ op (geo.connection H v hv) hx
        (frame x hx) (dual x hx) (H^2))
  · exact sub_ne_zero.mpr (ne x hx)
  · funext i j
    have t := geo.ricci H v hv x hx i j
    rw [← FieldTheory.Cartan.Contractions.constantRicci] at t
    simp only [FieldVacuum.shifted,curvatureRicci,mul_sub,Finset.sum_sub_distrib,Pi.zero_apply]
    exact sub_eq_zero.mpr t

end
end Physics.TraceResponse
