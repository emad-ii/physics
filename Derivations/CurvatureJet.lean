module

public import Derivations.PatchConnection
import Batteries.Tactic.OpenPrivate
import all Derivations.PatchConnection

@[expose] public section

/-! Take the covariant derivative of curvature at an event where it is differentiable.
Differentiating the Ricci identity on the open domain gives its contraction. -/
open private Physics.PatchConnection.ofPatch from Derivations.PatchConnection

namespace Physics.CurvatureJet
noncomputable section
open Single FieldTheory.Cartan FieldTheory.Cartan.Contractions FieldTheory.Cartan.FieldVacuum
open TraceResponse (Algebraic Tensor)
open scoped Topology

def jet (E : Frame) (Γ : Connection) (x : Point) (e : Idx) : Curvature := fun a b i j =>
  along E e (fun y => curvature E Γ y a b i j) x -
  ∑ m, sign m * (Γ x e a m * curvature E Γ x m b i j +
    Γ x e b m * curvature E Γ x a m i j +
    Γ x e i m * curvature E Γ x a b m j +
    Γ x e j m * curvature E Γ x a b i m)

def adjust (R : Curvature) (G : Tensor) : Curvature := fun a b i j =>
  ∑ m, sign m * (G a m * R m b i j + G b m * R a m i j +
    G i m * R a b m j + G j m * R a b i m)

private theorem algebraic_adjust {R : Curvature} (r : Algebraic R) (G : Tensor) :
    Algebraic (adjust R G) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro a b i j
    unfold adjust
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro m _
    rw [r.1 m b,r.1 a m,r.1 a b m j,r.1 a b i m]
    ring
  · intro a b i j
    unfold adjust
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro m _
    rw [r.2.1 m b i j,r.2.1 a m i j,r.2.1 a b m j,r.2.1 a b i m]
    ring
  · intro a b i j
    unfold adjust
    apply Finset.sum_congr rfl
    intro m _
    rw [r.2.2.1 m b i j,r.2.2.1 a m i j,r.2.2.1 a b m j,r.2.2.1 a b i m]
    ring
  · intro a i j k
    unfold bianchiRow adjust
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro m _
    have c := r.2.2.2
    unfold bianchiRow at c
    linear_combination (sign m * G a m) * c m i j k + (sign m * G i m) * c a m j k +
      (sign m * G j m) * c a i m k + (sign m * G k m) * c a i j m

private theorem algebraic_sub {R S : Curvature} (r : Algebraic R) (s : Algebraic S) :
    Algebraic (R - S) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro a b i j
    simp only [Pi.sub_apply]
    rw [r.1 a b i j,s.1 a b i j]
    ring
  · intro a b i j
    simp only [Pi.sub_apply]
    rw [r.2.1 a b i j,s.2.1 a b i j]
    ring
  · intro a b i j
    simp only [Pi.sub_apply]
    rw [r.2.2.1 a b i j,s.2.2.1 a b i j]
  · intro a i j k
    have p := r.2.2.2 a i j k
    have q := s.2.2.2 a i j k
    simp only [bianchiRow,Pi.sub_apply] at p q ⊢
    linear_combination p - q

def raw (R : Point → Curvature) (x v : Point) : Curvature :=
  fun a b i j => fderiv ℝ (fun y => R y a b i j) x v

private theorem algebraic_raw {R : Point → Curvature} {x : Point} (v : Point)
    (h : ∀ᶠ y in 𝓝 x, Algebraic (R y))
    (d : ∀ a b i j, DifferentiableAt ℝ (fun y => R y a b i j) x) :
    Algebraic (raw R x v) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro a b i j
    have he : (fun y => R y a b i j) =ᶠ[𝓝 x] (fun y => -R y b a i j) :=
      h.mono fun y hy => hy.1 a b i j
    unfold raw
    rw [he.fderiv_eq,fderiv_fun_neg]
    rfl
  · intro a b i j
    have he : (fun y => R y a b i j) =ᶠ[𝓝 x] (fun y => -R y a b j i) :=
      h.mono fun y hy => hy.2.1 a b i j
    unfold raw
    rw [he.fderiv_eq,fderiv_fun_neg]
    rfl
  · intro a b i j
    have he : (fun y => R y a b i j) =ᶠ[𝓝 x] (fun y => R y i j a b) :=
      h.mono fun y hy => hy.2.2.1 a b i j
    unfold raw
    rw [he.fderiv_eq]
  · intro a i j k
    have he : (fun y => R y a i j k + R y a j k i + R y a k i j) =ᶠ[𝓝 x] (fun _ => 0) :=
      h.mono fun y hy => hy.2.2.2 a i j k
    have p := he.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_fun_add (f := fun y => R y a i j k + R y a j k i) ((d a i j k).add (d a j k i)) (d a k i j),
      fderiv_fun_add (d a i j k) (d a j k i),fderiv_fun_const] at p
    exact congrArg (fun L : Point →L[ℝ] ℝ => L v) p

private theorem ricci_raw {R : Point → Curvature} {x : Point} (v : Point)
    (d : ∀ a b i j, DifferentiableAt ℝ (fun y => R y a b i j) x) (a b : Idx) :
    curvatureRicci (raw R x v) a b = fderiv ℝ (fun y => curvatureRicci (R y) a b) x v := by
  unfold curvatureRicci raw
  rw [fderiv_fun_sum (A := fun i y => FieldTheory.Cartan.lorentzSign i * R y i a i b)
    (fun i _ => (d i a i b).const_mul _),sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [fderiv_const_mul (d i a i b)]
  rfl

private theorem ricci_adjust (R : Curvature) {G : Tensor} (sk : ∀ i j, G i j = -G j i)
    (a b : Idx) :
    curvatureRicci (adjust R G) a b =
    ∑ m, sign m * (G a m * curvatureRicci R m b + G b m * curvatureRicci R a m) := by
  let L (s m : Idx) := sign s * sign m * G s m * R m a s b
  let P (s m : Idx) := sign m * (G a m * (sign s * R s m s b) + G b m * (sign s * R s a s m))
  calc
    _ = ∑ s, ∑ m, (L s m - L m s + P s m) := by
      unfold curvatureRicci adjust
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _
      unfold L P
      change sign s * _ = _
      rw [sk m s]
      ring
    _ = ∑ s, ∑ m, P s m := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [Finset.sum_comm (f := L), sub_self,zero_add]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro m _
      unfold curvatureRicci P
      simp only [← Finset.mul_sum,Finset.sum_add_distrib]
      rfl

private theorem lorentz (m i : Idx) :
    sign m * lorentzMetric m i = if m = i then 1 else 0 := by
  unfold lorentzMetric sign FieldTheory.Cartan.lorentzSign
  split_ifs <;> norm_num

private theorem stationary (k : ℝ) {G : Tensor} (sk : ∀ i j, G i j = -G j i) (a b : Idx) :
    (∑ m, sign m * (G a m * (k * lorentzMetric m b) + G b m * (k * lorentzMetric a m))) = 0 := by
  have sym (m : Idx) : lorentzMetric a m = lorentzMetric m a := by
    by_cases t : a = m
    · rw [t]
    simp [lorentzMetric,t,Ne.symm t]
  have aux (m i : Idx) (c : ℝ) :
      sign m * (c * (k * lorentzMetric m i)) = c * k * (if m = i then 1 else 0) := by
    rw [← lorentz]
    ring
  simp only [sym,mul_add,Finset.sum_add_distrib,aux,mul_ite,mul_one,mul_zero]
  simp [sk a b]

/-- For a local solution of Einstein’s vacuum equations, each covariant derivative of curvature has
the algebraic curvature symmetries and zero Ricci contraction wherever the derivative exists. -/
theorem fromRun {z : AllScales} (geo : GeometryFacts z) {H : ℝ} {v : Patch}
    (hv : v ∈ (z.1 H).patches) {x : Point} (hx : x ∈ v.U)
    (d : ∀ a b i j, DifferentiableAt ℝ (fun y => curvature v.E v.Γ y a b i j) x)
    (e : Idx) : Algebraic (jet v.E v.Γ x e) ∧ ∀ a b, curvatureRicci (jet v.E v.Γ x e) a b = 0 := by
  have g := ((geo.fields H v).mp hv).choose
  have alg : ∀ᶠ y in 𝓝 x, Algebraic (curvature v.E v.Γ y) :=
    Filter.mem_of_superset (g.1.mem_nhds hx) (fun _ hy =>
      Physics.PatchConnection.ofPatch g (geo.connection H v hv) hy)
  have sk : ∀ i j, v.Γ x e i j = -v.Γ x e j i := g.2.2.1 x hx e
  have form : jet v.E v.Γ x e = raw (curvature v.E v.Γ) x (axis v.E e x) -
      adjust (curvature v.E v.Γ x) (v.Γ x e) := rfl
  rw [form]
  refine ⟨algebraic_sub (algebraic_raw _ alg d) (algebraic_adjust alg.self_of_nhds _),?_⟩
  intro a b
  have sub (R S : Curvature) : curvatureRicci (R-S) a b =
      curvatureRicci R a b - curvatureRicci S a b := by
    simp only [curvatureRicci,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
  have t : (fun y => curvatureRicci (curvature v.E v.Γ y) a b) =ᶠ[𝓝 x]
      (fun _ => 3 * H^2 * lorentzMetric a b) :=
    Filter.mem_of_superset (g.1.mem_nhds hx) (fun y hy => geo.ricci H v hv y hy a b)
  rw [sub,ricci_raw _ d,t.fderiv_eq,fderiv_fun_const,ricci_adjust _ sk]
  simp only [geo.ricci H v hv x hx,stationary _ sk,sub_zero]
  rfl

end
end Physics.CurvatureJet
