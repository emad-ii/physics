module

public import Physics.Cascade.Equations

@[expose] public section

open FieldTheory.Cartan Single.Dimension
open scoped ContDiff
noncomputable section
namespace Physics.Uniform

variable {n : ℕ}

structure Patch (n : ℕ) where
  E : Pt n → (Pt n ≃L[ℝ] Pt n)
  Γ : Pt n → Tor n
  U : Set (Pt n)
def ax (E : Pt n → (Pt n ≃L[ℝ] Pt n)) (i : Fin (n+1)) (x : Pt n) : Pt n := E x (Pi.single i 1)
def along (E : Pt n → (Pt n ≃L[ℝ] Pt n)) (i : Fin (n+1)) (f : Pt n → ℝ) (x : Pt n) : ℝ :=
  fderiv ℝ f x (ax E i x)
def bracket (E : Pt n → (Pt n ≃L[ℝ] Pt n)) (x : Pt n) (i j a : Fin (n+1)) : ℝ :=
  sg a * ((E x).symm (fderiv ℝ (ax E j) x (ax E i x) - fderiv ℝ (ax E i) x (ax E j x))) a
def torsion (v : Patch n) (x : Pt n) : Tor n := fun a i j =>
  sg a * ((v.Γ x i j a - v.Γ x j i a) - bracket v.E x i j a)
def curvature (v : Patch n) (x : Pt n) : Cur n := fun a b i j =>
  along v.E i (fun y => v.Γ y j b a) x - along v.E j (fun y => v.Γ y i b a) x +
  ∑ k, sg k * (v.Γ x j b k * v.Γ x i k a - v.Γ x i b k * v.Γ x j k a - bracket v.E x i j k * v.Γ x k b a)
def regular (v : Patch n) : Prop :=
  IsOpen v.U ∧ v.U.Nonempty ∧ (∀ x ∈ v.U, ∀ i j k, v.Γ x i j k = -v.Γ x i k j) ∧
  (∀ x ∈ v.U, ∀ i, ContDiffAt ℝ 2 (ax v.E i) x) ∧
  (∀ x ∈ v.U, DifferentiableAt ℝ (fun y => (v.E y).symm.toContinuousLinearMap) x)

def compare (n : ℕ) (C : Biv n × Vec n → Prop) : Comparison where
  Response := Biv n × Vec n
  Field := {v : Patch n // regular v}
  admissible := C
  vacuum := fun r v => ∀ x ∈ v.val.U, ∀ e,
    (∀ a b, r.1 a b (datum (torsion v.val x) (curvature v.val x) e) = 0) ∧
    ∀ a, r.2 a (datum (torsion v.val x) (curvature v.val x) e) = 0
  curved := fun v => ∃ x ∈ v.val.U, ∀ c, curvature v.val x ≠ const c

def uniform (n : ℕ) (H : ℝ) : Comparison := compare n fun r => Admissible H r.1 r.2

open Physics.RealContinuation FieldTheory.Cartan.RawRestrictions FieldTheory.Cartan.FourDimensions
def patchEquiv : Patch 3 ≃ Single.Patch := ⟨fun v => ⟨v.E,v.Γ,v.U⟩, fun v => ⟨v.E,v.Γ,v.U⟩, fun _ => rfl, fun _ => rfl⟩

theorem bracket_skew (E : Pt n → (Pt n ≃L[ℝ] Pt n)) (x i j a) : bracket E x i j a = -bracket E x j i a := by
  simp only [bracket, map_sub, Pi.sub_apply]; ring
theorem torsion_skew (v : Patch n) (x) : ∀ a i j, torsion v x a i j = -torsion v x a j i := by
  intro a i j; simp only [torsion]; rw [bracket_skew v.E x i j a]; ring
theorem curvature_right (v : Patch n) (x) : ∀ a b i j, curvature v x a b i j = -curvature v x a b j i := by
  intro a b i j
  unfold curvature
  simp_rw [bracket_skew v.E x j i]
  rw [neg_add, ← Finset.sum_neg_distrib]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun k _ => by ring

theorem vacuumAtFour (H : ℝ) (C) (r : Biv 3 × Vec 3) (hr : Admissible H r.1 r.2) (v : (compare 3 C).Field) :
    (compare 3 C).vacuum r v ↔ (fourDimensional H).vacuum r ⟨patchEquiv v.val,v.property⟩ := by
  refine forall_congr' fun x => forall_congr' fun _ => ?_
  have ts := torsion_skew v.val x
  have rs := curvature_right v.val x
  change _ ↔ originalVolumes r.1 r.2 (torsion v.val x) (curvature v.val x) = 0
  rw [Prod.ext_iff]
  constructor
  · intro h
    refine ⟨?_,?_⟩ <;> funext s a
    · funext b
      obtain ⟨A,hA⟩ := read (hr.bivector_natural a b) _ _ ts rs
      exact (volumes _ A hA).mpr (fun e => (h e).1 a b) s
    · obtain ⟨A,hA⟩ := read (hr.vector_natural a) _ _ ts rs
      exact (volumes _ A hA).mpr (fun e => (h e).2 a) s
  · rintro ⟨h,k⟩ e
    refine ⟨fun a b => ?_, fun a => ?_⟩
    · obtain ⟨A,hA⟩ := read (hr.bivector_natural a b) _ _ ts rs
      exact (volumes _ A hA).mp (fun s => congrFun (congrFun (congrFun h s) a) b) e
    · obtain ⟨A,hA⟩ := read (hr.vector_natural a) _ _ ts rs
      exact (volumes _ A hA).mp (fun s => congrFun (congrFun k s) a) e

theorem vacuumFour (H : ℝ) (C) (r : Biv 3 × Vec 3) (hr : Admissible H r.1 r.2) (v : (compare 3 C).Field) :
    (compare 3 C).vacuum r v ↔ Single.einstein Single.ground (-(H^2)) (patchEquiv v.val) :=
  (vacuumAtFour H C r hr v).trans
    (fourEquation H r ((Physics.Axes.matched H _ _).mpr ((atFour H _ _).mp hr)) ⟨patchEquiv v.val,v.property⟩)

theorem four_pass (H : ℝ) (C : Biv 3 × Vec 3 → Prop) (live : ∃ r, C r)
    (sub : ∀ r, C r → Admissible H r.1 r.2) : Pass (compare 3 C) := by
  obtain ⟨⟨r,hr⟩,_,v,⟨x,hx,no⟩,ok⟩ := (dimensionCriterion H 2).mpr rfl
  have e := (fourEquation H r hr v).mp (ok r hr)
  refine ⟨live,fun a b ha hb f => (vacuumFour H C a (sub a ha) f).trans (vacuumFour H C b (sub b hb) f).symm,
    ⟨patchEquiv.symm v.val,v.property⟩,⟨x,hx,fun c q => no c ?_⟩,
    fun W h => (vacuumFour H C W (sub W h) _).mpr e⟩
  rw [← FieldVacuum.curvature_congr v.val.E e.1.1 e.2.1 hx]; exact q

theorem uniform_four (H : ℝ) (r : Biv 3 × Vec 3) (v : (uniform 3 H).Field) :
    ((uniform 3 H).admissible r ↔ (fourDimensional H).admissible r) ∧
    ((uniform 3 H).admissible r → ((uniform 3 H).vacuum r v ↔
      (fourDimensional H).vacuum r ⟨patchEquiv v.val,v.property⟩)) ∧
    ((uniform 3 H).admissible r → (uniform 3 H).vacuum r v → ((uniform 3 H).curved v ↔
      (fourDimensional H).curved ⟨patchEquiv v.val,v.property⟩)) := by
  have e : (uniform 3 H).admissible r ↔ (fourDimensional H).admissible r :=
    (atFour H r.1 r.2).trans (Physics.Axes.matched H _ _).symm
  refine ⟨e,fun h => (vacuumFour H _ r h v).trans (fourEquation H r (e.mp h) ⟨patchEquiv v.val,v.property⟩).symm,fun h ok => ?_⟩
  have g := (vacuumFour H (fun r => Admissible H r.1 r.2) r h v).mp ok
  refine exists_congr fun x => and_congr_right fun hx => forall_congr' fun c => ?_
  have q := FieldVacuum.curvature_congr v.val.E g.1.1 g.2.1 hx
  exact not_congr ⟨fun e => q.symm.trans e,fun e => q.trans e⟩

def speed (k : ℝ) (x : Pt n) : ℝ := 1 + k * x 0
def cE (k : ℝ) (x : Pt n) : Pt n ≃L[ℝ] Pt n :=
  if h : speed k x ≠ 0 then ContinuousLinearEquiv.smulLeft (Units.mk0 _ h) else ContinuousLinearEquiv.refl ℝ _
def cΓ (n : ℕ) (k : ℝ) (_ : Pt n) : Tor n := fun i j a =>
  k * (gm i j * (Pi.single 0 1 : Pt n) a - gm i a * (Pi.single 0 1 : Pt n) j)
def curved (n : ℕ) (k : ℝ) : Patch n := ⟨cE k, cΓ n k, {x | 0 < speed k x}⟩

theorem curved_open (n : ℕ) (k : ℝ) : IsOpen (curved n k).U :=
  isOpen_lt continuous_const (by unfold speed; fun_prop)

theorem curved_axis {k : ℝ} {x : Pt n} (hx : x ∈ (curved n k).U) (i : Fin (n+1)) :
    ax (cE k) i =ᶠ[nhds x] fun y => speed k y • (Pi.single i 1 : Pt n) := by
  filter_upwards [(curved_open n k).mem_nhds hx] with y hy
  unfold ax cE
  rw [dite_eq_left (ne_of_gt hy)]; rfl

theorem curved_fd (k : ℝ) (x w : Pt n) (i : Fin (n+1)) :
    fderiv ℝ (fun y : Pt n => speed k y • (Pi.single i 1 : Pt n)) x w = (k * w 0) • (Pi.single i 1 : Pt n) := by
  let L : Pt n →L[ℝ] Pt n := (k • (ContinuousLinearMap.proj 0 : Pt n →L[ℝ] ℝ)).smulRight (Pi.single i 1)
  have e : (fun y : Pt n => speed k y • (Pi.single i 1 : Pt n)) = fun y => (Pi.single i 1 : Pt n) + L y := by
    funext y; simp only [speed, add_smul, one_smul]; rfl
  rw [e, fderiv_const_add, L.fderiv]; rfl

theorem curved_symm {k : ℝ} {x : Pt n} (h : x ∈ (curved n k).U) (w : Pt n) :
    (cE k x).symm w = (speed k x)⁻¹ • w := by
  have h : speed k x ≠ 0 := ne_of_gt h
  rw [ContinuousLinearEquiv.symm_apply_eq]
  unfold cE; rw [dite_eq_left h]
  change w = speed k x • ((speed k x)⁻¹ • w)
  rw [smul_smul, mul_inv_cancel₀ h, one_smul]

theorem curved_bracket {k : ℝ} {x : Pt n} (hx : x ∈ (curved n k).U) (i j a : Fin (n+1)) :
    bracket (cE k) x i j a = k * ((Pi.single i 1 : Pt n) 0 * gm j a - (Pi.single j 1 : Pt n) 0 * gm i a) := by
  have h : speed k x ≠ 0 := ne_of_gt hx
  have s (i a : Fin (n+1)) : gm i a = sg a * (Pi.single i 1 : Pt n) a := by
    unfold gm; by_cases e : i = a
    · subst e; simp
    · simp [e, Ne.symm e]
  unfold bracket
  rw [(curved_axis hx j).fderiv_eq, (curved_axis hx i).fderiv_eq, curved_fd, curved_fd,
    (curved_axis hx i).self_of_nhds, (curved_axis hx j).self_of_nhds, curved_symm hx]
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, s]
  field_simp

theorem curved_regular (n : ℕ) (k : ℝ) : regular (curved n k) := by
  refine ⟨curved_open n k, ⟨0, by simp [curved, speed]⟩, ?_, ?_, ?_⟩
  · intro x _ i j a; simp only [curved, cΓ]; ring
  · intro x hx i
    refine ContDiffAt.congr_of_eventuallyEq ?_ (curved_axis hx i)
    unfold speed; fun_prop
  · intro x hx
    have e : (fun y => (cE k y).symm.toContinuousLinearMap) =ᶠ[nhds x]
        fun y => (speed k y)⁻¹ • ContinuousLinearMap.id ℝ (Pt n) := by
      filter_upwards [(curved_open n k).mem_nhds hx] with y hy
      ext w : 1
      exact curved_symm hy w
    refine DifferentiableAt.congr_of_eventuallyEq ?_ e
    exact ((by unfold speed; fun_prop : DifferentiableAt ℝ (fun y : Pt n => speed k y) x).inv (ne_of_gt hx)).smul_const _

theorem gm_symm (a b : Fin (n+1)) : gm a b = gm b a := by
  unfold gm; by_cases h : a = b
  · subst h; rfl
  · simp [h, Ne.symm h]

theorem origin (i : Fin (n+1)) : (Pi.single i 1 : Pt n) 0 = (Pi.single 0 1 : Pt n) i := by
  simp [Pi.single_apply, eq_comm]

theorem curved_torsion {k : ℝ} {x : Pt n} (hx : x ∈ (curved n k).U) : torsion (curved n k) x = 0 := by
  funext a i j
  change sg a * ((cΓ n k x i j a - cΓ n k x j i a) - bracket (cE k) x i j a) = 0
  rw [curved_bracket hx]
  simp only [cΓ]
  rw [gm_symm j i, origin, origin]
  ring

theorem lower (j : Fin (n+1)) (F : Fin (n+1) → ℝ) : ∑ k, sg k * (gm j k * F k) = F j := by
  have e (k) : sg k * (gm j k * F k) = if j = k then F k else 0 := by
    unfold gm sg; by_cases h : j = k
    · subst h; by_cases h0 : j = 0 <;> simp [h0]
    · simp [h]
  simp [e]

theorem curved_curvature {k : ℝ} {x : Pt n} (hx : x ∈ (curved n k).U) : curvature (curved n k) x = const (k^2) := by
  funext a b i j
  let o : Pt n := Pi.single 0 1
  have z (i) (c : ℝ) : along (cE k) i (fun _ => c) x = 0 := by simp [along]
  change along (cE k) i (fun _ => cΓ n k 0 j b a) x - along (cE k) j (fun _ => cΓ n k 0 i b a) x +
    ∑ m, sg m * (cΓ n k 0 j b m * cΓ n k 0 i m a - cΓ n k 0 i b m * cΓ n k 0 j m a -
      bracket (cE k) x i j m * cΓ n k 0 m b a) = _
  rw [z, z]
  have o0 (i : Fin (n+1)) : gm i 0 = - o i := by
    simp only [gm, o, Pi.single_apply]; by_cases h : i = 0 <;> simp [h, sg]
  have g0 (F : Fin (n+1) → ℝ) : ∑ m, sg m * (o m * F m) = -F 0 := by
    rw [← lower 0 F, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [gm_symm, o0]; ring
  have c1 (i j b : Fin (n+1)) (F : Fin (n+1) → ℝ) : ∑ m, sg m * (cΓ n k 0 j b m * F m) =
      k * (-gm j b * F 0 - o b * F j) := by
    have e (m) : sg m * (cΓ n k 0 j b m * F m) =
        k * gm j b * (sg m * (o m * F m)) - k * o b * (sg m * (gm j m * F m)) := by
      simp only [cΓ, o]; ring
    simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, g0, lower]; ring
  have c2 (F : Fin (n+1) → ℝ) : ∑ m, sg m * (bracket (cE k) x i j m * F m) = k * (o i * F j - o j * F i) := by
    have e (m) : sg m * (bracket (cE k) x i j m * F m) =
        k * o i * (sg m * (gm j m * F m)) - k * o j * (sg m * (gm i m * F m)) := by
      rw [curved_bracket hx, origin, origin]; ring
    simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, lower]; ring
  simp only [mul_sub, Finset.sum_sub_distrib, c1 i, c2 fun m => cΓ n k 0 m b a]
  simp only [cΓ, const]
  change _ = k^2 * _
  rw [show (Pi.single 0 1 : Pt n) = o from rfl, o0, o0, gm_symm a i, gm_symm a j, gm_symm b i, gm_symm b j, gm_symm j i]
  rw [show o 0 = 1 by simp [o]]
  ring

theorem curvature_left (v : Patch n) (h : regular v) {x} (hx : x ∈ v.U) :
    ∀ a b i j, curvature v x a b i j = -curvature v x b a i j := by
  have g (i j a b) : along v.E i (fun y => v.Γ y j b a) x = -along v.E i (fun y => v.Γ y j a b) x := by
    have e : (fun y => v.Γ y j b a) =ᶠ[nhds x] -(fun y => v.Γ y j a b) :=
      Filter.mem_of_superset (h.1.mem_nhds hx) (fun y hy => h.2.2.1 y hy j b a)
    unfold along; rw [e.fderiv_eq, fderiv_neg]; rfl
  intro a b i j
  have r := h.2.2.1 x hx
  unfold curvature
  rw [g i j a b, g j i a b, neg_add, ← Finset.sum_neg_distrib]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [r j b k, r i b k, r i k a, r j k a, r k b a]; ring
theorem small_const (hn : n ≤ 1) (R : Cur n) (l : ∀ a b i j, R a b i j = -R b a i j)
    (r : ∀ a b i j, R a b i j = -R a b j i) : ∃ c, R = const c := by
  have dl (a i j) : R a a i j = 0 := by linarith [l a a i j]
  have dr (a b i) : R a b i i = 0 := by linarith [r a b i i]
  obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
  · refine ⟨0,?_⟩
    funext a b i j
    rw [show b = a by omega, dl]; simp [const]
  · refine ⟨-R 0 1 0 1,?_⟩
    have l1 := l 1 0 0 1; have l2 := l 1 0 1 0; have r1 := r 0 1 1 0
    funext a b i j
    fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;> simp [dl, dr, const, gm, sg] <;> linarith

section Three
open HigherDimensionWitness HigherNaturality
theorem first_two (X : IntBiv (Fin 2)) (K : Fin 2 → Fin 2 → IntBiv (Fin 2)) (hs : K 1 0 = -K 0 1)
    (hi : ∀ p q, K 0 1 p q = -K 0 1 q p) {i j : Fin 2} (h : i ≠ j) :
    firstChannel X K i j = X none none * K 0 1 (some 0) (some 1) + X none (some 0) * K 0 1 (some 1) none +
      X none (some 1) * K 0 1 none (some 0) := by
  have dop (M : Matrix (Option (Fin 2)) (Option (Fin 2)) ℝ) : M.det =
      M none none * M (some 0) (some 0) * M (some 1) (some 1) - M none none * M (some 0) (some 1) * M (some 1) (some 0) -
      M none (some 0) * M (some 0) none * M (some 1) (some 1) + M none (some 0) * M (some 0) (some 1) * M (some 1) none +
      M none (some 1) * M (some 0) none * M (some 1) (some 0) - M none (some 1) * M (some 0) (some 0) * M (some 1) none := by
    rw [← Matrix.det_submatrix_equiv_self (finSuccEquiv 2) M]
    exact Matrix.det_fin_three (M.submatrix (finSuccEquiv 2) (finSuccEquiv 2))
  have pu : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  have d (p) : K 0 1 p p = 0 := self_eq_neg.mp (hi p p)
  have a1 := hi (some 1) (some 0); have a2 := hi none (some 1); have a3 := hi (some 0) none
  have sn : Equiv.swap (some (0 : Fin 2)) (some 1) none = none := by decide
  have c : (Fintype.card (Equiv.Perm (Fin 2)) : ℝ) = 2 := by simp [Fintype.card_perm]
  unfold firstChannel contractPair
  rw [pu, Finset.sum_insert (by decide), Finset.sum_singleton, c]
  simp only [dop, Fintype.sum_option, Fin.sum_univ_two, Matrix.updateRow_apply, relabel,
    Matrix.of_apply, unitRow, Pi.single_apply]
  obtain ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by omega
  · simp [hs, d, a1, a2, a3, sn]; ring
  · simp [hs, d, a1, a2, a3, sn]; ring

theorem lin_two (H : ℝ) (T : Tor 2) (R : Cur 2) (rs : ∀ a b i j, R a b i j = -R a b j i)
    (ls : ∀ a b i j, R a b i j = -R b a i j)
    {i j : Fin 2} (h : i ≠ j) (z : ∀ e a, lin H i j a (datum T R e) = 0) : R = const (H^2) := by
  have form (a : Fin 3) (x y : Fin 3) (p q : Fin 3) :
      shifted H a (datum T R ![x,y]) 0 1 (lab 2 p) (lab 2 q) = sg p * sg q * (R p q x y - const (H^2) p q x y) := by
    simp only [shifted, coframeWedge, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sub_apply,
      Matrix.smul_apply, wedge, Matrix.of_apply, smul_eq_mul, rows, Option.elim, int, datum, Sum.elim_inr, const,
      Equiv.symm_apply_apply, Matrix.cons_val_zero, Matrix.cons_val_one, ← raise, ls q p]
    ring
  have key (a x y : Fin 3) := z ![x,y] a
  have sl (x y : Fin 3) (a : Fin 3) := first_two (rows a (datum T R ![x,y])) (shifted H a (datum T R ![x,y]))
    (by
      ext p q
      simp only [shifted, coframeWedge, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sub_apply, Matrix.neg_apply,
        Matrix.smul_apply, wedge, Matrix.of_apply, smul_eq_mul, rows, Option.elim, datum, Sum.elim_inr,
        Matrix.cons_val_zero, Matrix.cons_val_one, rs _ _ y x]
      ring)
    (by
      intro p q
      simp only [shifted, coframeWedge, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sub_apply,
        Matrix.smul_apply, wedge, Matrix.of_apply, smul_eq_mul]
      ring) h
  have l0 : lab 2 0 = none := rfl
  have l1 : lab 2 1 = some 0 := rfl
  have l2 : lab 2 2 = some 1 := rfl
  have e12 (x y) : R 1 2 x y = const (H^2) 1 2 x y := by
    have q := (sl x y 0).symm.trans (z ![x,y] 0)
    rw [← l0, ← l1, ← l2, form, form, form] at q
    simp [rows, l0, l1, l2, unitRow, sg] at q
    linarith
  have e20 (x y) : R 2 0 x y = const (H^2) 2 0 x y := by
    have q := (sl x y 1).symm.trans (z ![x,y] 1)
    rw [← l0, ← l1, ← l2, form, form, form] at q
    simp [rows, l0, l1, l2, unitRow, sg] at q
    linarith
  have e01 (x y) : R 0 1 x y = const (H^2) 0 1 x y := by
    have q := (sl x y 2).symm.trans (z ![x,y] 2)
    rw [← l0, ← l1, ← l2, form, form, form] at q
    simp [rows, l0, l1, l2, unitRow, sg] at q
    linarith
  have cl (a b i j : Fin 3) : const (H^2) a b i j = -const (H^2) b a i j := by simp only [const]; ring
  have dl (a i j) : R a a i j = const (H^2) a a i j := by linarith [ls a a i j, cl a a i j]
  funext a b x y
  fin_cases a <;> fin_cases b <;> first
    | exact dl _ _ _ | exact e12 _ _ | exact e20 _ _ | exact e01 _ _
    | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; rw [ls, cl]; first | rw [e12] | rw [e20] | rw [e01])
end Three

theorem below (H : ℝ) (hn : n < 3) (C : Biv n × Vec n → Prop) (has : ∀ r, Explicit H r → C r) :
    ¬ Pass (compare n C) := by
  rintro ⟨_,_,v,⟨x,hx,no⟩,ok⟩
  have l := curvature_left v.val v.property hx
  have r := curvature_right v.val x
  obtain h | rfl : n ≤ 1 ∨ n = 2 := by omega
  · obtain ⟨c,e⟩ := small_const h _ l r
    exact no c e
  · exact no _ (lin_two H _ _ r l (show (0:Fin 2) ≠ 1 by decide) fun e a =>
      (ok _ (has _ (.inl ⟨0,1,by decide,rfl⟩)) x hx e).2 a)

theorem disagree (H : ℝ) {i j k l : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k)
    (hjl : j ≠ l) (hkl : k ≠ l) (C : Biv n × Vec n → Prop) :
    ∃ v, (compare n C).vacuum (tors i j, lin H i j - quad H i j k l) v ∧
      ¬ (compare n C).vacuum (tors i j, lin H i j) v := by
  let k' := Real.sqrt (H^2+1)
  have hk : k'^2 = H^2 + 1 := Real.sq_sqrt (by positivity)
  refine ⟨⟨curved n k',curved_regular n k'⟩,?_,?_⟩
  · intro x hx e
    change (∀ a b, tors i j a b (datum (torsion (curved n k') x) (curvature (curved n k') x) e) = 0) ∧
      ∀ a, (lin H i j - quad H i j k l) a (datum (torsion (curved n k') x) (curvature (curved n k') x) e) = 0
    rw [curved_torsion hx, curved_curvature hx, hk]
    refine ⟨fun a b => tors_zero _ _ _ _ _ _, fun a => ?_⟩
    simp only [Pi.sub_apply, lin_const H _ _ _ _ hij, quad_const H _ _ _ _ hij hik hil hjk hjl hkl]
    ring
  · intro h
    have x0 : (0 : Pt n) ∈ (curved n k').U := by simp [curved, speed]
    have q := (h 0 x0 Fin.succ).2 0
    change lin H i j 0 (datum (torsion (curved n k') 0) (curvature (curved n k') 0) Fin.succ) = 0 at q
    rw [curved_curvature x0, hk, lin_const H _ _ _ _ hij, rows_one, Matrix.det_one] at q
    norm_num at q

theorem slots (hn : 3 < n) : ∃ i j k l : Fin n, i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l :=
  ⟨⟨0,by omega⟩,⟨1,by omega⟩,⟨2,by omega⟩,⟨3,by omega⟩,by simp,by simp,by simp,by simp,by simp,by simp⟩

theorem above (H : ℝ) (hn : 3 < n) (C : Biv n × Vec n → Prop) (has : ∀ r, Explicit H r → C r) :
    ¬ Common (compare n C) := by
  obtain ⟨i,j,k,l,hij,hik,hil,hjk,hjl,hkl⟩ := slots hn
  obtain ⟨v,yes,no⟩ := disagree H hij hik hil hjk hjl hkl C
  exact fun c => no ((c _ _ (has _ (.inr ⟨i,j,k,l,hij,hik,hil,hjk,hjl,hkl,rfl⟩))
    (has _ (.inl ⟨i,j,hij,rfl⟩)) v).mp yes)

theorem only_four (H : ℝ) (n : ℕ) (C : Biv n × Vec n → Prop) (has : ∀ r, Explicit H r → C r)
    (sub : n + 1 = 4 → ∀ r, C r → Admissible H r.1 r.2) : Pass (compare n C) ↔ n + 1 = 4 := by
  rcases lt_trichotomy n 3 with h | rfl | h
  · exact ⟨fun p => (below H h C has p).elim,fun e => by omega⟩
  · exact ⟨fun _ => rfl,fun _ => four_pass H C ⟨_,has _ (.inl ⟨0,1,by decide,rfl⟩)⟩ (sub rfl)⟩
  · exact ⟨fun p => (above H h C has p.2.1).elim,fun e => by omega⟩

theorem uniform_only_four (H : ℝ) (n : ℕ) : Pass (uniform n H) ↔ n + 1 = 4 :=
  only_four H n _ (explicit_admissible H) fun _ _ h => h

theorem explicit_only_four (H : ℝ) (n : ℕ) : Pass (compare n (Explicit H)) ↔ n + 1 = 4 :=
  only_four H n _ (fun _ h => h) fun _ => explicit_admissible H
end Physics.Uniform
end
