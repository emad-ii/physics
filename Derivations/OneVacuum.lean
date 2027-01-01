module

public import Derivations.Corollaries

@[expose] public section

/-! For the uniform class `Admissible` in dimension D = n + 1, a unique
vacuum set exists exactly at D = 4 (`uniform_uniqueVacuum`), however the
empty and full sets are counted (`uniform_counted`). The smaller class
`Explicit` also gives one set in dimension three (`explicit_three`). Using
`Admissible` in step 3 gives the same table and law (`stable_complete`). -/
open FieldTheory.Cartan FieldTheory.Cartan.Naturality FieldTheory.Cartan.HigherNaturality
open FieldTheory.Cartan.HigherDimensionWitness Single.Dimension Physics.RealContinuation
noncomputable section
namespace Physics.Uniform
variable {n : ℕ} {H : ℝ}


/-! ## Two forms in dimension three -/

/-- The wedge of the frame one-forms a and b in dimension three, with both indices
lowered. It depends only on the frame and can be nonzero at zero torsion. -/
def area : Biv 2 := fun a b d => sg a * sg b * (d.one 0 a * d.one 1 b - d.one 1 a * d.one 0 b)

/-- The torsion two-form on the two slots of dimension three, with its index lowered. -/
def twist : Vec 2 := fun a d => sg a * d.two 0 1 (.inl a)

/-- The sign of the ordering i, j, k of the three axes, and zero when two of them agree. -/
def eps (i j k : Fin 3) : ℤ := (j-i)*(k-i)*(k-j)/2

/-- In dimension three, when the two-forms change sign under exchange of the two slots, the form
`tors 0 1` is minus the torsion on the slots 0, 1 contracted with `eps`. -/
private theorem tors_two (d : Datum 2) (s : d.two 1 0 = -d.two 0 1) (a b) :
    tors 0 1 a b d = -∑ c, eps a b c * d.two 0 1 (.inl c) := by
  unfold tors torsionChannel
  rw [first_two _ _ (by ext p q; simp [int, wedge, s]; ring)
    (by intro p q; simp [wedge, mul_comm]) (by decide)]
  have l0 : lab 2 0 = none := rfl
  have l1 : lab 2 1 = some 0 := rfl
  have l2 : lab 2 2 = some 1 := rfl
  have m0 : (lab 2).symm none = 0 := rfl
  have m1 : (lab 2).symm (some 0) = 1 := rfl
  have m2 : (lab 2).symm (some 1) = 2 := rfl
  fin_cases a <;> fin_cases b <;>
    simp [rows, wedge, unitRow, l0, l1, l2, m0, m1, m2, int, eps, Fin.sum_univ_three]

private theorem natural_area (a b) : Natural (area a b) := by
  intro d _ _
  let u (c : Fin 3) : Carrier (Fin 2) →ₗ[ℝ] ℝ :=
    LinearMap.proj c ∘ₗ Fintype.linearCombination ℝ d.one
  let A : (Carrier (Fin 2)) [⋀^(Fin 2)]→ₗ[ℝ] ℝ :=
    (sg a * sg b) • (Matrix.detRowAlternating (n := Fin 2) (R := ℝ)).compLinearMap
      (LinearMap.pi ![u a,u b])
  refine ⟨A,fun x => ?_⟩
  change _ = (sg a * sg b) * Matrix.det (Matrix.of fun i => LinearMap.pi ![u a,u b] (x i))
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply, LinearMap.pi_apply, Matrix.cons_val_zero, Matrix.cons_val_one, u,
    LinearMap.comp_apply, Fintype.linearCombination_apply, LinearMap.proj_apply, area, pullback]
  ring

private theorem natural_twist (a) : Natural (twist a) := by
  intro d z s
  obtain ⟨A,hA⟩ := natural_tors (show (0 : Fin 2) ≠ 1 by decide) (a+1) (a+2) d z s
  refine ⟨-sg a • A,fun x => ?_⟩
  have k : (pullback d x).two 1 0 = -(pullback d x).two 0 1 := by
    simp only [pullback]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun q _ => by rw [s q p, smul_neg, mul_comm]
  change _ = -sg a * A x
  rw [← hA, tors_two _ k]
  fin_cases a <;> simp [twist, eps, Fin.sum_univ_three]

/-- For a proper Lorentz matrix M and the metric η, Mᵀ η M u = η u. -/
private theorem lowered {M : Fin (n+1) → Fin (n+1) → ℝ} (hM : Proper M) (u : Pt n) (c) :
    ∑ b, M b c * (sg b * ∑ i, M b i * u i) = sg c * u c := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc _ = ∑ i, (∑ b, sg b * M b c * M b i) * u i := Finset.sum_congr rfl fun i _ => by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun b _ => by ring
    _ = _ := by simp [hM.2.2, gm]

private theorem proper_area (M) (hM : Proper M) (d : Datum 2) (a : Fin 2 → Fin 3) :
    (∑ b : Fin 2 → Fin 3, (∏ i, M (b i) (a i)) * area (b 0) (b 1) (move M d)) =
      area (a 0) (a 1) d := by
  have low (k : Fin 2) (c) : ∑ b, M b c * (sg b * (move M d).one k b) = sg c * d.one k c :=
    lowered hM (d.one k) c
  rw [← (finTwoArrowEquiv (Fin 3)).symm.sum_comp, Fintype.sum_prod_type]
  change ∑ x, ∑ y, (∏ i, M (![x,y] i) (a i)) * area x y (move M d) = _
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  trans (∑ x, M x (a 0) * (sg x * (move M d).one 0 x)) *
      (∑ y, M y (a 1) * (sg y * (move M d).one 1 y)) -
    (∑ x, M x (a 0) * (sg x * (move M d).one 1 x)) *
      ∑ y, M y (a 1) * (sg y * (move M d).one 0 y)
  · simp only [Finset.sum_mul_sum, ← Finset.sum_sub_distrib, area]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  · simp only [low, area]; ring

/-- In dimension three the frame wedge may be added to the two-index form of an admissible
response. -/
theorem admissible_area {B : Biv 2} {V : Vec 2} (h : Admissible H B V) :
    Admissible H (B + area) V := by
  refine ⟨fun a b d z s => ?_,h.vector_natural,fun M hM d z s a => ?_,h.vector_proper,
    fun T ts e => h.detects T ts fun k a b => add_right_cancel (e k a b),h.nonzero,h.calibrated⟩
  · obtain ⟨A,hA⟩ := h.bivector_natural a b d z s
    obtain ⟨A',hA'⟩ := natural_area a b d z s
    exact ⟨A + A',fun x => congrArg₂ (· + ·) (hA x) (hA' x)⟩
  · simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    rw [h.bivector_proper M hM d z s a, proper_area M hM d a]

/-- In dimension three any multiple of the torsion may be added to the vector form of an admissible
response. -/
theorem admissible_twist {B : Biv 2} {V : Vec 2} (h : Admissible H B V) (c : ℝ) :
    Admissible H B (V + c • twist) := by
  have z (K e a) : (V + c • twist) a (datum 0 K e) = V a (datum 0 K e) := by simp [twist, datum]
  refine ⟨h.bivector_natural,fun a d z s => ?_,h.bivector_proper,fun M hM d a => ?_,h.detects,?_,
    fun e a => (z _ e a).trans (h.calibrated e a)⟩
  · obtain ⟨A,hA⟩ := h.vector_natural a d z s
    obtain ⟨A',hA'⟩ := natural_twist a d z s
    exact ⟨A + c • A',fun x => congrArg₂ (· + c * ·) (hA x) (hA' x)⟩
  · have l := lowered hM (fun i => d.two 0 1 (.inl i)) a
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
      mul_left_comm _ c, ← Finset.mul_sum]
    rw [h.vector_proper M hM d a]
    exact congrArg (V a d + c * ·) l
  · simpa only [z] using h.nonzero


/-! ## A field with torsion in dimension three -/

/-- The flat frame on ℝ³ with the constant connection −ε/2. -/
def turned : Patch 2 := ⟨fun _ => .refl ℝ _,fun _ i j a => -eps i j a/2,Set.univ⟩

private theorem turned_regular : regular turned :=
  ⟨isOpen_univ,Set.univ_nonempty,fun _ _ i j k => by
    have : ∀ i j k, eps i j k = -eps i k j := by decide
    simp only [turned]; rw [this i j k]; push_cast; ring,
    fun _ _ _ => contDiffAt_const,fun _ _ => differentiableAt_const (𝕜 := ℝ)
      (c := (ContinuousLinearEquiv.refl ℝ (Pt 2)).symm.toContinuousLinearMap)⟩

private theorem turned_bracket (x i j a) : bracket turned.E x i j a = 0 := by
  have t (i) : ax turned.E i = fun _ => Pi.single i 1 := rfl
  simp [bracket, t]

/-- Its torsion is −ε with the signature sign of the first index. -/
private theorem turned_torsion (x) : torsion turned x = fun a i j => -(sg a * eps i j a) := by
  funext a i j
  have : ∀ i j k, eps j i k = -eps i j k := by decide
  simp only [torsion, turned_bracket]
  simp only [turned, this i j]; push_cast; ring

/-- The signature on three axes as integers. -/
private def sig (a : Fin 3) : ℤ := if a = 0 then -1 else 1
private theorem sg_sig (a : Fin 3) : sg a = sig a := by simp only [sg, sig]; split_ifs <;> simp

/-- Its curvature is that of constant curvature 1/4. -/
private theorem turned_curvature (x) : curvature turned x = const (1/4) := by
  funext a b i j
  let g (a b : Fin 3) : ℤ := if a = b then sig a else 0
  have hg (a b : Fin 3) : gm a b = g a b := by simp only [gm, g, sg_sig]; split_ifs <;> simp
  have key : ∀ a b i j : Fin 3, ∑ k, sig k * (eps j b k * eps i k a - eps i b k * eps j k a) =
      g a i * g b j - g a j * g b i := by decide
  have l (i f) (h : ∀ y, f y = f 0) : along turned.E i f x = 0 := by
    rw [show f = fun _ => f 0 from funext h]; simp [along]
  unfold curvature
  rw [l i _ fun _ => rfl, l j _ fun _ => rfl]
  simp only [turned_bracket, const, sg_sig, hg]
  have := congrArg (Int.cast (R := ℝ)) (key a b i j)
  push_cast at this
  rw [← this, Finset.mul_sum, sub_zero, zero_add]
  exact Finset.sum_congr rfl fun k _ => by simp only [turned]; ring

/-- In dimension three the rows of a frame list have determinant `eps`. -/
private theorem rows_det (a T R) (e : Fin 2 → Fin 3) :
    (rows a (datum T R e)).det = eps a (e 0) (e 1) := by
  have u (x y : Fin 3) : (Pi.single (lab 2 x) 1 : IntVec (Fin 2)) (lab 2 y) =
      if y = x then 1 else 0 := by simp [Pi.single_apply]
  have r (p q : Fin 3) : rows a (datum T R e) (lab 2 p) (lab 2 q) =
      if q = ![a,e 0,e 1] p then 1 else 0 := by
    fin_cases p
    · exact u a q
    · change (Pi.single (e 0) 1 : Pt 2) ((lab 2).symm (lab 2 q)) = _
      rw [Equiv.symm_apply_apply]; exact Pi.single_apply ..
    · change (Pi.single (e 1) 1 : Pt 2) ((lab 2).symm (lab 2 q)) = _
      rw [Equiv.symm_apply_apply]; exact Pi.single_apply ..
  rw [← Matrix.det_submatrix_equiv_self (lab 2), Matrix.det_fin_three]
  simp only [Matrix.submatrix_apply, r]
  generalize e 0 = x
  generalize e 1 = y
  fin_cases a <;> fin_cases x <;> fin_cases y <;> simp [eps]


/-! ## Vacuum sets in each dimension -/

/-- In dimensions one and two no response is admissible. -/
theorem none_low (hn : n ≤ 1) {B : Biv n} {V : Vec n} (h : Admissible H B V) : False := by
  obtain ⟨K,_,r,_,e,a,ne⟩ := h.nonzero
  refine ne (congrArg (fun R => V a ⟨_,R⟩) (funext₂ fun p q => ?_))
  obtain rfl : p = q := Fin.ext (by omega)
  funext s
  rcases s with c | b
  · rfl
  · simp [show K b.1 b.2 (e p) (e p) = 0 by linarith [r b.1 b.2 (e p) (e p)]]

/-- When V is f times the determinant at constant curvature k² and zero torsion, the field of
constant curvature k² solves the response (`tors i j`, V) exactly when f = 0. -/
theorem on_curved {i j : Fin n} {V : Vec n} {k f : ℝ} (hV : ∀ e a,
      V a (datum 0 (const (k^2)) e) = f * (rows a (datum 0 (const (k^2)) e)).det) :
    (uniform n H).vacuum (tors i j,V) ⟨curved n k,curved_regular n k⟩ ↔ f = 0 := by
  constructor
  · intro h
    have x0 : (0 : Pt n) ∈ (curved n k).U := by simp [curved, speed]
    have q := (h 0 x0 Fin.succ).2 0
    change V 0 (datum (torsion (curved n k) 0) (curvature (curved n k) 0) Fin.succ) = 0 at q
    rwa [curved_torsion x0, curved_curvature x0, hV, rows_one, Matrix.det_one, mul_one] at q
  · rintro rfl x hx e
    change (∀ a b, tors i j a b (datum (torsion (curved n k) x) (curvature (curved n k) x) e) = 0) ∧
      ∀ a, V a (datum (torsion (curved n k) x) (curvature (curved n k) x) e) = 0
    rw [curved_torsion hx, curved_curvature hx]
    exact ⟨fun a b => tors_zero ..,fun a => by rw [hV, zero_mul]⟩

/-- In dimension three, for every H, there are two admissible responses such that each has a vacuum
field that is not a vacuum field of the other. The two fields are `curved` at H, with zero torsion,
and `turned`, with torsion. The second response contains `area`, which is admissible by
`admissible_area`. -/
theorem three_disagree (H : ℝ) : ∃ r s v w,
    (uniform 2 H).admissible r ∧ (uniform 2 H).admissible s ∧
    ((uniform 2 H).vacuum r v ∧ ¬(uniform 2 H).vacuum s v) ∧
    (uniform 2 H).vacuum s w ∧ ¬(uniform 2 H).vacuum r w := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have ad := explicit_admissible H (tors (0 : Fin 2) 1,lin H 0 1) (.inl ⟨0,1,h01,rfl⟩)
  have one (T R) : area 0 1 (datum T R ![0,1]) = -1 := by simp [area, datum, sg]
  have sum (x e a b) : tors (0 : Fin 2) 1 a b (datum (torsion turned x) (curvature turned x) e) +
      area a b (datum (torsion turned x) (curvature turned x) e) = 0 := by
    have key : ∀ a b x y : Fin 3, ∑ c, eps a b c * (sig c * eps x y c) + sig a * sig b *
        ((if a = x then 1 else 0) * (if b = y then 1 else 0) -
          (if a = y then 1 else 0) * (if b = x then 1 else 0)) = 0 := by decide
    rw [tors_two _ (funext fun s => by
      rcases s with c | c
      · exact torsion_skew ..
      · exact (congrArg (_ * ·) (curvature_right ..)).trans (mul_neg ..)), turned_torsion]
    have := congrArg (Int.cast (R := ℝ)) (key a b (e 0) (e 1))
    push_cast at this
    simpa [datum, area, sg_sig, Pi.single_apply] using this
  refine ⟨_,(tors 0 1 + area,lin H 0 1 + (1/4-H^2) • twist),⟨curved 2 H,curved_regular 2 H⟩,
    ⟨turned,turned_regular⟩,ad,admissible_twist (admissible_area ad) _,
    ⟨(on_curved (f := H^2-H^2) fun e a => lin_const H _ _ _ _ h01).mpr (sub_self _),fun h => ?_⟩,
    fun x _ e => ⟨sum x e,fun a => ?_⟩,fun h => ?_⟩
  · have x0 : (0 : Pt 2) ∈ (curved 2 H).U := by simp [curved, speed]
    have q := (h 0 x0 ![0,1]).1 0 1
    change tors 0 1 0 1 (datum (torsion (curved 2 H) 0) _ ![0,1]) + area 0 1 _ = 0 at q
    rw [curved_torsion x0, tors_zero, one] at q
    norm_num at q
  · change lin H 0 1 a (datum (torsion turned x) (curvature turned x) e) +
      (1/4-H^2) * (sg a * torsion turned x a (e 0) (e 1)) = 0
    have cyc : ∀ a x y, eps x y a = eps a x y := by decide
    have sq : sg a * sg a = 1 := by unfold sg; split_ifs <;> norm_num
    rw [turned_curvature, lin_const H _ _ _ _ h01, rows_det, turned_torsion, ← cyc a (e 0) (e 1)]
    linear_combination -(1/4-H^2) * eps (e 0) (e 1) a * sq
  · have q := (h 0 trivial ![0,1]).1 0 1
    have s := sum 0 ![0,1] 0 1
    rw [one] at s
    exact absurd (q.symm.trans (eq_of_sub_eq_zero s)) (by norm_num)

/-- Let Q say which vacuum sets count. Q may be any property that holds for every set with some
fields in it and some outside it, so only the empty and the full set are left open. For every real
H, exactly one vacuum set counts if and only if n + 1 = 4. -/
theorem uniform_counted (H : ℝ) (n : ℕ) (Q : Set (uniform n H).Field → Prop)
    (keep : ∀ V, V.Nonempty → Vᶜ.Nonempty → Q V) :
    (∃! V, realized (uniform n H) V ∧ Q V) ↔ n + 1 = 4 := by
  have split {r s v w y} (hr : (uniform n H).admissible r) (hs : (uniform n H).admissible s)
      (yes : (uniform n H).vacuum r v) (no : ¬(uniform n H).vacuum s v)
      (hw : (uniform n H).vacuum s w) (hy : ¬(uniform n H).vacuum r y) :
      ¬∃! V, realized (uniform n H) V ∧ Q V := fun one =>
    no ((Set.ext_iff.mp (one.unique ⟨⟨r,hr,rfl⟩,keep _ ⟨v,yes⟩ ⟨y,hy⟩⟩
      ⟨⟨s,hs,rfl⟩,keep _ ⟨w,hw⟩ ⟨v,no⟩⟩) v).mp yes)
  have hk (c : ℝ) (hc : 0 ≤ c) : Real.sqrt (H^2+c)^2 = H^2+c := Real.sq_sqrt (by positivity)
  have linear {i j : Fin n} (h : i ≠ j) (k) : (uniform n H).vacuum (tors i j,lin H i j)
      ⟨curved n k,curved_regular n k⟩ ↔ k^2-H^2 = 0 :=
    on_curved fun e a => lin_const H _ _ _ _ h
  refine ⟨fun one => ?_,?_⟩
  · by_contra ne
    obtain h | rfl | h : n ≤ 1 ∨ n = 2 ∨ 3 < n := by omega
    · obtain ⟨_,⟨⟨r,hr,_⟩,_⟩,_⟩ := one
      exact none_low h hr
    · obtain ⟨r,s,v,w,hr,hs,⟨yes,no⟩,hw,hy⟩ := three_disagree H
      exact split hr hs yes no hw hy one
    · obtain ⟨i,j,k,l,hij,hik,hil,hjk,hjl,hkl⟩ := slots h
      have quadratic (c) := on_curved (H := H) (i := i) (j := j) (k := c)
        (V := lin H i j - quad H i j k l) (f := c^2-H^2-(c^2-H^2)^2) fun e a => by
          rw [Pi.sub_apply, Pi.sub_apply, lin_const H _ _ _ _ hij,
            quad_const H _ _ _ _ hij hik hil hjk hjl hkl, sub_mul (c^2-H^2)]
      refine split (explicit_admissible H _ (.inr ⟨i,j,k,l,hij,hik,hil,hjk,hjl,hkl,rfl⟩))
        (explicit_admissible H _ (.inl ⟨i,j,hij,rfl⟩))
        ((quadratic (Real.sqrt (H^2+1))).mpr ?_) (mt (linear hij (Real.sqrt (H^2+1))).mp ?_)
        ((linear hij H).mpr (sub_self _)) (mt (quadratic (Real.sqrt (H^2+2))).mp ?_) one <;>
      rw [hk _ (by norm_num)] <;> ring_nf <;> norm_num
  · intro e
    obtain rfl : n = 3 := by omega
    have h : (0 : Fin 3) ≠ 1 := by decide
    have hr := explicit_admissible H (tors (0 : Fin 3) 1,lin H 0 1) (.inl ⟨0,1,h,rfl⟩)
    refine ⟨_,⟨⟨_,hr,rfl⟩,keep _ ⟨_,(linear h H).mpr (sub_self _)⟩
      ⟨_,mt (linear h (Real.sqrt (H^2+1))).mp ?_⟩⟩,fun V ⟨⟨s,hs,e⟩,_⟩ =>
        e.trans (Set.ext (((uniform_only_four H 3).mpr rfl).2.1 s _ hs hr))⟩
    rw [hk _ (by norm_num)]; ring_nf; norm_num

/-- For every real H, the admissible responses in dimension n + 1 have exactly one vacuum set if and
only if n + 1 = 4. -/
theorem uniform_uniqueVacuum (H : ℝ) (n : ℕ) :
    (∃! V, realized (uniform n H) V) ↔ n + 1 = 4 := by
  simpa using uniform_counted H n (fun _ => True) fun _ _ _ => trivial

/-- For every real H, `Entailment.stable` holds for the uniform comparison if and only if
n + 1 = 4. -/
theorem uniform_stable (H : ℝ) (n : ℕ) : Entailment.stable (uniform n H) ↔ n + 1 = 4 :=
  ⟨fun q => (uniform_uniqueVacuum H n).mp (by simpa using q (fun _ => True) fun _ _ _ => trivial),
    fun e Q keep => (uniform_counted H n Q keep).mpr e⟩

/-- `three_disagree` uses a two-index form that does not vanish at zero torsion. The explicit
responses alone have exactly one vacuum set in dimension three, for every H. -/
theorem explicit_three (H : ℝ) : ∃! V, realized (compare 2 (Explicit H)) V := by
  have key (r) (hr : Explicit (n := 2) H r) (v) : (compare 2 (Explicit H)).vacuum r v ↔
      ∀ x ∈ v.val.U, torsion v.val x = 0 ∧ curvature v.val x = const (H^2) := by
    obtain ⟨i,j,h,rfl⟩ | ⟨i,j,k,l,h1,h2,h3,h4,h5,h6,_⟩ := hr
    · refine forall₂_congr fun x hx => ⟨fun q => ?_,fun ⟨t,c⟩ e => ?_⟩
      · refine ⟨detects_tors le_rfl h _ (torsion_skew _ _) fun e a b => ?_,
          lin_two H _ _ (curvature_right _ _) (curvature_left _ v.property hx) h
            fun e a => (q e).2 a⟩
        rw [tors_zero]; exact (q e).1 a b
      · rw [t, c]
        exact ⟨fun a b => tors_zero .., fun a => (lin_const H _ _ _ _ h).trans (by ring)⟩
    · omega
  have h0 : Explicit (n := 2) H (tors 0 1,lin H 0 1) := .inl ⟨0,1,by decide,rfl⟩
  exact ⟨_,⟨_,h0,rfl⟩,fun V ⟨s,hs,e⟩ =>
    e.trans (Set.ext fun v => (key s hs v).trans (key _ h0 v).symm)⟩

end Physics.Uniform

/-! ## Entry 3 with the one comparison and vacuum sets -/
namespace Physics.Corollaries
open Foundation.Root Single Dynamics.OneStructure
universe u v
variable {L : Type u} {G : Type v} (S : Consequence L G)

/-- `Entailment.step` with `Uniform.uniform`, written once for every dimension, in entry 3. The rule
`Entailment.stable`, the pair in entry 3 and the other five entries are the same. -/
def countStep (s : Source) (h : ℝ) : Node → Trial → Prop
  | .index, x => Entailment.stable (Uniform.uniform ((x .index).1+1) h) ∧
      HEq (x .index).2 (x .scores (x .index).1)
  | i, x => Entailment.step s h i x

theorem countStep_iff (s : Source) (h : ℝ) (i : Node) (x : Trial) :
    countStep s h i x ↔ Entailment.step s h i x := by
  cases i
  case index =>
    exact (and_congr_left' ((Uniform.uniform_stable h _).trans
      (Uniform.uniform_only_four h _).symm)).trans (uniformIndex s h x).symm
  all_goals exact Iff.rfl

/-- Let entry 3 use the one comparison for every dimension with the rule of `Entailment.step`, and
let the other five steps be those of `Entailment.step`. The steps hold at every scale and assemble
into a law exactly when S has a consistent inference and the table and the law are the determined
ones. -/
theorem stable_complete (y : (ℝ → Trial) × AllScales) :
    (∀ h i, countStep (source S) h i (y.1 h)) ∧ Assembles y.1 y.2 ↔
      S.MU ∧ y = (values,determinedLaw) := by
  simp only [countStep_iff]
  exact Entailment.chain S y

/-- Derive stability via the entailment clause of determination. -/
theorem stable_complete_of_determination (y : (ℝ → Trial) × AllScales) :
    (∀ h i, countStep (source S) h i (y.1 h)) ∧ Assembles y.1 y.2 ↔
      S.MU ∧ y = (values,determinedLaw) := by
  simp only [countStep_iff]
  exact (Physics.determination.entailment S).complete y

end Physics.Corollaries
end
