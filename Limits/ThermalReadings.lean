module

public import Derivations.ThermalGauge
import all Derivations.ThermalGauge
@[expose] public section


namespace Physics.ThermalGauge
noncomputable section
open Matrix Equilibrium.Heat Gauge
open scoped Matrix
set_option maxHeartbeats 950000
universe u v

/-- The log ratio of the determinants of the empty and occupied correlations. -/
def logOdds (C : Five) : ℝ := Real.log (((1-C).det / C.det).re)

theorem logOdds_conjugate (C : Five) (u : U 5) :
    logOdds (u.val * C * u.valᴴ) = logOdds C := by
  have left : u.valᴴ * u.val = 1 := Matrix.mem_unitaryGroup_iff'.mp u.property
  have right : u.val * u.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp u.property
  have det_eq (B : Five) : (u.val * B * u.valᴴ).det = B.det := by
    rw [Matrix.mul_assoc,Matrix.det_mul_comm,Matrix.mul_assoc,left,Matrix.mul_one]
  have comp : 1 - u.val * C * u.valᴴ = u.val * (1-C) * u.valᴴ := by
    rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,right]
  rw [logOdds,logOdds,comp,det_eq,det_eq]

private theorem occupied (b : Temp) :
    correlation resolved b =
      Matrix.diagonal (fun i => ((Response.occ b.val (if i.val < 3 then 5/2 else 3/2) : ℝ) : ℂ)) := by
  rw [diagonalForm]
  ext i j
  simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,Matrix.diagonal_apply,smul_eq_mul]
  by_cases e : i = j
  · subst j
    fin_cases i <;> simp [w,gap]
  · simp [e]

theorem determinant_ratio (b : Temp) :
    let C := correlation resolved b
    C.det ≠ 0 ∧ (1-C).det / C.det = (Real.exp (21*b.val/2) : ℂ) := by
  let E (i : Fin 5) : ℝ := if i.val < 3 then 5/2 else 3/2
  let p (i : Fin 5) : ℂ := Response.occ b.val (E i)
  have nz : ∏ i, p i ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    apply Complex.ofReal_ne_zero.mpr
    unfold Response.occ
    positivity
  have eq : ∏ i, (1-p i) = (Real.exp (21 * b.val / 2) : ℂ) * ∏ i, p i := by
    have sum : 21 * b.val / 2 = ∑ i, b.val * E i := by
      simp [Fin.sum_univ_succ,E]
      ring
    rw [sum,Real.exp_sum,Complex.ofReal_prod,← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    have prob : 1 - Response.occ b.val (E i) =
        Real.exp (b.val*E i) * Response.occ b.val (E i) := by
      unfold Response.occ
      field_simp
      ring
    simpa only [Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_mul] using
      congrArg Complex.ofReal prob
  rw [occupied]
  change (Matrix.diagonal p).det ≠ 0 ∧
    (1 - Matrix.diagonal p).det / (Matrix.diagonal p).det = _
  have sub : 1 - Matrix.diagonal p = Matrix.diagonal (fun i => 1 - p i) := by
    rw [← Matrix.diagonal_sub (fun _ => 1) p,Matrix.diagonal_one]
  rw [sub,Matrix.det_diagonal,Matrix.det_diagonal,eq,mul_div_cancel_right₀ _ nz]
  exact ⟨nz,rfl⟩

theorem logOdds_resolved (b : Temp) :
    logOdds (correlation resolved b) = 21 * b.val / 2 := by
  rw [logOdds,(determinant_ratio b).2,Complex.ofReal_re,Real.log_exp]

theorem logOdds_from_solution {L : Type u} {G : Type v} {S : Foundation.Root.Consequence L G}
    {y : (ℝ → Trial) × AllScales} (r : Comparison.run S y) (h : ℝ) (b : Temp) (u : U 5) :
    logOdds (u.val * correlation (y.2.2 h) b * u.valᴴ) = 21 * b.val / 2 := by
  rw [logOdds_conjugate]
  obtain ⟨_,rfl⟩ := (Comparison.complete S y).mp r
  exact logOdds_resolved b

def combineReadings (t : ℝ) (Y : Five) : Five :=
  let b := 2*t/21
  let x : ℂ := Response.occ b (5/2)
  let d := (Response.occ b (3/2) : ℂ) - x
  x • (1 : Five) + (d/5) • (Y + (2 : ℂ) • (1 : Five))

theorem reconstruct (b : Temp) (u : U 5) :
    let C := u.val * correlation resolved b * u.valᴴ
    combineReadings (logOdds C) (chargeMatrix C) = C := by
  have right : u.val * u.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp u.property
  have t : (∑ i, w i) = 2 := by norm_num [w,Fin.sum_univ_succ]
  dsimp only
  rw [logOdds_conjugate,logOdds_resolved,conjugate,(projection b).2,combineReadings]
  simp only [show 2*(21*b.val/2)/21 = b.val by ring, centered, trace_diagonal, t,
    diagonalForm, gap, Complex.ofReal_sub, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,right]
  module

def measured (p : Profile) (C : Five) : Prop :=
  ∃ (b : Temp) (u : U 5), C = u.val * correlation p b * u.valᴴ

def ChargeShape (Y : Five) : Prop :=
  Y.IsHermitian ∧ Y.trace = 0 ∧ Y * Y = Y + (6:ℂ) • (1 : Five)

private theorem rotate {Y : Five} (h : ChargeShape Y) (u : U 5) :
    ChargeShape (u.val * Y * u.valᴴ) := by
  have l : u.valᴴ * u.val = 1 := Matrix.mem_unitaryGroup_iff'.mp u.property
  have r : u.val * u.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp u.property
  refine ⟨?_,?_,?_⟩
  · change (u.val * Y * u.valᴴ)ᴴ = _
    rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,h.1.eq,Matrix.mul_assoc]
  · rw [trace_mul_cycle,l,Matrix.one_mul,h.2.1]
  · rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc (u.val * Y),
      l, Matrix.mul_one,Matrix.mul_assoc u.val,h.2.2,Matrix.mul_add,Matrix.add_mul,
      Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,r]

private theorem diagonal_root {d : Fin 5 → ℂ} (q : ChargeShape (diagonal d)) (i : Fin 5) :
    d i = 3 ∨ d i = -2 := by
  have e := congrArg (fun M : Five => M i i) q.2.2
  simp only [diagonal_mul_diagonal,diagonal_apply_eq,Matrix.add_apply,Matrix.smul_apply,
    one_apply_eq,smul_eq_mul,mul_one] at e
  have z : (d i - 3)*(d i - -2) = 0 := by linear_combination e
  simpa only [mul_eq_zero,sub_eq_zero] using z

private theorem multiplicity {d : Fin 5 → ℂ} (q : ChargeShape (diagonal d)) :
    Fintype.card {i : Fin 5 // d i = 3} = 2 := by
  classical
  have t : ∑ i, d i = 0 := by simpa only [trace_diagonal] using q.2.1
  have e (i : Fin 5) : d i = 5*(if d i = 3 then 1 else 0) - 2 := by
    rcases diagonal_root q i with hi|hi <;> norm_num [hi]
  have s := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin 5)) = _) (fun i _ => e i)
  rw [t,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_boole,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin] at s
  rw [Fintype.card_subtype]
  have h : ((Finset.univ.filter (fun i => d i = 3)).card : ℂ) = 2 := by
    norm_num at s
    linear_combination -s/5
  exact_mod_cast h

private theorem same_spectrum {d c : Fin 5 → ℂ}
    (p : ChargeShape (diagonal d)) (q : ChargeShape (diagonal c)) :
    ∃ e : Equiv.Perm (Fin 5), d ∘ e = c := by
  classical
  let P := fun i => c i = 3
  let Q := fun i => d i = 3
  have h : Fintype.card {i // P i} = Fintype.card {i // Q i} :=
    (multiplicity q).trans (multiplicity p).symm
  let f := Fintype.equivOfCardEq h
  let g : {i // ¬P i} ≃ {i // ¬Q i} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype_compl,Fintype.card_subtype_compl,h])
  let e := (Equiv.sumCompl P).symm.trans ((Equiv.sumCongr f g).trans (Equiv.sumCompl Q))
  refine ⟨e,?_⟩
  funext i
  obtain ⟨j,rfl⟩ := (Equiv.sumCompl P).surjective i
  rw [Function.comp_apply]
  change d ((Equiv.sumCompl Q) ((Equiv.sumCongr f g)
    ((Equiv.sumCompl P).symm ((Equiv.sumCompl P) j)))) = _
  rw [Equiv.symm_apply_apply]
  cases j with
  | inl a => exact Eq.trans (show d (f a).val = 3 from (f a).property) (Eq.symm a.property)
  | inr a =>
    exact ((diagonal_root p (g a).val).resolve_left (g a).property).trans
      ((diagonal_root q a.val).resolve_left a.property).symm

private theorem model_shape :
    ∃ c : Fin 5 → ℂ, centered (diagonal w) = diagonal c ∧ ChargeShape (diagonal c) := by
  let c (i : Fin 5) : ℂ := 5*w i - 2
  have t : (∑ i, w i) = 2 := by norm_num [w,Fin.sum_univ_succ]
  refine ⟨c,?_,?_,?_,?_⟩
  · rw [centered,trace_diagonal,t]
    ext i j
    simp only [Matrix.smul_apply,Matrix.one_apply,Matrix.sub_apply,diagonal_apply,smul_eq_mul,c]
    split <;> ring
  · change (diagonal c)ᴴ = diagonal c
    ext i j
    by_cases h : i = j
    · subst j
      fin_cases i <;> norm_num [c,w]
    · simp [conjTranspose_apply,h,Ne.symm h]
  · rw [trace_diagonal]
    norm_num [c,w,Fin.sum_univ_succ]
  · rw [diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst j
      fin_cases i <;> norm_num [c,w]
    · simp [h]

/-- The normalized charge orbit has an intrinsic description in the
five-dimensional Hermitian space. -/
theorem orbit_iff (Y : Five) :
    (∃ u : U 5, Y = u.val * centered (diagonal w) * u.valᴴ) ↔ ChargeShape Y := by
  obtain ⟨c,hc,q⟩ := model_shape
  rw [hc]
  constructor
  · rintro ⟨u,rfl⟩
    exact rotate q u
  · intro h
    let a : U 5 := h.1.eigenvectorUnitary
    let d (i : Fin 5) : ℂ := h.1.eigenvalues i
    have spec : Y = a.val * diagonal d * a.valᴴ := h.1.spectral_theorem
    have diag : a.valᴴ * Y * a.val = diagonal d := by
      have f := h.1.conjStarAlgAut_star_eigenvectorUnitary
      rw [Unitary.conjStarAlgAut_star_apply] at f
      exact f
    have p : ChargeShape (diagonal d) := by
      rw [← diag]
      simpa only [Unitary.coe_star,star_eq_conjTranspose,conjTranspose_conjTranspose] using
        rotate h (star a)
    obtain ⟨e,he⟩ := same_spectrum p q
    let V := a.val.submatrix id e
    have unit : V ∈ Matrix.unitaryGroup (Fin 5) ℂ := by
      apply Matrix.mem_unitaryGroup_iff.mpr
      change V * Vᴴ = 1
      have r : a.val * a.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp a.property
      rw [show V = a.val.submatrix id e from rfl,conjTranspose_submatrix,
        submatrix_mul_equiv,r]
      rfl
    refine ⟨⟨V,unit⟩,?_⟩
    change Y = a.val.submatrix id e * diagonal c * (a.val.submatrix id e)ᴴ
    rw [← he,← submatrix_diagonal_equiv,conjTranspose_submatrix,submatrix_mul_equiv,
      submatrix_mul_equiv,← spec]
    rfl

/-- Every positive log ratio and every normalized charge with the intrinsic
matrix identities reconstruct exactly one correlation. -/
theorem readings_iff {L : Type u} {G : Type v} {S : Foundation.Root.Consequence L G}
    {y : (ℝ → Trial) × AllScales} (r : Comparison.run S y) (h t : ℝ) (Y C : Five) :
    (measured (y.2.2 h) C ∧ logOdds C = t ∧ chargeMatrix C = Y) ↔
      0 < t ∧ ChargeShape Y ∧ C = combineReadings t Y := by
  obtain ⟨_,rfl⟩ := (Comparison.complete S y).mp r
  change (measured resolved C ∧ logOdds C = t ∧ chargeMatrix C = Y) ↔ _
  constructor
  · rintro ⟨⟨b,u,rfl⟩,rfl,rfl⟩
    refine ⟨?_,?_,(reconstruct b u).symm⟩
    · have hb : 0 < b.val := b.property
      rw [logOdds_conjugate,logOdds_resolved]
      positivity
    · rw [conjugate,(projection b).2]
      exact (orbit_iff _).mp ⟨u,rfl⟩
  · rintro ⟨ht,s,rfl⟩
    obtain ⟨u,rfl⟩ := (orbit_iff _).mpr s
    let b : Temp := ⟨2*t/21, by change 0 < 2*t/21; positivity⟩
    have eq : logOdds (u.val * correlation resolved b * u.valᴴ) = t := by
      rw [logOdds_conjugate,logOdds_resolved]
      change 21*(2*t/21)/2 = t
      ring
    have val := conjugate (correlation resolved b) u
    rw [(projection b).2] at val
    have x := reconstruct b u
    dsimp only at x
    rw [eq,val] at x
    rw [x]
    exact ⟨⟨b,u,rfl⟩,eq,val⟩

theorem coordinates {L : Type u} {G : Type v} {S : Foundation.Root.Consequence L G}
    {y : (ℝ → Trial) × AllScales} (r : Comparison.run S y) (h t : ℝ) (Y : Five) :
    (∃! C, measured (y.2.2 h) C ∧ logOdds C = t ∧ chargeMatrix C = Y) ↔
      0 < t ∧ ChargeShape Y := by
  rw [existsUnique_congr fun C => readings_iff r h t Y C]
  exact ⟨fun ⟨_,⟨p,q,_⟩,_⟩ => ⟨p,q⟩,fun ⟨p,q⟩ => ⟨_,⟨p,q,rfl⟩,fun _ h => h.2.2⟩⟩

end
end Physics.ThermalGauge
