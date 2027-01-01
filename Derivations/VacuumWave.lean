module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Derivations.ObserverMetric

@[expose] public section

/-! Nonlinear plane waves in the exact zero-scale vacuum.
The frame is a shear by a null vector. Its two independent transverse
profiles may be any twice continuously differentiable functions. -/


namespace Physics.VacuumWave
noncomputable section
open Foundation.Root
open Single (Patch regular)
open FieldTheory.Cartan FieldTheory.Cartan.Contractions FieldTheory.Cartan.FieldVacuum
open ContinuousLinearMap (proj)
set_option maxHeartbeats 1500000
universe u v

structure Pulse where
  A : ℝ → ℝ
  B : ℝ → ℝ
  smoothA : ContDiff ℝ 2 A
  smoothB : ContDiff ℝ 2 B

def phase : Point →L[ℝ] ℝ := proj (R := ℝ) (φ := fun _ : Idx => ℝ) 0 - proj (R := ℝ) (φ := fun _ : Idx => ℝ) 3
def ray : Point := ![1,0,0,1]
def unit (i : Idx) : Point := Pi.single i 1
def l (i : Idx) := phase (unit i)
def X (i : Idx) := unit i 1
def Y (i : Idx) := unit i 2

private theorem phase_ray : phase ray = 0 := by simp [phase,ray]
private theorem lower (i : Idx) : sign i * ray i = -l i := by
  fin_cases i <;> norm_num [sign,ray,l,phase,unit,Pi.single_apply]

def shear (f : ℝ) (v : Point) : Point := v + (f * phase v) • ray
private theorem cancel (f : ℝ) (v : Point) : shear (-f) (shear f v) = v := by
  simp [shear,phase_ray]

def change (f : ℝ) : Point ≃L[ℝ] Point :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := shear f
    invFun := shear (-f)
    left_inv := by exact cancel f
    right_inv := by intro v; simpa only [neg_neg] using cancel (-f) v
    map_add' := by
      intro a b
      simp only [shear,map_add,mul_add,add_smul]
      abel
    map_smul' := by
      intro a b
      simp only [shear,map_smul,smul_eq_mul,smul_add,smul_smul,RingHom.id_apply]
      rw [mul_left_comm] }

variable (w : Pulse)

def height (p : Point) :=
  w.A (phase p) * (p 1 * p 1 - p 2 * p 2) * (1/2) + w.B (phase p) * (p 1 * p 2)

def frame : Frame := fun p => change (height w p)
def patch : Patch := ⟨frame w,levi (frame w),Set.univ⟩

private theorem axes (i : Idx) : axis (frame w) i =
    fun p => unit i + (height w p * l i) • ray := rfl

private theorem coframe (p : Point) :
    (frame w p).symm.toContinuousLinearMap =
      ContinuousLinearMap.id ℝ Point + (-height w p) • phase.smulRight ray := by
  ext v i
  change (v + ((-height w p)*phase v) • ray) i = (v + (-height w p) • phase.smulRight ray v) i
  rw [ContinuousLinearMap.smulRight_apply,smul_smul]

private theorem smooth : ContDiff ℝ 2 (height w) := by
  have ha := w.smoothA
  have hb := w.smoothB
  unfold height
  fun_prop

private theorem valid : regular (patch w) := by
  refine ⟨isOpen_univ,Set.univ_nonempty,levi_lorentz _ _,?_,?_⟩
  · intro p _ i
    change ContDiffAt ℝ 2 (axis (frame w) i) p
    rw [axes]
    have hf := smooth w
    fun_prop
  · intro p _
    change DifferentiableAt ℝ (fun q => (frame w q).symm.toContinuousLinearMap) p
    simp only [coframe]
    have hf := (smooth w).differentiable (by norm_num)
    fun_prop

private theorem phase_axis (i : Idx) (p : Point) : phase (axis (frame w) i p) = l i := by
  simp [axes,phase_ray,l]

private theorem x_axis (i : Idx) (p : Point) : axis (frame w) i p 1 = X i := by
  simp [axes,ray,X]

private theorem y_axis (i : Idx) (p : Point) : axis (frame w) i p 2 = Y i := by
  simp [axes,ray,Y]

private theorem dA (p : Point) : HasFDerivAt (fun q => w.A (phase q))
    (deriv w.A (phase p) • phase) p :=
  ((w.smoothA.differentiable (by norm_num) _).hasDerivAt).comp_hasFDerivAt p phase.hasFDerivAt

private theorem dB (p : Point) : HasFDerivAt (fun q => w.B (phase q))
    (deriv w.B (phase p) • phase) p :=
  ((w.smoothB.differentiable (by norm_num) _).hasDerivAt).comp_hasFDerivAt p phase.hasFDerivAt

def grad (p : Point) (i : Idx) :=
  (w.A (phase p) * p 1 + w.B (phase p) * p 2) * X i +
  (w.B (phase p) * p 1 - w.A (phase p) * p 2) * Y i

def rate (p : Point) :=
  deriv w.A (phase p) * (p 1 * p 1 - p 2 * p 2) * (1/2) + deriv w.B (phase p) * (p 1 * p 2)

private theorem height_d (i : Idx) (p : Point) :
    fderiv ℝ (height w) p (axis (frame w) i p) = grad w p i + l i * rate w p := by
  have x := hasFDerivAt_apply (𝕜 := ℝ) 1 p
  have y := hasFDerivAt_apply (𝕜 := ℝ) 2 p
  have h := (((dA w p).mul ((x.mul x).sub (y.mul y))).mul_const (1/2)).add
    ((dB w p).mul (x.mul y))
  have h' : fderiv ℝ (height w) p = _ := h.fderiv
  rw [h']
  simp only [add_apply,smul_apply,
    sub_apply,ContinuousLinearMap.proj_apply,smul_eq_mul,
    Pi.mul_apply,Pi.sub_apply,phase_axis,x_axis,y_axis,grad,rate]
  ring


private theorem axis_d (i j : Idx) (p : Point) :
    fderiv ℝ (axis (frame w) j) p (axis (frame w) i p) =
      (l j * (grad w p i + l i * rate w p)) • ray := by
  have h := (((smooth w).differentiable (by norm_num) p).hasFDerivAt.mul_const (l j)).smul_const ray
  have d : fderiv ℝ (axis (frame w) j) p = _ := (h.const_add (unit j)).fderiv
  rw [d,ContinuousLinearMap.smulRight_apply,smul_apply,smul_eq_mul,height_d]

private theorem bracket_eq (p : Point) (i j a : Idx) :
    bracket (frame w) p i j a = (l i * grad w p j - l j * grad w p i) * l a := by
  have h (c : ℝ) : (frame w p).symm (c • ray) = c • ray := by
    change shear (-height w p) (c • ray) = _
    simp [shear,phase_ray]
  rw [bracket,axis_d,axis_d,← sub_smul,h,Pi.smul_apply,smul_eq_mul,mul_left_comm,lower]
  ring

def Γ : Connection := fun p i j k => l i * (grad w p j * l k - grad w p k * l j)
private theorem connection : levi (frame w) = Γ w := by
  funext p i j k
  rw [levi,FieldTheory.Projections.contorsion,bracket_eq,bracket_eq,bracket_eq,Γ]
  ring


def hessian (p : Point) (i j : Idx) :=
  w.A (phase p) * (X i * X j - Y i * Y j) + w.B (phase p) * (X i * Y j + Y i * X j)
def changeGrad (p : Point) (i : Idx) :=
  (deriv w.A (phase p) * p 1 + deriv w.B (phase p) * p 2) * X i +
  (deriv w.B (phase p) * p 1 - deriv w.A (phase p) * p 2) * Y i

private theorem grad_d (p : Point) (i j : Idx) :
    DifferentiableAt ℝ (fun q => grad w q j) p ∧
    fderiv ℝ (fun q => grad w q j) p (axis (frame w) i p) =
      hessian w p i j + l i * changeGrad w p j := by
  have x := hasFDerivAt_apply (𝕜 := ℝ) 1 p
  have y := hasFDerivAt_apply (𝕜 := ℝ) 2 p
  have h := ((((dA w p).mul x).add ((dB w p).mul y)).mul_const (X j)).add
    ((((dB w p).mul x).sub ((dA w p).mul y)).mul_const (Y j))
  refine ⟨h.differentiableAt,?_⟩
  have h' : fderiv ℝ (fun q => grad w q j) p = _ := h.fderiv
  rw [h']
  simp only [add_apply,smul_apply,sub_apply,ContinuousLinearMap.proj_apply,smul_eq_mul,
    phase_axis,x_axis,y_axis,hessian,changeGrad]
  ring

private theorem along_Γ (p : Point) (i j b a : Idx) :
    along (frame w) i (fun q => Γ w q j b a) p =
    l j * (l a * (hessian w p i b + l i * changeGrad w p b) -
      l b * (hessian w p i a + l i * changeGrad w p a)) := by
  have d (k : Idx) := (grad_d w p i k).1.hasFDerivAt
  have h := (((d b).mul_const (l a)).sub ((d a).mul_const (l b))).const_mul (l j)
  have e : fderiv ℝ (fun q => Γ w q j b a) p = _ := h.fderiv
  simp only [along,e,smul_apply,sub_apply,smul_eq_mul,(grad_d w p i _).2]

private theorem quadratic (p : Point) (a b i j : Idx) :
    ∑ k, sign k * (Γ w p j b k * Γ w p i k a - Γ w p i b k * Γ w p j k a -
      bracket (frame w) p i j k * Γ w p k b a) = 0 := by
  have comm (k : Idx) : Γ w p j b k * Γ w p i k a = Γ w p i b k * Γ w p j k a := by
    simp only [Γ]
    ring
  simp only [comm,sub_self,bracket_eq,Fin.sum_univ_four]
  norm_num [Γ,sign,l,phase,unit,Pi.single_apply]
  ring

def blade (U : Idx → ℝ) (i j : Idx) := l i * U j - l j * U i

/-- Curvature of the Levi-Civita connection. The profile derivatives cancel,
as do all quadratic connection and bracket terms. -/
theorem tidal (p : Point) (a b i j : Idx) :
    curvature (patch w).E (patch w).Γ p a b i j =
      -w.A (phase p) * (blade X a b * blade X i j - blade Y a b * blade Y i j) -
       w.B (phase p) * (blade X a b * blade Y i j + blade Y a b * blade X i j) := by
  change curvature (frame w) (levi (frame w)) p a b i j = _
  rw [connection,curvature,along_Γ,along_Γ,quadratic]
  simp only [blade,hessian]
  ring

/-- Both profiles disappear in the Ricci contraction everywhere. -/
theorem ricci (p : Point) (a b : Idx) :
    curvatureRicci (curvature (patch w).E (patch w).Γ p) a b = 0 := by
  simp only [curvatureRicci,tidal,Fin.sum_univ_four]
  fin_cases a <;> fin_cases b <;>
    norm_num [blade,FieldTheory.Cartan.lorentzSign,l,X,Y,phase,unit,Pi.single_apply]


variable {L : Type u} {G : Type v} {S : Consequence L G} {y : (ℝ → Trial) × AllScales}

/-- The observer metric of this frame has just one null-square term. -/
theorem metric (p v z : Point) : ObserverMetric.metric (patch w).E p v z =
    ObserverMetric.η v z + 2 * height w p * phase v * phase z := by
  change ObserverMetric.η (shear (-height w p) v) (shear (-height w p) z) = _
  norm_num [ObserverMetric.η,Fin.sum_univ_four,sign,shear,ray,phase]
  ring

/-- Translation along the same null direction preserves all the data.
In particular the profiles move one unit in z per unit of chart time. -/
theorem propagation (p : Point) (s : ℝ) :
    ObserverMetric.metric (patch w).E p ray ray = 0 ∧
    (patch w).E (p + s • ray) = (patch w).E p ∧
    (patch w).Γ (p + s • ray) = (patch w).Γ p ∧
    curvature (patch w).E (patch w).Γ (p + s • ray) =
      curvature (patch w).E (patch w).Γ p := by
  have h : phase (p + s • ray) = phase p := by simp [phase_ray]
  have x : (p + s • ray) 1 = p 1 := by simp [ray]
  have y : (p + s • ray) 2 = p 2 := by simp [ray]
  refine ⟨?_,?_,?_,?_⟩
  · rw [metric,phase_ray]
    norm_num [ObserverMetric.η,Fin.sum_univ_four,sign,ray]
  · change change (height w (p + s • ray)) = change (height w p)
    simp only [height,h,x,y]
  · change levi (frame w) (p + s • ray) = levi (frame w) p
    rw [connection]
    funext i j a
    simp only [Γ,grad,h,x,y]
  · funext a b i j
    rw [tidal,tidal,h]

/-- The full equations of the cascade retain every member of this family. -/
theorem retained (r : Entailment.run S y) : patch w ∈ (y.2.1 0).patches := by
  rw [((determination.entailment S).complete y |>.mp r).2]
  change Single.einstein Single.ground (-((0:ℝ)^2)) (patch w)
  refine ⟨valid w,fun _ _ => rfl,fun p _ a b => ?_⟩
  change curvatureRicci (curvature (patch w).E (patch w).Γ p) a b = _
  rw [ricci]
  ring

def line (t : ℝ) : Point := t • unit 0
private theorem phase_line (t : ℝ) : phase (line t) = t := by
  simp [phase,line,unit]

/-- On this clock line, even the full frame and connection are independent
of the two profiles. The time tangent is the unit time axis of that frame. -/
theorem clock (t : ℝ) :
    (patch w).E (line t) = ContinuousLinearEquiv.refl ℝ Point ∧
    (patch w).Γ (line t) = 0 ∧
    HasDerivAt line (axis (patch w).E 0 (line t)) t ∧
    ObserverMetric.metric (patch w).E (line t) (unit 0) (unit 0) = -1 := by
  have h : (patch w).E (line t) = ContinuousLinearEquiv.refl ℝ Point := by
    ext v
    change shear (height w (line t)) v _ = _
    simp [shear,height,line,unit]
  refine ⟨h,?_,?_,?_⟩
  · change levi (frame w) (line t) = 0
    rw [connection]
    funext i j a
    simp [Γ,grad,line,unit]
  · rw [axis,h]
    simpa only [one_smul] using! (hasDerivAt_id' t).smul_const (unit 0)
  · rw [ObserverMetric.metric,h]
    norm_num [ObserverMetric.η,sign,Fin.sum_univ_four,unit,Pi.single_apply]

/-- The two independent measured polarizations of a vacuum wave. -/
theorem read (t : ℝ) :
    curvature (patch w).E (patch w).Γ (line t) 0 1 0 1 = -w.A t ∧
    curvature (patch w).E (patch w).Γ (line t) 0 1 0 2 = -w.B t := by
  rw [tidal,tidal,phase_line]
  norm_num [blade,l,X,Y,phase,unit,Pi.single_apply]


/-- Vanishing profiles at a single phase suffice for complete agreement
with flat data there, independent of both profile derivatives. -/
private theorem zero_event (p : Point) (ha : w.A (phase p) = 0) (hb : w.B (phase p) = 0) :
    (patch w).E p = ContinuousLinearEquiv.refl ℝ Point ∧
    (patch w).Γ p = 0 ∧ curvature (patch w).E (patch w).Γ p = 0 := by
  refine ⟨?_,?_,?_⟩
  · ext v
    change shear (height w p) v _ = _
    simp [shear,height,ha,hb]
  · change levi (frame w) p = 0
    rw [connection]
    funext i j a
    simp [Γ,grad,ha,hb]
  · funext a b i j
    simp [tidal,ha,hb]

def ramp (a b : ℝ) : Pulse :=
  ⟨fun t => -a*t, fun t => -b*t, by fun_prop, by fun_prop⟩

/-- Every pair of curvature slopes is realized with *the same* frame,
connection and full curvature at the origin. -/
theorem slopes (r : Entailment.run S y) (a b : ℝ) :
    ∃ v ∈ (y.2.1 0).patches, v.U = Set.univ ∧
      v.E 0 = ContinuousLinearEquiv.refl ℝ Point ∧ v.Γ 0 = 0 ∧ curvature v.E v.Γ 0 = 0 ∧
      HasDerivAt (fun t => curvature v.E v.Γ (line t) 0 1 0 1) a 0 ∧
      HasDerivAt (fun t => curvature v.E v.Γ (line t) 0 1 0 2) b 0 := by
  let f := ramp a b
  obtain ⟨e,g,k⟩ := zero_event f 0 (by simp [f,ramp]) (by simp [f,ramp])
  refine ⟨patch f,retained f r,rfl,e,g,k,?_,?_⟩
  · rw [funext fun t => (read f t).1]
    simp only [f,ramp,neg_mul,neg_neg]
    simpa using (hasDerivAt_id' (0:ℝ)).const_mul a
  · rw [funext fun t => (read f t).2]
    simp only [f,ramp,neg_mul,neg_neg]
    simpa using (hasDerivAt_id' (0:ℝ)).const_mul b

def rest : Pulse := ⟨fun _ => 0, fun _ => 0, contDiff_const, contDiff_const⟩
def arrival : Pulse := ⟨expNegInvGlue, fun _ => 0, expNegInvGlue.contDiff, contDiff_const⟩

/-- A flat solution and a smooth incoming wave agree on a closed null half-space bounded by a
characteristic surface. They differ at every positive clock time on the central line. -/
theorem branching (r : Entailment.run S y) :
    ∃ v ∈ (y.2.1 0).patches, ∃ q ∈ (y.2.1 0).patches,
      v.U = Set.univ ∧ q.U = Set.univ ∧
      (∀ p, phase p ≤ 0 → v.E p = q.E p ∧ v.Γ p = q.Γ p ∧
        curvature v.E v.Γ p = curvature q.E q.Γ p) ∧
      (∀ t, v.E (line t) = q.E (line t) ∧ v.Γ (line t) = q.Γ (line t)) ∧
      (∀ t, 0 < t → curvature v.E v.Γ (line t) 0 1 0 1 ≠ curvature q.E q.Γ (line t) 0 1 0 1) := by
  refine ⟨patch rest,retained rest r,patch arrival,retained arrival r,rfl,rfl,?_,?_,?_⟩
  · intro p h
    obtain ⟨e,g,k⟩ := zero_event rest p rfl rfl
    obtain ⟨e',g',k'⟩ := zero_event arrival p (expNegInvGlue.zero_of_nonpos h) rfl
    exact ⟨e.trans e'.symm,g.trans g'.symm,k.trans k'.symm⟩
  · intro t
    exact ⟨(clock rest t).1.trans (clock arrival t).1.symm,
      (clock rest t).2.1.trans (clock arrival t).2.1.symm⟩
  · intro t ht
    rw [(read rest t).1,(read arrival t).1]
    change -(0:ℝ) ≠ -expNegInvGlue t
    simp only [neg_inj,ne_eq]
    exact (expNegInvGlue.pos_of_pos ht).ne

end
end Physics.VacuumWave
