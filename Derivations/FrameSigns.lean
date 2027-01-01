module

public import Derivations.ObserverMetric

@[expose] public section

/-! A frame carries a direction of time and a handedness, and its metric carries neither. Reversing
any axes of a solution leaves the metric unchanged at every event and gives a solution in the table
at the same scale. The first-order changes of a frame that leave the inverse metric unchanged have
dimension six. -/
namespace Physics.FrameSigns
noncomputable section
open FieldTheory.Cartan FieldTheory.Cartan.Contractions FieldTheory.Cartan.FieldVacuum
open FieldTheory.Projections Single ObserverMetric Foundation.Root
open scoped ContDiff Matrix
set_option maxHeartbeats 800000

/-- One sign for each axis. -/
abbrev Signs := Idx → ℤˣ
variable (s : Signs)

/-- The sign of axis i as a real number. -/
def val (i : Idx) : ℝ := ((s i : ℤ) : ℝ)

private theorem val_sq (i : Idx) : val s i * val s i = 1 := by
  rcases Int.units_eq_one_or (s i) with h | h <;> simp [val,h]

/-- Multiply each coordinate by the sign of its axis. -/
def flip : Point ≃L[ℝ] Point :=
  (LinearEquiv.ofInvolutive (LinearMap.pi fun i => val s i • LinearMap.proj i) fun x =>
    funext fun i => by simp [← mul_assoc,val_sq]).toContinuousLinearEquiv

/-- The frame with the chosen axes reversed. -/
def turned (E : Frame) : Frame := fun p => (flip s).trans (E p)

/-- Reversing any set of axes leaves the metric unchanged at every event. -/
theorem metric_same (E : Frame) : metric (turned s E) = metric E := by
  funext p x y
  change ∑ i, sign i * (val s i * (E p).symm x i) * (val s i * (E p).symm y i) =
    ∑ i, sign i * (E p).symm x i * (E p).symm y i
  exact Finset.sum_congr rfl fun i _ => by
    linear_combination (sign i * (E p).symm x i * (E p).symm y i) * val_sq s i

private theorem axis_eq (E : Frame) (i : Idx) : axis (turned s E) i = val s i • axis E i := by
  have e : flip s (Pi.single i 1) = val s i • Pi.single i 1 := funext fun j => by
    change val s j * (Pi.single i 1 : Point) j = val s i * (Pi.single i 1 : Point) j
    rcases eq_or_ne j i with rfl | h <;> simp [*]
  exact funext fun p => (congrArg (E p) e).trans (map_smul (E p) _ _)

/-- A local geometry with the chosen axes of its frame reversed, on the same domain and with the
metric connection of the new frame. -/
def move (v : Patch) : Patch := ⟨turned s v.E, levi (turned s v.E), v.U⟩

private theorem bracket_eq (E : Frame) (x : Point) (i j k : Idx) :
    bracket (turned s E) x i j k = val s i * val s j * val s k * bracket E x i j k := by
  have dual (y : Point) : (turned s E x).symm y = fun k => val s k * (E x).symm y k := rfl
  simp only [bracket,dual,axis_eq,fderiv_const_smul_field,Pi.smul_apply,smul_apply,map_smul,
    map_sub,Pi.sub_apply,smul_eq_mul]
  ring

private theorem levi_eq (E : Frame) : levi (turned s E) =
    fun x i j k => val s i * val s j * val s k * levi E x i j k := by
  funext x i j k
  simp only [levi,contorsion,bracket_eq]
  ring

private theorem curvature_eq (E : Frame) (x : Point) (a b i j : Idx) :
    curvature (turned s E) (levi (turned s E)) x a b i j =
      val s a * val s b * val s i * val s j * curvature E (levi E) x a b i j := by
  have along_eq (k t : Idx) : along (turned s E) k (fun y => levi (turned s E) y t b a) x =
      val s k * val s t * val s b * val s a * along E k (fun y => levi E y t b a) x := by
    rw [levi_eq,show (fun y => val s t * val s b * val s a * levi E y t b a) =
      (val s t * val s b * val s a) • (fun y => levi E y t b a) from rfl]
    simp only [along,axis_eq,fderiv_const_smul_field,Pi.smul_apply,smul_apply,map_smul,smul_eq_mul]
    ring
  unfold curvature
  rw [along_eq,along_eq,mul_add,mul_sub,Finset.mul_sum]
  congr 1
  · ring
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [bracket_eq,levi_eq]
  linear_combination (sign k * val s a * val s b * val s i * val s j *
    (levi E x j b k * levi E x i k a - levi E x i b k * levi E x j k a -
      bracket E x i j k * levi E x k b a)) * val_sq s k

universe u v
/-- Reverse any chosen axes of a solution in the determined table at scale h and take the metric
connection of the new frame. The result is again in the table at h, with the same domain and the
same metric at every event, and each axis is multiplied by its sign. -/
theorem table {L : Type u} {G : Type v} {S : Consequence L G}
    {y : (ℝ → Trial) × AllScales} (r : Entailment.run S y) (h : ℝ) {w : Patch}
    (hw : w ∈ (y.2.1 h).patches) :
    move s w ∈ (y.2.1 h).patches ∧ (move s w).U = w.U ∧ metric (move s w).E = metric w.E ∧
      ∀ i, axis (move s w).E i = val s i • axis w.E i := by
  rw [((determination.entailment S).complete y |>.mp r).2] at hw ⊢
  obtain ⟨⟨op,ne,_,d,c⟩,_,ric⟩ := hw
  refine ⟨⟨⟨op,ne,levi_lorentz _ _,fun x hx i => ?_,fun x hx => (differentiableAt_const (𝕜 := ℝ)
    (c := (flip s).symm.toContinuousLinearMap)).clm_comp (c x hx)⟩,fun _ _ => rfl,
    fun x hx i j => ?_⟩,rfl,metric_same s w.E,axis_eq s w.E⟩
  · change ContDiffAt ℝ 2 (axis (turned s w.E) i) x
    rw [axis_eq]
    exact (d x hx i).const_smul (val s i)
  · have q : curvatureRicci (curvature (turned s w.E) (levi (turned s w.E)) x) i j =
        val s i * val s j * curvatureRicci (curvature w.E (levi w.E) x) i j := by
      simp only [curvatureRicci,curvature_eq,Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      linear_combination
        (lorentzSign k * val s i * val s j * curvature w.E (levi w.E) x k i k j) * val_sq s k
    refine q.trans ?_
    rw [ric x hx i j,tangent_metric]
    rcases eq_or_ne i j with rfl | e
    · linear_combination (3 * h^2 * lorentzMetric i i) * val_sq s i
    · simp [lorentzMetric,e]

/-- The first-order change of the inverse metric F η Fᵀ at F = 1 when the frame F changes by X. Here
η is the diagonal matrix of the signs of the metric. -/
def variation : Matrix Idx Idx ℝ →ₗ[ℝ] Matrix Idx Idx ℝ where
  toFun X := X * Matrix.diagonal sign + Matrix.diagonal sign * Xᵀ
  map_add' X Y := by rw [Matrix.transpose_add]; noncomm_ring
  map_smul' a X := by simp [Matrix.transpose_smul]

private def silent : LinearMap.ker variation ≃ₗ[ℝ] (Fin 6 → ℝ) where
  toFun X := ![X.1 0 1,X.1 0 2,X.1 0 3,X.1 1 2,X.1 1 3,X.1 2 3]
  invFun v := ⟨!![0,v 0,v 1,v 2; v 0,0,v 3,v 4; v 1,-v 3,0,v 5; v 2,-v 4,-v 5,0], by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [variation,sign,Matrix.vecMul_diagonal,Matrix.diagonal_mul]⟩
  map_add' X Y := by ext i; fin_cases i <;> rfl
  map_smul' a X := by ext i; fin_cases i <;> rfl
  left_inv X := by
    ext i j
    have e : variation X.1 i j = 0 := congrFun (congrFun X.2 i) j
    simp only [variation,LinearMap.coe_mk,AddHom.coe_mk,Matrix.add_apply,Matrix.mul_diagonal,
      Matrix.diagonal_mul,Matrix.transpose_apply] at e
    fin_cases i <;> fin_cases j <;> norm_num [sign] at e ⊢ <;> linarith
  right_inv v := by ext i; fin_cases i <;> rfl

/-- The first-order changes X of a frame, written in its own components, have dimension sixteen. The
kernel of `variation` has dimension six and its range has dimension ten. -/
theorem count : Module.finrank ℝ (Matrix Idx Idx ℝ) = 16 ∧
    Module.finrank ℝ (LinearMap.ker variation) = 6 ∧
    Module.finrank ℝ (LinearMap.range variation) = 10 := by
  have a : Module.finrank ℝ (Matrix Idx Idx ℝ) = 16 := by simp [Module.finrank_matrix]
  have b : Module.finrank ℝ (LinearMap.ker variation) = 6 := by simp [silent.finrank_eq]
  have c := LinearMap.finrank_range_add_finrank_ker variation
  exact ⟨a,b,by omega⟩

end
end Physics.FrameSigns
