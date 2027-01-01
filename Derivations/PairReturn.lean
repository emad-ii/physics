module

public import Derivations.Entries
public import Derivations.Weights

@[expose] public section

/-! The later entries give entry 2 back at five labels. The reflection comes from entry 5
(`Corollaries.reflection`). The boosts of a pair and their planes give its pairing matrix up to one
real factor (`boosts`). The planes of entry 6 give it up to sign (`signs`), and the time component
of the metric fixes the factor (`pairing`). The occupation probabilities of the law in the limit of
infinite temperature are the equal weights of entry 2 (`hot_weights`). -/
namespace Physics.PairReturn
noncomputable section
open Single Dynamics.OneStructure Dynamics.Opening Equilibrium.Heat
open FieldTheory.Foundation (euclidean)
open FieldTheory.RealForm (wickMatrix wick_skew_iff wick_matrix_bracket)
open FieldTheory.Vacuum.WeylBasis (Mode)
open Filter Topology Matrix
variable {d : ℕ}

private theorem sg0 : sg 0 = -1 := by simp [sg, mark, FieldTheory.RealForm.sign]
private theorem sg1 (i : J) : sg i.succ = 1 := by simp [sg, mark, FieldTheory.RealForm.sign]
private theorem scaled (c : ℝ) (x y : Vec) : polarized (c • 1,ground.2) x y = c * q x y := by
  rw [← signed_chart]
  simp [polarized, ground, euclidean, Matrix.smul_mulVec, Finset.mul_sum, mul_left_comm]

/-- If the form of A on the axes is c times the signed form, then A is c times the identity. -/
private theorem unread {A : Mat} {c : ℝ} (h : ∀ a b, polarized (A,ground.2) (axis a) (axis b) =
    c * q (axis a) (axis b)) : A = c • 1 := by
  let N : Mat := .of fun i j => U (axis j) i
  let D : Mat := .diagonal sg
  let M : Mat := (ground.2 * N)ᵀ
  have g {A : Mat} {c : ℝ} (h : ∀ a b, polarized (A,ground.2) (axis a) (axis b) =
      c * q (axis a) (axis b)) : M * (A * N) = c • D := by
    ext a b
    refine (h a b).trans ?_
    by_cases e : a = b <;> simp [D, q_axis, axis, e, Ne.symm]
  have dd : D * D = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg _ (funext fun i => by cases i using Fin.cases <;> simp [sg0, sg1])
  have u : N * (D * M) = 1 := mul_eq_one_comm.mp (by
    rw [mul_assoc, show M * N = D by simpa using g fun a b => scaled 1 (axis a) (axis b), dd])
  calc A = N * (D * M) * A * (N * (D * M)) := by rw [u, one_mul, mul_one]
    _ = N * (D * (M * (A * N)) * (D * M)) := by simp only [mul_assoc]
    _ = c • 1 := by rw [g h, mul_smul_comm, dd, smul_mul_assoc, one_mul, mul_smul_comm, u]

/-- For a scalar field correlation C of p, `readPlanes p C R` says that the boosts,
with i on axis 0, lie in so(5,ℂ), preserve C and have commutators R. This holds
exactly when p.1 = cI and R is c² times the planes of step 6 for some real c. -/
theorem planes_iff {p : Mat × Mat} {C : Cov} (h : ScalarTest p C) (R : Planes) :
    readPlanes p C R ↔ ∃ c : ℝ, p.1 = c • 1 ∧ R = c^2 • standard := by
  obtain ⟨A,B⟩ := p
  obtain rfl : B = ground.2 := (Corollaries.reflection _).mp ⟨C,h⟩
  have hC := (family_iff ⟨1,one_pos⟩ C).mp ((scalar_iff _ C).mp h)
  have boost (c : ℝ) (i) : boostMatrix (c • 1,ground.2) i = Single.L c (space i) (axis 0) := by
    ext k j
    simp only [boostMatrix, fromSeed, Single.L, scaled, q_axis]; ring
  have s (c u v) : Single.L c u v = c • Single.L 1 u v := by ext; simp [Single.L]
  have rot (c : ℝ) (i j) : rotations (c • 1,ground.2) i j = c^2 • standard i j := by
    rw [← boostBracket, rotations, rotations, boost, boost, s, s c, boostMatrix, boostMatrix,
      from_ground, from_ground]
    simp only [smul_mul_smul_comm, ← pow_two, smul_sub]
  constructor
  · intro r
    obtain ⟨c,rfl⟩ : ∃ c : ℝ, A = c • 1 := by
      refine ⟨-polarized (A,ground.2) (axis 0) (axis 0),unread ?_⟩
      -- the boosts are skew for the signed form
      have z (i : J) (k j : Ix) : sg k * boostMatrix (A,ground.2) i k j +
          sg j * boostMatrix (A,ground.2) i j k = 0 := by
        obtain ⟨X,_,⟨hx,_⟩,_⟩ := r i i
        have t := congrFun (congrFun ((LieAlgebra.Orthogonal.mem_so Ix ℂ _).mp X.2) j) k
        rw [hx] at t
        exact (wick_skew_iff (mark k) (mark j) _ _).mp (add_eq_zero_iff_eq_neg.mpr t)
      have ne (i : J) : (0 : Ix) ≠ i.succ := (Fin.succ_ne_zero i).symm
      have z0 (j : J) := z j j.succ j.succ
      have z1 (i : J) := z i 0 0
      have z2 (i j : J) := z i 0 j.succ
      simp [boostMatrix, fromSeed, space, axis, sg0, sg1, ne] at z0 z1 z2
      refine fun a b => Fin.cases (Fin.cases ?_ (fun j => ?_) b)
        (fun i => Fin.cases ?_ (fun j => ?_) b) a
      · simp [q_axis, axis, sg0]
      · simp [q_axis, axis, z0]
      · simp [q_axis, axis, z1, ne i]
      · have := z2 i j
        by_cases e : j = i <;> simp [q_axis, axis, sg1, e] at this ⊢ <;> linarith
    refine ⟨c,rfl,funext₂ fun i j => ?_⟩
    obtain ⟨X,Y,hx,hy,hxy⟩ := r i j
    refine Eq.trans (unwind ?_) (rot c i j)
    rw [← hxy.1, rotations, wick_matrix_bracket, ← hx.1, ← hy.1]
    rfl
  · rintro ⟨c,rfl,rfl⟩ i j
    have hx (r) : realizes C (boostMatrix (c • 1,ground.2) r) (Z c (space r) (axis 0)) :=
      boost c r ▸ measuredZ C hC _ _ _
    refine ⟨_,_,hx i,hx j,?_⟩
    have : ⁅Z c (space i) (axis 0),Z c (space j) (axis 0)⁆ = Z (c^2) (space i) (space j) := by
      apply Subtype.ext
      change wickMatrix mark _ * wickMatrix mark _ - wickMatrix mark _ * wickMatrix mark _ =
        wickMatrix mark _
      rw [← wick_matrix_bracket, s (c^2), ← boost, ← boost]
      exact congrArg _ (rot c i j)
    rw [this, show (c^2 • standard) i j = Single.L (c^2) (space i) (space j) from (s _ _ _).symm]
    exact measuredZ C hC _ _ _

/-- The pair p has a scalar field correlation and planes R of its boosts exactly when its reflection
is the determined one and its pairing matrix is a real multiple of the identity. Every real multiple
occurs, zero among them. -/
theorem boosts (p : Mat × Mat) :
    (∃ C R, ScalarTest p C ∧ readPlanes p C R) ↔ ∃ c : ℝ, p = (c • 1,ground.2) := by
  refine ⟨fun ⟨C,R,h,r⟩ => ?_,?_⟩
  · obtain ⟨c,e,_⟩ := (planes_iff h R).mp r
    exact ⟨c,Prod.ext e ((Corollaries.reflection p).mp ⟨C,h⟩)⟩
  · rintro ⟨c,rfl⟩
    obtain ⟨C,h⟩ := (Corollaries.reflection (c • 1,ground.2)).mpr rfl
    exact ⟨C,_,h,(planes_iff h _).mpr ⟨c,rfl,rfl⟩⟩

/-- At five labels entry 2 comes back. A pair p is the determined one, the identity matrix and the
determined reflection, exactly when it has a scalar field correlation, its boosts are symmetries of
that correlation with some planes as commutators, and the time component of its metric is −1. The
other widths of entry 2 are not in this statement. -/
theorem pairing (p : Mat × Mat) : ((∃ C R, ScalarTest p C ∧ readPlanes p C R) ∧
    tangentMetric p 0 0 = -1) ↔ p = ground := by
  have t (c : ℝ) : tangentMetric (c • 1,ground.2) 0 0 = -c := by
    simp [tangentMetric, scaled, q_axis, axis, sg0]
  have o : ((1:ℝ) • 1,ground.2) = ground := by rw [one_smul]; rfl
  rw [boosts]
  exact ⟨fun ⟨⟨c,k⟩,e⟩ => by rw [k, t, neg_inj] at e; rw [k, e, o],
    by rintro rfl; exact ⟨⟨1,o.symm⟩,o ▸ t 1⟩⟩

/-- A pair p has a scalar field correlation on which its boosts have the planes of entry 6 as
commutators exactly when its pairing matrix is the identity or its negative and its reflection is
the determined one. -/
theorem signs (p : Mat × Mat) : (∃ C, ScalarTest p C ∧ readPlanes p C standard) ↔
    (p.1 = 1 ∨ p.1 = -1) ∧ p.2 = ground.2 := by
  have one : standard 0 1 1 2 = 1 := by simpa using standardEntry 0 1 0 1
  constructor
  · rintro ⟨C,h,r⟩
    obtain ⟨c,e,k⟩ := (planes_iff h _).mp r
    have k : c = 1 ∨ c = -1 := by
      simpa [one, eq_comm] using congrFun (congrFun (congrFun (congrFun k 0) 1) 1) 2
    exact ⟨k.imp (by rintro rfl; simpa using e) (by rintro rfl; simpa using e),
      (Corollaries.reflection p).mp ⟨C,h⟩⟩
  · rintro ⟨e,k⟩
    obtain ⟨C,h⟩ := (Corollaries.reflection p).mpr k
    refine ⟨C,h,(planes_iff h _).mpr ?_⟩
    exact e.elim (fun e => ⟨1,by simp [e]⟩) fun e => ⟨-1,by simp [e]⟩

/-! ### The weights -/

private theorem trace_weights (e : Fin (d+3) ↪ Mode) (w : (Fin (d+3) → Bool) → ℝ) :
    Score.Balanced w ↔ ∃ φ, TraceLaw φ ∧ w = table φ e := by
  have t : table (state 0) e = fun _ => 1/2^(d+3) := funext fun n => by simpa using uniform e n
  simp only [trace_iff, exists_eq_left, t]
  refine ⟨fun h => funext fun f => ?_,by rintro rfl; exact ⟨by simp,fun _ _ => rfl⟩⟩
  obtain ⟨one,h⟩ := (Weights.balanced_iff w).mpr h
  rw [Finset.sum_congr rfl fun g _ => h g f] at one
  exact eq_div_of_mul_eq (by positivity) (by simpa [mul_comm] using one)

/-- Let e be a list of d + 3 different modes and h a real scale. As b > 0 falls to zero, the
occupation probabilities of these modes in the thermal states of the law tend to 1/2^(d+3) on every
pattern. These are the balanced weights of entry 2, so w is `Score.Balanced` exactly when it is this
limit. -/
theorem hot_weights (h : ℝ) (e : Fin (d+3) ↪ Mode) (w : (Fin (d+3) → Bool) → ℝ) :
    Score.Balanced w ↔
      ∀ f, Tendsto (fun b => table ((determinedLaw.2 h).family b) e f) atBot (𝓝 (w f)) := by
  have k f : Tendsto (fun b => table ((determinedLaw.2 h).family b) e f) atBot
      (𝓝 (table (state 0) e f)) :=
    (tendsto_comp_coe_Ioi_atBot (a := (0:ℝ)) (f := fun b => table (state b) e f)).mpr
      ((Complex.continuous_re.tendsto _).comp (hot _))
  simp only [trace_weights e, trace_iff, exists_eq_left]
  exact ⟨fun q => q ▸ k,fun q => funext fun f => tendsto_nhds_unique (q f) (k f)⟩

end
end Physics.PairReturn
