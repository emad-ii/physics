module

public import Bridge.Laws

@[expose] public section


namespace Physics
universe u v

theorem patternsComplete {L : Type u} {G : Type v} (S : Palomar.Consequence L G) :
    S.MU ↔ ∀ n (f : Fin n → Bool), f ∈ Palomar.patterns S n := by
  classical
  rw [Palomar.mu_stock]
  simp only [Palomar.patterns_stock, Equilibrium.Context.patterns, Finset.mem_filter,
    Finset.mem_univ, true_and]
  refine ⟨fun m _ f => Equilibrium.Context.all_of_mu S.stock m f, fun all => ?_⟩
  obtain ⟨g,c,T,sound,bits⟩ := all 1 fun _ => true
  exact ⟨(g,c),sound 0 g c ((bits 0).mp rfl)⟩

theorem scorePair {L : Type u} {G : Type v} (S : Palomar.Consequence L G)
    (d : ℕ) (p : Palomar.M d × Palomar.M d) :
    Palomar.matchesScores (Palomar.patterns S (d+3)) p ↔ S.MU ∧
      p = (1, Matrix.of fun i j => if i = j then 1 - (2 : ℝ) / ((d+3 : ℕ) : ℝ)
        else -((2 : ℝ) / ((d+3 : ℕ) : ℝ))) := by
  rw [Palomar.matchesScores_stock, Palomar.mu_stock]
  change InferenceOpening.matchesScores (Equilibrium.Context.patterns S.stock (d+3)) p ↔
    S.stock.MU ∧ p = Physics.pair d
  have all (m : S.stock.MU) : Equilibrium.Context.patterns S.stock = Physics.cube := by
    funext n
    apply Finset.eq_univ_of_forall
    intro f
    rw [← Palomar.patterns_stock]
    exact (patternsComplete S).mp ((Palomar.mu_stock S).mpr m) n f
  constructor
  · intro q
    have m : S.stock.MU := by
      rw [Equilibrium.Context.bridge_patterns] at q
      exact (Equilibrium.Context.bridge_mu S.stock).mp
        (Equilibrium.Heat.necessary (Equilibrium.Context.premise S.stock)
          (Equilibrium.Context.step S.stock) q.2)
    rw [all m] at q
    exact ⟨m,(Physics.each_pair d p).mp q⟩
  · rintro ⟨m,rfl⟩
    rw [all m]
    exact (Physics.each_pair d _).mpr rfl

theorem vacuumDimension (H : ℝ) (d : ℕ) :
    (∃! V, Palomar.Native.realized (Palomar.Native.problem H d) V) ↔ d+2 = 4 := by
  rw [Palomar.Native.unique_stock, Physics.RealContinuation.uniqueVacuum]
  omega

theorem vacuumGeometry (H : ℝ) (v : Palomar.Patch) :
    Palomar.Native.accepts H 2 v ↔
      let Γ : Palomar.Connection := fun x a b c =>
        (Palomar.Cartan.bracket v.E x a b c - Palomar.Cartan.bracket v.E x b c a +
          Palomar.Cartan.bracket v.E x c a b) / 2
      Palomar.Cartan.regular v ∧ Set.EqOn v.Γ Γ v.U ∧
        ∀ x ∈ v.U, ∀ i j,
          (∑ k : Fin 4, Palomar.Cartan.sign k * Palomar.Cartan.curvature v.E Γ x k i k j) =
            3*H^2 * Palomar.Cartan.metric i j := by
  rw [Palomar.Native.accepts_stock]
  have native (w : Single.Patch) : Physics.accepted H 2 w ↔ Single.einstein Single.ground (-(H^2)) w := by
    constructor
    · rintro ⟨_, f, rfl, b, hb, hv⟩
      exact (Physics.RealContinuation.fourEquation H b hb f).mp hv
    intro hv
    obtain ⟨b,hb⟩ := ((Physics.RealContinuation.dimensionCriterion H 2).mpr rfl).1
    let f : (Physics.RealContinuation.fourDimensional H).Field := ⟨w,hv.1⟩
    exact ⟨(Physics.RealContinuation.uniqueVacuum H 2).mpr rfl, f, rfl, b, hb,
      (Physics.RealContinuation.fourEquation H b hb f).mpr hv⟩
  rw [native v.stock]
  simp only [Single.einstein, Single.tangent_metric, neg_mul_neg]
  rfl

theorem scalarResolution (C : Palomar.Cov) :
    Palomar.Scalar.accepts C ↔ ∃ b t : ℝ, 0 < b ∧ 0 < t ∧ Palomar.Scalar.resolution C b t := by
  rw [Palomar.Scalar.accepts_stock, Observables.scalarCovarianceFibre (0 : Palomar.Ix) (by decide)]
  constructor
  · rintro ⟨b,t,hb,ht,h⟩
    exact ⟨b,t,hb,ht,(Palomar.Scalar.resolution_stock C b t hb ht).mpr h⟩
  · rintro ⟨b,t,hb,ht,h⟩
    exact ⟨b,t,hb,ht,(Palomar.Scalar.resolution_stock C b t hb ht).mp h⟩

theorem curvatureCoefficient (H : ℝ) (C : Palomar.Cov)
    (h : Palomar.Scalar.accepts C) (a : ℝ) :
    Palomar.Planar.measured H C a ↔ a = -(H^2) := by
  rw [Palomar.bracket_stock]
  apply Physics.bracket_iff H C _ a
  rwa [Palomar.Scalar.accepts_stock, Observables.scalarCovarianceFibre (0 : Palomar.Ix) (by decide)] at h

theorem oneLaw : ∃! law : Palomar.Candidate, ∀ (L : Type u) (G : Type v)
    (S : Palomar.Consequence L G) (z : Palomar.Candidate),
    z ∈ Palomar.physicalModels S ↔
      (∃ context sentence, S.consistent context ∧ S.valid context sentence) ∧ z = law := by
  exact Palomar.oneLaw_iff.{u,v}.mpr Physics.commonLaw.{u,v}

end Physics
