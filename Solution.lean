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
  exact Equilibrium.Context.everyPattern S.stock

theorem scorePair {L : Type u} {G : Type v} (S : Palomar.Consequence L G)
    (d : ℕ) (p : Palomar.M d × Palomar.M d) :
    Palomar.matchesScores (Palomar.patterns S (d+3)) p ↔ S.MU ∧
      p = (1, Matrix.of fun i j => if i = j then 1 - (2 : ℝ) / ((d+3 : ℕ) : ℝ)
        else -((2 : ℝ) / ((d+3 : ℕ) : ℝ))) := by
  rw [Palomar.matchesScores_stock, Palomar.mu_stock]
  exact Physics.scored S.stock d p

theorem vacuumDimension (H : ℝ) (n : ℕ) :
    (∃! V, Palomar.Cartan.realized H n V) ↔ n+1 = 4 := by
  rw [Palomar.Cartan.unique_stock]
  exact Uniform.uniform_uniqueVacuum H n

theorem vacuumGeometry (H : ℝ) (v : Palomar.Patch 3) :
    Palomar.Cartan.accepts H ⟨3,v⟩ ↔
      let Γ : Palomar.Connection 3 := fun x a b c =>
        (Palomar.Cartan.bracket v.E x a b c - Palomar.Cartan.bracket v.E x b c a +
          Palomar.Cartan.bracket v.E x c a b) / 2
      Palomar.Cartan.regular v ∧ Set.EqOn v.Γ Γ v.U ∧
        ∀ x ∈ v.U, ∀ i j,
          (∑ k : Fin 4, Palomar.Cartan.sign k * Palomar.Cartan.curvature v.E Γ x k i k j) =
            3*H^2 * Palomar.Cartan.metric i j := by
  have four : Palomar.Cartan.accepts H ⟨3,v⟩ ↔ Physics.accepted H 2 ⟨v.E,v.Γ,v.U⟩ := by
    rw [Palomar.Cartan.accepts_stock]
    refine ⟨fun ⟨w,e,h⟩ => ?_,fun h => ⟨_,rfl,h⟩⟩
    rwa [Palomar.Spacetime.lift_injective (a₁ := ⟨v.E,v.Γ,v.U⟩) e]
  rw [four, Physics.accepted_iff]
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
  obtain ⟨b,t,hb,ht,r⟩ := (scalarResolution C).mp h
  exact Physics.bracket_iff H C ⟨b,t,hb,ht,(Palomar.Scalar.resolution_stock C b t hb ht).mp r⟩ a

theorem oneLaw : ∃! law : Palomar.Candidate, ∀ (L : Type u) (G : Type v)
    (S : Palomar.Consequence L G) (z : Palomar.Candidate),
    z ∈ Palomar.physicalModels S ↔
      (∃ context sentence, S.consistent context ∧ S.valid context sentence) ∧ z = law := by
  exact Palomar.oneLaw_iff.{u,v}.mpr Physics.commonLaw.{u,v}

end Physics
