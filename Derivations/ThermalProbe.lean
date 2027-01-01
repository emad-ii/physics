module

public import Derivations.GravityFlow

@[expose] public section

/-! The quadrature probe can be conditioned on in every thermal state of the law.
Its weight is half the probability that exactly one of its two modes is occupied. -/

namespace Physics.ThermalProbe
noncomputable section
open Foundation.Root RotatedTransport GravityFlow Equilibrium.Heat
open FieldTheory.Vacuum FieldTheory.Vacuum.WeylBasis FieldTheory.Vacuum.WeylOccupation
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000

universe u v
variable {L : Type u} {G : Type v} {S : Consequence L G}
    {y : (ℝ → Trial) × AllScales} {i j : Mode}

private theorem offDiagonal (b : ℝ) (ne : i ≠ j) : state b (hop i j) = 0 := by
  have e := (spec b).2 j (star (lower i))
  rw [anticomm' ne.symm,map_neg,mul_neg] at e
  have nz : (1 : ℂ) + (odds b j : ℂ) ≠ 0 := by
    exact_mod_cast (add_pos one_pos (odds_pos b j)).ne'
  have z : (1 + (odds b j : ℂ)) * state b (hop i j) = 0 := by
    rw [add_mul,one_mul]
    exact eq_neg_iff_add_eq_zero.mp e
  exact (mul_eq_zero.mp z).resolve_left nz

private theorem transfer (b : ℝ) (ne : i ≠ j) :
    state b (hop i j * hop j i) = ((fermi b i * (1 - fermi b j) : ℝ) : ℂ) := by
  have q : Commute (lower i) (1 - Equilibrium.Heat.number j) := other ne false
  have e : hop i j * hop j i = Equilibrium.Heat.number i * (1 - Equilibrium.Heat.number j) := by
    rw [hop,hop,mul_assoc,← mul_assoc (lower j),eq_sub_of_add_eq (mixed j),
      ← q.eq,← mul_assoc]
    rfl
  have c : Commute (lower j) (Equilibrium.Heat.number i) := other ne.symm true
  rw [e,mul_sub,mul_one,map_sub,Equilibrium.Heat.split b j _ c.eq,occupation]
  push_cast
  ring

private theorem squareTurn (ne : i ≠ j) :
    turn i j * turn i j = hop i j * hop j i + hop j i * hop i j := by
  have nil {a b : Mode} (d : a ≠ b) : hop a b * hop a b = 0 := by
    rw [hop,mul_assoc,← mul_assoc (lower b),anticomm' d.symm,neg_mul,
      mul_assoc (star (lower a)) (lower b),square,mul_zero,neg_zero,mul_zero]
  rw [turn,smul_mul_assoc,mul_smul_comm,smul_smul,Complex.I_mul_I,neg_smul,one_smul]
  simp only [sub_mul,mul_sub,nil ne,nil ne.symm]
  abel

/-- Exact probability in the thermal state of any solution, for all distinct modes. -/
theorem expectation (r : Entailment.run S y) (h : ℝ) (b : Temp) (ne : i ≠ j) :
    (y.2.2 h).family b (probe i j) =
      (((odds b.val i + odds b.val j) /
        (2 * (1 + odds b.val i) * (1 + odds b.val j)) : ℝ) : ℂ) := by
  rw [((determination.entailment S).complete y |>.mp r).2]
  change state b.val (probe i j) = _
  have mean : state b.val (turn i j) = 0 := by
    rw [turn,map_smul,map_sub,offDiagonal _ ne,offDiagonal _ ne.symm,sub_zero,smul_zero]
  rw [probe,positive,squareTurn ne,map_smul,smul_eq_mul,map_add,mean,add_zero,map_add,
    transfer _ ne,transfer _ ne.symm]
  have value : (fermi b.val i * (1 - fermi b.val j) + fermi b.val j * (1 - fermi b.val i)) / 2 =
      (odds b.val i + odds b.val j) / (2 * (1 + odds b.val i) * (1 + odds b.val j)) := by
    rw [odds_eq,odds_eq]
    have pi := odds_pos b.val i
    have pj := odds_pos b.val j
    field_simp
    ring
  rw [← value]
  push_cast
  ring

/-- The denominator in `GravityFlow.conditional` is nonzero at every positive temperature. -/
theorem nonzero (r : Entailment.run S y) (h : ℝ) (b : Temp) (d : GravityFlow.Adjacent i j) :
    (y.2.2 h).family b (GravityFlow.probe i j) ≠ 0 := by
  rw [expectation r h b d.ne,Complex.ofReal_ne_zero]
  have pi := odds_pos b.val i
  have pj := odds_pos b.val j
  exact ne_of_gt (by positivity)

end
end Physics.ThermalProbe
