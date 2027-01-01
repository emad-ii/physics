module

public import Derivations.RadialFreedom

@[expose] public section

/-!
# Testing mass insertions by directional work

For one of the three pre-projection axes, compare the derivative of a
sector's residual energy to the work of the known response. The test is
an extra identification of observables. No value of the energy at a
nonzero doublet is supplied. The massless origin fixes the integration
constant, and one- and two-slot probes recover the full Hermitian matrix.
-/
namespace Physics.MassResponse
noncomputable section
open Gauge (Pair unitPoint)
open BeforeProjection (energy response)
open Matrix
open Complex (I)
set_option maxHeartbeats 1400000

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β]

def weight (v : α → ℂ) := (star v ⬝ᵥ v).re

def read (M : Matrix α α ℂ) (v : α → ℂ) := (star v ⬝ᵥ (M *ᵥ v)).re / 16

def residual (Y : Pair → Matrix β α ℂ) (z : Pair) :=
  ((Y z)ᴴ * Y z - (2:ℂ) • 1)^2

def sector (Y : Pair → Matrix β α ℂ) (v : α → ℂ) (z : Pair) :=
  read (residual Y z) v

/-- Work compared at every base point and in every real direction.
The probe need not have unit norm. -/
def Work (k : Fin 3) (Y : Pair → Matrix β α ℂ) (v : α → ℂ) : Prop :=
  ∀ z w : Pair, HasDerivAt (fun t : ℝ => sector Y v (z + t • w))
    (weight v * Higgs.pairing (response k z) w) 0

/-- The finite measurements needed for Hermitian polarization. -/
def Probes (P : (α → ℂ) → Prop) : Prop :=
  (∀ i, P (Pi.single i 1)) ∧
  (∀ i j, P (Pi.single i 1 + Pi.single j 1)) ∧
  (∀ i j, P (Pi.single i 1 + I • Pi.single j 1))

variable {Y : Pair → Matrix β α ℂ} {k : Fin 3} {v : α → ℂ}

theorem scalar (a : ℝ) (v : α → ℂ) :
    read ((16*(a:ℂ)) • (1:Matrix α α ℂ)) v = weight v * a := by
  rw [read,smul_mulVec,one_mulVec,dotProduct_smul,smul_eq_mul]
  simp [weight]
  ring

theorem zero_value (zero : Y 0 = 0) (v : α → ℂ) : sector Y v 0 = weight v / 4 := by
  have e : residual Y 0 = (16*((1/4:ℝ):ℂ)) • 1 := by
    rw [residual,zero,conjTranspose_zero,Matrix.zero_mul,zero_sub,neg_sq,pow_two,
      Matrix.smul_mul,Matrix.one_mul,smul_smul]
    norm_num
  rw [sector,e,scalar]
  ring

/-- Integrate along the radius to an event. The zero value fixes the
constant even though the test observes only directional derivatives. -/
theorem at_event (zero : Y 0 = 0) (h : Work k Y v) (z : Pair) (hz : unitPoint z) :
    sector Y v z = 0 := by
  let f := fun t : ℝ => sector Y v (t • z) - weight v * energy (t • z)
  have d (t : ℝ) : HasDerivAt f 0 t := by
    have a := (h (t • z) z).sub ((BeforeProjection.differential k (t • z) z).const_mul (weight v))
    rw [sub_self] at a
    have g : HasDerivAt (fun s : ℝ => s - t) 1 t := (hasDerivAt_id' t).sub_const t
    have b := a.scomp_of_eq t g (by simp)
    simpa [f,Function.comp_def,← add_smul,add_comm t] using! b
  have e := is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt)
    (fun t => (d t).deriv) 1 0
  have s : Higgs.size 0 = 0 := by simp [Higgs.size]
  norm_num [f,zero_value zero,energy,(BeforeProjection.unit_iff z).mp hz,s] at e
  linarith

/-- Apply primitive uniqueness to a correction whose derivative has unit
weight. This works for the zero vector as well as nonunit probes. -/
theorem calibrated (zero : Y 0 = 0) :
    Work k Y v ↔ ∀ z, sector Y v z = weight v * energy z := by
  constructor
  · intro h
    let V := fun z => sector Y v z + (1 - weight v) * energy z
    have p : BeforeProjection.Primitive k V := by
      constructor
      · intro z hz
        simp [V,at_event zero h z hz,energy,(BeforeProjection.unit_iff _).mp hz]
      intro z w
      refine ((h z w).add ((BeforeProjection.differential k z w).const_mul
        (1 - weight v))).congr_deriv ?_
      ring
    have e := (BeforeProjection.unique determination.{0,0}.tomography k V).mp p
    intro z
    have q := congrFun e z
    unfold V at q
    linarith
  · intro h z w
    simp_rw [h]
    exact (BeforeProjection.differential k z w).const_mul (weight v)

private theorem hermitian (Y : Pair → Matrix β α ℂ) (z : Pair) :
    (residual Y z).IsHermitian := by
  exact ((isHermitian_conjTranspose_mul_self _).sub
    (isHermitian_one.smul (show IsSelfAdjoint (2:ℂ) from star_ofNat _))).pow 2

private theorem diagonal (M : Matrix α α ℂ) (i : α) :
    read M (Pi.single i 1) = (M i i).re / 16 := by
  simp [read,Pi.star_single,single_dotProduct]

private theorem realPair {M : Matrix α α ℂ} (h : M.IsHermitian) (i j : α) :
    read M (Pi.single i 1 + Pi.single j 1) =
      ((M i i).re + (M j j).re + 2*(M i j).re)/16 := by
  have e := congrArg Complex.re (h.apply i j)
  simp at e
  simp [read,Pi.star_single,mulVec_add,single_dotProduct,
    add_dotProduct,dotProduct_add]
  linarith

private theorem imagPair {M : Matrix α α ℂ} (h : M.IsHermitian) (i j : α) :
    read M (Pi.single i 1 + I • Pi.single j 1) =
      ((M i i).re + (M j j).re - 2*(M i j).im)/16 := by
  have e := congrArg Complex.im (h.apply i j)
  simp at e
  simp only [read,star_add,star_smul,Pi.star_single,star_one,mulVec_add,mulVec_smul,
    mulVec_single_one,add_dotProduct,dotProduct_add,dotProduct_smul,smul_dotProduct,
    single_dotProduct,smul_eq_mul,one_mul]
  simp
  linarith

theorem polarization {M N : Matrix α α ℂ} (h : M.IsHermitian) (g : N.IsHermitian)
    (p : Probes (fun v => read M v = read N v)) : M = N := by
  ext i j
  have a := p.1 i
  have b := p.1 j
  dsimp only at a b
  rw [diagonal,diagonal] at a b
  apply Complex.ext
  · have q := p.2.1 i j
    dsimp only at q
    rw [realPair h,realPair g] at q
    linarith
  · have q := p.2.2 i j
    dsimp only at q
    rw [imagPair h,imagPair g] at q
    linarith

/-- The work law for finitely many input polarizations recovers the matrix
identity. There is no homogeneity, covariance or ray regularity hypothesis
in this step. -/
theorem recover (zero : Y 0 = 0) (p : Probes (Work k Y)) : RadialFreedom.EnergyLaw Y := by
  intro z
  have test (v : α → ℂ) (d : Work k Y v) : read (residual Y z) v =
      read ((16*(energy z:ℂ)) • (1:Matrix α α ℂ)) v := by
    rw [scalar]
    exact (calibrated zero).mp d z
  have adj : IsSelfAdjoint (16*(energy z:ℂ)) := by simp [IsSelfAdjoint]
  exact polarization (hermitian Y z) (isHermitian_one.smul adj)
    ⟨fun i => test _ (p.1 i),fun i j => test _ (p.2.1 i j),fun i j => test _ (p.2.2 i j)⟩

theorem all_probes (q : RadialFreedom.EnergyLaw Y) (k : Fin 3) (v : α → ℂ) :
    Work k Y v := by
  have e (z : Pair) : sector Y v z = weight v * energy z := by
    rw [sector,residual,q z,scalar]
  intro z w
  simp_rw [e]
  exact (BeforeProjection.differential k z w).const_mul _

theorem finite_iff (zero : Y 0 = 0) (k : Fin 3) :
    Probes (Work k Y) ↔ ∀ l v, Work l Y v := by
  exact ⟨fun p => all_probes (recover zero p),
    fun p => ⟨fun _ => p k _,fun _ _ => p k _,fun _ _ => p k _⟩⟩

/-- One pre-projection axis and the finite polarization set suffice.
Continuity along rays now selects the global Gram branch. -/
theorem work_iff (zero : Y 0 = 0) (cont : ∀ z, Continuous (fun t : ℝ => Y (t • z)))
    (k : Fin 3) :
    Probes (Work k Y) ↔ ∀ z, (Y z)ᴴ * Y z = (2*(Higgs.size z:ℂ)) • 1 := by
  rw [← RadialFreedom.energy_iff zero cont]
  exact ⟨recover zero,fun q => (finite_iff zero k).mpr (all_probes q)⟩

theorem full_iff (zero : Y 0 = 0) (cont : ∀ z, Continuous (fun t : ℝ => Y (t • z))) :
    (∀ k v, Work k Y v) ↔ ∀ z, (Y z)ᴴ * Y z = (2*(Higgs.size z:ℂ)) • 1 :=
  (finite_iff zero 0).symm.trans (work_iff zero cont 0)

open scoped Kronecker
open DoubletMap (Q)
open SignedMass (paired F V)

/-- A covariant map vanishes at the origin. The finite tests still
distinguish maps with identical on-event values. -/
theorem spin_iff {T : Pair → DoubletMap.Map}
    (g : ∀ z, unitPoint z → ∀ w, T (SpinOrbit.rotate z w) =
      ((1 : Matrix Pairing.Output Pairing.Output ℂ) ⊗ₖ Q z) * T w)
    (cont : ∀ z, Continuous (fun t : ℝ => T (t • z))) (k : Fin 3) :
    Probes (Work k T) ↔ ∀ z, (T z)ᴴ * T z = (2*(Higgs.size z:ℂ)) • 1 :=
  work_iff (RadialFreedom.spin_zero g) cont k

theorem cubic_sector {A : V} (h : Aᴴ * A = (2:ℂ) • (1:F))
    (v : Pairing.Input × Fin 2 → ℂ) (z : Pair) :
    sector (RadialFreedom.cubic A) v z = weight v * ((Higgs.size z ^ 3 - 1)^2 / 4) := by
  have e : residual (RadialFreedom.cubic A) z =
      (16*(((Higgs.size z ^ 3 - 1)^2 / 4:ℝ):ℂ)) • 1 := by
    rw [residual,RadialFreedom.diagonal h,← sub_smul,pow_two,Matrix.smul_mul,Matrix.one_mul,
      smul_smul]
    congr 1
    push_cast
    ring
  rw [sector,e,scalar]

/-- The radial derivative of the unit-probe energy at radius two. -/
theorem witness {A : V} (h : Aᴴ * A = (2:ℂ) • (1:F))
    (i : Pairing.Input × Fin 2) (k : Fin 3) :
    let z := Higgs.neutral 2
    let w := Higgs.neutral 1
    let v := (Pi.single i 1 : Pairing.Input × Fin 2 → ℂ)
    HasDerivAt (fun t : ℝ => sector (DoubletMap.insert A) v (z + t • w)) 6 0 ∧
    HasDerivAt (fun t : ℝ => sector (RadialFreedom.cubic A) v (z + t • w)) 6048 0 ∧
    weight v * Higgs.pairing (response k z) w = 6 := by
  intro z w v
  have unit : weight v = 1 := by simp [weight,v,Pi.star_single]
  have test : weight v * Higgs.pairing (response k z) w = 6 := by
    norm_num [unit,BeforeProjection.cubic,z,w,Higgs.size,Higgs.neutral,Higgs.pairing,
      Complex.real_smul,Complex.normSq_apply]
  refine ⟨(all_probes (DoubletMap.quartic h) k v z w).congr_deriv test,?_,test⟩
  have amp (t : ℝ) : Higgs.size (z + t • w) = (2+t)^2 := by
    simp [z,w,Higgs.size,Higgs.neutral,Complex.real_smul,Complex.normSq_apply]
    ring
  simp_rw [cubic_sector h,amp,unit,one_mul,← pow_mul]
  refine ((((((hasDerivAt_id' (0:ℝ)).const_add 2).pow 6).sub_const 1).pow 2).div_const
    4).congr_deriv ?_
  norm_num

/-- The actual insertion passes the work test. The cubic agrees on every
event but must fail on some off-event measurement. -/
theorem distinguish {A : V} (h : Aᴴ * A = (2:ℂ) • (1:F)) (k : Fin 3) :
    (∀ v, Work k (DoubletMap.insert A) v) ∧
    (∀ z, unitPoint z → RadialFreedom.cubic A z = DoubletMap.insert A z) ∧
    ¬ Probes (Work k (RadialFreedom.cubic A)) := by
  refine ⟨all_probes (DoubletMap.quartic h) k,fun _ hz => RadialFreedom.on_unit A hz,?_⟩
  exact fun p => RadialFreedom.fails_energy h
    (recover (RadialFreedom.spin_zero (RadialFreedom.spin A)) p)

/-- Both candidates can be compared using the same MU run, scale and
pre-projection axis. Relating a candidate's work to the response remains
the extra test identified above. -/
theorem underMU {L G : Type*} {S : Foundation.Root.Consequence L G} (mu : S.MU) (H : ℝ) :
    ∃! y, Entailment.run S y ∧
      ∀ (k : Fin 3) (i j : Fin 3), i ≠ j →
      let A := paired i j 2
      (∀ v, Work k (DoubletMap.insert A) v) ∧
      (∀ z, unitPoint z → RadialFreedom.cubic A z = DoubletMap.insert A z) ∧
      ¬ Probes (Work k (RadialFreedom.cubic A)) := by
  obtain ⟨z,r,unique⟩ := (determination.entailment S).determined.mp mu
  exact ⟨z,⟨r,fun k _ _ ne => distinguish (DoubletMap.actual r H ne) k⟩,
    fun w q => unique w q.1⟩

end
end Physics.MassResponse
