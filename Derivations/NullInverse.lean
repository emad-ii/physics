module

public import Derivations.NullData

@[expose] public section

namespace Physics.NullData
noncomputable section
open EightCurrent
open Complex (I)
open scoped Matrix
set_option maxHeartbeats 4200000

def direction : Fin 9 → Space :=
  ![![1,0,0],![-1,0,0],![0,1,0],![0,-1,0],![0,0,1],![0,0,-1],
    ![3/5,4/5,0],![3/5,0,4/5],![0,3/5,4/5]]

theorem unit (a : Fin 9) : direction a ⬝ᵥ direction a = 1 := by
  fin_cases a <;> norm_num [dotProduct,direction,Fin.sum_univ_three]

abbrev Data := Fin 9 → ℂ

def read : Eight →ₗ[ℂ] Data where
  toFun M a := sample M (direction a)
  map_add' M N := by
    funext a
    simp [sample,Matrix.mul_add,Matrix.add_mul,Matrix.trace_add]
  map_smul' c M := by
    funext a
    simp [sample,Matrix.mul_smul,Matrix.smul_mul,Matrix.trace_smul]

/-- Polarize along the three coordinate axes and the three rational
directions. The trace relation supplies the missing diagonal equation. -/
def decode (u : Data) : Three :=
  let x := (u 0 + u 1)/2
  let y := (u 2 + u 3)/2
  let z := (u 4 + u 5)/2
  let a := (u 0 - u 1)/4
  let b := (u 2 - u 3)/4
  let c := (u 4 - u 5)/4
  let mix := fun t r s i j : ℂ => (25*t-9*r-16*s-30*i-40*j)/24
  let f := mix (u 6) x y a b
  let g := mix (u 7) x z a c
  let h := mix (u 8) y z b c
  !![(x-y-z)/8,(f+I*c)/4,(g-I*b)/4;
     (f-I*c)/4,(y-x-z)/8,(h+I*a)/4;
     (g+I*b)/4,(h-I*a)/4,(z-x-y)/8]

theorem inverse (D : Three) : decode (read (K D)) = D := by
  have e (a : Fin 9) : read (K D) a = _ := polynomial D (direction a)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [decode,e,p,s,Moments.lost_momentum,Moments.lost_energy,
      Moments.lost_stress] <;>
    norm_num [direction,Matrix.trace,Fin.sum_univ_three,
      show (1:Fin 3)+2=0 from rfl,show (2:Fin 3)+1=0 from rfl,show (2:Fin 3)+2=1 from rfl] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

theorem bijective : Function.Bijective (read.comp invisibleMap) := by
  have inj := Function.LeftInverse.injective
    (show Function.LeftInverse decode (read.comp invisibleMap) from inverse)
  exact ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [Three,Data,Module.finrank_matrix])).mp inj⟩

theorem restore (d : EightCurrent.Facts) {M N : Eight} (h : silent (M - N)) :
    M = N + K (decode (read M - read N)) := by
  obtain ⟨D,e,_⟩ := (d.reduction.kernel _).mp ((d.physical _).mp h)
  rw [← map_sub,e,inverse,← e]
  abel

theorem complete (d : EightCurrent.Facts) (M N : Eight) :
    silent (M-N) ∧ read M = read N ↔ M = N := by
  constructor
  · rintro ⟨s,h⟩
    have q := restore d s
    rw [h,sub_self] at q
    have zero : K (decode 0) = 0 := by
      have k : K 0 = 0 := map_zero invisibleMap
      simpa only [k,map_zero] using congrArg K (inverse 0)
    simpa only [zero,add_zero] using q
  · rintro rfl
    exact ⟨by rw [sub_self]; exact (d.physical _).mpr (by intros r _ z _; simp [observe]),rfl⟩

theorem characterization (d : EightCurrent.Facts) (pulse : EightPulse.Facts)
    (e : EightEvent.Facts) :
    (∀ a, Module.finrank ℂ (LinearMap.ker (1-turn (direction a)).mulVecLin) = 1) ∧
    (∀ M N, silent (M-N) ∧ read M = read N ↔ M = N) ∧
    (∀ n : ℕ, n < 9 → ∀ L : Eight →ₗ[ℂ] (Fin n → ℂ),
      ∃ M, M ≠ 0 ∧ silent M ∧ M.trace = 0 ∧ L M = 0) ∧
    ∀ T, TraceResponse.Stress T → ∃! M : Eight, Mᴴ = M ∧ silent M ∧
      ∀ a, read M a = (flux T (direction a):ℂ) := by
  refine ⟨fun a => (geometry e (unit a)).2.2.2.2.1,complete d,?_,?_⟩
  · intro n h l
    obtain ⟨M,m,p,t,k⟩ := pulse.minimal n h l
    exact ⟨M,m,(d.physical _).mpr p,t,k⟩
  intro T t
  obtain ⟨M,⟨b,a⟩,_⟩ := (Stress.characterization d T).mpr t
  refine ⟨M,⟨b,a.1,fun _ => light d a _⟩,?_⟩
  rintro N ⟨_,s,h⟩
  apply (complete d _ _).mp
  constructor
  · rw [d.physical] at s ⊢
    have e := (d.physical _).mp a.1
    intro u hu z hz
    simp only [observe,Matrix.mul_sub,Matrix.sub_mul] at *
    exact sub_eq_zero.mpr ((s u hu z hz).trans (e u hu z hz).symm)
  exact funext fun i => (h i).trans (light d a _).symm

end
end Physics.NullData
