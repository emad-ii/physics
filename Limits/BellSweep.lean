module

public import Limits.BellOptimal

@[expose] public section

namespace Physics.ModeBell
open FieldTheory.Vacuum FieldTheory.Vacuum.WeylOccupation FieldTheory.Vacuum.WeylBasis
open Equilibrium.Heat
open VacuumBell (binary chsh)
open scoped ComplexOrder Topology
noncomputable section
local notation "A" => FieldAlgebra
local notation "St" => State FieldAlgebra
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 140000

open Filter
variable {φ : St} {a b c d : A}

def rotate (a b : A) (θ : ℝ) : A :=
  (↑(Real.cos θ) : ℂ) • a + (↑(Real.sin θ) : ℂ) • b

theorem rotate_binary (p : binary a) (q : binary b) (f : Flip a b) (θ : ℝ) :
    binary (rotate a b θ) := by
  let x : ℂ := ↑(Real.cos θ)
  let y : ℂ := ↑(Real.sin θ)
  have e : x*x+y*y=1 := by
    unfold x y
    rw [← Complex.ofReal_mul,←Complex.ofReal_mul,←Complex.ofReal_add,←sq,←sq,
      add_comm,Real.sin_sq_add_cos_sq,Complex.ofReal_one]
  constructor
  · have re (x : ℝ) : star (x:ℂ) = (x:ℂ) := by simp
    rw [rotate,star_add,star_smul,star_smul,re,re,p.1,q.1]
  · change (x • a + y • b) * (x • a + y • b) = 1
    rw [add_mul,mul_add,mul_add]
    simp only [smul_mul_assoc,mul_smul_comm,smul_smul,p.2,q.2,mul_comm y x]
    rw [f,smul_neg]
    rw [show (x*x) • (1:A) + -((x*y) • (b*a)) + ((x*y) • (b*a) + (y*y) • (1:A)) =
          (x*x) • (1:A) + (y*y) • (1:A) by abel, ← add_smul,e,one_smul]

theorem Settings.rotate_left (s : Settings a b c d) (f : Flip a b) (θ : ℝ) :
    Settings (rotate a b θ) (rotate b (-a) θ) c d := by
  have g : Flip b (-a) := by rw [Flip,mul_neg,neg_mul,f.rev]
  exact ⟨rotate_binary s.binary_a s.binary_b f θ,
    rotate_binary s.binary_b (neg_binary s.binary_a) g θ,s.binary_c,s.binary_d,
    (s.ac.smul_left _).add_left (s.bc.smul_left _),
    (s.ad.smul_left _).add_left (s.bd.smul_left _),
    (s.bc.smul_left _).add_left (s.ac.neg_left.smul_left _),
    (s.bd.smul_left _).add_left (s.ad.neg_left.smul_left _)⟩

private theorem continuous_angle (φ : St) (a b c d : A) :
    Continuous (fun θ => (φ (chsh (rotate a b θ) (rotate b (-a) θ) c d)).re) := by
  have linear (θ : ℝ) :
      chsh (rotate a b θ) (rotate b (-a) θ) c d =
        (↑(Real.cos θ) : ℂ) • chsh a b c d +
        (↑(Real.sin θ) : ℂ) • chsh b (-a) c d := by
    simp only [rotate,chsh,add_mul,smul_mul_assoc,smul_add]
    abel
  simp only [linear,map_add,map_smul,smul_eq_mul]
  fun_prop

/-- Rotating only the first wing sweeps every intermediate score. -/
theorem Settings.sweep (s : Settings a b c d) (f : Flip a b) (φ : St)
    {r : ℝ} (h : |r| ≤ (φ (chsh a b c d)).re) :
    ∃ θ, (φ (chsh (rotate a b θ) (rotate b (-a) θ) c d)).re = r ∧
      Settings (rotate a b θ) (rotate b (-a) θ) c d := by
  let F := fun θ => (φ (chsh (rotate a b θ) (rotate b (-a) θ) c d)).re
  have l : F 0 = (φ (chsh a b c d)).re := by simp [F,rotate]
  have m : F Real.pi = -(φ (chsh a b c d)).re := by
    simp only [F,rotate,Real.cos_pi,Real.sin_pi,Complex.ofReal_neg,Complex.ofReal_one,
      Complex.ofReal_zero,neg_smul,one_smul,zero_smul,add_zero]
    rw [chsh,neg_mul,neg_mul,←neg_add,map_neg,Complex.neg_re,chsh]
  have q : r ∈ Set.Icc (F Real.pi) (F 0) := by rw [l,m]; exact abs_le.mp h
  obtain ⟨θ,_,e⟩ := intermediate_value_Icc' Real.pi_pos.le
    (show ContinuousOn F _ from (continuous_angle φ a b c d).continuousOn) q
  exact ⟨θ,e,s.rotate_left f θ⟩

private theorem negative_settings (s : Settings a b c d) : Settings (-a) (-b) c d :=
  ⟨neg_binary s.binary_a,neg_binary s.binary_b,s.binary_c,s.binary_d,
    s.ac.neg_left,s.ad.neg_left,s.bc.neg_left,s.bd.neg_left⟩

theorem absolute {r : ℝ} (v : r ∈ scores φ) : |r| ∈ scores φ := by
  rcases le_total 0 r with p|p
  · rwa [abs_of_nonneg p]
  rw [abs_of_nonpos p]
  obtain ⟨a,b,c,d,s,rfl⟩ := v
  exact ⟨_,_,_,_,negative_settings s,by rw [chsh,neg_mul,neg_mul,←neg_add,map_neg,Complex.neg_re,chsh]⟩

theorem flip_window (n : ℕ) :
    Flip (left (shell n) (shell (n+1))) (left (shell n) (shell (n+2))) :=
  blade_flip (p_binary _) (pp (distinct.ne (by omega))) (pp (distinct.ne (by omega)))
    (pp (distinct.ne (by omega)))

theorem vacuum_scores :
    scores completedWeylState = Set.Icc (-(2*Real.sqrt 2)) (2*Real.sqrt 2) := by
  ext r
  constructor
  · intro m
    exact abs_le.mp (vacuum_max.2 (absolute m))
  · intro m
    have h := abs_le.mpr (show -(2*Real.sqrt 2) ≤ r ∧ r ≤ 2*Real.sqrt 2 from m)
    obtain ⟨θ,e,s⟩ := (window 0).1.sweep (flip_window 0) completedWeylState (r:=r)
      (by rw [←experiment,vacuum,Complex.ofReal_re]; exact h)
    exact ⟨_,_,_,_,s,e⟩

/-- Temperatures are visible to a fixed triple of modes. If the settings
can vary, every finite positive temperature has the same open interval
of attainable scores. -/
theorem thermal_scores {t : ℝ} (p : 0 < t) :
    scores (state t) = Set.Ioo (-(2*Real.sqrt 2)) (2*Real.sqrt 2) := by
  ext r
  constructor
  · intro m
    obtain ⟨a,b,c,d,s,e⟩ := absolute m
    exact abs_lt.mp (e ▸ s.strict_bound (spec t) (odds_pos t))
  · intro m
    have h := abs_lt.mpr (show -(2*Real.sqrt 2) < r ∧ r < 2*Real.sqrt 2 from m)
    obtain ⟨n,hn⟩ := ((ultraviolet p).eventually (lt_mem_nhds h)).exists
    obtain ⟨θ,e,s⟩ := (window n).1.sweep (flip_window n) (state t) (r:=r)
      (by rw [←experiment,(window n).2 t];exact le_of_lt hn)
    exact ⟨_,_,_,_,s,e⟩

end
end Physics.ModeBell
