module

public import Derivations.EightCompression

@[expose] public section

/- The scalar ranges over the whole open interval and recovers a unique
member of the determined family. All sites, times and scales agree. -/
namespace Physics.ThermalEight
noncomputable section
open FieldTheory.Vacuum FieldTheory.Vacuum.WeylOccupation FieldTheory.Vacuum.WeylBasis
open FieldTheory.Vacuum.ModeReadings FieldTheory.Vacuum.ConcreteWeyl
open FieldTheory.Vacuum.FieldEvolution FieldTheory.Vacuum.GlobalOccupation
open Equilibrium.Heat EightCurrent
open scoped Matrix Topology
universe u v
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000

open Filter
theorem falling : StrictAnti value := by
  intro a b h
  have e (g : ℝ) (p : 0 < g) : Response.occ b g < Response.occ a g :=
    one_div_lt_one_div_of_lt (by positivity) (add_lt_add_right
      (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right h p)) _)
  exact add_lt_add (mul_lt_mul_of_pos_left (e (5/2) (by norm_num)) (by norm_num))
    (e (3/2) (by norm_num))

theorem hot : value 0 = 2 := by norm_num [value,Response.occ]

theorem cold : Tendsto value atTop (𝓝 0) := by
  have occ (g : ℝ) (p : 0 < g) : Tendsto (fun b => Response.occ b g) atTop (𝓝 0) := by
    have h : Tendsto (fun b : ℝ => 1 + Real.exp (b*g)) atTop atTop :=
      tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one)
        (Real.tendsto_exp_atTop.comp (tendsto_id.atTop_mul_const p))
    simp only [Response.occ,one_div]
    exact tendsto_inv_atTop_zero.comp h
  unfold value
  simpa only [mul_zero,add_zero] using
    ((tendsto_const_nhds (x := (3:ℝ))).mul (occ (5/2) (by norm_num))).add (occ (3/2) (by norm_num))

theorem image (b : Temp) : value b.val ∈ Set.Ioo (0:ℝ) 2 := by
  refine ⟨?_, (falling b.property).trans_eq hot⟩
  unfold value Response.occ
  positivity

theorem exact_range (r : ℝ) :
    (∃! b : Temp, value b.val = r) ↔ r ∈ Set.Ioo (0:ℝ) 2 := by
  constructor
  · rintro ⟨b,rfl,_⟩
    exact image b
  · rintro ⟨p,q⟩
    have c : Continuous value := by
      unfold value Response.occ
      fun_prop (disch := intro b; positivity)
    obtain ⟨k,hk,low⟩ := ((eventually_ge_atTop (0:ℝ)).and
      (cold.eventually (gt_mem_nhds p))).exists
    obtain ⟨b,hb,e⟩ := intermediate_value_Icc' hk c.continuousOn
      (show r ∈ Set.Icc (value k) (value 0) from ⟨low.le,by rw [hot];exact q.le⟩)
    have bp : 0 < b := lt_of_le_of_ne hb.1 (by intro z;rw [←z,hot] at e;linarith)
    exact ⟨⟨b,bp⟩,e,fun w hw => Subtype.ext (falling.injective (hw.trans e.symm))⟩

structure Thermometer (z : AllScales) : Prop where
  matrix : ∀ h b t x, localMatrix (z.2 h) b t x = (value b.val:ℂ) • (1 : Gauge.Two)
  range : ∀ h t x r, (∃! b : Temp, scalar (z.2 h) b t x = r) ↔ r ∈ Set.Ioo (0:ℝ) 2
  recovers : ∀ h b t x, ∃! M : Eight, ∃ c : Temp,
    value c.val = scalar (z.2 h) b t x ∧ M = correlation (z.2 h) c
  exact : ∀ h b t x, correlation (z.2 h) b =
    ((scalar (z.2 h) b t x / 4:ℝ):ℂ) • (1 : Eight) + (shift b.val:ℂ) • K 1
  order : ∀ h k b c t s x y, scalar (z.2 h) b t x < scalar (z.2 k) c s y ↔ c.val < b.val
  identifies : ∀ h k b c t s x y, scalar (z.2 h) b t x = scalar (z.2 k) c s y ↔ b = c

theorem from_solution {L : Type u} {G : Type v} {S : Foundation.Root.Consequence L G}
    {y : (ℝ → Trial) × AllScales} (r : Comparison.run S y) : Thermometer y.2 := by
  obtain ⟨_,rfl⟩ := (Comparison.complete S y).mp r
  change Thermometer determinedLaw
  constructor
  · exact fun _ => matrix_value
  · intro h t x r
    exact (existsUnique_congr (fun b => iff_of_eq (congrArg (· = r) (scalar_value b t x)))).trans
      (exact_range r)
  · intro h b t x
    refine ⟨correlation resolved b,⟨b,(scalar_value b t x).symm,rfl⟩,?_⟩
    rintro M ⟨c,e,rfl⟩
    exact congrArg (correlation resolved) (Subtype.ext
      (falling.injective (e.trans (scalar_value b t x))))
  · intro h b t x
    change correlation resolved b = ((scalar resolved b t x / 4:ℝ):ℂ) • _ + _
    rw [scalar_value,decomposition]
  · intro h k b c t s x y
    exact (iff_of_eq (congrArg₂ (· < ·) (scalar_value b t x) (scalar_value c s y))).trans
      falling.lt_iff_gt
  · intro h k b c t s x y
    exact (iff_of_eq (congrArg₂ (· = ·) (scalar_value b t x) (scalar_value c s y))).trans
      (falling.injective.eq_iff.trans Subtype.val_injective.eq_iff)

end
end Physics.ThermalEight
