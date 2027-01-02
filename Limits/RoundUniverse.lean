module

public import Limits.ExpandingCylinder
public import Mathlib.Analysis.SpecialFunctions.Arsinh
import Batteries.Tactic.OpenPrivate
import all Limits.StaticCylinder

@[expose] public section

/-! Closed universes of any radius, and the exact ones curved by radiation. -/

open private Physics.StaticCylinder.df from Limits.StaticCylinder

namespace Physics.RoundUniverse
noncomputable section
open FieldTheory.Cartan FieldTheory.Cartan.Contractions FieldTheory.Cartan.FieldVacuum
open FieldTheory.Projections
open Physics.StaticCylinder (f)
/-- Any positive radius of the closed space, with its first two rates. -/
structure Scale where
  r : ℝ → ℝ
  h : ℝ → ℝ
  j : ℝ → ℝ
  positive : ∀ t, 0 < r t
  smooth : ContDiff ℝ 2 r
  dr : ∀ t, HasDerivAt r (h t * r t) t
  dh : ∀ t, HasDerivAt h (j t) t
def radius (m : Scale) := m.r
def u (m : Scale) (t : ℝ) := (radius m t)⁻¹
def h (m : Scale) := m.h
def rate (m : Scale) := m.j
theorem pos (m : Scale) (t : ℝ) : 0 < radius m t := m.positive t
theorem upos (m : Scale) (t : ℝ) : 0 < u m t := inv_pos.mpr (pos _ _)
theorem dr (m : Scale) (t : ℝ) : HasDerivAt (radius m) (h m t * radius m t) t := m.dr t
theorem dh (m : Scale) (t : ℝ) : HasDerivAt (h m) (rate m t) t := m.dh t
theorem du (m : Scale) (t : ℝ) : HasDerivAt (u m) (-h m t * u m t) t := by
  convert (dr m t).inv (pos m t).ne' using 1
  · rfl
  unfold u
  have n := pos m t
  field_simp

def c (i : Idx) : Point →L[ℝ] ℝ := ContinuousLinearMap.proj i
def time : Point →L[ℝ] Point := (c 0).smulRight (Pi.single 0 1)
def space := ContinuousLinearMap.id ℝ Point - time
def w (m : Scale) (p : Point) := u m (p 0) * f p
private theorem wpos (m : Scale) (p : Point) : 0 < w m p :=
  mul_pos (upos _ _) (StaticCylinder.positive _)

def moving (m : Scale) (p : Point) := time + w m p • space
def coframe (m : Scale) (p : Point) := time + (w m p)⁻¹ • space

theorem inverses (m : Scale) (p v : Point) :
    coframe m p (moving m p v) = v ∧ moving m p (coframe m p v) = v := by
  have n := (wpos m p).ne'
  constructor <;> funext i <;> fin_cases i <;>
    simp [coframe,moving,space,time,c,n]

def E (m : Scale) : Frame := fun p =>
  { toFun := moving m p
    invFun := coframe m p
    left_inv := fun v => (inverses m p v).1
    right_inv := fun v => (inverses m p v).2
    map_add' := (moving m p).map_add
    map_smul' := (moving m p).map_smul
    continuous_toFun := (moving m p).continuous
    continuous_invFun := (coframe m p).continuous }

def patch (m : Scale) : Single.Patch := ⟨E m,levi (E m),Set.univ⟩

def scale (m : Scale) (i : Idx) (p : Point) := if i = 0 then 1 else w m p

private theorem axis_eq (m : Scale) (i : Idx) :
    axis (E m) i = fun p => scale m i p • (Pi.single i 1 : Point) := by
  funext p j
  change moving m p (Pi.single i 1) j = _
  fin_cases i <;> fin_cases j <;> norm_num [moving,space,time,c,scale,Pi.single_apply]

private theorem smooth (m : Scale) : ContDiff ℝ 2 (w m) := by
  have a : ContDiff ℝ 2 (fun p : Point => radius m (p 0)) :=
    m.smooth.comp (show ContDiff ℝ 2 (fun p : Point => p 0) by fun_prop)
  exact (a.inv (fun p => (pos m (p 0)).ne')).mul
    (show ContDiff ℝ 2 f by unfold f; fun_prop)

theorem regular (m : Scale) : Single.regular (patch m) := by
  refine ⟨isOpen_univ,Set.univ_nonempty,levi_lorentz (E m) _,?_,?_⟩
  · intro p _ i
    change ContDiffAt ℝ 2 (axis (E m) i) p
    rw [axis_eq]
    by_cases e : i = 0
    · simp [scale,e]; exact contDiffAt_const
    · simp [scale,e]
      exact (smooth m).contDiffAt.smul contDiffAt_const
  · intro p _
    change DifferentiableAt ℝ (coframe m) p
    have d := ((smooth m).differentiable (by norm_num) p).inv (wpos m p).ne'
    exact (d.smul (differentiableAt_const space)).const_add time

def δ (i j : Idx) : ℝ := if i = j ∧ i ≠ 0 then 1 else 0
def q (m : Scale) (p : Point) (i : Idx) :=
  if i = 0 then -h m (p 0) else u m (p 0) * p i
def comm (m : Scale) (p : Point) (i j a : Idx) :=
  q m p i * δ j a - q m p j * δ i a
def Γ (m : Scale) : Connection := fun p i j a =>
  δ i j * q m p a - δ i a * q m p j

private theorem warp (m : Scale) (p : Point) (i : Idx) :
    fderiv ℝ (w m) p (axis (E m) i p) = w m p * q m p i := by
  have b : DifferentiableAt ℝ f p := by unfold f; fun_prop
  have a := (du m (p 0)).comp_hasFDerivAt p ((c 0).hasFDerivAt (x := p))
  have d := a.fun_mul b.hasFDerivAt
  change fderiv ℝ (fun x => (u m ∘ c 0) x * f x) p _ = _
  rw [d.fderiv,add_apply,smul_apply,smul_apply,Physics.StaticCylinder.df,axis_eq]
  fin_cases i <;> norm_num [c,scale,q,Pi.single_apply,w] <;> ring

private theorem daxis (m : Scale) (p : Point) (i j : Idx) :
    fderiv ℝ (axis (E m) j) p (axis (E m) i p) =
      (if j = 0 then 0 else w m p * q m p i) • (Pi.single j 1 : Point) := by
  rw [axis_eq m j]
  by_cases e : j = 0
  · simp [scale,e]
  simp [scale,e]
  have d := (smooth m).differentiable (by norm_num) p
  rw [(d.hasFDerivAt.smul_const (Pi.single j 1 : Point)).fderiv]
  exact congrArg (fun k : ℝ => k • (Pi.single j 1 : Point)) (warp m p i)

private theorem frame_bracket (m : Scale) (p : Point) : bracket (E m) p = comm m p := by
  funext i j a
  unfold bracket
  rw [daxis,daxis]
  change sign a * coframe m p _ a = _
  have n := (wpos m p).ne'
  fin_cases i <;> fin_cases j <;> fin_cases a <;>
    norm_num [coframe,space,time,c,comm,δ,sign,Pi.single_apply] <;> field_simp

private theorem connection (m : Scale) : levi (E m) = Γ m := by
  funext p i j a
  rw [levi,frame_bracket]
  simp only [contorsion,comm,Γ]
  have sym (a b : Idx) : δ a b = δ b a := by
    by_cases e : a = b
    · rw [e]
    simp [δ,e,Ne.symm e]
  rw [sym j i,sym a j,sym a i]
  ring

def Dq (m : Scale) (p : Point) (i j : Idx) :=
  if i = 0 then (if j = 0 then -rate m (p 0) else -h m (p 0)*u m (p 0)*p j)
  else δ i j * (u m (p 0))^2 * f p

private theorem dq (m : Scale) (p : Point) (i j : Idx) :
    DifferentiableAt ℝ (fun x => q m x j) p ∧
    along (E m) i (fun x => q m x j) p = Dq m p i j := by
  by_cases e : j = 0
  · have d := ((dh m (p 0)).comp_hasFDerivAt p ((c 0).hasFDerivAt (x := p))).neg
    refine ⟨by simpa [q,e,c,Function.comp_def] using! d.differentiableAt,?_⟩
    unfold along
    rw [show (fun x => q m x j) = -(h m ∘ c 0) by funext x; simp [q,e,c],d.fderiv,axis_eq]
    fin_cases i <;> norm_num [c,e,Dq,δ,scale,Pi.single_apply]
  · have d := ((du m (p 0)).comp_hasFDerivAt p ((c 0).hasFDerivAt (x := p))).fun_mul
      ((c j).hasFDerivAt (x := p))
    refine ⟨by simpa [q,e,c,Function.comp_def] using! d.differentiableAt,?_⟩
    unfold along
    rw [show (fun x => q m x j) = (fun x => (u m ∘ c 0) x * c j x) by funext x; simp [q,e,c],
      d.fderiv,axis_eq]
    fin_cases i <;> fin_cases j <;>
      norm_num [c,Dq,δ,scale,Pi.single_apply,w] at * <;> ring

private theorem gamma_derivative (m : Scale) (p : Point) (i j a b : Idx) :
    along (E m) i (fun x => Γ m x j b a) p =
      δ j b * Dq m p i a - δ j a * Dq m p i b := by
  have da := dq m p i a
  have db := dq m p i b
  have r := (da.1.hasFDerivAt.const_mul (δ j b)).fun_sub (db.1.hasFDerivAt.const_mul (δ j a))
  rw [← da.2,← db.2]
  unfold along Γ
  rw [r.fderiv,sub_apply,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul]

def acceleration (m : Scale) (t : ℝ) := rate m t + h m t^2
def sectional (m : Scale) (t : ℝ) := h m t^2 + u m t^2

set_option maxHeartbeats 9500000 in
/-- The contractions are evaluated directly on the differentiated
connection, with neither a curvature shape nor a Friedmann law as input. -/
theorem ricci (m : Scale) (p : Point) (a b : Idx) :
    mixedRicci (curvature (E m) (levi (E m)) p) a b =
      if a = b then (if a = 0 then 3*acceleration m (p 0)
        else acceleration m (p 0) + 2*sectional m (p 0)) else 0 := by
  rw [connection]
  simp only [mixedRicci,curvatureRicci,curvature,frame_bracket,gamma_derivative]
  fin_cases a <;> fin_cases b <;>
    norm_num [Fin.sum_univ_four,sign,Γ,comm,Dq,q,δ,FieldTheory.Cartan.lorentzSign,
      acceleration,sectional] <;> (try unfold f) <;> ring

theorem scalar (m : Scale) (p : Point) :
    scalarCurvature (patch m) p = 6 * (acceleration m (p 0) + sectional m (p 0)) := by
  norm_num [scalarCurvature,patch,ricci,Fin.sum_univ_four]
  ring

/-- Radiation of density ρ: isotropic and traceless, as for every massless field. -/
def radiation (ρ : ℝ) (i j : Idx) : ℝ := if i = j then (if i = 0 then -ρ else ρ/3) else 0

/-- Einstein's equation at scale H with radiation as source is the Friedmann pair, for every radius. -/
theorem friedmann (m : Scale) (H κ ρ : ℝ) (p : Point) :
    (∀ i j, Gravity.einsteinTensor (patch m) H p i j = κ * radiation ρ i j) ↔
      sectional m (p 0) = H^2 + κ*ρ/3 ∧ acceleration m (p 0) = H^2 - κ*ρ/3 := by
  constructor
  · intro e
    have a := e 0 0
    have b := e 1 1
    rw [Gravity.einsteinTensor,scalar] at a b
    norm_num [patch,ricci,radiation] at a b
    constructor <;> linarith
  · rintro ⟨a,b⟩ i j
    rw [Gravity.einsteinTensor,scalar]
    simp only [patch,ricci,a,b,radiation]
    split_ifs <;> ring


/-- Any positive twice differentiable radius gives such a space. -/
def ofSmooth (r : ℝ → ℝ) (pos : ∀ t, 0 < r t) (sm : ContDiff ℝ 2 r) : Scale where
  r := r
  h t := deriv r t / r t
  j := deriv fun t => deriv r t / r t
  positive := pos
  smooth := sm
  dr t := by
    rw [div_mul_cancel₀ _ (pos t).ne']
    exact (sm.differentiable (by norm_num) t).hasDerivAt
  dh t := by
    have a : ContDiff ℝ 1 (deriv r) := (contDiff_succ_iff_deriv (n := 1).mp sm).2.2
    exact ((a.differentiable (by norm_num) t).fun_div (sm.differentiable (by norm_num) t) (pos t).ne').hasDerivAt
/-- Positive extension used only outside the region of interest. -/
def lid (ε s : ℝ) : ℝ := ε + Real.smoothTransition ((s-ε/2)/(ε/2)) * (s-ε)
theorem lid_eq {ε s : ℝ} (he : 0 < ε) (h : ε ≤ s) : lid ε s = s := by
  rw [lid, Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith)]; ring
theorem lid_pos {ε : ℝ} (he : 0 < ε) (s : ℝ) : 0 < lid ε s := by
  unfold lid
  by_cases h : s ≤ ε/2
  · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))]; linarith
  · have a := Real.smoothTransition.nonneg ((s-ε/2)/(ε/2)); have b := Real.smoothTransition.le_one ((s-ε/2)/(ε/2))
    push Not at h
    nlinarith
theorem lid_smooth (ε : ℝ) : ContDiff ℝ 2 (lid ε) := by
  unfold lid
  have : ContDiff ℝ 2 Real.smoothTransition := Real.smoothTransition.contDiff
  exact contDiff_const.add ((this.comp (by fun_prop)).mul (by fun_prop))
/-- The space whose squared radius is y wherever y exceeds ε. -/
def squared (y : ℝ → ℝ) (sm : ContDiff ℝ 2 y) {ε : ℝ} (he : 0 < ε) : Scale :=
  ofSmooth (fun t => Real.sqrt (lid ε (y t))) (fun _ => Real.sqrt_pos.mpr (lid_pos he _))
    (((lid_smooth ε).comp sm).sqrt fun _ => (lid_pos he _).ne')
/-- Every squared radius obeying y'' = 4H²y - 2 and y'² = 4H²y² - 4y + 4K is the exact closed universe
curved by radiation of density 3K/(κ r⁴). K measures the radiation. -/
theorem exact {y y1 : ℝ → ℝ} (sm : ContDiff ℝ 2 y) {H κ K : ℝ} (hk : κ ≠ 0)
    (d1 : ∀ t, HasDerivAt y (y1 t) t) (d2 : ∀ t, HasDerivAt y1 (4*H^2*y t - 2) t)
    (con : ∀ t, y1 t^2 = 4*H^2*y t^2 - 4*y t + 4*K) {ε : ℝ} (he : 0 < ε) (p : Point) (in_ : ε < y (p 0)) (i j : Idx) :
    let m := squared y sm he
    radius m (p 0)^2 = y (p 0) ∧
      Gravity.einsteinTensor (patch m) H p i j = κ * radiation (3*K/(κ * radius m (p 0)^4)) i j := by
  intro m
  have near : ∀ᶠ t in nhds (p 0), ε < y t := (d1 (p 0)).continuousAt.eventually (lt_mem_nhds in_)
  have pp : 0 < y (p 0) := he.trans in_
  have rad (t) (h : ε < y t) : m.r t = Real.sqrt (y t) := by change Real.sqrt (lid ε (y t)) = _; rw [lid_eq he h.le]
  have hh : ∀ᶠ t in nhds (p 0), m.h t = y1 t / (2*y t) := by
    filter_upwards [eventually_eventually_nhds.mpr near] with t ht
    have yt : 0 < y t := he.trans ht.self_of_nhds
    have e : m.r =ᶠ[nhds t] fun s => Real.sqrt (y s) := ht.mono rad
    have q := Real.sqrt_pos.mpr yt
    change deriv m.r t / m.r t = _
    rw [e.deriv_eq, ((d1 t).sqrt yt.ne').deriv, rad t ht.self_of_nhds]
    have := Real.sq_sqrt yt.le
    field_simp
    rw [this]
  have s : radius m (p 0)^2 = y (p 0) := by
    change m.r (p 0)^2 = _; rw [rad _ in_]; exact Real.sq_sqrt pp.le
  have hj : rate m (p 0) = ((4*H^2*y (p 0) - 2) * (2*y (p 0)) - y1 (p 0) * (2*y1 (p 0))) / (2*y (p 0))^2 := by
    change deriv m.h (p 0) = _
    rw [Filter.EventuallyEq.deriv_eq hh]
    exact ((d2 _).fun_div ((d1 _).const_mul 2) (by positivity)).deriv
  have h0 : RoundUniverse.h m (p 0) = y1 (p 0) / (2*y (p 0)) := hh.self_of_nhds
  refine ⟨s, (friedmann m H κ _ p).mpr ?_ i j⟩
  have s4 : radius m (p 0)^4 = y (p 0)^2 := by rw [← s]; ring
  have hu : u m (p 0)^2 = (y (p 0))⁻¹ := by rw [u,inv_pow,s]
  have c := con (p 0)
  have e1 : κ * (3*K/(κ * y (p 0)^2))/3 = K / y (p 0)^2 := by field_simp
  rw [s4, e1]
  have sq : RoundUniverse.h m (p 0)^2 = H^2 - (y (p 0))⁻¹ + K/y (p 0)^2 := by
    rw [h0, div_pow, c]; field_simp; ring
  constructor
  · unfold sectional; rw [sq,hu]; ring
  · unfold acceleration
    have jj : rate m (p 0) = (2*H^2 - (y (p 0))⁻¹) - 2*RoundUniverse.h m (p 0)^2 := by
      rw [hj,h0]; field_simp; ring
    rw [jj,sq]; ring
/-- Starting from zero size: for 4H²K > 1 the squared radius is 1/(2H²) + C sinh(2H(t+s)), zero at the start and always growing. -/
theorem hot {H K : ℝ} (hH : 0 < H) (hK : 1 < 4*H^2*K) : ∃ y y1 : ℝ → ℝ, ContDiff ℝ 2 y ∧
    (∀ t, HasDerivAt y (y1 t) t) ∧ (∀ t, HasDerivAt y1 (4*H^2*y t - 2) t) ∧
    (∀ t, y1 t^2 = 4*H^2*y t^2 - 4*y t + 4*K) ∧ y 0 = 0 ∧ StrictMono y := by
  let C := Real.sqrt (K/H^2 - 1/(4*H^4))
  have inside : 0 < K/H^2 - 1/(4*H^4) := by
    have : K/H^2 - 1/(4*H^4) = (4*H^2*K-1)/(4*H^4) := by field_simp
    rw [this]; exact div_pos (by linarith) (by positivity)
  have hC : 0 < C := Real.sqrt_pos.mpr inside
  have C2 : C^2 = K/H^2 - 1/(4*H^4) := Real.sq_sqrt inside.le
  let s := Real.arsinh (-1/(2*H^2*C))
  let y (t : ℝ) := 1/(2*H^2) + C * Real.sinh (2*H*t + s)
  let y1 (t : ℝ) := 2*H*C*Real.cosh (2*H*t + s)
  have l (t) : HasDerivAt (fun t : ℝ => 2*H*t + s) (2*H) t := by
    simpa using ((hasDerivAt_id' t).const_mul (2*H)).add_const s
  have d1 (t) : HasDerivAt y (y1 t) t := (((l t).sinh.const_mul C).const_add _).congr_deriv (by change _ = 2*H*C*_; ring)
  refine ⟨y, y1, by unfold y; fun_prop, d1, fun t => ?_, fun t => ?_, ?_, ?_⟩
  · refine ((l t).cosh.const_mul (2*H*C)).congr_deriv ?_
    change _ = 4*H^2*(1/(2*H^2) + C * Real.sinh (2*H*t + s)) - 2
    field_simp; ring
  · change (2*H*C*Real.cosh _)^2 = 4*H^2*(1/(2*H^2) + C * Real.sinh (2*H*t + s))^2 - 4*(1/(2*H^2) + C * Real.sinh (2*H*t + s)) + 4*K
    have k := Real.cosh_sq (2*H*t + s)
    have : (2*H*C*Real.cosh (2*H*t+s))^2 = 4*H^2*C^2*(Real.sinh (2*H*t+s)^2+1) := by rw [← k]; ring
    rw [this]
    have : 4*H^2*C^2 = 4*K - 1/H^2 := by rw [C2]; field_simp
    field_simp
    have h4 : C^2*4*H^4 = 4*K*H^2 - 1 := by rw [C2]; field_simp
    linear_combination h4
  · change 1/(2*H^2) + C * Real.sinh (2*H*0 + s) = 0
    rw [mul_zero, zero_add, Real.sinh_arsinh]; field_simp; ring
  · refine strictMono_of_deriv_pos fun t => ?_
    rw [(d1 t).deriv]
    have := Real.cosh_pos (2*H*t+s)
    change 0 < 2*H*C*Real.cosh _
    positivity

/-- Every amount of radiation has its own exact universe. Up to the critical amount its size stays positive.
Above that amount it starts from zero size and always grows. -/
theorem every {H : ℝ} (hH : 0 < H) (K : ℝ) : ∃ y y1 : ℝ → ℝ, ContDiff ℝ 2 y ∧
    (∀ t, HasDerivAt y (y1 t) t) ∧ (∀ t, HasDerivAt y1 (4*H^2*y t - 2) t) ∧
    (∀ t, y1 t^2 = 4*H^2*y t^2 - 4*y t + 4*K) ∧ ((∀ t, 0 < y t) ∧ 4*H^2*K ≤ 1 ∨ y 0 = 0 ∧ StrictMono y ∧ 1 < 4*H^2*K) := by
  have l (t) : HasDerivAt (fun t : ℝ => 2*H*t) (2*H) t := by simpa using (hasDerivAt_id' t).const_mul (2*H)
  rcases lt_trichotomy (4*H^2*K) 1 with h | h | h
  · let C := Real.sqrt (1/(4*H^4) - K/H^2)
    have inside : 0 < 1/(4*H^4) - K/H^2 := by
      have : 1/(4*H^4) - K/H^2 = (1-4*H^2*K)/(4*H^4) := by field_simp
      rw [this]; exact div_pos (by linarith) (by positivity)
    have hC : 0 < C := Real.sqrt_pos.mpr inside
    have C2 : C^2 = 1/(4*H^4) - K/H^2 := Real.sq_sqrt inside.le
    have h4 : C^2*4*H^4 = 1 - 4*K*H^2 := by rw [C2]; field_simp
    refine ⟨fun t => 1/(2*H^2) + C * Real.cosh (2*H*t), fun t => 2*H*C*Real.sinh (2*H*t), by fun_prop, fun t => ?_, fun t => ?_, fun t => ?_, Or.inl ⟨fun t => ?_, h.le⟩⟩
    · exact (((l t).cosh.const_mul C).const_add _).congr_deriv (by ring)
    · refine ((l t).sinh.const_mul (2*H*C)).congr_deriv ?_
      field_simp; ring
    · have k := Real.cosh_sq (2*H*t)
      have : (2*H*C*Real.sinh (2*H*t))^2 = 4*H^2*C^2*(Real.cosh (2*H*t)^2-1) := by rw [k]; ring
      dsimp only
      rw [this]; field_simp
      linear_combination -h4
    · have := Real.cosh_pos (2*H*t); positivity
  · refine ⟨fun t => 1/(2*H^2) + Real.exp (2*H*t), fun t => 2*H*Real.exp (2*H*t), by fun_prop, fun t => ?_, fun t => ?_, fun t => ?_, Or.inl ⟨fun t => ?_, h.le⟩⟩
    · exact ((l t).exp.const_add _).congr_deriv (by ring)
    · refine ((l t).exp.const_mul (2*H)).congr_deriv ?_
      field_simp; ring
    · dsimp only
      field_simp
      linear_combination (-4)*h
    · positivity
  · obtain ⟨y, y1, a, b, c, d, e, f⟩ := hot hH h
    exact ⟨y, y1, a, b, c, d, Or.inr ⟨e, f, h⟩⟩
end
end Physics.RoundUniverse
