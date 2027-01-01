module

public import Physics.Cascade.EightMaxwell
public import Physics.Cascade.EightCurrent
import Batteries.Tactic.OpenPrivate
import all Physics.Cascade.EightMaxwell

@[expose] public section

/-! Sourced electromagnetic waves in the free-mode sector. On
the 18 harmonics the second derivative is the square of the
time operator. The curl includes the round-frame connection. -/
open private Physics.EightMaxwell.ext Physics.EightMaxwell.cut_dt Physics.EightMaxwell.cut_dx Physics.EightMaxwell.cut_sub from Physics.Cascade.EightMaxwell

namespace Physics.EightMaxwell
noncomputable section
open EightCurrent
open scoped Matrix
set_option maxHeartbeats 800000

private theorem delta_sub (f g : Hist) : dt (f-g) = dt f - dt g := by
  apply Physics.EightMaxwell.ext
  intro p
  simp only [Physics.EightMaxwell.cut_dt,Physics.EightMaxwell.cut_sub]
  funext k; fin_cases k <;> simp [Radiation.dt] <;> ring

private theorem delta_smul (a : ℂ) (f : Hist) : dt (a • f) = a • dt f := by
  apply Physics.EightMaxwell.ext
  intro p
  simp only [Physics.EightMaxwell.cut_dt,Physics.EightMaxwell.cut_smul]
  funext k; fin_cases k <;> simp [Radiation.dt]

theorem time_space (k : Fin 3) (f : Hist) : dt (dx k f) = dx k (dt f) := by
  apply Physics.EightMaxwell.ext
  intro p
  simp only [Physics.EightMaxwell.cut_dt,Physics.EightMaxwell.cut_dx]
  funext i
  fin_cases k <;> fin_cases i <;> simp [Radiation.dt,Radiation.dx]

theorem time_curl (V : Vector) : dot (curl V) = curl (dot V) := by
  funext i
  simp only [dot,curl,delta_sub,delta_smul,time_space]

private theorem time_sub (V W : Vector) : dot (V-W) = dot V - dot W :=
  funext fun _ => delta_sub _ _

private theorem curl_sub (V W : Vector) : curl (V-W) = curl V - curl W := by
  have d (k : Fin 3) (f g : Hist) : dx k (f-g) = dx k f - dx k g := by
    apply Physics.EightMaxwell.ext
    intro p
    simp only [Physics.EightMaxwell.cut_dx,Physics.EightMaxwell.cut_sub]
    funext i
    fin_cases k <;> fin_cases i <;> simp [Radiation.dx] <;> ring
  funext i
  simp only [curl,Pi.sub_apply,d,smul_sub]
  abel

def waveOp (V : Vector) := dot (dot V) + curl (curl V)

theorem waves {q : Source} {E B : Vector} (h : maxwell q (E,B)) :
    waveOp E = -dot q.2 ∧ waveOp B = curl q.2 := by
  obtain ⟨_,_,amp,far⟩ := h
  change curl B - dot E = q.2 at amp
  change curl E + dot B = 0 at far
  have f := eq_neg_of_add_eq_zero_left far
  have t : dot (-dot B) = -dot (dot B) := by
    have z : dot 0 = 0 := by simpa using time_sub 0 0
    simpa [z] using time_sub 0 (dot B)
  have c : curl (-dot B) = -curl (dot B) := by
    have z : curl 0 = 0 := by simpa using curl_sub 0 0
    simpa [z] using curl_sub 0 (dot B)
  rw [waveOp,waveOp,← amp,time_sub,curl_sub,← time_curl E,f,t,c,time_curl B]
  constructor <;> abel

/-- For any trace-free eight-mode coefficient matrix, the field is fixed
already at first order. The same field solves the second-order equations. -/
theorem radiation (data : Transport) (law : Facts) (M : Eight) (zero : M.trace = 0) :
    ∃! y : Source × Vector × Vector, records M y.1 ∧ maxwell y.1 y.2 ∧
      waveOp y.2.1 = -dot y.1.2 ∧ waveOp y.2.2 = curl y.1.2 := by
  obtain ⟨q,⟨c,r⟩,u⟩ := data.currents M
  have n := (data.charge M q c r).trans zero
  have m := (law.fields q (electric q,magnetic q)).mpr ⟨n,c,rfl⟩
  refine ⟨(q,electric q,magnetic q),⟨r,m,waves m⟩,?_⟩
  rintro ⟨p,F⟩ ⟨rp,mf,_⟩
  obtain ⟨_,cp,hf⟩ := (law.fields p F).mp mf
  have eq := u p ⟨cp,rp⟩
  subst p
  exact Prod.ext rfl hf

/-- The coefficient matrix u uᴴ of a single amplitude u in the eight modes. By `pure_iff` a source
recorded from it has a field solving `solves` only when u = 0. -/
def pureCurrent (u : Fin 8 → ℂ) : Eight := fun i j => u i * star (u j)

theorem pure_iff (data : Transport) (u : Fin 8 → ℂ) :
    (∃ q Z, records (pureCurrent u) q ∧ solves q Z) ↔ u = 0 := by
  rw [data.netZero]
  constructor
  · intro h
    have s := congrArg Complex.re h
    simp only [Matrix.trace,Matrix.diag,pureCurrent,Complex.re_sum,Complex.star_def,
      Complex.mul_conj,Complex.ofReal_re,Complex.zero_re] at s
    funext i
    have a := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j (_ : j ∈ (Finset.univ : Finset (Fin 8))) => Complex.normSq_nonneg (u j))).mp s
    exact Complex.normSq_eq_zero.mp (a i (Finset.mem_univ _))
  · rintro rfl; simp [Matrix.trace,Matrix.diag,pureCurrent]

/-- The eight free columns at one event determine a matrix potential:
the only matrix V annihilating all of them is zero. -/
theorem feedback (facts : EightCurrent.Facts) (r : ℂ) (hr : r * star r = 1)
    (z : Gauge.Pair) (hz : Gauge.unitPoint z) (V : Gauge.Two) :
    V * T r z = 0 ↔ V = 0 := by
  constructor
  · intro h
    have eq := congrArg (fun Y : Columns => Y * (T r z)ᴴ) h
    change V * T r z * (T r z)ᴴ = 0 * (T r z)ᴴ at eq
    rw [Matrix.mul_assoc, facts.gram r hr z hz, Matrix.mul_smul,
      Matrix.mul_one, Matrix.zero_mul, smul_eq_zero] at eq
    exact eq.resolve_left (by norm_num)
  · rintro rfl; exact Matrix.zero_mul _

end
end Physics.EightMaxwell
