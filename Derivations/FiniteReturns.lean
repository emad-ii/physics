module

public import Derivations.RadialComparison
public import Mathlib.Analysis.Polynomial.Basic

@[expose] public section

namespace Physics.FiniteReturns
noncomputable section
open RadialComparison Physics.Comparison Polynomial Filter

def basis (k : ℕ) : ℝ[X] :=
  ∏ j ∈ Finset.range k, (C (L j) - X) * C ((((j:ℝ)+1)*(2*j+4))⁻¹)
def fit (m : Seq) (N : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range (N+1), basis k * C (m k)

theorem degree_bound (m : Seq) (N : ℕ) : (fit m N).natDegree ≤ N := by
  apply natDegree_sum_le_of_forall_le
  intro k hk
  apply le_trans natDegree_mul_le
  rw [natDegree_C,add_zero]
  have a : k ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  refine le_trans ?_ a
  unfold basis
  apply le_trans (natDegree_prod_le _ _)
  apply le_trans (b := ∑ _j ∈ Finset.range k, 1)
  · refine Finset.sum_le_sum fun j _ => le_trans natDegree_mul_le ?_
    rw [natDegree_C,add_zero]
    exact le_trans (natDegree_sub_le _ _) (by simp)
  · simp

theorem eval_fit (m : Seq) (N n : ℕ) :
    (fit m N).eval (L n) = ∑ k ∈ Finset.range (N+1), z n k * m k := by
  simp only [fit,eval_finsetSum,basis,eval_mul,eval_C,eval_prod,eval_sub,eval_X,z,div_eq_mul_inv]

theorem beyond {n k : ℕ} (h : n < k) : z n k = 0 := by
  exact Finset.prod_eq_zero (Finset.mem_range.mpr h) (by simp)

theorem atNode (m : Seq) {N n : ℕ} (h : n ≤ N) : (fit m N).eval (L n) = RadialComparison.spectrum m n := by
  rw [eval_fit,RadialComparison.spectrum]
  refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ h)) ?_).symm
  intro k _ hk
  rw [beyond (by simp at hk;omega : n < k),zero_mul]

theorem everywhere (m : Seq) (N : ℕ) (h : ∀ k, N < k → m k = 0) (n : ℕ) :
    (fit m N).eval (L n) = RadialComparison.spectrum m n := by
  rcases le_total n N with a|a
  · exact atNode m a
  rw [eval_fit,RadialComparison.spectrum]
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ a)) ?_
  intro k _ hk
  rw [h k (by simp at hk;omega),mul_zero]

theorem nodes : Function.Injective L := by
  intro n m e
  rw [level,level] at e
  have z : ((n:ℝ)-m)*(n+m+3) = 0 := by linarith
  exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_right (by positivity))

theorem termination (m : Seq) (N : ℕ) :
    RadialComparison.read m (N+1) = 0 ↔ ∃ P : ℝ[X], P.natDegree ≤ N ∧
      ∀ n, RadialComparison.spectrum m n = P.eval (L n) := by
  constructor
  · intro eq
    refine ⟨fit m N,degree_bound _ _,fun n => (everywhere m N ?_ n).symm⟩
    intro k hk
    have e := congrFun (congrFun eq 1) (k-(N+1))
    simpa only [RadialComparison.read,one_pow,one_mul,Nat.add_sub_of_le hk,Pi.zero_apply] using e
  · rintro ⟨P,hp,q⟩
    have ef : fit m N = P := by
      apply eq_of_natDegree_lt_card_of_eval_eq _ _ (f := fun i : Fin (N+1) => L i)
        (nodes.comp Fin.val_injective)
      · intro i
        rw [atNode m (Nat.le_of_lt_succ i.isLt),q]
      · rw [Fintype.card_fin]
        exact Nat.lt_succ_of_le (max_le (degree_bound _ _) hp)
    let t : Seq := fun k => if k ≤ N then m k else 0
    have tf : fit t N = fit m N := by
      refine Finset.sum_congr rfl fun i hi => ?_
      simp [t,Nat.le_of_lt_succ (Finset.mem_range.mp hi)]
    have e : m = t := by
      apply inject
      funext n
      rw [q,← ef,← tf,everywhere t N (fun k h => by simp [t,not_le.mpr h])]
    rw [e]
    funext a j
    simp [RadialComparison.read,t,show ¬ N+1+j ≤ N by omega]

def bounded (m : Seq) := good m ∧ ∃ M, ∀ n, RadialComparison.spectrum m n ≤ M

theorem noEnd (m : Seq) (h : bounded m) (k : ℕ) : RadialComparison.read m k ≠ 0 := by
  intro e
  have es : RadialComparison.read m (k+1) = 0 := by
    funext t j
    rw [RadialComparison.read,add_assoc,show m (k+(1+j)) = 0 by
      simpa only [RadialComparison.read,one_pow,one_mul,Pi.zero_apply] using congrFun (congrFun e 1) (1+j),
      mul_zero]
    rfl
  obtain ⟨P,_,fitP⟩ := (termination m k).mp es
  obtain ⟨⟨pos,live⟩,M,b⟩ := h
  have high : 0 < P.degree := by
    by_contra! g
    apply live
    refine ⟨P.coeff 0, fun n => ?_⟩
    rw [fitP]
    conv_lhs => rw [eq_C_of_degree_le_zero g]
    rw [eval_C]
  have tend : Tendsto L atTop atTop := by
    refine tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ)) ?_ tendsto_natCast_atTop_atTop
    intro n
    rw [level]
    nlinarith [Nat.cast_nonneg (α := ℝ) n,sq_nonneg (n:ℝ)]
  obtain ⟨n,hn⟩ := (((P.abs_tendsto_atTop high).comp tend).eventually (eventually_gt_atTop M)).exists
  change M < |P.eval (L n)| at hn
  rw [← fitP,abs_of_pos (pos n)] at hn
  exact (b n).not_gt hn

theorem bounded_exact (m : Seq) : Exact bounded RadialComparison.read m ↔ bounded m := by
  refine ⟨fun h => h.1,fun h => ⟨h,fun k l => ⟨fun ne s hs e => ?_,fun f => f m h⟩⟩⟩
  apply noEnd s hs k
  have kl : k ≠ l := fun a => ne (congrArg _ a)
  funext t j
  simp [RadialComparison.read,shiftZero e kl]

end
end Physics.FiniteReturns
