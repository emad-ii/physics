module

public import Physics.Cascade.Spectrum

@[expose] public section

/-! A relation between three modes and a fourth at their total energy propagates
agreement on pairs to agreement on every finite moment. The spectator modes are arbitrary.
The proof first treats an abstract spectrum and then uses the realized Weyl levels. -/
namespace Physics.ResonantMoments
noncomputable section
open Filter
open scoped Topology
set_option maxHeartbeats 850000

private theorem weighted (a b c x y z : ℝ) :
    let d := a+b+c
    d * (a*b*c * (x+y+z)) = a * (d*b*c*x) + b*(a*d*c*y) + c*(a*b*d*z) := by
  dsimp
  ring

/-- With the gap product as weight the recurrence is a convex average. -/
private theorem climb {a b c x y z : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    let d := a+b+c
    let m := |a*b*c * (x+y+z)|
    m ≤ |d*b*c*x| ∨ m ≤ |a*d*c*y| ∨ m ≤ |a*b*d*z| := by
  let d := a+b+c
  let m := |a*b*c * (x+y+z)|
  have hd : 0 < d := by unfold d; positivity
  have bd : d*m ≤ a*|d*b*c*x| + b*|a*d*c*y| + c*|a*b*d*z| := by
    calc
      d*m = |d*(a*b*c*(x+y+z))| := by rw [abs_mul,abs_of_pos hd]
      _ = |a*(d*b*c*x) + b*(a*d*c*y) + c*(a*b*d*z)| := congrArg abs (weighted a b c x y z)
      _ ≤ |a*(d*b*c*x)| + |b*(a*d*c*y)| + |c*(a*b*d*z)| :=
        (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
      _ = _ := by rw [abs_mul a,abs_mul b,abs_mul c,abs_of_pos ha,abs_of_pos hb,abs_of_pos hc]
  change m ≤ |d*b*c*x| ∨ m ≤ |a*d*c*y| ∨ m ≤ |a*b*d*z|
  by_contra! t
  have u := add_lt_add (add_lt_add (mul_lt_mul_of_pos_left t.1 ha)
    (mul_lt_mul_of_pos_left t.2.1 hb)) (mul_lt_mul_of_pos_left t.2.2 hc)
  have bad := lt_of_le_of_lt bd u
  exact (lt_irrefl (d*m)) (by simpa only [d,m,add_mul] using bad)

private theorem escape {I : Type*} (M D : I → ℝ) {ε : ℝ} (pos : 0 < ε)
    (b : ∀ i, |D i| ≤ (M i)^3 * Real.exp (-(M i)))
    (step : ∀ i, ∃ j, M i + ε ≤ M j ∧ |D i| ≤ |D j|) (i : I) : D i = 0 := by
  by_contra ne
  obtain ⟨T,hT⟩ := eventually_atTop.1
    ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).eventually (gt_mem_nhds (abs_pos.mpr ne)))
  have iter (n : ℕ) : ∃ j, M i + n*ε ≤ M j ∧ |D i| ≤ |D j| := by
    induction n with
    | zero => exact ⟨i,by simp,le_rfl⟩
    | succ n ih =>
      obtain ⟨j,u,v⟩ := ih
      obtain ⟨k,s,t⟩ := step j
      exact ⟨k,by push_cast; linarith,v.trans t⟩
  obtain ⟨n,hn⟩ := exists_nat_gt ((T - M i)/ε)
  obtain ⟨j,u,v⟩ := iter n
  have hj : T ≤ M j := by have := (div_lt_iff₀ pos).mp hn; linarith
  exact (not_lt_of_ge (v.trans (b j))) (hT (M j) hj)

/-- The largest of three scaled gaps. -/
def radius (a b c : ℝ) := max a (max b c)

private theorem rise {a b c r : ℝ} (p : 0 < r) (ha : r ≤ a) (hb : r ≤ b) (hc : r ≤ c) :
    radius a b c + r ≤ a+b+c := by
  rw [←le_sub_iff_add_le]
  exact max_le (by linarith) (max_le (by linarith) (by linarith))

/-- A nonzero discrepancy times the product of the three gaps would persist along a
sequence of increasing maximum gaps. Exponential decay excludes that sequence. -/
theorem rigidity {I : Type*} (g : I → ℝ) (D : I → I → I → ℝ) (V : I → I → I → Prop)
    {r : ℝ} (pos : 0 < r) (lo : ∀ i, r ≤ g i)
    (tail : ∀ a b c, V a b c → |D a b c| ≤ Real.exp (-(radius (g a) (g b) (g c))))
    (join : ∀ a b c, V a b c →
      ∃ d, g d = g a + g b + g c ∧ V d b c ∧ V a d c ∧ V a b d ∧
        D a b c = D d b c + D a d c + D a b d)
    (a b c : I) (h : V a b c) : D a b c = 0 := by
  let S := {t : I × I × I // V t.1 t.2.1 t.2.2}
  let M : S → ℝ := fun t => radius (g t.val.1) (g t.val.2.1) (g t.val.2.2)
  let F : S → ℝ := fun t => g t.val.1 * g t.val.2.1 * g t.val.2.2 * D t.val.1 t.val.2.1 t.val.2.2
  have hp (i : I) := pos.trans_le (lo i)
  have bd : ∀ t : S, |F t| ≤ (M t)^3 * Real.exp (-(M t)) := by
    rintro ⟨⟨i,j,k⟩,v⟩
    let m := radius (g i) (g j) (g k)
    change |g i * g j * g k * D i j k| ≤ m^3 * Real.exp (-m)
    have hi : g i ≤ m := le_max_left _ _
    have hj : g j ≤ m := (le_max_left _ _).trans (le_max_right _ _)
    have hk : g k ≤ m := (le_max_right _ _).trans (le_max_right _ _)
    have hm : 0 < m := (hp i).trans_le hi
    have hi' := hp i
    have hj' := hp j
    have hk' := hp k
    rw [abs_mul,abs_of_pos (show 0 < g i*g j*g k by positivity),pow_succ,pow_two]
    exact mul_le_mul (by gcongr) (tail i j k v) (abs_nonneg _) (by positivity)
  have nextStep : ∀ t : S, ∃ u, M t + r ≤ M u ∧ |F t| ≤ |F u| := by
    rintro ⟨⟨i,j,k⟩,v⟩
    obtain ⟨d,e,p,q,s,u⟩ := join i j k v
    have rd : radius (g i) (g j) (g k) + r ≤ g d :=
       (rise pos (lo i) (lo j) (lo k)).trans_eq e.symm
    have x := climb (x := D d j k) (y := D i d k) (z := D i j d) (hp i) (hp j) (hp k)
    dsimp only at x
    rw [← e, ← u] at x
    rcases x with x|x|x
    · exact ⟨⟨(d,j,k),p⟩,rd.trans (le_max_left _ _),x⟩
    · exact ⟨⟨(i,d,k),q⟩,rd.trans ((le_max_left _ _).trans (le_max_right _ _)),x⟩
    · exact ⟨⟨(i,j,d),s⟩,rd.trans ((le_max_right _ _).trans (le_max_right _ _)),x⟩
  have z : g a * g b * g c * D a b c = 0 := escape M F pos bd nextStep ⟨(a,b,c),h⟩
  exact (mul_eq_zero.mp z).resolve_left ((mul_pos (mul_pos (hp a) (hp b)) (hp c)).ne')
variable {I : Type} [DecidableEq I]

/-- Three distinct modes outside the finite spectator set. -/
def free (S : Finset I) (a b c : I) : Prop :=
  a ∉ S ∧ b ∉ S ∧ c ∉ S ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c

/-- Include a highest gap among the three selected modes so the new mode is fresh. -/
private def top (g : I → ℝ) (S : Finset I) (a b c : I) : Prop :=
  free S a b c ∧ ∀ i ∈ S, g i ≤ radius (g a) (g b) (g c)

/-- Extend the spectator set by the three selected modes. -/
def add3 (S : Finset I) (a b c : I) := insert a (insert b (insert c S))

private theorem split_three (g : I → ℝ) (s : Finset I) (h : 2 < s.card) :
    ∃ (S : Finset I) (a b c : I), top g S a b c ∧
      s = add3 S a b c ∧ s.card = S.card + 3 := by
  obtain ⟨a,ha,ma⟩ := Finset.exists_max_image s g (Finset.card_pos.mp (by omega))
  have u := Finset.card_erase_of_mem ha
  obtain ⟨b,hb⟩ := Finset.card_pos.mp (show 0 < (s.erase a).card by omega)
  have v := Finset.card_erase_of_mem hb
  obtain ⟨c,hc⟩ := Finset.card_pos.mp (show 0 < ((s.erase a).erase b).card by omega)
  have w := Finset.card_erase_of_mem hc
  let S := ((s.erase a).erase b).erase c
  have z := Finset.mem_erase.mp hb
  obtain ⟨cb,hc'⟩ := Finset.mem_erase.mp hc
  have ca := (Finset.mem_erase.mp hc').1
  refine ⟨S,a,b,c,⟨⟨?_,?_,?_,Ne.symm z.1,ca.symm,cb.symm⟩,?_⟩,?_,?_⟩
  · simp [S]
  · simp [S]
  · simp [S]
  · intro i hi
    have hi' : i ∈ s := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).2).2
    exact (ma _ hi').trans (le_max_left _ _)
  · unfold add3 S; rw [Finset.insert_erase hc,Finset.insert_erase hb,Finset.insert_erase ha]
  · unfold S; omega

/-- Equality of the probabilities of 1110 and 0001 with all spectator modes occupied,
expanded in moments. The two terms of order |S| + 4 cancel. -/
def swapRule (g : I → ℝ) (p : Finset I → ℝ) : Prop :=
  ∀ (S : Finset I) (a b c d : I), free S a b c → d ∉ add3 S a b c →
    g d = g a+g b+g c →
    p (add3 S a b c) - p (insert d (add3 S a b c)) =
      p (insert d S) - p (insert a (insert d S)) - p (insert b (insert d S)) -
      p (insert c (insert d S)) + p (add3 S d b c) + p (add3 S a d c) + p (add3 S a b d) -
      p (insert d (add3 S a b c))

/-- An occupied set has probability at most the exponential bound for each of its members. -/
def decay (g : I → ℝ) (p : Finset I → ℝ) : Prop :=
  ∀ (s : Finset I) (i : I), i ∈ s → 0 ≤ p s ∧ p s ≤ Real.exp (-(g i))

private theorem decay_three (g : I → ℝ) (p : Finset I → ℝ) (h : decay g p)
    (S : Finset I) (a b c : I) :
    0 ≤ p (add3 S a b c) ∧ p (add3 S a b c) ≤ Real.exp (-(radius (g a) (g b) (g c))) := by
  have ha := h (add3 S a b c) a (by simp [add3])
  have hb := h (add3 S a b c) b (by simp [add3])
  have hc := h (add3 S a b c) c (by simp [add3])
  rcases max_choice (g a) (max (g b) (g c)) with x|x
  · rw [radius,x]; exact ha
  rcases max_choice (g b) (g c) with y|y
  · rw [radius,x,y]; exact hb
  · rw [radius,x,y]; exact hc

private theorem grow {g : I → ℝ} {r : ℝ} (pos : 0 < r) (lo : ∀ i, r ≤ g i)
    {S : Finset I} {a b c d : I} (v : top g S a b c) (e : g d = g a+g b+g c) :
    d ∉ add3 S a b c ∧ top g S d b c ∧ top g S a d c ∧ top g S a b d := by
  let m := radius (g a) (g b) (g c)
  have less : m < g d := lt_of_lt_of_le (lt_add_of_pos_right _ pos)
    ((rise pos (lo a) (lo b) (lo c)).trans_eq e.symm)
  have na : d ≠ a := ne_of_apply_ne g (ne_of_gt (lt_of_le_of_lt (le_max_left _ _) less))
  have nb : d ≠ b := ne_of_apply_ne g (ne_of_gt
    (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) less))
  have nc : d ≠ c := ne_of_apply_ne g (ne_of_gt
    (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) less))
  have ns : d ∉ S := fun h => (not_le_of_gt less) (v.2 d h)
  have t : ∀ i ∈ S, g i ≤ g d := fun i h => (v.2 i h).trans less.le
  obtain ⟨a0,b0,c0,ab,ac,bc⟩ := v.1
  refine ⟨by simp [add3,na,nb,nc,ns],
    ⟨⟨ns,b0,c0,nb,nc,bc⟩,fun i h => (t i h).trans (le_max_left _ _)⟩,
    ⟨⟨a0,ns,c0,na.symm,ac,nc⟩,fun i h => (t i h).trans ((le_max_left _ _).trans (le_max_right _ _))⟩,
    ⟨⟨a0,b0,ns,ab,na.symm,nb.symm⟩,fun i h => (t i h).trans ((le_max_right _ _).trans (le_max_right _ _))⟩⟩

/-- On a spectrum bounded away from zero and closed under sums of three gaps, the
resonance identity and decay extend equality on the empty set, singletons and pairs to all sets. -/
theorem sameMoments {g : I → ℝ} {r : ℝ} (pos : 0 < r) (lo : ∀ i, r ≤ g i)
    (full : ∀ a b c : I, ∃ d, g d = g a + g b + g c)
    (p q : Finset I → ℝ) (dp : decay g p) (dq : decay g q)
    (sp : swapRule g p) (sq : swapRule g q)
    (pairs : ∀ s : Finset I, s.card ≤ 2 → p s = q s) : p = q := by
  suffices hs : ∀ n : ℕ, ∀ s : Finset I, s.card = n → p s = q s from funext fun s => hs s.card s rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro s hn
    by_cases small : s.card ≤ 2
    · exact pairs s small
    obtain ⟨S,a,b,c,v,e,f⟩ := split_three g s (by omega)
    let D (i j k : I) := p (add3 S i j k) - q (add3 S i j k)
    have bt : ∀ i j k, top g S i j k → |D i j k| ≤ Real.exp (-(radius (g i) (g j) (g k))) := by
      intro i j k _
      obtain ⟨x,y⟩ := decay_three g p dp S i j k
      obtain ⟨z,u⟩ := decay_three g q dq S i j k
      unfold D
      exact abs_le.mpr ⟨by linarith only [x,u], by linarith only [y,z]⟩
    have step : ∀ i j k, top g S i j k →
        ∃ d, g d = g i+g j+g k ∧ top g S d j k ∧ top g S i d k ∧ top g S i j d ∧
           D i j k = D d j k + D i d k + D i j d := by
      intro i j k good
      obtain ⟨d,ed⟩ := full i j k
      obtain ⟨fresh,dt,dt',dt''⟩ := grow pos lo good ed
      refine ⟨d,ed,dt,dt',dt'',?_⟩
      have ch := Finset.card_insert_le d S
      have one : p (insert d S) = q (insert d S) := ih _ (by omega) _ rfl
      have two (l : I) : p (insert l (insert d S)) = q (insert l (insert d S)) := by
        have := Finset.card_insert_le l (insert d S)
        exact ih _ (by omega) _ rfl
      have x := sp S i j k d good.1 fresh ed
      have y := sq S i j k d good.1 fresh ed
      unfold D
      linarith only [x,y,one,two i,two j,two k]
    rw [e]
    exact sub_eq_zero.mp (rigidity g D (top g S) pos lo bt step a b c v)

open FieldTheory.Vacuum.WeylBasis Equilibrium.Heat

/-- A gap in units of temperature. -/
def scaled (β : ℝ) (i : Mode) := β * gap i

/-- The product of the individual Fermi–Dirac occupations. -/
def joint (β : ℝ) (S : Finset Mode) : ℝ := ∏ i ∈ S, fermi β i

/-- The Weyl gaps give a common positive lower bound at positive inverse temperature. -/
theorem scaledLower (β : ℝ) (hb : 0 < β) (i : Mode) : β ≤ scaled β i := by
  obtain ⟨n,h,_⟩ := Physics.Frequency.levels i
  have h1 : 1 ≤ gap i := by unfold gap; rw [h]; linarith [(Nat.cast_nonneg (α:=ℝ) n)]
  exact le_mul_of_one_le_right hb.le h1

/-- The sum of three gaps is realized on layer i + j + k + 3. -/
theorem realized (β : ℝ) (a b c : Mode) :
    ∃ d, scaled β d = scaled β a + scaled β b + scaled β c := by
  obtain ⟨i,hi,_⟩ := Physics.Frequency.levels a
  obtain ⟨j,hj,_⟩ := Physics.Frequency.levels b
  obtain ⟨k,hk,_⟩ := Physics.Frequency.levels c
  obtain ⟨d,hd⟩ := Physics.Frequency.attained (i+j+k+3)
  refine ⟨d,?_⟩
  simp only [scaled,gap,hi,hj,hk,hd,abs_neg,abs_of_pos (show 0 < ((i+j+k+3:ℕ):ℝ)+3/2 by positivity)]
  push_cast
  ring

/-- A single Fermi–Dirac occupation is bounded by its Boltzmann weight. -/
theorem fermi_bound (β : ℝ) (i : Mode) : fermi β i ≤ Real.exp (-scaled β i) := by
  rw [odds_eq]
  change odds β i / (1+odds β i) ≤ odds β i
  exact div_le_self (odds_pos _ _).le (by linarith [odds_pos β i])

private theorem product_decay (β : ℝ) : decay (scaled β) (joint β) := by
  intro S i hi
  unfold joint
  refine ⟨Finset.prod_nonneg fun j _ => (fermi_pos _ _).le,?_⟩
  rw [← Finset.prod_erase_mul _ _ hi]
  refine (mul_le_of_le_one_left (fermi_pos β i).le ?_).trans (fermi_bound β i)
  refine Finset.prod_le_one₀ (fun j _ => (fermi_pos β j).le) (fun j _ => ?_)
  unfold fermi
  exact div_le_self zero_le_one (by have := Real.exp_pos (β * gap j); linarith)

private theorem attachment {β : ℝ} {a b c d : Mode} (t : scaled β d = scaled β a + scaled β b + scaled β c) :
    fermi β a * fermi β b * fermi β c * (1-fermi β d) =
      fermi β d * (1-fermi β a) * (1-fermi β b) * (1-fermi β c) := by
  have m : odds β d = odds β a * odds β b * odds β c := by
    unfold scaled at t
    rw [odds, t, neg_add, neg_add,Real.exp_add,Real.exp_add]; rfl
  have aux (i : Mode) : fermi β i = odds β i * (1-fermi β i) := by
    have e := odds_eq β i
    have v := (eq_div_iff (show 1+odds β i ≠ 0 by linarith [odds_pos β i])).mp e
    linarith
  calc
    _ = odds β a * (1-fermi β a) * (odds β b * (1-fermi β b)) * (odds β c * (1-fermi β c)) * (1-fermi β d) := by
      rw [←aux a,←aux b,←aux c]
    _ = odds β d * (1-fermi β d) * (1-fermi β a) * (1-fermi β b) * (1-fermi β c) := by rw [m]; ring
    _ = _ := by rw [←aux d]

private theorem product_swap (β : ℝ) : swapRule (scaled β) (joint β) := by
  intro S a b c d f n t
  obtain ⟨as',bs,cs,ab,ac,bc⟩ := f
  simp only [add3,Finset.mem_insert,not_or] at n
  obtain ⟨da,db,dc,ds⟩ := n
  simp [joint, add3, Finset.prod_insert, as',bs,cs,ds,ab,ac,bc,da,db,dc,Ne.symm da,Ne.symm db,Ne.symm dc]
  linear_combination (∏ i ∈ S, fermi β i) * attachment t

/-- The product moments are forced by the resonance identity, the elementary monotonicity
for intersections and the moments of at most two modes. -/
theorem pair_to_all {β : ℝ} (hb : 0 < β) (p : Finset Mode → ℝ)
    (m : ∀ S : Finset Mode, ∀ i ∈ S, 0 ≤ p S ∧ p S ≤ p {i})
    (r : swapRule (scaled β) p)
    (small : ∀ s : Finset Mode, s.card ≤ 2 → p s = joint β s) : p = joint β := by
  refine sameMoments hb (scaledLower β hb) (realized β) p (joint β) ?_
    (product_decay β) r (product_swap β) small
  intro S i hi
  obtain ⟨n,l⟩ := m S i hi
  rw [small {i} (by simp),joint,Finset.prod_singleton] at l
  exact ⟨n,l.trans (fermi_bound β i)⟩

end
end Physics.ResonantMoments
