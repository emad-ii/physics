module

public import Physics.Cascade.EightModes

@[expose] public section

namespace Physics.EightCircle
noncomputable section
open Physics.EightCurrent Matrix
open Complex (I)
set_option maxHeartbeats 1000000

/-- A common two-by-two operation on the two triplets and a scalar on the constants. -/
def blocks (A : Gauge.Two) (b : ℂ) : Eight :=
  !![A 0 0,0,0,0,0,A 0 1,0,0;
     0,A 0 0,0,0,0,0,A 0 1,0;
     0,0,A 0 0,0,0,0,0,A 0 1;
     0,0,0,b,0,0,0,0;
     0,0,0,0,b,0,0,0;
     A 1 0,0,0,0,0,A 1 1,0,0;
     0,A 1 0,0,0,0,0,A 1 1,0;
     0,0,A 1 0,0,0,0,0,A 1 1]

def trim (X : Eight) : Eight :=
  !![X 0 0,0,0,0,0,X 0 5,0,0;
     0,X 1 1,0,0,0,0,X 1 6,0;
     0,0,X 2 2,0,0,0,0,X 2 7;
     0,0,0,X 3 3,X 3 4,0,0,0;
     0,0,0,X 4 3,X 4 4,0,0,0;
     X 5 0,0,0,0,0,X 5 5,0,0;
     0,X 6 1,0,0,0,0,X 6 6,0;
     0,0,X 7 2,0,0,0,0,X 7 7]

private theorem central (X : Eight) (h : ∀ D, Commute X (K D)) :
    X = blocks !![X 0 0,X 0 5;X 5 0,X 5 5] (X 3 3) := by
  let v : Fin 8 → ℂ := ![0,1,2,-3,-3,0,1,2]
  have first : X = trim X := by
    have d : K !![0,0,0;0,1,0;0,0,2] = diagonal v := by
      ext i j
      fin_cases i <;> fin_cases j <;> first | rfl |
        norm_num [K,low,Matrix.trace,Fin.sum_univ_succ,v,Matrix.diagonal]
    have z (i j : Fin 8) (e : v j ≠ v i) : X i j = 0 := by
      have c := (h !![0,0,0;0,1,0;0,0,2]).eq
      rw [d] at c
      have t := congrFun (congrFun c i) j
      rw [Matrix.mul_diagonal,Matrix.diagonal_mul,mul_comm (v i)] at t
      exact (mul_eq_zero.mp (show X i j * (v j-v i) = 0 by rw [mul_sub,t,sub_self])).resolve_right
        (sub_ne_zero.mpr e)
    ext i j
    fin_cases i <;> fin_cases j <;> first | rfl | exact z _ _ (by norm_num [v])
  have atEntry (D : Three) (i j : Fin 8) : (trim X * K D) i j = (K D * trim X) i j := by
    rw [← first,(h D).eq]
  have c := atEntry !![1,1,1;1,1,1;1,1,1]
  have u := atEntry !![0,-I,0;0,0,0;1,0,0]
  have l := atEntry !![0,-I,0;0,0,0;-1,0,0]
  have a1 := c 1 0
  have a2 := c 2 0
  have b1 := c 1 5
  have b2 := c 2 5
  have c1 := c 6 0
  have c2 := c 7 0
  have d1 := c 6 5
  have d2 := c 7 5
  have e := l 3 3
  have f := u 3 3
  have g := u 3 4
  norm_num [Matrix.mul_apply,Fin.sum_univ_succ,K,low,trim,Matrix.trace,Complex.I_mul_I]
    at a1 a2 b1 b2 c1 c2 d1 d2 e f g
  have e' : X 3 4 = 0 := e
  have f' : X 4 3 = 0 := f
  have g' : X 4 4 = X 3 3 := by linear_combination -g/2
  calc
    _ = trim X := first
    _ = _ := by simp only [trim,blocks,a1,a2,b1,b2,c1,c2,d1,d2,e',f',g']; rfl

def pos : (Fin 3 ⊕ Fin 3) ⊕ Fin 2 → Fin 8
  | .inl (.inl i) => i.castAdd 5
  | .inl (.inr i) => i.natAdd 5
  | .inr i => (i.natAdd 3).castAdd 3

def idx := Equiv.ofBijective pos (by
  unfold Function.Bijective Function.Injective Function.Surjective
  decide +kernel)

def flat (n : ℕ) (a : ℂ) : Matrix (Fin n) (Fin n) ℂ := diagonal fun _ => a

private theorem flat_eq (n : ℕ) (a : ℂ) : flat n a = a • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  ext i j
  simp [flat,Matrix.diagonal_apply,Matrix.one_apply]

private theorem shape (A : Gauge.Two) (b : ℂ) :
    (blocks A b).submatrix idx idx =
      fromBlocks (fromBlocks (flat 3 (A 0 0)) (flat 3 (A 0 1))
                    (flat 3 (A 1 0)) (flat 3 (A 1 1))) 0 0 (flat 2 b) := by
  ext i j
  rcases i with (i|i)|i <;> rcases j with (j|j)|j <;>
    fin_cases i <;> fin_cases j <;> rfl

private theorem form (D : Three) :
    (K D).submatrix idx idx = fromBlocks (fromBlocks D 0 0 D) 0 0 (low D) := by
  ext i j
  rcases i with (i|i)|i <;> rcases j with (j|j)|j <;>
    fin_cases i <;> fin_cases j <;> rfl

private theorem commutant (X : Eight) :
    (∀ D, Commute X (K D)) ↔ ∃ A b, X = blocks A b := by
  refine ⟨fun h => ⟨_,_,central X h⟩,?_⟩
  rintro ⟨A,b,rfl⟩ D
  let e := Matrix.reindexRingEquiv ℂ idx.symm
  rw [Commute,SemiconjBy]
  apply e.injective
  rw [map_mul,map_mul]
  change (blocks A b).submatrix idx idx * (K D).submatrix idx idx =
    (K D).submatrix idx idx * (blocks A b).submatrix idx idx
  rw [form,shape]
  simp [flat_eq,Matrix.fromBlocks_multiply,Matrix.mul_smul]
/-- Special unitaries on the five modes that fix the three pointwise and, by conjugation, preserve
the space of matrices hidden from the currents. -/
def Preserves (G : Eight) : Prop :=
  Gᴴ*G = 1 ∧ G.det = 1 ∧ (∀ a : Fin 8, ∀ f : Fin 3, G a (f.natAdd 5) = (1:Eight) a (f.natAdd 5)) ∧
    ∀ D, ∃ E, G * K D * Gᴴ = K E

def turn (q : Fin 5 → ℤ) (z : ℂ) : Eight :=
  diagonal ![z ^ q 0,z ^ q 1,z ^ q 2,z ^ q 3,z ^ q 4,1,1,1]

def scales (a b : ℂ) : Eight := diagonal ![a,a,a,b,b,1,1,1]

private theorem unpack (a b : ℂ) : blocks !![a,0;0,1] b = scales a b := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem fixed (G : Eight) (h : Preserves G) :
    ∃ a b : ℂ, star a * a = 1 ∧ star b * b = 1 ∧ a^3*b^2 = 1 ∧ G = scales a b := by
  obtain ⟨u,d,s,n⟩ := h
  have comm (D) : Commute G (K D) := by
    obtain ⟨E,e⟩ := n D
    have t := congrArg (· * G) e
    simp only [Matrix.mul_assoc,u,mul_one] at t
    have w : E = D := by
      have a (r : Fin 8) : G r 5 = (1:Eight) r 5 := s r 0
      have b (r : Fin 8) : G r 6 = (1:Eight) r 6 := s r 1
      have c (r : Fin 8) : G r 7 = (1:Eight) r 7 := s r 2
      ext i j
      have e' := congrFun (congrFun t (i.natAdd 5)) (j.natAdd 5)
      fin_cases i <;> fin_cases j <;>
        simpa [K,Matrix.mul_apply,Fin.sum_univ_succ,Fin.natAdd,a,b,c,Matrix.one_apply] using e'.symm
    rw [w] at t
    exact t
  obtain ⟨A,b,rfl⟩ := (commutant G).mp comm
  have r : A 0 1 = 0 := s 0 0
  have v : A 1 1 = 1 := s 5 0
  have u' := congrFun (congrFun u 5) 0
  have x := congrFun (congrFun u 0) 0
  have y := congrFun (congrFun u 3) 3
  simp [Matrix.mul_apply,Fin.sum_univ_succ,blocks,r,v] at u'
  simp [Matrix.mul_apply,Fin.sum_univ_succ,blocks,u'] at x y
  have t : blocks A b = scales (A 0 0) b := by
    rw [← unpack]
    have t : A = !![A 0 0,0;0,1] := by
      ext i j
      fin_cases i <;> fin_cases j <;> first | rfl | assumption
    exact congrArg (fun x => blocks x b) t
  rw [t,scales,Matrix.det_diagonal,Fin.prod_univ_succ] at d
  refine ⟨_,_,x,y,?_,t⟩
  simpa [Fin.prod_univ_succ,pow_succ,mul_assoc] using d

private theorem sufficient (a b : ℂ) (ha : star a * a = 1)
    (hb : star b * b = 1) (d : a^3*b^2 = 1) : Preserves (scales a b) := by
  have u : (scales a b)ᴴ * scales a b = 1 := by
    rw [scales,Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal,
      ← Matrix.diagonal_one,Matrix.diagonal_injective.eq_iff]
    funext i
    fin_cases i <;> simp <;> assumption
  refine ⟨u,?_,?_,?_⟩
  · rw [scales,Matrix.det_diagonal]
    simpa [Fin.prod_univ_succ,pow_succ,mul_assoc] using d
  · intro i f
    rw [scales,Matrix.diagonal_apply,Matrix.one_apply]
    split
    · next e => subst i; fin_cases f <;> rfl
    · rfl
  · intro D
    have c := (commutant (scales a b)).mpr ⟨_,_,(unpack a b).symm⟩
    exact ⟨D,by rw [(c D).eq,Matrix.mul_assoc,mul_eq_one_comm.mp u,mul_one]⟩

private theorem hyper (z : ℂ) :
    turn Gauge.hypercharge z = scales (z^2)⁻¹ (z^3) := by
  norm_num [turn,Gauge.hypercharge,scales]

private theorem circle (G : Eight) :
    Preserves G ↔ ∃ z : ℂ, star z*z = 1 ∧ G = turn Gauge.hypercharge z := by
  constructor
  · intro h
    obtain ⟨a,b,u,v,d,rfl⟩ := fixed G h
    have e : a = ((a*b)^2)⁻¹ := eq_inv_of_mul_eq_one_left (by linear_combination d)
    have f : b = (a*b)^3 := by linear_combination -b*d
    refine ⟨a*b,by rw [star_mul,← mul_assoc,mul_assoc (star b),u,mul_one,v],?_⟩
    rw [hyper,← e,← f]
  · rintro ⟨z,h,rfl⟩
    rw [hyper]
    have ne : z ≠ 0 := by intro e; simp [e] at h
    apply sufficient
    · rw [star_inv₀,star_pow,← mul_inv,← mul_pow,h,one_pow,inv_one]
    · rw [star_pow,← mul_pow,h,one_pow]
    · field_simp

def circleOf (q : Fin 5 → ℤ) : Set Eight :=
  {G | ∃ z : ℂ, star z*z = 1 ∧ G = turn q z}

private theorem crossing (z w : ℂ) :
    turn Gauge.hypercharge z = turn Gauge.charge w ↔ z^3 = 1 ∧ w = z^2 := by
  rw [hyper,scales,turn,Matrix.diagonal_injective.eq_iff]
  constructor
  · intro h
    exact ⟨congrFun h 4,by simpa [Gauge.charge] using (congrFun h 0).symm⟩
  · rintro ⟨h,rfl⟩
    funext i
    fin_cases i <;> norm_num [Gauge.charge,h,show (z^2)^3 = 1 by rw [← pow_mul,mul_comm, pow_mul,h,one_pow]]

private theorem three :
    (circleOf Gauge.hypercharge ∩ circleOf Gauge.charge).ncard = 3 := by
  let R := {w : ℂ | w^3 = 1}
  have both : circleOf Gauge.hypercharge ∩ circleOf Gauge.charge = turn Gauge.charge '' R := by
    ext G
    constructor
    · rintro ⟨⟨z,_,rfl⟩,w,_,e⟩
      obtain ⟨h,rfl⟩ := (crossing z w).mp e
      exact ⟨z^2,by change (z^2)^3 = 1; rw [← pow_mul,mul_comm,pow_mul,h,one_pow],e.symm⟩
    · rintro ⟨w,h,rfl⟩
      change w^3 = 1 at h
      have u : star w*w = 1 := by
        have e : ‖w‖ = 1 := (pow_left_inj₀ (norm_nonneg _) zero_le_one (by decide : 3 ≠ 0)).mp
          (by rw [← norm_pow,h,norm_one,one_pow])
        rw [Complex.star_def,mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,e]
        norm_num
      refine ⟨⟨w^2,by rw [star_pow,← mul_pow,u,one_pow],?_⟩,w,u,rfl⟩
      exact ((crossing _ _).mpr ⟨by rw [← pow_mul,mul_comm,pow_mul,h,one_pow],
        by rw [← pow_mul,show 2*2=3+1 by decide,pow_succ,h,one_mul]⟩).symm
  have inj : Function.Injective (turn Gauge.charge) := by
    intro x y h
    rw [turn,turn,Matrix.diagonal_injective.eq_iff] at h
    simpa [Gauge.charge] using congrFun h 0
  rw [both,Set.ncard_image_of_injective _ inj,Set.ncard_eq_three]
  let w := Grade.omega3
  obtain ⟨h,n⟩ : w^3 = 1 ∧ w ≠ 1 := Physics.Grade.facts.root
  have q : w^2 + w + 1 = 0 := by
    apply (mul_eq_zero.mp (show (w-1)*(w^2+w+1) = 0 by linear_combination h)).resolve_left
    exact sub_ne_zero.mpr n
  refine ⟨1,w,w^2,n.symm,?_,?_,?_⟩
  · intro e
    apply n
    rw [pow_succ,← e,one_mul] at h
    exact h
  · intro e
    apply n
    have z : w ≠ 0 := by intro r; simp [r] at h
    exact mul_left_cancel₀ z (by rw [← sq,← e,mul_one])
  · ext z
    change z^3 = 1 ↔ _
    rw [← sub_eq_zero,show z^3-1=(z-1)*(z-w)*(z-w^2) by
      linear_combination (z-1)*z*q - (z-1)*h]
    simp [mul_eq_zero,sub_eq_zero,or_assoc]

structure Facts : Prop where
  commutant : ∀ X : Eight, (∀ D, Commute X (K D)) ↔ ∃ A b, X = blocks A b
  normalizer : ∀ G, Preserves G ↔ G ∈ circleOf Gauge.hypercharge
  intersection : ∀ z w, turn Gauge.hypercharge z = turn Gauge.charge w ↔ z^3=1 ∧ w=z^2
  order : (circleOf Gauge.hypercharge ∩ circleOf Gauge.charge).ncard = 3

theorem facts : Facts := ⟨commutant,circle,crossing,three⟩

end
end Physics.EightCircle
