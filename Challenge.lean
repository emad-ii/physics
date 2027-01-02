module

public import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Complex.Hadamard
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Data.Matrix.Mul
public import Mathlib.GroupTheory.Perm.Option
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity

@[expose] public section





noncomputable section
namespace Palomar
universe u v
variable {L : Type u} {G : Type v}
structure Consequence (L : Type u) (G : Type v) where
  consistent : G → Prop
  valid : G → L → Prop

def Consequence.CI (S : Consequence L G) (x : G × L) := S.consistent x.1 ∧ S.valid x.1 x.2
def Consequence.MU (S : Consequence L G) := ∃ x, S.CI x

def patterns (S : Consequence L G) (n : ℕ) : Finset (Fin n → Bool) := by
  classical
  exact Finset.univ.filter fun f => ∃ (g : G) (c : L) (T : Fin n → G → L → Prop),
    (∀ i a b, T i a b → S.CI (a,b)) ∧ (∀ i, f i = true ↔ T i g c)

abbrev M (d : ℕ) := Matrix (Fin (d+3)) (Fin (d+3)) ℝ
section
open scoped Matrix
variable {d : ℕ}
local notation "I" => Fin (d+3)
local notation "V" => (I → ℝ)
def label (i : I) : V := fun j => if j = i then 1 else 0
def score (A : Finset (I → Bool)) (z : V) (i : I) : ℝ :=
  let s (f : I → Bool) (j : I) : ℝ := if f j then 1 else -1
  (∑ f ∈ A, ((∑ j, z j * s f j) - s f i)^2) / (A.card : ℝ)
def matchesScores (A : Finset (I → Bool)) (p : M d × M d) : Prop :=
  let q (x : V) := score A (fun i => x i + 1 / ((d+3 : ℕ) : ℝ))
  (∃ B : V → V → ℝ, ((∀ x y, B x y = B y x) ∧ (∀ x y z, B (x+y) z = B x z + B y z) ∧
    (∀ z i, B (z - label i) (z - label i) = score A z i)) ∧
    ∀ i j, p.1 i j = B (label i) (label j)) ∧
  ∀ x y, (∃ z, q z = q x ∧ z = y) ↔ y = x ∨ y = p.2 *ᵥ x
end
end Palomar
end


noncomputable section
namespace Palomar
open MeasureTheory Filter
open scoped Topology ComplexOrder lp
abbrev Ix := Fin 5
abbrev Vec := Ix → ℝ
abbrev Mat := Matrix Ix Ix ℝ
abbrev Cal := {h : ℝ // 0 < h}
abbrev Planes := Fin 4 → Fin 4 → Mat
abbrev Space := EuclideanSpace ℝ Ix
abbrev Field := Lp ℂ 2 ((volume : Measure Space).toSphere)
abbrev Cov := Field →L[ℂ] Field
abbrev Point (n : ℕ) := Fin (n+1) → ℝ
abbrev Frame (n : ℕ) := Point n → (Point n ≃L[ℝ] Point n)
abbrev Connection (n : ℕ) := Point n → Fin (n+1) → Fin (n+1) → Fin (n+1) → ℝ

structure Patch (n : ℕ) where
  E : Frame n
  Γ : Connection n
  U : Set (Point n)
abbrev Spacetime := Σ n, Patch n
structure Geometry where
  coefficient : ℝ
  planes : Planes
  patch : Spacetime
namespace Spin
open MvPolynomial
abbrev E := EuclideanSpace ℝ (Fin 4)
abbrev Sphere := Metric.sphere (0 : E) 1
abbrev μ : Measure Sphere := (volume : Measure E).toSphere
abbrev Pol := MvPolynomial (Fin 4) ℂ
def coord (j : Fin 4) : C(Sphere, ℂ) :=
  ⟨fun x => (x.val j : ℂ), Complex.continuous_ofReal.comp
    ((continuous_apply j).comp ((EuclideanSpace.equiv (Fin 4) ℝ).continuous.comp
      continuous_subtype_val))⟩
def ev : Pol →ₗ[ℂ] Lp ℂ 2 μ :=
  (ContinuousMap.toLp 2 μ ℂ).toLinearMap.comp (MvPolynomial.aeval coord).toLinearMap
abbrev Scalar := ev.range
abbrev Spinor := WithLp 2 (Scalar × Scalar)
abbrev FullSpinor := WithLp 2 (Lp ℂ 2 μ × Lp ℂ 2 μ)
abbrev unpack := WithLp.prodContinuousLinearEquiv 2 ℂ Scalar Scalar
def embed (x : Spinor) : FullSpinor :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ (Lp ℂ 2 μ) (Lp ℂ 2 μ)).symm
    ((unpack x).1.val, (unpack x).2.val)

def axisTable (k : Fin 3) (x : Point 3) : Point 3 :=
  ![![-x 1,x 0,x 3,-x 2], ![-x 2,-x 3,x 0,x 1], ![-x 3,x 2,-x 1,x 0]] k
def rotate (k : Fin 3) (p : Pol) : Pol :=
  ∑ i, ∑ j, (axisTable k (Pi.single j 1) i : ℂ) • (X j * pderiv i p)
def axisD (k : Fin 3) : Scalar →ₗ[ℂ] Scalar :=
  Classical.epsilon fun D => ∀ p, D (ev.rangeRestrict p) = ev.rangeRestrict (rotate k p)
def deriv (k : Fin 3) (x : Spinor) : Spinor :=
  unpack.symm (axisD k (unpack x).1, axisD k (unpack x).2)
abbrev W := Matrix (Fin 2) (Fin 2) ℂ
def pauli (M : W) (x : Spinor) : Spinor :=
  let (p,q) := unpack x
  unpack.symm (M 0 0 • p + M 0 1 • q, M 1 0 • p + M 1 1 • q)
def clifford (k : Fin 3) : W :=
  ![!![Complex.I,0;0,-Complex.I], !![0,1;-1,0], !![0,Complex.I;Complex.I,0]] k
def firstOrder (x : Spinor) : Spinor :=
  let op := fun k => pauli (clifford k) (deriv k x)
  op 0 + op 1 + op 2
def dirac (x : Spinor) := firstOrder x - (3/2 : ℂ) • x

def eps (i j k : Fin 3) : ℤ :=
  if (i,j,k) = (0,1,2) ∨ (i,j,k) = (1,2,0) ∨ (i,j,k) = (2,0,1) then 1
  else if (i,j,k) = (0,2,1) ∨ (i,j,k) = (1,0,2) ∨ (i,j,k) = (2,1,0) then -1
  else 0
abbrev C := Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ
abbrev Tetrad := Unit ⊕ Fin 3
def spatialBlock (i : Fin 3) : W := Complex.I • clifford i
def gUp : Tetrad → C :=
  Sum.elim (fun _ => Matrix.fromBlocks 0 (-1) 1 0)
    (fun i => Matrix.fromBlocks 0 (spatialBlock i) (spatialBlock i) 0)
def loweredBracket (ρ v : ℂ) : Tetrad → Tetrad → Tetrad → ℂ
  | .inl _, .inr i, .inr j => if i=j then -v else 0
  | .inr i, .inl _, .inr j => if i=j then v else 0
  | .inr i, .inr j, .inr k => 2*ρ*(eps i j k : ℂ)
  | _, _, _ => 0
def leftLift (ρ v : ℂ) (a : Tetrad) : W :=
  let B := loweredBracket ρ v
  (-1/8 : ℂ) • ∑ b, ∑ c, (B a b c - B b c a + B c a b) • (gUp b * gUp c).toBlocks₁₁
def cauchy (ρ v : ℂ) (ψ Ψ : Spinor) : Spinor :=
  ρ • (Ψ + Complex.I • firstOrder ψ) +
    pauli (∑ i, spatialBlock i * leftLift ρ v (.inr i)) ψ
end Spin
abbrev Spinor := Spin.Spinor
abbrev FullSpinor := Spin.FullSpinor
abbrev strip := Set.Ioo (-(Real.pi/2)) (Real.pi/2)
abbrev Velocity := strip → Spinor → Spinor
abbrev Curve := ℝ → Spinor
def normal (H : ℝ) (u : Curve) : Prop :=
  let w := fun t => (1 / (1 * Real.cos t)) ^ (-3/2 : ℝ)
  ∀ t : strip, ∃ du dv : Spinor,
    HasDerivAt u du t.val ∧ HasDerivAt (fun s => w s • u s) dv t.val ∧
    Spin.cauchy (H * Real.cos t.val : ℝ) (H * Real.sin t.val : ℝ)
      (w t.val • u t.val) dv = 0
def fits (P : Curve → Prop) (F : Velocity) : Prop :=
  ∀ u, P u → ∀ t : strip, HasDerivAt u (F t (u t.val)) t.val
namespace Spin
def piece (n : ℕ) : Submodule ℂ Spinor :=
  let P := ((MvPolynomial.restrictTotalDegree (Fin 4) ℂ n).map ev).comap ev.range.subtype
  (P.prod P).comap unpack.toLinearEquiv.toLinearMap
def layer : ℕ → Submodule ℂ Spinor
  | 0 => piece 0
  | n+1 => piece (n+1) ⊓ (piece n)ᗮ
abbrev Mode := Σ n : ℕ, Fin (Module.finrank ℂ (layer n))
def slot (k : Mode) : ℕ := Encodable.encode k
end Spin


abbrev Occupation := ℓ²(Finset ℕ, ℂ)
abbrev Operators := Occupation →L[ℂ] Occupation
def ladder (i : ℕ) (b : Bool) (T : Operators) : Prop :=
  ∀ (x : Occupation) (s : Finset ℕ),
    T x s = (if decide (i ∈ s) = b then (-1 : ℂ) ^ (s.filter (· < i)).card else 0) *
      x (if i ∈ s then s.erase i else insert i s)
def fieldAlgebra : StarSubalgebra ℂ Operators :=
  (StarAlgebra.adjoin ℂ {T | ∃ k b, ladder (Spin.slot k) b T}).topologicalClosure

def readsLayer {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (X : Submodule ℂ E) (D : E → E) (encode : Fin (Module.finrank ℂ X) → ℕ)
    (read : E → Operators) : Prop :=
  ∃ (fd : FiniteDimensional ℂ X) (R : X →ₗ[ℂ] X) (sym : R.IsSymmetric),
    (∀ x, (R x).val = D x.val) ∧
    ∀ i : Fin (Module.finrank ℂ X),
      letI := fd
      ladder (encode i) (!decide (0 < sym.eigenvalues rfl i))
        (read (sym.eigenvectorBasis rfl i).val)
def fieldGraph (Φ : FullSpinor →L[ℂ] Operators) : Prop :=
  ∀ n, readsLayer (Spin.layer n) Spin.dirac (fun i => Spin.slot ⟨n,i⟩)
    (fun x => Φ (Spin.embed x))
def field (u : FullSpinor) : ↥fieldAlgebra :=
  Classical.epsilon fun T => ∃ Φ, fieldGraph Φ ∧ T.val = Φ u
open Complex.HadamardThreeLines
abbrev Temp := Set.Ioi (0 : ℝ)
abbrev Algebra := StarSubalgebra ℂ Operators
abbrev StateFor (A : Algebra) := ↥A →ₚ[ℂ] ℂ
abbrev FlowFor (A : Algebra) := ℝ → (↥A ≃⋆ₐ[ℂ] ↥A)
def edge (a t : ℝ) : ℂ := (a : ℂ) - (t : ℂ) * Complex.I
def KMS {A : Algebra} (α : FlowFor A) (b : ℝ) (φ : StateFor A) : Prop :=
  φ 1 = 1 ∧ ∀ x y : ↥A, ∃ f : ℂ → ℂ,
    (ContinuousOn f (verticalClosedStrip 0 b) ∧
     DifferentiableOn ℂ f (verticalStrip 0 b) ∧
     ∃ M : ℝ, ∀ z ∈ verticalClosedStrip 0 b, ‖f z‖ ≤ M) ∧
    (∀ t, f (edge 0 t) = φ (x * α t y)) ∧ (∀ t, f (edge b t) = φ (α t y * x))
structure ProfileFor (A : Algebra) where
  flow : FlowFor A
  family : Temp → StateFor A
def ExtendsFor (A : Algebra) (F : FullSpinor → ↥A)
    (v : Velocity) (φ : StateFor A) (p : ProfileFor A) : Prop :=
  (∀ (x : Spinor) (ν : ℝ), (∀ t, v t x = (-Complex.I) • ((ν : ℂ) • x)) →
    ∀ s, p.flow s (F (Spin.embed x)) =
      Complex.exp ((↑(-(s * ν)) : ℂ) * Complex.I) • F (Spin.embed x)) ∧
    (∀ b, KMS p.flow b.val (p.family b)) ∧
    ∀ x, Tendsto (fun b => p.family b x) atTop (𝓝 (φ x))
abbrev ReportFor (A : Algebra) := Velocity × StateFor A × (FullSpinor → ℂ)
structure LawFor (A : Algebra) where
  labels : ℕ
  pair : Mat × Mat
  scalars : Set Cov
  coefficient : ℝ
  planes : Planes
  patches : Set Spacetime
  report : ReportFor A
def LawFor.covers {A : Algebra} (s : LawFor A) (n : ℕ) (p : Mat × Mat)
    (C : Cov) (g : Geometry) (r : ReportFor A) : Prop :=
  n = s.labels ∧ p = s.pair ∧ C ∈ s.scalars ∧ g.coefficient = s.coefficient ∧
    g.planes = s.planes ∧ g.patch ∈ s.patches ∧ r = s.report
abbrev CandidateFor (A : Algebra) := (Cal → LawFor A) × (Cal → ProfileFor A)
abbrev Candidate := CandidateFor fieldAlgebra
end Palomar
end


namespace Palomar
noncomputable section
open scoped Matrix ContDiff

namespace Cartan
variable {n : ℕ}

abbrev Tensor (n : ℕ) := Fin (n+1) → Fin (n+1) → Fin (n+1) → Fin (n+1) → ℝ
abbrev Torsion (n : ℕ) := Fin (n+1) → Fin (n+1) → Fin (n+1) → ℝ
def sign (i : Fin (n+1)) : ℝ := if i = 0 then -1 else 1
def metric (i j : Fin (n+1)) : ℝ := if i = j then sign i else 0

def axis (E : Frame n) (i : Fin (n+1)) (x : Point n) : Point n := E x (Pi.single i 1)
def along (E : Frame n) (i : Fin (n+1)) (f : Point n → ℝ) (x : Point n) : ℝ :=
  fderiv ℝ f x (axis E i x)
def bracket (E : Frame n) (x : Point n) (i j a : Fin (n+1)) : ℝ :=
  sign a * ((E x).symm (fderiv ℝ (axis E j) x (axis E i x) -
    fderiv ℝ (axis E i) x (axis E j x))) a
def torsion (E : Frame n) (Γ : Connection n) (x : Point n) : Torsion n := fun a i j =>
  sign a * (Γ x i j a - Γ x j i a - bracket E x i j a)
def curvature (E : Frame n) (Γ : Connection n) (x : Point n) : Tensor n := fun a b i j =>
  along E i (fun y => Γ y j b a) x - along E j (fun y => Γ y i b a) x +
    ∑ k, sign k * (Γ x j b k * Γ x i k a - Γ x i b k * Γ x j k a -
      bracket E x i j k * Γ x k b a)
def regular (v : Patch n) : Prop :=
  IsOpen v.U ∧ v.U.Nonempty ∧ (∀ x ∈ v.U, ∀ i j k, v.Γ x i j k = -v.Γ x i k j) ∧
  (∀ x ∈ v.U, ∀ i, ContDiffAt ℝ 2 (axis v.E i) x) ∧
  (∀ x ∈ v.U, DifferentiableAt ℝ (fun y => (v.E y).symm.toContinuousLinearMap) x)

structure Input (I U V : Type) where
  one : I → U
  two : I → I → V
abbrev Joint (n : ℕ) := Fin (n+1) ⊕ (Fin (n+1) × Fin (n+1)) → ℝ
abbrev Data (n : ℕ) := Input (Fin n) (Point n) (Joint n)
abbrev Biv (n : ℕ) := Fin (n+1) → Fin (n+1) → Data n → ℝ
abbrev VecRow (n : ℕ) := Fin (n+1) → Data n → ℝ
abbrev Carrier (n : ℕ) := Option (Fin n) → ℝ
def pullback (d : Input (Option (Fin n)) (Point n) (Joint n)) (x : Fin n → Carrier n) : Data n :=
  ⟨fun i => ∑ j, x i j • d.one j,
   fun i j => ∑ a, ∑ b, (x i a * x j b) • d.two a b⟩
def natural (F : Data n → ℝ) : Prop :=
  ∀ d : Input (Option (Fin n)) (Point n) (Joint n), (∀ i, d.two i i = 0) →
    (∀ i j, d.two i j = -d.two j i) →
    ∃ A : Carrier n [⋀^(Fin n)]→ₗ[ℝ] ℝ, ∀ x, F (pullback d x) = A x

def proper (M : Fin (n+1) → Fin (n+1) → ℝ) : Prop :=
  (Matrix.of M).det = 1 ∧ 0 < M 0 0 ∧
    ∀ i j, (∑ p, sign p * M p i * M p j) = metric i j
def move (M : Fin (n+1) → Fin (n+1) → ℝ) (d : Data n) : Data n :=
  ⟨fun k a => ∑ i, M a i * d.one k i,
   fun k l => Sum.elim (fun a => ∑ i, M a i * d.two k l (.inl i))
     (fun a => ∑ i, ∑ j, (M a.1 i * M a.2 j) * d.two k l (.inr (i,j)))⟩
def sample (T : Torsion n) (R : Tensor n) (e : Fin n → Fin (n+1)) : Data n :=
  ⟨fun k => Pi.single (e k) 1, fun p q => Sum.elim (fun c => T c (e p) (e q))
    (fun b => sign b.1 * sign b.2 * R b.1 b.2 (e p) (e q))⟩
def reference (H : ℝ) : Tensor n := fun a b i j =>
  H^2 * (metric a i * metric b j - metric a j * metric b i)

structure Response (H : ℝ) (B : Biv n) (V : VecRow n) : Prop where
  bivector : ∀ a b, natural (B a b)
  vector : ∀ a, natural (V a)
  properB : ∀ M, proper M → ∀ d : Data n, (∀ i, d.two i i = 0) →
    (∀ i j, d.two i j = -d.two j i) → ∀ a : Fin 2 → Fin (n+1),
      (∑ b : Fin 2 → Fin (n+1), (∏ i, M (b i) (a i)) * B (b 0) (b 1) (move M d)) = B (a 0) (a 1) d
  properV : ∀ M, proper M → ∀ d a, (∑ b, M b a * V b (move M d)) = V a d
  detects : ∀ T : Torsion n, (∀ a i j, T a i j = -T a j i) →
    (∀ e a b, B a b (sample T 0 e) = B a b (sample 0 0 e)) → T = 0
  nonzero : ∃ R : Tensor n, (∀ a b i j, R a b i j = -R b a i j) ∧
    (∀ a b i j, R a b i j = -R a b j i) ∧
    (∀ a i j k, R a i j k + R a j k i + R a k i j = 0) ∧
    ∃ e a, V a (sample 0 R e) ≠ V a (sample 0 0 e)
  calibrated : ∀ e a, V a (sample 0 (reference H) e) = 0

def vacuum (B : Biv n) (V : VecRow n) (v : Patch n) : Prop :=
  ∀ x ∈ v.U, ∀ e,
    (∀ a b, B a b (sample (torsion v.E v.Γ x) (curvature v.E v.Γ x) e) = 0) ∧
      ∀ a, V a (sample (torsion v.E v.Γ x) (curvature v.E v.Γ x) e) = 0
def realized (H : ℝ) (n : ℕ) (A : Set {v : Patch n // regular v}) : Prop :=
  ∃ B V, Response H B V ∧ A = {v | vacuum B V v.val}
def accepts (H : ℝ) (v : Spacetime) : Prop :=
  (∃! A, realized H v.1 A) ∧ regular v.2 ∧ ∃ B V, Response H B V ∧ vacuum B V v.2

end Cartan

universe u v
variable {L : Type u} {G : Type v}

def starts (S : Consequence L G) (H : ℝ) (n : ℕ) (p : Mat × Mat) (v : Spacetime) :=
  ∃ d, n = d+3 ∧ v.1 = d+1 ∧ Cartan.accepts H v ∧ ∃ q : M d × M d,
    matchesScores (patterns S (d+3)) q ∧ HEq q p

namespace Scalar
open MeasureTheory
open scoped InnerProductSpace


abbrev Sphere := Metric.sphere (0 : Space) 1
def round : Measure Sphere := (volume : Measure Space).toSphere
def flip (x : Vec) (i : Ix) := if i = 0 then -x i else x i
def reflected (u v : Field) : Prop :=
  ∀ᵐ x ∂round, ∀ y : Sphere, (∀ i, y.val i = flip (fun j => x.val j) i) → v x = u y
def north (u : Field) : Prop := ∀ᵐ x ∂round, x.val 0 ≤ 0 → u x = 0
def positive (C : Cov) : Prop :=
  (∀ u v, north u → reflected u v → 0 ≤ (inner ℂ v (C u)).re) ∧
    ∃ u v, north u ∧ reflected u v ∧ (inner ℂ v (C u)).re ≠ 0

def angular (i j : Ix) (f : Space → ℂ) (x : Space) : ℂ :=
  fderiv ℝ f x ((EuclideanSpace.equiv Ix ℝ).symm fun a =>
    (if a = j then x i else 0) - (if a = i then x j else 0))
def laplace (f : Space → ℂ) (x : Space) : ℂ :=
  (-1/2 : ℂ) * ∑ i, ∑ j, angular i j (angular i j f) x
def iterate (f : Space → ℂ) : ℕ → Space → ℂ
  | 0 => f
  | j+1 => laplace (iterate f j)
def asField (f : C(Sphere, ℂ)) : Field :=
  ContinuousMap.toLp 2 (volume : Measure Space).toSphere ℂ f
def graph {n : ℕ} (c : Fin n → ℝ) : Set (Field × Field) :=
  {q | ∃ (f : Space → ℂ) (g : ℕ → C(Sphere, ℂ)), ContDiff ℝ ∞ f ∧
    (∀ j x, g j x = iterate f j x.val) ∧
    q = (asField (g 0), ∑ j : Fin n, (c j : ℂ) • asField (g j.val))}
def symbol {n : ℕ} (c : Fin n → ℝ) (x : ℝ) := ∑ j : Fin n, c j * x^j.val
def accepts (C : Cov) : Prop :=
  positive C ∧ ∃ (n : ℕ) (c : Fin n → ℝ),
    (∀ k : ℕ, 0 < symbol c ((k:ℝ) * ((k:ℝ) + (5:ℕ) - 2))) ∧
    ∀ f u, (u, f) ∈ closure (graph c) ↔ u = C f
def resolution (C : Cov) (b t : ℝ) : Prop :=
  ∀ f : Field,
    let u := (b : ℂ) • C f
    (u, f - (t : ℂ) • u) ∈ closure (graph ![0,1])
end Scalar

namespace Planar


def chart (x : Vec) (i : Ix) :=
  let s := Real.sqrt 5
  let d := ((s+1)*x 0 - (1+s/5)*(∑ j, x j))/4
  let e := x 0 + d - s/5*(∑ j, x j)
  x i + d - (if i = 0 then e else 0)
def mirror (p : Mat × Mat) := ∀ x : Vec, chart (p.2 *ᵥ x) = Scalar.flip (chart x)
def axis (i : Ix) : Vec := fun j => if j = i then 1 else 0
def sign (i : Ix) : ℝ := if decide (i = 0) then -1 else 1
def skew (A : Mat) : Prop := ∀ i j, sign i * A i j + sign j * A j i = 0
def plane (a : ℝ) (u v : Vec) : Mat := fun i j =>
  a * (sign j * v j * u i - sign j * u j * v i)
def polarized (p : Mat × Mat) (x y : Vec) : ℝ := ∑ i, (p.2 *ᵥ chart x) i * (p.1 *ᵥ chart y) i
def boost (p : Mat × Mat) (k : Fin 4) : Mat := fun i j =>
  let u := axis k.succ
  let v := axis 0
  1 * (polarized p v (axis j) * u i - polarized p u (axis j) * v i)
def commutator (A B : Mat) := A * B - B * A
open scoped InnerProductSpace

abbrev Probe := {f : Space → ℂ // ContDiff ℝ ∞ f ∧
  ∃ δ : ℝ, 0 < δ ∧ ∀ x, x 0 < δ → f x = 0}
def restrict (f : Probe) : Field :=
  Scalar.asField ⟨fun x => f.val x.val, f.property.1.continuous.comp continuous_subtype_val⟩
def tangent (i j : Ix) (f : Probe) : Field :=
  Scalar.asField ⟨fun x => Scalar.angular i j f.val x.val, by
    have h : Continuous (Scalar.angular i j f.val) := by
      apply (f.property.1.continuous_fderiv (by simp)).clm_apply
      apply (EuclideanSpace.equiv Ix ℝ).symm.continuous.comp
      apply continuous_pi
      intro a
      split_ifs <;> fun_prop
    exact h.comp continuous_subtype_val⟩

def wick (A : Mat) (i j : Ix) : ℂ :=
  let b := decide (i = 0)
  let c := decide (j = 0)
  if b = c then A i j else if b then (A i j : ℂ) * Complex.I else -(A i j : ℂ) * Complex.I
def act (A : Mat) (f : Probe) : Field :=
  ∑ i, ∑ j, (wick A j i / 2) • tangent i j f

def realizes (C : Cov) (A : Mat) : Prop :=
  skew A ∧ ∀ (f g : Probe) (u v : Field),
    Scalar.reflected (act A f) u → Scalar.reflected (restrict f) v →
    inner ℂ u (C (restrict g)) = -inner ℂ v (C (act A g))
def planes (p : Mat × Mat) (C : Cov) (R : Planes) : Prop :=
  (∀ i, realizes C (boost p i)) ∧
    ∀ i j, commutator (boost p i) (boost p j) = R i j ∧ realizes C (R i j)

def agrees (C : Cov) (A B : Mat) : Prop :=
  ∀ (f g : Probe) (u : Field), Scalar.reflected (restrict f) u →
    inner ℂ u (C (act A g)) = inner ℂ u (C (act B g))
def bracket (H : ℝ) (C : Cov) (a : ℝ) : Prop :=
  agrees C (commutator (plane H (axis 1) (axis 4)) (plane H (axis 2) (axis 4)))
    (plane a (axis 1) (axis 2))
def measured (H : ℝ) (C : Cov) (a : ℝ) : Prop :=
  ∀ b t : ℝ, 0 < b → 0 < t → Scalar.resolution C b t → bracket H C a
end Planar

def relations {L : Type u} {G : Type v} (S : Consequence L G) (H : ℝ) (n : ℕ)
    (p : Mat × Mat) (C : Cov) (g : Geometry) : Prop :=
  starts S H n p g.patch ∧ (Planar.mirror p ∧ Scalar.accepts C) ∧
    Planar.measured H C g.coefficient ∧ Planar.planes p C g.planes

end
end Palomar

namespace Palomar
noncomputable section
universe u v
variable {L : Type u} {G : Type v}

def geometricFor (A : Algebra) (F : FullSpinor → ↥A) (S : Consequence L G)
    (H : ℝ) (n : ℕ) (p : Mat × Mat) (C : Cov) (g : Geometry)
    (r : ReportFor A) (a : ProfileFor A) : Prop :=
  relations S H n p C g ∧ fits (normal H) r.1 ∧ ExtendsFor A F r.1 r.2.1 a ∧
    ∀ u, r.2.2 u = r.2.1 (F u * star (F u))

def physicalModelsFor (A : Algebra) (F : FullSpinor → ↥A)
    (S : Consequence L G) : Set (CandidateFor A) :=
  {z | (∀ h : Cal, ∃ n p C g r a, geometricFor A F S h.val n p C g r a) ∧
    ∀ (h : Cal) n p C g r a, geometricFor A F S h.val n p C g r a ↔
      (z.1 h).covers n p C g r ∧ a = z.2 h}


def physicalModels (S : Consequence L G) : Set Candidate := physicalModelsFor fieldAlgebra field S
end
end Palomar

namespace Physics

/-
Seven theorems, stated here and proved in Solution.lean.
Each `sorry` is a deliberate blank. Solution.lean has none.
`lake run verify` checks that the statements match exactly.
-/

universe u v

set_option warningAsError false in
theorem patternsComplete {L : Type u} {G : Type v} (S : Palomar.Consequence L G) :
    S.MU ↔ ∀ n (f : Fin n → Bool), f ∈ Palomar.patterns S n := by
  sorry

set_option warningAsError false in
theorem scorePair {L : Type u} {G : Type v} (S : Palomar.Consequence L G)
    (d : ℕ) (p : Palomar.M d × Palomar.M d) :
    Palomar.matchesScores (Palomar.patterns S (d+3)) p ↔ S.MU ∧
      p = (1, Matrix.of fun i j => if i = j then 1 - (2 : ℝ) / ((d+3 : ℕ) : ℝ)
        else -((2 : ℝ) / ((d+3 : ℕ) : ℝ))) := by
  sorry

set_option warningAsError false in
theorem vacuumDimension (H : ℝ) (n : ℕ) :
    (∃! V, Palomar.Cartan.realized H n V) ↔ n+1 = 4 := by
  sorry

set_option warningAsError false in
theorem vacuumGeometry (H : ℝ) (v : Palomar.Patch 3) :
    Palomar.Cartan.accepts H ⟨3,v⟩ ↔
      let Γ : Palomar.Connection 3 := fun x a b c =>
        (Palomar.Cartan.bracket v.E x a b c - Palomar.Cartan.bracket v.E x b c a +
          Palomar.Cartan.bracket v.E x c a b) / 2
      Palomar.Cartan.regular v ∧ Set.EqOn v.Γ Γ v.U ∧
        ∀ x ∈ v.U, ∀ i j,
          (∑ k : Fin 4, Palomar.Cartan.sign k * Palomar.Cartan.curvature v.E Γ x k i k j) =
            3*H^2 * Palomar.Cartan.metric i j := by
  sorry

set_option warningAsError false in
theorem scalarResolution (C : Palomar.Cov) :
    Palomar.Scalar.accepts C ↔ ∃ b t : ℝ, 0 < b ∧ 0 < t ∧ Palomar.Scalar.resolution C b t := by
  sorry

set_option warningAsError false in
theorem curvatureCoefficient (H : ℝ) (C : Palomar.Cov)
    (h : Palomar.Scalar.accepts C) (a : ℝ) :
    Palomar.Planar.measured H C a ↔ a = -(H^2) := by
  sorry

set_option warningAsError false in
theorem oneLaw : ∃! law : Palomar.Candidate, ∀ (L : Type u) (G : Type v)
    (S : Palomar.Consequence L G) (z : Palomar.Candidate),
    z ∈ Palomar.physicalModels S ↔
      (∃ context sentence, S.consistent context ∧ S.valid context sentence) ∧ z = law := by
  sorry

end Physics
