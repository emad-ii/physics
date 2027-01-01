module

public import Physics.Cascade.ResponseField

@[expose] public section

namespace Physics.EightCurrent
noncomputable section
open Gauge FieldTheory.Vacuum.ConcreteWeyl
open Complex (I)
open scoped Matrix
set_option maxHeartbeats 2600000

abbrev Eight := Matrix (Fin 8) (Fin 8) ℂ
abbrev Three := Matrix (Fin 3) (Fin 3) ℂ
abbrev Columns := Matrix (Fin 2) (Fin 8) ℂ

/-- The columns of Affine.eight with the common time phase removed. -/
def T (r : ℂ) (z : Pair) : Columns := fun i =>
  ![r * (clifford 0 *ᵥ z) i,r * (clifford 1 *ᵥ z) i,r * (clifford 2 *ᵥ z) i,
    (1 : Two) i 0,(1 : Two) i 1,
    r * (clifford 0 *ᵥ Affine.mate z) i,r * (clifford 1 *ᵥ Affine.mate z) i,
    r * (clifford 2 *ᵥ Affine.mate z) i]

def observe (M : Eight) (r : ℂ) (z : Pair) : Two := T r z * M * (T r z)ᴴ

def Invisible (M : Eight) : Prop :=
  ∀ r : ℂ, r * star r = 1 → ∀ z, unitPoint z → observe M r z = 0

def low (D : Three) : Two :=
  !![-D.trace + I*(D 1 2-D 2 1), D 2 0-D 0 2 + I*(D 0 1-D 1 0);
     D 0 2-D 2 0 + I*(D 0 1-D 1 0), -D.trace - I*(D 1 2-D 2 1)]

def K (D : Three) : Eight :=
  !![D 0 0,D 0 1,D 0 2,0,0,0,0,0;
     D 1 0,D 1 1,D 1 2,0,0,0,0,0;
     D 2 0,D 2 1,D 2 2,0,0,0,0,0;
     0,0,0,low D 0 0,low D 0 1,0,0,0;
     0,0,0,low D 1 0,low D 1 1,0,0,0;
     0,0,0,0,0,D 0 0,D 0 1,D 0 2;
     0,0,0,0,0,D 1 0,D 1 1,D 1 2;
     0,0,0,0,0,D 2 0,D 2 1,D 2 2]

def spare (M : Eight) : Three := fun i j => M (i.natAdd 5) (j.natAdd 5)

end
end Physics.EightCurrent
