import Zodiac.Emission.Alphabet
import Zodiac.Emission.Direction

namespace Zodiac.Emission

open Distance

def innovations : List Bool → Nat
  | [] => 0
  | true :: rest => innovations rest + 1
  | false :: rest => innovations rest

def evolve (q : Nat) : Nat → List Bool → Nat
  | _, [] => 1
  | m, true :: tail => (m*q) * evolve q (m-1) tail
  | m, false :: tail => q * evolve q m tail

def UniformWeight : Prop :=
  ∀ m q flags, evolve q m flags = falling m (innovations flags) * q ^ flags.length

def LabelSplit : Prop :=
  ∀ m q xs ys, evolve q m (xs ++ ys) =
    evolve q m xs * evolve q (m - innovations xs) ys

def Exchange : Prop :=
  ∀ m q e (rotations : List Cycle) (x y : List Nat),
    (rotations.map fun f => joint m q e f [x,y]).sum =
    (rotations.map fun f => joint m q e f [y,x]).sum

end Zodiac.Emission
