import Zodiac.Emission.Direction

namespace Zodiac.Emission

def tied (m q : Nat) (a : Nat) (xs : List Nat) : Nat :=
  if ∀ b ∈ xs, b = a then (m*q)^xs.length else 0

def restricted (m q e fWeight sWeight : Nat) (f : Cycle) (a : Nat) (xs : List Nat) :=
  fWeight * chain m q e f (a::xs) + sWeight * tied m q a xs

def SingleLikelihood : Prop :=
  ∀ m q e (f : Cycle) a (xs : List Nat),
    f a ≠ a → (∀ b ∈ xs, b = a) → chain m q e f (a::xs) = e^xs.length

def Reweighting : Prop :=
  ∀ (m q e u v : Nat) (f g : Cycle) (a : Nat) (xs ys : List Nat),
    f a ≠ a → g a ≠ a →
    restricted m q e u v f a xs * chain m q e f ys * joint m q e g [a::xs,ys] =
    restricted m q e u v g a xs * chain m q e g ys * joint m q e f [a::xs,ys]

def Switch : Prop :=
  ∀ (m q e u v : Nat) (f : Cycle) (a b : Nat) (xs : List Nat),
    b ≠ a →
    restricted m q e u v f a (xs ++ [b]) = u * chain m q e f (a::(xs ++ [b]))

def Scaling : Prop :=
  ∀ (m q e u v : Nat) (f : Cycle) (a : Nat) (xs : List Nat),
    f a ≠ a → (∀ b ∈ xs, b = a) →
    restricted m q e u v f a (a::xs) =
      e * (u * e^xs.length) + (m*q) * (v * (m*q)^xs.length)

end Zodiac.Emission
