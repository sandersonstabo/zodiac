import Zodiac.Emission.Law

namespace Zodiac.Emission

abbrev Cycle := Nat → Nat

def cost (m q e : Nat) (f : Cycle) (a b : Nat) :=
  weight m q e (some (f a)) b

def chain (m q e : Nat) (f : Cycle) : List Nat → Nat
  | [] => 1
  | [_] => 1
  | a::b::tail => cost m q e f a b * chain m q e f (b::tail)

def joint (m q e : Nat) (f : Cycle) (xs : List (List Nat)) :=
  (xs.map (chain m q e f)).prod

def inverseOn (m : Nat) (f g : Cycle) :=
  ∀ a b, a < m → b < m → (b = f a ↔ a = g b)

def OrbitSymmetry : Prop :=
  ∀ (m q e : Nat) (rotations : List Cycle) (rev : Cycle → Cycle) (xs : List (List Nat)),
    (rotations.map rev).Perm rotations →
    (∀ f ∈ rotations, inverseOn m f (rev f)) →
    (∀ ys ∈ xs, ∀ a ∈ ys, a < m) →
    (rotations.map fun f => joint m q e f xs).sum =
    (rotations.map fun f => joint m q e f (xs.map List.reverse)).sum

def reflection (m a : Nat) := (m-1)-a

def StepReversal : Prop :=
  ∀ m a b, a < m → b < m →
    (b = (a + 1) % m ↔ reflection m a = (reflection m b + 1) % m)

end Zodiac.Emission
