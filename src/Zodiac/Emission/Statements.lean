import Std

namespace Zodiac.Emission

def weight (m q e : Nat) (next : Option Nat) (j : Nat) : Nat :=
  match next with
  | none => q
  | some k => e + if j = k then m * (q - e) else 0

def mass (m q e : Nat) (next : Option Nat) (slots : List Nat) :=
  (slots.map (weight m q e next)).sum

def free (m : Nat) (seen : Nat → Bool) :=
  (List.range m).filter fun i => !(seen i)

def remaining (m q e : Nat) (next : Option Nat) (seen : Nat → Bool) :=
  match next with
  | none => (free m seen).length * q
  | some k => (free m seen).length * e + if seen k then 0 else m * (q - e)

def Allowed (m : Nat) (next : Option Nat) := ∀ k, next = some k → k < m

def Partition : Prop :=
  ∀ (m q e : Nat) (next : Option Nat) (seen : Nat → Bool),
    e ≤ q → Allowed m next →
    mass m q e next ((List.range m).filter seen) + remaining m q e next seen = m * q ∧
    remaining m q e next seen = mass m q e next (free m seen)

def Restart : Prop :=
  ∀ (m q e : Nat) (seen : Nat → Bool),
    mass m q e none (free m seen) = (free m seen).length * q ∧
    ∀ next, mass m q q next (free m seen) = mass m q e none (free m seen)

def expand {α : Type} (advance : α → List (α × Nat)) (n : Nat) (x : α) (f : α → Nat) : Nat :=
  match n with
  | 0 => f x
  | t+1 => ((advance x).map fun y => y.2 * expand advance t y.1 f).sum

def ProbabilityLaw : Prop :=
  ∀ {α : Type} (advance : α → List (α × Nat)) (denominator : Nat),
    (∀ x, ((advance x).map Prod.snd).sum = denominator) →
    ∀ (n : Nat) (x : α), expand advance n x (fun _ => 1) = denominator ^ n

def Forward : Prop :=
  ∀ {α : Type} (advance : α → List (α × Nat)) (n k : Nat) (x : α) (f : α → Nat),
    expand advance (n+k) x f = expand advance n x (fun y => expand advance k y f)

end Zodiac.Emission
