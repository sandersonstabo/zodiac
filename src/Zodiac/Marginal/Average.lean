import Std

namespace Zodiac.Marginal

def weights : List (Nat × Nat) :=
  [(0,549),(1,2048),(2,2016),(4,4004),(6,2016),(7,2048),(8,549)]

def factorial (n : Nat) := ((List.range n).map Nat.succ).prod

def powerMass (d k i : Nat) := i ^ k * (8-i) ^ (d-k)

def weighted (p : Nat → Nat) := (weights.map (fun v => v.2 * p v.1)).sum

def countUse (xs alphabet : List Char) := (alphabet.map fun a => xs.count a).sum

def DegreeLimit : Prop :=
  ∀ xs alphabet : List Char, xs.length = 13 → alphabet.Nodup →
    (∀ a ∈ alphabet, 2 ≤ xs.count a) → alphabet.length ≤ 6

def CoefficientRule : Prop :=
  ∀ d ∈ List.range 7, ∀ k ∈ List.range (d+1),
    weighted (powerMass d k) * factorial (d+1) =
      13230 * 8^d * factorial k * factorial (d-k)

def mixture (d : Nat) (terms : List (Nat × Nat)) (i : Nat) :=
  (terms.map (fun v => v.2 * powerMass d v.1 i)).sum

def flat (d : Nat) (terms : List (Nat × Nat)) :=
  (terms.map (fun v => v.2 * factorial v.1 * factorial (d-v.1))).sum

def UniformAverage : Prop :=
  ∀ d : Nat, d ≤ 6 → ∀ terms : List (Nat × Nat), (∀ v ∈ terms, v.1 ≤ d) →
    weighted (mixture d terms) * factorial (d+1) =
      13230 * 8^d * flat d terms

end Zodiac.Marginal
