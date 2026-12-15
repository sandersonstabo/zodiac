import Zodiac.Spacing.Statements

namespace Zodiac.Spacing

abbrev Histogram := List (Nat × Nat)

def endings (H : Histogram) (i : Nat) :=
  (H.map fun v => if i = v.1 then v.2 else 0).sum

def survive (H : Histogram) (i : Nat) :=
  (H.map fun v => if i ≤ v.1 then v.2 else 0).sum

def internal (H : Histogram) (i : Nat) :=
  (H.map fun v => (v.1+1-i)*v.2).sum

def renewal (tokens : Nat) (last first next : Nat → Nat) (n : Nat) :=
  last n * tokens^n + ((List.range n).map fun i => first i * tokens^i * next (n-1-i)).sum

def Normalization : Prop :=
  ∀ (H : Histogram) (B W : Nat → Nat),
    let tokens := survive H 0
    let characters := internal H 0
    (∀ n, B n = renewal tokens (survive H) (endings H) B n) →
    (∀ n, W n = renewal tokens (internal H) (survive H) B n) →
    ∀ n, B n = tokens^(n+1) ∧ W n = characters*tokens^n

end Zodiac.Spacing
