import Zodiac.Swap.Statements
import Zodiac.Symmetry.Edges

namespace Zodiac.Distance

open Rotation Orders Symmetry Counting

def missing (s t : Word) (p : Key Char → Prop) (w : Word) :=
  Draw s p w ∧ ¬Draw t p w

def AtLeast {α : Type} (p : α → Prop) (n : Nat) :=
  ∃ xs : List α, xs.Nodup ∧ n ≤ xs.length ∧ ∀ x ∈ xs, p x

def Separate : Prop :=
  ∀ s t : Word, same s z13 → same t z13 → s ≠ t → s.map flip ≠ t →
    AtLeast (missing s t Shared) 3315312000 ∧ AtLeast (missing s t Panel.Eligible) 98017920

def Closest : Prop :=
  ∀ s t : Word, same s z13 → same t z13 → s ≠ t →
    (AtLeast (missing s t Shared) 198057600 ∧ AtLeast (missing s t Panel.Eligible) 54960558) ∧
    (Size (missing s t Shared) 198057600 ↔ s.map flip = t) ∧
    (Size (missing s t Panel.Eligible) 54960558 ↔ s.map flip = t)

def One (s t : Word) :=
  ∀ a ∈ old, ∀ b ∈ old, edge a b = false → Draw t (admits .alone) (s.map (probe a b))

def Complete : Prop :=
  ∀ s t : Word, same s z13 → same t z13 →
    (One s t ↔ ∀ w, Draw s (admits .alone) w → Draw t (admits .alone) w)

def colors (k : Key Char) := (old.map k).eraseDups

def injects (xs pool : Word) (j : Key Char) :=
  (∀ x ∈ xs, j x ∈ pool) ∧ (∀ x ∈ xs, ∀ y ∈ xs, j x = j y → x = y)

def falling : Nat → Nat → Nat
  | _,0 => 1
  | n,m+1 => n * falling (n-1) m

def Labelings : Prop :=
  ∀ xs pool : Word, xs.Nodup → pool.Nodup →
    Size (Draw xs (injects xs pool)) (falling pool.length xs.length)

end Zodiac.Distance
