import Zodiac.Completion.Statements

namespace Zodiac.Completion

open Rotation Misprint

def observed := z13 ++ z32

def Reserve (p : Placement) := p.2 = 11 ∨ p.2 = 12

instance (p : Placement) : Decidable (Reserve p) := by unfold Reserve; infer_instance

def Stock (p : Placement) (g : Key Char) :=
  Reserve p ∨ Stream p g 'F' ≠ [] ∨ Stream p g 'M' ≠ []

def Capitals (p : Placement) (g : Key Char) :=
  ∀ i ∈ long, g (clean p i) ∈ "ABCDEFGHIJKLMNOPQRSTUVWXYZ".toList

def InStock (p : Placement) (g : Key Char) :=
  ∃ f k, Realized p f k ∧ Agrees p g f k ∧ Within f k

def Restricted : Prop :=
  ∀ p, possible p → ∀ g, InStock p g ↔ Test p g ∧ Stock p g ∧ Capitals p g

end Zodiac.Completion
