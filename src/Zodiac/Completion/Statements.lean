import Zodiac.Misprint.Vocabulary

namespace Zodiac.Completion

open Misprint Rotation

def clean (p : Placement) (i : Nat) := if i = 17 + p.2 then '0' else original i

def Stream (p : Placement) (g : Key Char) (l : Char) :=
  project g l (long.map (clean p))

def Agrees (p : Placement) (g : Key Char) (f : Copy) (k : Key Char) : Prop :=
  ∀ i ∈ long, k (f i) = g (clean p i)

def Achievable (p : Placement) (g : Key Char) :=
  ∃ f k, Realized p f k ∧ Agrees p g f k

def Follows (w : Word) : Prop :=
  ∃ cycle, cycle.Nodup ∧ Fragment cycle w

structure Test (p : Placement) (g : Key Char) : Prop where
  words : ∀ s ∈ Misprint.words p, g (clean p s.1) = s.2
  anchorA : g 'A' = 'A'
  anchorN : g 'M' = 'N'
  anchorU : g '[' = 'U'
  anchorR : g 'z' = 'R'
  anchorL : p.2 ≠ 23 → g 'E' = 'L'
  only : ∀ i ∈ long, g (clean p i) = 'E' ↔ i = 17 + p.2
  follows : ∀ l, Follows (Stream p g l)
  d : (Stream p g 'D').Nodup
  l : p.2 = 23 → (Stream p g 'L').Nodup
  either : (Stream p g 'F').Nodup ∨ (Stream p g 'M').Nodup

def Canonical : Prop :=
  ∀ p, layout p → ∀ f k, Realized p f k → Agrees p k f k

def Characterization : Prop :=
  ∀ p, possible p → ∀ g, Achievable p g ↔ Test p g

end Zodiac.Completion
