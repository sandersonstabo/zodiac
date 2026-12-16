import Zodiac.Anchors.Fills

namespace Zodiac.Turns

open Rotation Clues Partial Covering

structure Schedule where
  key : Key Char
  deck : Word

def CoversAll (w : Schedule) :=
  w.deck.Nodup ∧ w.deck ⊆ z13 ++ z32 ∧ z13 ++ z32 ⊆ w.deck ∧
    Multiplicity.Upper w.key (z13 ++ z32)

def Exact (w : Schedule) (x y : Char) (p : Spot) :=
  CoversAll w ∧ p ∈ spots ∧ Matches w.key (Anchors.span x y) ∧ Matches w.key (pins p)

def wheel (w : Schedule) (a : Char) := project w.key a w.deck

def jump (r : Word) (s t : Char) :=
  let i := r.idxOf s
  let j := r.idxOf t
  if i < j then j - i - 1 else r.length + j - i - 1

def gaps (r : Word) : Word → List Nat
  | [] => []
  | [_] => []
  | a::b::rest => jump r a b :: gaps r (b::rest)

def skips (w : Schedule) (a : Char) (s : Word) :=
  (gaps (wheel w a) (project w.key a s)).sum

def breaks (w : Schedule) (a : Char) (s : Word) :=
  ((gaps (wheel w a) (project w.key a s)).filter (· > 0)).length

def both (f : Schedule → Char → Word → Nat) (w : Schedule) :=
  (alphabet.map fun a => f w a z13 + f w a z32).sum

def Limits : Prop :=
  ∀ w x y p, Exact w x y p →
    1 ≤ skips w 'A' z13 ∧ 2 ≤ skips w 'N' z13 ∧
    1 ≤ breaks w 'A' z13 ∧ 1 ≤ breaks w 'N' z13 ∧
    2 ≤ both breaks w ∧ 3 ≤ both skips w ∧
    (y ≠ 'I' → 2 ≤ skips w 'A' z13 ∧ 4 ≤ both skips w)

def Minima : Prop :=
  (∃ w, Exact w 'B' 'I' (5,15) ∧ both breaks w = 2 ∧ both skips w = 3) ∧
  (∃ w, Exact w 'I' 'R' (24,11) ∧ both breaks w = 2 ∧ both skips w = 4)

end Zodiac.Turns
