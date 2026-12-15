import Zodiac.Misprint.Patterns
import Zodiac.Misprint.Anchors

namespace Zodiac.Misprint

def tabulate (p : Placement) :=
  fixed ++
    ((glyphs p).filter (fun t => t.1 != 17+p.2)).map (fun t => (original t.1,t.2))

def resolve (p : Placement) (i : Nat) :=
  if i = 17+p.2 then some 'E'
  else ((tabulate p).find? (fun q => original i == q.1)).map Prod.snd

def Realized (p : Placement) (f : Copy) (k : Key Char) :=
  Correct f k p ∧ (mistakes f).length = 4

def ExactLetters : Prop :=
  ∀ p, possible p →
    (∀ f k, Realized p f k → ∀ i ∈ long, ∀ c, resolve p i = some c → k (f i) = c) ∧
    (∃ f k g l, Realized p f k ∧ Within f k ∧ Realized p g l ∧ Within g l ∧
      ∀ i ∈ long, resolve p i = none → k (f i) ≠ l (g i))

def shared (i : Nat) : Option Char :=
  match i with
  | 21 => some 'U'
  | 22 => some 'A'
  | 23 => some 'N'
  | 42 => some 'R'
  | _ => none

def CommonLetters : Prop :=
  ∀ i ∈ long, ∀ c, (∀ p, layout p → ∀ f k, Realized p f k → k (f i) = c) ↔ shared i = some c

end Zodiac.Misprint
