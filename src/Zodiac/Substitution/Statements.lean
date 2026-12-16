import Zodiac.Partial.Statements

namespace Zodiac.Substitution

open Partial

abbrev Cell := Char × List Char
abbrev Run := List Cell

def safe (c : Cell) := c.1 ∈ alphabet ∧ c.2.Nodup ∧ c.2 ⊆ alphabet

def valid (p : Run) := ∀ c ∈ p, safe c

def alternatives (c : Char) := alphabet.filter fun a => a != c

def attempts : Run → List Run
  | [] => []
  | c :: rest =>
    ((alternatives c.1).map fun a => (a,c.2)::rest) ++
    (attempts rest).map (c :: ·)

def ok (c : Cell) := decide (c.1 ∈ c.2)

def exactFit (p : Run) := if p.all ok then 1 else 0

def off (p : Run) := p.filter fun c => !ok c

def boxes (p : Run) :=
  match off p with
  | [] => (p.map fun (c : Cell) => c.2.length-1).sum
  | [bad] => bad.2.length
  | _ => 0

def correct (p : Run) := ((attempts p).map exactFit).sum

def Coefficient : Prop :=
  ∀ p, valid p → (attempts p).length = 25*p.length ∧ correct p = boxes p

def Product : Prop :=
  ∀ p q,
    exactFit (p++q) = exactFit p * exactFit q ∧
    boxes (p++q) = boxes p * exactFit q + exactFit p * boxes q

def score (p : Run) := 475 * exactFit p + boxes p

def mixture (p : Run) :=
  (List.replicate 475 p ++ attempts p).map exactFit

def Normalized : Prop :=
  ∀ p, valid p → p.length = 19 → (mixture p).length = 950 ∧ (mixture p).sum = score p

end Zodiac.Substitution
