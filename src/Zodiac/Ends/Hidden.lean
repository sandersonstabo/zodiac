import Zodiac.Ends.Labelings
import Zodiac.Ends.Denominators
import Zodiac.Intervals.Panel
import Zodiac.Columns.Population

namespace Zodiac.Ends

open Rotation Marginal Counting Profiles Intervals

abbrev Layout := Cells × Word

def capitals := initial.filter Char.isUpper

def admissible (p : Layout) := panel p.1 ∧ selection capitals 3 p.2

def narrow (s : Cells) := s.all fun i => decide (7 ≤ i%17 ∧ i%17 ≤ 11)

def fixedSigns : List (Nat × Char) := [(7,'['),(28,'z')]

def markedCells (p : Layout) := fixedSigns ++ p.1.zip p.2

def insertMark (x : Nat × Char) : List (Nat × Char) → List (Nat × Char)
  | [] => [x]
  | y::ys => if x.1 ≤ y.1 then x::y::ys else y::insertMark x ys

def readMarks (p : Layout) :=
  ((markedCells p).foldr insertMark []).map Prod.snd

def fullOrder (p : Layout) := predict initial (readMarks p) == readMarks p

def shortOrder (p : Layout) := reduced initial (readMarks p) == readMarks p

def gap (d : Nat) (p : Layout) := (markedCells p).any fun a =>
  (markedCells p).any fun b => a.1 + d == b.1 && (z13.zip (z13.drop d)).contains (a.2,b.2)

def spaced (p : Layout) := gap 1 p && gap 2 p

def rules (p : Layout) := spaced p && fullOrder p && shortOrder p

def offset (r i : Nat) := z13.getD ((((z32.take i).filter (fun c => z32.count c == 1)).length + r) % 13) ' '

def projected (s : Cells) (r : Nat) : Layout := (s,s.map (offset r))

def hit (r : Nat) (p : Nat × Char) := offset r p.1 == p.2

def fits (p : Layout) (r : Nat) := ((markedCells p).filter (hit r)).length

def aligns (p : Layout) := ∃ r ∈ List.range 13, 4 ≤ fits p r

def original : Layout := ([8,9,26],['A','M','E'])

def five : List Layout :=
  [original,([9,24,27],['A','K','N']),([9,26,27],['A','K','N']),
    ([9,24,27],['A','M','N']),([9,26,27],['A','M','N'])]

def FixedPositions : Prop :=
  z32.length = 32 ∧ (fixedSigns.map fun c => z32.getD c.1 ' ') = ['[','z'] ∧
  initial.filter (fun c => z32.contains c && !c.isUpper) = ['z','['] ∧
  (upright.filter (fun i => z13.contains (z32.getD i ' '))) = original.1 ∧
  original.1.map (fun i => z32.getD i ' ') = original.2 ∧
  capitals = "AENKM".toList ∧ upright.length = 15 ∧
  7%17 = 7 ∧ 28%17 = 11

def Blank : Prop :=
  Size admissible 27300 ∧
  Size (fun p => admissible p ∧ narrow p.1) 600 ∧
  Size (fun p => admissible p ∧ narrow p.1 ∧ spaced p) 37 ∧
  Size (fun p => admissible p ∧ narrow p.1 ∧ spaced p ∧ fullOrder p) 12 ∧
  five.Nodup ∧ five.length = 5 ∧
  (∀ p, admissible p ∧ narrow p.1 ∧ spaced p ∧ shortOrder p ↔ p ∈ five) ∧
  (∀ p ∈ five, fullOrder p ∧ 'A' ∈ p.2 ∧ (8 ∈ p.1 ∨ 9 ∈ p.1))

def Distinguish : Prop :=
  (∀ p, admissible p → ∀ r ∈ List.range 13, fits p r ≤ 4) ∧
  (∀ p, admissible p → ∀ r ∈ List.range 13,
    4 ≤ fits p r ↔ (r = 5 ∨ r = 6) ∧ p = projected p.1 r) ∧
  Size (fun p => admissible p ∧ aligns p) 94 ∧
  Size (fun p => admissible p ∧ aligns p ∧ spaced p) 16 ∧
  Size (fun p => admissible p ∧ aligns p ∧ spaced p ∧ fullOrder p) 4 ∧
  Size (fun p => admissible p ∧ aligns p ∧ spaced p ∧ shortOrder p) 2 ∧
  (∀ p, admissible p ∧ aligns p ∧ rules p ↔ p = original) ∧
  (∀ p, admissible p ∧ aligns p ∧ narrow p.1 ∧ spaced p ∧ shortOrder p ↔ p = original) ∧
  (∀ r ∈ List.range 13, 4 ≤ fits original r ↔ r = 6)

end Zodiac.Ends
