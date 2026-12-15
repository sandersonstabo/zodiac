import Zodiac.Multiplicity.Statements

namespace Zodiac.Narrow

open Rotation Clues Partial Multiplicity Counting

def units := place "INCHES".toList "RADIANS".toList 6 13

def readings (w : Word) :=
  ∃ k : Key Char, Cycling k ∧ Matches k units ∧ Upper k (z13 ++ z32) ∧ z13.map k = w

def spare := "BFGJKLMOPQTUVWXYZ".toList
def third := 'H' :: spare
def sixth := "CDEIN".toList ++ spare

def template (b n k : Char) := ['C','A',n,'I',b,k,b,'H',b,'N',n,'C','H']

def rows (w : Word) := ∃ b ∈ spare, ∃ n ∈ third.erase b, ∃ k ∈ sixth.erase b, template b n k = w

def Exact : Prop := ∀ w, readings w ↔ rows w
def Count : Prop := Size readings 6069

end Zodiac.Narrow
