import Zodiac.Only.Statements
import Zodiac.Counting.Statements

namespace Zodiac.Competition

open Rotation Clues Partial Covering Counting

abbrev Slots := Char × Char × Char × Char × Char × Char × Char

def phrase : Slots → Word
  | (a,b,c,d,e,f,g) => [a,b,c,'N','O','T',d,e,f,g,'M','A','N']

def tick (x y : Char) := if x = y then 0 else 1

def triple (frozen : Bool) (d f : Char) :=
  if frozen = false ∧ d = f then tick d 'O' else tick d 'O' + tick f 'O'

def closest (frozen : Bool) : Slots → Nat
  | (a,_,c,d,e,f,_) => tick a 'A' + tick c 'M' + tick e 'N' + triple frozen d f

def charges (k : Key Char) (v : Slots) := mismatches k (z13.zip (phrase v))

def available (frozen : Bool) (k : Key Char) :=
  Multiplicity.Upper k (z13 ++ z32) ∧ (frozen = true → Matches k Anchors.outline) ∧
    ∃ p ∈ spots, Matches k (pins p)

def permits (frozen : Bool) (v : Slots) (n : Nat) :=
  ∃ k, available frozen k ∧ charges k v ≤ n

def fits (frozen : Bool) (n : Nat) (s : Word) :=
  s ⊆ alphabet ∧ ∃ v, phrase v = s ∧ permits frozen v n

def Distance : Prop :=
  ∀ frozen v, phrase v ⊆ alphabet → ∀ n, permits frozen v n ↔ closest frozen v ≤ n

def Census : Prop :=
  Size (fits false 0) 676 ∧ Size (fits true 0) 676 ∧
  Size (fits false 1) 102076 ∧ Size (fits true 1) 85176 ∧
  Size (fits false 2) 5577676 ∧ Size (fits true 2) 4310176

def Unrestricted : Prop :=
  Size (fun t => t ⊆ alphabet ∧ ∃ v, phrase v = t) 8031810176

end Zodiac.Competition
