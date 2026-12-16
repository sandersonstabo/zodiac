import Zodiac.Competition.Statements

namespace Zodiac.Competition

open Rotation Partial Counting

abbrev Values := Char × Char × Char × Char × Char × Char × Char × Char

def assignment : Values → Key Char
  | (z,o,t,m,a,n,e,y) =>
    fun c => match c with
    | 'z' => z
    | '0' => o
    | 'K' => t
    | 'N' => m
    | 'A' => a
    | 'M' => n
    | 'E' => e
    | '[' => y
    | _ => 'A'

def marked := [('z','N'),('0','O'),('K','T'),('N','M'),('A','A'),('M','N')]

def keys (v : Values) :=
  Multiplicity.Upper (assignment v) z13 ∧ mismatches (assignment v) marked ≤ 2

def pair (v : Values × Slots) :=
  Multiplicity.Upper (assignment v.1) z13 ∧ phrase v.2 ⊆ alphabet ∧ charges (assignment v.1) v.2 ≤ 2

def Scanned : Prop :=
  Size keys 6439576 ∧ Size pair 33175376

def extract (k : Key Char) : Values :=
  (k 'z',k '0',k 'K',k 'N',k 'A',k 'M',k 'E',k '[')

def Coverage : Prop :=
  (∀ v, extract (assignment v) = v) ∧
  ∀ k, (∀ c ∈ z13, assignment (extract k) c = k c) ∧
    (mismatches k marked = 0 ↔ Clues.Matches k Anchors.outline) ∧
    ∀ t, (Multiplicity.Upper k z13 ∧ phrase t ⊆ alphabet ∧ charges k t ≤ 2 ↔
      keys (extract k) ∧ pair (extract k,t))

end Zodiac.Competition
