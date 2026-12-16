import Zodiac.Numbers.Statements

namespace Zodiac.Precedence

open Numbers

abbrev Letters := List Char

def numeral (words : List String) := words.flatMap String.toList

def phrase (words : List String) (unit : String) := numeral words ++ unit.toList

def valid (words : List String) := words ≠ [] ∧ ∀ w ∈ words, w ∈ names

def spelled (k : Key Char) (start : Nat) (s : Letters) :=
  start + s.length ≤ 32 ∧ ∀ j c, s[j]? = some c → (z32.map k)[start+j]? = some c

def apart (r i n m : Nat) := r+n ≤ i ∨ i+m ≤ r

def covers (r n j : Nat) := r ≤ j ∧ j < r+n

def hits (r i n m j : Nat) := covers r n j ∨ covers i m j

def complete (k : Key Char) (a b : List String) (r i : Nat) :=
  valid a ∧ valid b ∧ spelled k r (phrase a "RADIANS") ∧ spelled k i (phrase b "INCHES") ∧
  apart r i (phrase a "RADIANS").length (phrase b "INCHES").length

def Geometry : Prop :=
  ∀ r i n m, 10 ≤ n → 9 ≤ m → r+n ≤ 32 → i+m ≤ 32 → apart r i n m →
    (hits r i n m 7 ∨ hits r i n m 26) ∧
    (hits r i n m 8 ∨ hits r i n m 9 ∨ hits r i n m 28)

def Exclusion : Prop :=
  ∀ k a b r i, complete k a b r i →
    k '[' ≠ 'Y' ∨ k 'A' ∉ ['I','A'] ∨ k 'E' ≠ 'A' ∨ k 'z' ≠ 'N'

def Minimum : Prop :=
  (∀ k a b r i, complete k a b r i → 3 ≤ mismatches k Only.target) ∧
  ∃ k u v r i, complete k [u] [v] r i ∧ mismatches k Only.target = 3

end Zodiac.Precedence
