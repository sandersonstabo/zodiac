import Zodiac.Anchors.Statements

namespace Zodiac.Anchors

open Rotation Clues Interior

def first := place inches radians 0 1

def lost : Mark := ('8','A')

def PairForcesWindow : Prop :=
  ∀ k : Key Char, Cycling k → k 'A' = 'A' → k 'z' = 'N' →
    ∀ m ∈ options, mismatches k m ≤ 1 →
      m = first ∧ Matches k (m.erase lost) ∧ k '8' ≠ 'A'

def Tight (k : Key Char) (m : Mask) :=
  Cycling k ∧ m ∈ options ∧ mismatches k pins ≤ 1 ∧ mismatches k m ≤ 1

def completions := "ABCEFGHJKLNPQRTUVWXYZ".toList

def family (x : Char) := ['A',x] ++ "MNOTODORMAD".toList

def Choices : Prop :=
  completions.Nodup ∧ completions.length = 21 ∧
  ∀ s : Word, ∀ m : Mask, (∃ k : Key Char, Tight k m ∧ k 'E' ∈ Partial.alphabet ∧ z13.map k = s) ↔
    m = first ∧ ∃ x ∈ completions, s = family x

end Zodiac.Anchors
