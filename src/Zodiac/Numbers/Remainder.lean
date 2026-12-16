import Zodiac.Numbers.Statements

namespace Zodiac.Numbers

open Free Counting

def allowed (k : Key Char) :=
  ∃ r a b, realizes k r ∧ permitted r a b ∧ changes k r a b ≤ 1

def stillPossible (w : List Char) := ∃ k, allowed k ∧ z32.map k = w

def connectors : List String :=
  ["AND","BY","OF","AT","TO","IN","ON","OR","A","AN","THE","FROM","PLUS"]

def Count : Prop := Size stillPossible 185220

def Edges : Prop := ∀ k, allowed k →
  k 'C' = 'S' ∧ k 'E' = 'A' ∧ k 'z' = 'N' ∧
  ∀ s ∈ connectors, (z32.take 2).map k ≠ s.toList ∧
    (((z32.drop 26).take s.length).map k = s.toList → s = "A" ∨ s = "AT")

end Zodiac.Numbers
