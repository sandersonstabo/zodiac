import Zodiac.Free.Statements

namespace Zodiac.Numbers

open Free

def names : List String := [
  "ZERO","ONE","TWO","THREE","FOUR","FIVE","SIX","SEVEN","EIGHT","NINE",
  "TEN","ELEVEN","TWELVE","THIRTEEN","FOURTEEN","FIFTEEN","SIXTEEN","SEVENTEEN",
  "EIGHTEEN","NINETEEN","TWENTY","THIRTY","FORTY","FIFTY","SIXTY","SEVENTY",
  "EIGHTY","NINETY","HUNDRED"]

def before (n : Nat) (s : String) :=
  ((z32.take n).drop (n-s.length)).zip s.toList

def permitted (r : Nat) (a b : String) :=
  r ∈ starts ∧ a ∈ names ∧ b ∈ names ∧ a.length ≤ 8 ∧ b.length ≤ r-15

def changes (k : Key Char) (r : Nat) (a b : String) :=
  mismatches k (before 8 a) + mismatches k (before (r-1) b)

def First : Prop :=
  ∀ k r, realizes k r → ∀ a ∈ names, a.length ≤ 8 →
    1 ≤ mismatches k (before 8 a) ∧
    (mismatches k (before 8 a) ≤ 1 →
      a = "TWENTY" ∧ (z32.take 8 |>.drop 2).map k = "TWESTY".toList)

def Second : Prop :=
  ∀ k r, realizes k r → ∀ b ∈ names, b.length ≤ r-15 →
    mismatches k (before (r-1) b) = 0 → r = 20 ∧ b = "THREE"

def Minimum : Prop :=
  (∀ k r a b, realizes k r → permitted r a b → 1 ≤ changes k r a b) ∧
  ∀ r a b, permitted r a b →
    ((∃ k, realizes k r ∧ changes k r a b ≤ 1) ↔
    r = 20 ∧ a = "TWENTY" ∧ b = "THREE")

end Zodiac.Numbers
