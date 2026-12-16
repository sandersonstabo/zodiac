import Zodiac.Marginal.Trigrams

namespace Zodiac.Marginal

open Rotation

def SimpleOn (cipher : List Char) (k : Char → Char) :=
  ∀ x ∈ cipher, ∀ y ∈ cipher, k x = k y → x = y

def OnlyOne : Prop :=
  ∀ v : PairChoice, SimpleOn z13 v.key →
    v.left.a ≠ v.right.c ∧ v.e ≠ v.hook

def RejectAnchors : Prop :=
  ∀ (k : Char → Char), SimpleOn z13 k →
    ¬ (((z13.map k).drop 3).take 3 = "NOT".toList ∧
       ((z13.map k).drop 10).take 3 = "MAN".toList)

def mismatch (x y : Char) := if x = y then 0 else 1

def blockCost (v : PairChoice) :=
  mismatch v.left.a 'N' + mismatch v.left.b 'O' + mismatch v.left.c 'T' +
  mismatch v.right.a 'M' + mismatch v.right.b 'A' + mismatch v.right.c 'N'

def RepairSites : Prop :=
  ∀ v : PairChoice, SimpleOn z13 v.key → blockCost v ≤ 1 →
    (v.left.a = 'N' ↔ v.right.c ≠ 'N') ∧ v.left.b = 'O' ∧ v.left.c = 'T' ∧
      v.right.a = 'M' ∧ v.right.b = 'A' ∧ blockCost v = 1

def CompleteRepair : Prop :=
  ∀ ch : Char, ch ∉ "NOMAT".toList →
    ∃ x y : PairChoice, SimpleOn z13 x.key ∧ SimpleOn z13 y.key ∧
      x.left.a = ch ∧ x.right.c = 'N' ∧ y.right.c = ch ∧ y.left.a = 'N' ∧
      blockCost x = 1 ∧ blockCost y = 1

end Zodiac.Marginal
