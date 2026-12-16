import Zodiac.Marginal.Bundles
import Zodiac.Marginal.Quadrature
import Zodiac.Capacities.Numbers

namespace Zodiac.Marginal.Coincidence

open Rotation Counting

abbrev Stock := Char → Nat

def short := "AENz0KM[".toList
def newSigns := "CLP".toList
def fixed := short ++ newSigns
def tail := z32.eraseDups.filter fun s => !fixed.contains s
def board := fixed ++ tail

def overlap (k : Key Char) :=
  (z13.map k).take 5 = ((z32.map k).drop 25).take 5

def room (c : Stock) (xs : Word) (k : Key Char) :=
  xs.map k ⊆ Partial.alphabet ∧ ∀ a, (xs.map k).count a ≤ c a

def total (c : Stock) := (Partial.alphabet.map c).sum

def adequate (c : Stock) :=
  32 ≤ total c ∧ ∀ a ∈ Partial.alphabet, 1 ≤ c a

def licensed (c : Stock) (v : PairChoice) :=
  ∃ k : Key Char, (∀ x ∈ z13, k x = v.key x) ∧ overlap k ∧ room c board k

def triples (v : PairChoice) : Word := [v.right.b,v.right.a,v.left.b]

def other (v : PairChoice) : Word := [v.e,v.left.a,v.left.c,v.right.c,v.hook]

def eligible (c : Stock) : Word := Partial.alphabet.filter fun a => 2 ≤ c a

def admitted (c : Stock) (w : Word) :=
  ∃ v, injective v ∧ licensed c v ∧ v.plain = w

def pairs (x : Char) :=
  Capacities.sizes.getD (Partial.alphabet.idxOf x) (0,0)

def early (x : Char) := max 1 (pairs x).1
def late (x : Char) := max 1 (pairs x).2
def common (x : Char) := min (early x) (late x)

def Locations : Prop :=
  board.Nodup ∧ board.length = 32 ∧
  (∀ x ∈ board, x ∈ z13 ++ z32) ∧ (∀ x ∈ z13 ++ z32, x ∈ board) ∧
  ∀ k : Key Char, overlap k ↔ k 'A' = k 'C' ∧ k 'N' = k 'L' ∧ k '0' = k 'P'

def Extension : Prop :=
  ∀ c : Stock, ∀ xs ys : Word, (xs ++ ys).Nodup → (xs ++ ys).length ≤ total c →
    ∀ k : Key Char, room c xs k → ∃ l, (∀ x ∈ xs, l x = k x) ∧ room c (xs ++ ys) l

def Equivalence : Prop :=
  ∀ c, adequate c → ∀ v, injective v →
    (licensed c v ↔ triples v ⊆ eligible c)

def Formula : Prop :=
  ∀ c, adequate c → Size (admitted c)
    (Distance.falling (eligible c).length 3 * Distance.falling 23 5)

def Population : Prop :=
  Size (admitted early) 5330001600 ∧ Size (admitted late) 11023412400 ∧
  Size (fun w => admitted early w ∧ admitted late w) 2907273600

end Zodiac.Marginal.Coincidence
