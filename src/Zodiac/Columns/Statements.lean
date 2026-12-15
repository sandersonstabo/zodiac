import Zodiac.Lapses.Statements
import Zodiac.Misprint.Statements
import Zodiac.Counting.Statements

namespace Zodiac.Columns

open Misprint Rotation Counting

def column (w : Word) (n : Nat) :=
  (List.range ((w.length + 16)/17)).filterMap (fun r => w[17*r+(n-1)%17]?)

def signAt (n : Nat) := z32.getD (n-1) ' '

def positions (w : Word) :=
  (List.range' 1 32).filter (fun n => (column w n).contains (signAt n))

def source := Lapses.raw
def part := source.take 390

def carried := (positions source).map signAt

def old (c : Char) := (Lapses.key.lookup c).getD ' '

def Keeps (k : Key Char) := ∀ c ∈ carried, k c = old c

def score (k : Key Char) (p : Placement) :=
  (words p).countP (fun t => k (original t.1) != t.2)

def best (p : Placement) := if p.1 < p.2 then 3 else 2

def tight (p : Placement) := p ∈ [(13,7),(13,21),(13,23)]

def Cost : Prop :=
  (∀ p, layout p → ∀ k, Keeps k → best p ≤ score k p ∧ (best p = score k p → tight p)) ∧
  (∀ p, tight p → layout p ∧ ∃ k, Keeps k ∧ (∀ c ∈ z13 ++ z32,
    k c ∈ "ABCDEFGHIJKLMNOPQRSTUVWXYZ".toList) ∧ score k p = best p)

def Observation : Prop :=
  positions source = [2,3,5,7,9,10,15,17,20,22,23,27,28,29,31] ∧
  positions part = positions source ∧
  (z32.filter (fun c => z13.contains c && source.contains c)) = "AMEz".toList ∧
  (carried.filter (fun c => z13.contains c)) = "AMEz".toList ∧
  carried.Nodup ∧ (carried.map old) = "IFLIWHGASBXETDE".toList

abbrev Triple := Nat × Nat × Nat

def available (caps : Bool) :=
  (List.range' 1 32).filter (fun n => z32.count (signAt n) == 1 && (signAt n).isUpper == caps)

def triple (p : Triple) :=
  p.1 ∈ available true ∧ p.2.1 ∈ available true ∧ p.2.2 ∈ available true ∧
  p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2

def shows (c : Char) (n : Nat) := c ∈ column source n

def agrees (p : Triple) := shows 'A' p.1 ∧ shows 'E' p.2.1 ∧ shows 'M' p.2.2

def spaced (p : Triple) :=
  (p.1 + 1 = p.2.1 ∨ p.1 + 1 = p.2.2) ∧
  (p.2.1 + 2 = 29 ∨ p.2.2 + 2 = 8 ∨ 8 + 2 = p.1)

def seven : List Triple := [(9,27,10),(15,27,16),(16,27,17),(17,27,18),(20,27,21),(21,27,22),(30,27,31)]

def hits : List Triple := [(9,27,10),(17,27,18),(30,27,31)]

def contacts (d : Nat) :=
  (z13.zip (z13.drop d)).filter (fun p => z32.contains p.1 && z32.contains p.2)

def Shared : Prop :=
  Size triple 2730 ∧ Size (fun p => triple p ∧ agrees p) 194 ∧
  Size (fun q : Triple × Nat => triple q.1 ∧ q.2 ∈ available false) 30030 ∧
  Size (fun q : Triple × Nat => (triple q.1 ∧ agrees q.1) ∧ q.2 ∈ available false ∧ shows 'z' q.2) 776 ∧
  contacts 1 = [('A','E'),('A','M')] ∧ contacts 2 = [('E','z'),('M','['),('[','A')] ∧
  (∀ p, (triple p ∧ spaced p) ↔ p ∈ seven) ∧
  (∀ p, (triple p ∧ spaced p ∧ agrees p) ↔ p ∈ hits) ∧
  shows 'z' 29 ∧ '[' ∉ source

def Partial : Prop :=
  Size (fun p => layout p ∧ ∃ k : Key Char, (∀ c ∈ carried, c ∈ z13 → k c = old c) ∧
    score k p = 0) 58

end Zodiac.Columns
