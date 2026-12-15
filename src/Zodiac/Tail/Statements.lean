import Zodiac.Columns.Statements

namespace Zodiac.Tail

open Rotation Counting Columns

abbrev Choice := Word × Word × Word × Word

def last := source.drop 390
def decoded := Lapses.literal.drop 390
def slice (c : Char) (w : Word) :=
  ((decoded.zip w).filter (fun p => p.1 == c)).map Prod.snd

def actual : Choice := (slice 'E' last,slice 'I' last,slice 'T' last,slice 'H' last)

def Allowed (v : Choice) :=
  v.1.Perm actual.1 ∧ v.2.1.Perm actual.2.1 ∧ v.2.2.1.Perm actual.2.2.1 ∧ v.2.2.2.Perm actual.2.2.2

def support (ns : List Nat) (w : Word) :=
  (ns.zip w).countP fun t => (column part (390 + t.1)).contains t.2

def score (v : Choice) :=
  support [2,4,5,10,15] "VXrq=".toList +
  support [1,3,7,9,11] v.1 + support [6,16,18] v.2.1 +
  support [8,12,17] v.2.2.1 + support [13,14] v.2.2.2

def block (v : Choice) :=
  ['q',v.1.getD 4 ' ',v.2.2.1.getD 1 ' ',v.2.2.2.getD 0 ' '] = (part.drop 127).take 4

def Counts : Prop :=
  decoded = "EBEORIETEMETHHPITI".toList ∧ last = "6VEXr9WI6qEHM)=UIk".toList ∧
  last.map old = decoded ∧ (part.drop 127).take 4 = "qEHM".toList ∧
  (390+9)%17 = 127%17 ∧ score actual = 12 ∧ block actual ∧
  Size Allowed 1080 ∧
  Size (fun v => Allowed v ∧ 12 ≤ score v) 324 ∧
  Size (fun v => Allowed v ∧ block v) 72 ∧
  Size (fun v => Allowed v ∧ 12 ≤ score v ∧ block v) 57

def aligns (w : Word) :=
  [(w.getD 0 ' ',w.getD 11 ' '),(w.getD 2 ' ',w.getD 10 ' '),(w.getD 7 ' ',w.getD 12 ' ')]

def circles (w : Word) := [w.getD 4 ' ',w.getD 6 ' ',w.getD 8 ' ']

def breaks (w : Word) := (aligns w).countP (fun p => p.1 != p.2)

def Weak : Prop :=
  z13 = "AENz0K0M0[NAM".toList ∧
  ((List.range 6).filter (fun i => circles (decoded.drop i) == "EEE".toList)) = [2] ∧
  aligns (decoded.drop 2) = [('E','H'),('R','H'),('M','P')] ∧
  breaks (decoded.drop 2) = 3 ∧
  ∀ n ∈ List.range 6, ExactMinimum (z13.zip ((decoded.drop n).take 13))
    ([3,5,3,4,3,5].getD n 0)

end Zodiac.Tail
