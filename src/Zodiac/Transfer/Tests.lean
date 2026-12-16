import Zodiac.Transfer.Cycles

namespace Zodiac.Transfer

open Rotation Overlap
open Inverse (atPos)
open Forward (Near fill change clean edits)
open Local (menu joins text headText)
open Grammar (Expr)

set_option maxRecDepth 32768
set_option maxHeartbeats 120000000
set_option synthInstance.maxSize 4096

variable {w u v t x y z : Word} {a b c : Char} {k : Key Char} {i j n : Nat} {d : Bool}
variable {q r : Expr} {s : String} {p : Slot} {g : Record}

def either (a b : Char) := a == b || a == ' ' || b == ' '

def loose (v : Word) (i j : Nat) := either (atPos v i) (atPos v j)

def aligned (v : Word) (p : Slot) := loose v p.1 31 && loose v (p.1+1) p.2

def guess (v : Word) (p : Slot) :=
  if atPos v 5 == ' ' then atPos v 13 else
  if atPos v 13 == ' ' then atPos v 5 else
  if atPos v p.1 == ' ' then atPos v 31 else
  if atPos v 31 == ' ' then atPos v p.1 else
  if atPos v (p.1+1) == ' ' then atPos v p.2 else
  if atPos v p.2 == ' ' then atPos v (p.1+1) else ' '

def accepted (g : Record) (w v : Word) :=
  conflict g v || reversed g v ||
    (g.1 == Survivor.tape && v == Survivor.literal && w == Survivor.phrase)

def certain (w v : Word) (p : Slot) :=
  !(aligned v p) || (region p).all fun g => accepted g w (fill v (guess v p))

def enough (v : Word) :=
  v.length == 32 && loose v 5 13 && (loose v 0 31 || loose v 1 31 || loose v 2 31)

def lookup (f : Nat → Char) :=
  either (f 5) (f 13) && (either (f 0) (f 31) || either (f 1) (f 31) || either (f 2) (f 31))

def stamp (f : Nat → Char) := (List.range 32).map f

def decideCase (w : Word) (f : Nat → Char) :=
  !lookup f || slots.all (certain w (stamp f))

def extra (w : Word) (i j : Nat) :=
  if j = i then ' ' else atPos w (if j < i then j else j-1)

def missing (w : Word) (i j : Nat) := atPos w (if j < i then j else j+1)

def steady (w : Word) (i j : Nat) :=
  if j = i then ' ' else atPos w j

def swap (w : Word) (i j : Nat) :=
  atPos w (if j = i then j+1 else if j = i+1 then j-1 else j)

def trials (w : Word) :=
  if w.length == 31 then (List.range 32).all fun i => decideCase w (extra w i)
  else if w.length == 33 then (List.range 34).all fun i => decideCase w (missing w i)
  else (List.range 33).all fun i => decideCase w (steady w i) && decideCase w (swap w i)

def solved (w : Word) :=
  !(w.contains ' ') && !(enough w && slots.any (aligned w)) && trials w

def nine (w : Word) (j : Nat) := Whole.pair w 0 j || Whole.pair w 1 j || Whole.pair w 2 j

def coarse (w : Word) (n : Nat) :=
  if n == 31 then Whole.pair w 4 12 || Whole.pair w 5 12 || Whole.pair w 5 13 || nine w 30
  else if n == 32 then Whole.pair w 5 13 || nine w 31
  else n == 33 && (Whole.pair w 6 14 || Whole.pair w 5 14 || Whole.pair w 5 13)

def test (a b : Word) :=
  let n := a.length + b.length
  !(31 ≤ n && n ≤ 33 && coarse (a++b) n) || solved (a++b)

def batch (d : Bool) (q : Expr) :=
  joins.all fun s => (menu (!d)).all fun r => test (headText d q s) (Grammar.term (!d) r)

end Zodiac.Transfer
