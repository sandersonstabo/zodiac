import Zodiac.Local.Statements

namespace Zodiac.Local

open Rotation Window Inverse
open Grammar (Expr Shape choices term fitting connects present)

set_option maxRecDepth 32768
set_option maxHeartbeats 84000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {pad d : Bool} {u v w x y z : Word} {i j n : Nat} {a b c : Char}
variable {p q : Expr} {m : Shape} {s : String}

def probe (w : Word) (i j : Nat) :=
  if i ≤ j then atPos w (j-i) else ' '

def allowed (c : Char) := c == ' ' || domain.contains c

def screen (w : Word) (i : Nat) :=
  let a := probe w i 13
  let b := probe w i 5
  allowed a && allowed (probe w i 25) && allowed (probe w i 31) &&
    (a == ' ' || b == ' ' || a == b)

def minSize (d : Bool) := if d then 6 else 7

def starts (d : Bool) (q : Expr) (s : String) :=
  let w := headText d q s
  (List.range (33 - (w.length + minSize (!d)))).filter (screen w)

def follow (d : Bool) (q : Expr) (s : String) (i : Nat) :=
  (menu (!d)).filterMap fun p =>
    let v := term (!d) p
    let u := headText d q s
    if decide (i + (u.length + v.length) ≤ 32) && screen (u ++ v) i then some (i,q,s,p) else none

def stage (d : Bool) (q : Expr) :=
  joins.flatMap fun s => (starts d q s).flatMap (follow d q s)

def rows (d : Bool) : List Row := (menu d).flatMap (stage d)

def through (w : Word) (i : Nat) :=
  let a := probe w i 13
  !(['L','S'].contains a) || ((List.range 7).any fun j =>
    let b := probe w i (6+j)
    b == ' ' || b == a)

def reduced := (rows true).filter (fun r => through (entry true r) r.1)
def last := reduced.filter (fun r => decide ((entry true r).count 'A' ≤ 4))

def four : List Row := [finalRow,(9,("AN",false),"AND",("A",false)),
  (7,("HALF",false),"AND",("A",false)),(6,("AHALF",false),"AND",("A",false))]

end Zodiac.Local
