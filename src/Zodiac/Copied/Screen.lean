import Zodiac.Copied.Alignment

namespace Zodiac.Copied

open Rotation Runs Window Inverse
open Forward (Near clean fill edits)
open Whole (phrase masks guess)
open Exempt (value)

set_option maxRecDepth 32768
set_option maxHeartbeats 90000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {m u v w x y z : Word} {i j n : Nat} {a b c : Char}

def slots := [0,1,5,13,25,31]
def inner := "Ok[AMf8?O".toList
def fromX := [('M',"?FjELz".toList),('A',"J8".toList)]
def fromY := "XDzW".toList

def collision (y : Word) (c : Char) (t : Word) := t.any (fun b => value y c == value y b)

def stopped (y : Word) (i : Nat) :=
  (fromX.any fun p => collision y p.1 p.2) ||
  (i != 5 && i != 13 && collision y 'O' fromY)

def test (w m : Word) :=
  let i := m.idxOf ' '
  slots.contains i && (stopped (fill m (guess m)) i ||
    (w == sentence && i == 5 && m.length == w.length + 1))

def guarded (w : Word) := (masks w).all (test w)

end Zodiac.Copied
