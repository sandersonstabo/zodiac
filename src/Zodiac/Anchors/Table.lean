import Zodiac.Anchors.Fills
import Zodiac.Covering.Transfer
import Zodiac.Spelling.Window

namespace Zodiac.Anchors

open Rotation Clues Spelling Counting
open Covering (Spot spots)

def baseLine (p : Spot) := outline ++ Covering.pins p
def blanks (p : Spot) := (Covering.pins p).filter fun q => q.1 == 'E' || q.1 == '['
def use (x y : Char) (g : Mask) : Bool :=
  g.all fun p => p.2 == (if p.1 == 'E' then x else y)

def viableSpots := spots.filter fun p => decide (Coherent (baseLine p))

def eTag (x : Char) : Mask := [('E',x)]
def hTag (y : Char) : Mask := [('[',y)]

def groups := List.replicate 38 ([] : Mask) ++
  List.replicate 13 (hTag 'S') ++ List.replicate 7 (hTag 'I') ++
  List.replicate 11 (eTag 'S') ++ List.replicate 6 (eTag 'E') ++
  List.replicate 9 (eTag 'I') ++ List.replicate 7 (eTag 'N') ++
  [hTag 'S' ++ eTag 'S',eTag 'S' ++ hTag 'S',hTag 'S' ++ eTag 'E',
   eTag 'N' ++ hTag 'S',eTag 'I' ++ hTag 'S',hTag 'I' ++ eTag 'S',hTag 'I' ++ eTag 'E']

set_option maxRecDepth 8192
set_option maxHeartbeats 16000000


theorem grouped : (viableSpots.map blanks).Perm groups := by decide +kernel

end Zodiac.Anchors
