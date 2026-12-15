import Zodiac.Counting.Trials

namespace Zodiac.Counting

open Misprint

def number (stock : Bool) (p : Placement) (e : Extra) :=
  if stock then Limited p e else Count p e upper

def subtotal (stock : Bool) (ts : List Trial) :=
  (ts.map (fun t => number stock t.1 t.2)).sum

set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

theorem ordinarySum :
    subtotal false ordinary = 527033202122304000 ∧
    subtotal true ordinary = 341571238907289976 := by decide +kernel

theorem overlapSum :
    subtotal false (pairs.map pair) = 48729600 ∧
    subtotal true (pairs.map pair) = 17136984 := by decide +kernel

theorem phraseSum :
    subtotal false phrases = 4826511360000 ∧
    subtotal true phrases = 2640537440640 := by decide +kernel

end Zodiac.Counting
