import Zodiac.Lapses.Complete

namespace Zodiac.Lapses

def position (bit : Nat) := (sites.getD bit (0,' ',' ')).1

def target (bit : Nat) := (sites.getD bit (0,' ',' ')).2.2

def before (bit : Nat) (m : Mask) :=
  ((trace (target bit)).takeWhile (· != .replacement bit) |>.filterMap (read m)).length

def predicted (m : Mask) (c : Schedule) (bit : Nat) :=
  atSlot c (target bit) (before bit m % (pool (target bit)).length)

def changes (m : Mask) (c : Schedule) :=
  [0,1,3,5].map fun b =>
    (position b,raw.getD (position b - 1) ' ',predicted m c b)

def Prediction : Prop :=
  ∀ m c, legal c → complete m c = 16 →
    ([0,1,3,5].all (chosen m) = true ∧
    changes m c = [(98,'8','7'),(108,'E','F'),(147,'8','7'),(233,'N','H')])

end Zodiac.Lapses
