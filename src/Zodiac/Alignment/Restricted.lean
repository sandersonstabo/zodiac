import Zodiac.Alignment.Statements

namespace Zodiac.Alignment

def capitals : List Slot :=
  (List.finRange 26).filter fun i => ((singles z32).getD i.val ' ').isUpper

def tied (p : Placement) : Prop :=
  p.1 ∈ capitals ∧ p.2.1 ∈ capitals ∧ p.2.2.1 ∈ capitals ∧
  p.2.2.2.1 = seat '[' ∧ p.2.2.2.2 = seat 'z'

def marked (a e m : Char) : Placement := (seat a,seat e,seat m,seat '[',seat 'z')

def six := [marked 'A' 'E' 'M', marked 'H' 'E' 'M',
  marked 'M' 'L' 'F', marked 'M' 'L' 'H', marked 'E' 'L' 'F', marked 'E' 'L' 'H']

def Restricted : Prop :=
  (∃ ps : List Placement, ps.Nodup ∧ ps.length = 2730 ∧
    ∀ p, p ∈ ps ↔ tied p ∧ (elements p).Nodup) ∧
  six.Nodup ∧ six.length = 6 ∧ observed ∈ six ∧
  (∀ p, (tied p ∧ ∃ r, Accept .four r p) ↔ p ∈ six) ∧
  (∀ p, (tied p ∧ ∃ r, Accept .close r p) ↔ p ∈ six) ∧
  (∀ p, tied p → ∀ r, ¬ Accept .perfect r p)

end Zodiac.Alignment
