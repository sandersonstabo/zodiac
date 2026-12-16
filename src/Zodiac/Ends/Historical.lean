import Zodiac.Ends.Rebuild

namespace Zodiac.Ends

open Rotation Counting

def historical (x : Word) := x.Perm z13 ∧ centered x ∧ parity x ['[']

def Historical : Prop :=
  ∀ x, historical x ∧ test x ∧ follows x.eraseDups ↔ x = z13

def crosses (x : Word) := x.getD 0 ' ' ≠ 'z' ∧ x.getD 1 ' ' ≠ 'z' ∧ x.getD 2 ' ' ≠ 'z'

def Minimum : Prop :=
  ∀ x, x.Perm z13 → predict x.eraseDups outgoing = outgoing → follows x.eraseDups → crosses x

def MaskSizes : Prop :=
  Size historical 272160 ∧ Size mask 75600 ∧
  Size (fun x => x.Perm z13 ∧ parity x singles ∧ centered x) 32400 ∧
  Size (fun x => x.Perm z13 ∧ countPattern x) 2160

end Zodiac.Ends
