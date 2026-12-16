import Zodiac.Ends.Mismatch

namespace Zodiac.Ends

open Rotation

def centered (x : Word) := x.getD 4 ' ' = '0' ∧ x.getD 6 ' ' = '0' ∧ x.getD 8 ' ' = '0'

def parity (x : Word) (labels : Word) :=
  ∀ i ∈ List.range x.length, x.getD i ' ' ∈ labels → i % 2 = 1

def light := ['z','[','K']
def singles := 'E' :: light

def mask (x : Word) := x.Perm z13 ∧ parity x light ∧ centered x

def test (x : Word) :=
  reduced x.eraseDups outgoing = outgoing ∧ predict x.eraseDups outgoing = outgoing ∧
  ∃ r ∈ List.range 13, 4 ≤ recovered x r

def countPattern (x : Word) :=
  ∀ i ∈ List.range 13, x.count (x.getD i ' ') = z13.count (z13.getD i ' ')

def Rebuild : Prop :=
  (∀ x, mask x ∧ test x ↔ x = z13) ∧
  (∀ x, x.Perm z13 ∧ parity x singles ∧ centered x ∧ test x ↔ x = z13) ∧
  (∀ x, x.Perm z13 ∧ countPattern x ∧ test x ↔ x = z13)

def SeparateMarks : Prop :=
  ∀ x, x.Perm z13 → reduced x.eraseDups outgoing = outgoing →
    parity x ['z','['] → separate x

end Zodiac.Ends
