import Zodiac.Ends.Combination

namespace Zodiac.Ends

open Rotation

def sight (x : Word) (r : Nat) (p : Nat × Char) :=
  x.getD ((((z32.take p.1).filter (fun c => z32.count c == 1)).length + r) % 13) ' ' == p.2

def visible (x : Word) (r : Nat) := (fixedSigns.filter (sight x r)).length

def recovered (x : Word) (r : Nat) := ((markedCells original).filter (sight x r)).length

def separate (x : Word) := ∀ r ∈ List.range 13, visible x r ≤ 1

def reverseTest (x : Word) (r : Nat) :=
  x.Perm z13 ∧ separate x ∧ r ∈ List.range 13 ∧ 4 ≤ recovered x r ∧
  reduced x.eraseDups outgoing = outgoing

def firstLast (x : Word) :=
  x.take 2 = "AE".toList ∧ x.drop 11 = "AM".toList

def paired (x : Word) (d : Nat) := (markedCells original).any fun a =>
  (markedCells original).any fun b => a.1+d == b.1 && (x.zip (x.drop d)).contains (a.2,b.2)

def Frame : Prop :=
  reverseTest z13 6 ∧
  ∀ x r, reverseTest x r →
    firstLast x ∧ r = 6 ∧ (x.getD 3 ' ' = 'z' ∨ x.getD 10 ' ' = '[') ∧
    paired x 1 ∧ paired x 2

def Mismatch : Prop :=
  ∀ x r, reverseTest x r → predict x.eraseDups outgoing = outgoing →
    x.eraseDups.take 2 = "AE".toList ∧ x.eraseDups.drop 6 = "M[".toList ∧
    project x.eraseDups before ≠ incoming ∧
    (follows x.eraseDups ↔ project x.eraseDups before = "AENzKM".toList)

end Zodiac.Ends
